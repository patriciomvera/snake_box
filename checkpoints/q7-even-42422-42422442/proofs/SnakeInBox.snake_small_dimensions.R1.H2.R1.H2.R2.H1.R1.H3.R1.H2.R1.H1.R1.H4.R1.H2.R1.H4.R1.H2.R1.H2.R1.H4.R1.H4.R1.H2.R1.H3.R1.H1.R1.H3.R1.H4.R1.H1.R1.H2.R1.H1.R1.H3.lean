import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s42191 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248952513) (lf 1099005863165591656) (lf 90117)) (node (lf 123705863954577) (lf 878301994170105896) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111478853765) (lf 1144024268058640456) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 17181696048) (lf 7047258181) (lf 7047258181))) (node (node (lf 40134926082057) (lf 3244337) (lf 1044942872669356080) (lf 40134926082057)) (node (lf 57727112241161) (lf 1008900884195442704) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480325) (lf 1004407179635572744) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 630578718380752904) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593097067841052682) (lf 3162467) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 100617462112403) (lf 131952670539816) (lf 100617462112403) (lf 100617462112403)) (node (lf 9003002018649834406036) (lf 122606285127700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 1153049057083326472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 107213927677976) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 139653010145376) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1062965521542905892) (lf 1728715) (lf 1728715)) (node (lf 135256306680024) (lf 81367618945044) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1335435) (lf 3178765) (lf 140748494602276) (lf 1335435)) (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 9298059832039456702516) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 127557509644344) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 3375425) (lf 8781713126461723738162) (lf 110512261177481)) (node (lf 128104447402121) (lf 112160387203096) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714443) (lf 122606285062156) (lf 16040714443) (lf 16040714443)) (node (lf 139104127639725) (lf 801728703729385480) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (node (lf 3825639445) (lf 109963242962996) (lf 3825639445) (lf 3825639445)) (node (lf 1827033) (lf 1044957719029415956) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 140748226920460) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 1409091) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 954857689606422558) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 950367284655325222) (lf 16980386013) (lf 16980386013)) (node (lf 8389615725) (lf 801730904363253796) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 855775192826708006) (lf 9463472261)) (node (lf 125906229502117) (lf 1144026468625399884) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 9371900858127027437632) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 1071972722542493758) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3539273) (lf 8781695118660283990078) (lf 11476770955)) (node (lf 95119165653132) (lf 1080958478770372632) (lf 95119165653132) (lf 95119165653132)) (node (lf 16174915785) (lf 1044957718492545036) (lf 16174915785) (lf 16174915785)) (node (lf 1957999) (lf 7010510420318724866056) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 122607493185586) (lf 5973385241) (lf 5973385241)) (node (lf 16980549813) (lf 87970460139534) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969714099905612644488) (lf 14228414548) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551833759) (lf 8855301933377975222302) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 116009885696042) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902529118) (lf 97867272699952) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 97860293378096) (lf 10134560903)) (node (lf 127004935774343) (lf 113259361976336) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772278987) (lf 116009215262728) (lf 15772278987) (lf 15772278987)) (node (lf 15638241449) (lf 1071984268823871592) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635782310) (lf 112160789856286) (lf 130854635782310) (lf 130854635782310)) (node (lf 696403) (lf 950357387439915022) (lf 696403) (lf 696403)) (node (lf 17114718443) (lf 882780298319167496) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801155093) (lf 13087408144) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 113263388508236) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 17181696160) (lf 761883) (lf 761883)) (node (lf 2023607) (lf 8781695092272004923406) (lf 2023607) (lf 2023607))) (node (node (lf 86441664369572064459407374) (lf 810737553727979550) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1597507) (lf 9298023796645367906344) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 116010422517808) (lf 1990885) (lf 1990885)) (node (lf 141304359002353) (lf 107762877497400) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 140753327358060) (lf 155659)) (node (lf 123708011454617) (lf 112161730093132) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 1135020367338766414) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1004407182454145074) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432583) (lf 3359031) (lf 1099005860212703280) (lf 84122371432583)) (node (lf 31338833158153) (lf 9297969740255699828752) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906480269) (lf 1062965519663857672) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 720654014831771656) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 3342691) (lf 9731956871) (lf 9731956871)) (node (lf 819754100241744018) (lf 12215222326) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 729159) (lf 950352989795991572) (lf 729159) (lf 729159)) (node (lf 16175194345) (lf 720654015100207116) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080563207) (lf 900827138058944536) (lf 2080563207) (lf 2080563207)) (node (lf 417835) (lf 6641584558137745408030) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1098994318561935396) (lf 1663131) (lf 1663131)) (node (lf 8523849851) (lf 801722101290909716) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 1153019372147982372) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1135014320695902262) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 9298086854736732602422) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 130856044576824) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454313395251101828) (lf 3547567) (lf 1062953972912341048) (lf 7379454313395251101828)) (node (lf 1044928033423917192) (lf 131951596797976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092016033906830) (lf 1004396184787566604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091597) (lf 1044923083607834632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175837705) (lf 3375473) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852171301) (lf 123157382692916) (lf 7852171301) (lf 7852171301)) (node (lf 1728711) (lf 1098994317488193556) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 1153014972490792972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988180) (lf 12215148598) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309023) (lf 1144008873956327454) (lf 4228309023) (lf 4228309023)) (node (lf 1135030266232471756) (lf 1062965521677123622) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224768245) (lf 91270202916902) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 10000375941) (lf 3473689) (lf 140748628885542) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 1144037463741677664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 9371954907919625748556) (lf 15638143177) (lf 15638143177)) (node (lf 13282160193960349040712) (lf 140751649882174) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 3457357) (lf 1153055657777070142) (lf 13624270987)) (node (lf 129753983254668) (lf 9297969744653746339864) (lf 129753983254668) (lf 129753983254668)) (node (lf 16174915729) (lf 1099000914021089292) (lf 16174915729) (lf 16174915729)) (node (lf 69826438324303) (lf 8560054936911655288840) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 116561118134336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 122608298491966) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 7010510423617259749390) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972865490711117960) (lf 15033172035) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362592313) (lf 9298113863140357341214) (lf 4362592313) (lf 4362592313)) (node (lf 17248821469) (lf 950367284923760682) (lf 17248821469) (lf 17248821469)) (node (lf 115457101795695841518534718) (lf 127554087092272) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 1071954575231434800) (lf 11208351879)) (node (lf 127005875298439) (lf 138548129792016) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336231399437) (lf 950350789967396872) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 140753059340392) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918813498284261508) (lf 3359067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416572945) (lf 131951999451166) (lf 35737416572945) (lf 35737416572945)) (node (lf 1990867) (lf 1004407180038225934) (lf 1990867) (lf 1990867)) (node (lf 16040911055) (lf 1098953083654176776) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516071190675) (lf 878300893047848976) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 138552156323916) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 1004396186398179364) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 801728704534691860) (lf 17114783927) (lf 17114783927))) (node (node (lf 88521357582479) (lf 878301993499017246) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663171) (lf 9371873823335123632168) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 116011227922480) (lf 1990887) (lf 1990887)) (node (lf 17249067233) (lf 134151156957240) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 7010510435711887654948) (lf 1204357)) (node (lf 1008911880453079192) (lf 139649520787582) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 1144037462198173792) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1044957721042681906) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111943) (lf 3178809) (lf 140753863868464) (lf 110512261111943)) (node (lf 57728186064937) (lf 9298239956233342550032) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 1098994316682887176) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 1152999579059339272) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10671480971) (lf 3342697) (lf 10671480971) (lf 10671480971)) (node (lf 1089971177395601554) (lf 13825835086) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974931) (lf 950357387842568212) (lf 974931) (lf 974931)) (node (lf 17248952557) (lf 765699906978791436) (lf 17248952557) (lf 17248952557))) (node (node (lf 10268893319) (lf 1135014318682636312) (lf 10268893319) (lf 10268893319)) (node (lf 532533) (lf 7822176178857304195102) (lf 532533) (lf 532533)) (node (lf 6510321749) (lf 950352991003951142) (lf 6510321749) (lf 6510321749)) (node (lf 17114833147) (lf 140747420925972) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 1098968476816965668) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 954870336271843392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12101532535098123534344) (lf 9372080996614564446262) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577798375) (lf 17181597752) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3260741) (lf 1062977062656868408) (lf 1138699)) (node (lf 1342130965958639626) (lf 9297870665461944008728) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893214353) (lf 1004400582834143244) (lf 13893214353) (lf 13893214353)) (node (lf 139104127590573) (lf 140748226887688) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225005488064790536) (lf 3506545) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134702322573477) (lf 105565330604086) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 122606553661476) (lf 2023647) (lf 2023647)) (node (lf 13724936101521842143284) (lf 1044912086343680012) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 88520954929301) (lf 12885450816) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575607) (lf 7600878300367170224158) (lf 12953575607) (lf 12953575607)) (node (lf 1040479) (lf 1098994318696153126) (lf 1040479) (lf 1040479)) (node (lf 9445872513900345131228) (lf 1071947981517602854) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 1153052357631524902) (lf 13221666949)) (node (lf 10847144912192706764834) (lf 86871082516496) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560262138234951729288) (lf 9298239993616737894484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 1062972120760156228) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797105876965343236) (lf 3457359) (lf 1153052362060709992) (lf 9887797105876965343236)) (node (lf 12819193999) (lf 9371900836136794882072) (lf 12819193999) (lf 12819193999)) (node (lf 16175079569) (lf 122606285078542) (lf 16175079569) (lf 16175079569)) (node (lf 140203907735787) (lf 1044909887320358920) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 139650862661696) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 127558315409512) (lf 15101272265) (lf 15101272265)) (node (lf 9298262528114529304756) (lf 140747018207246) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671579283) (lf 16912769148) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 6715425583125804515368) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9445746397716005191840) (lf 1062965521945559082) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 140204578889967) (lf 17181179952) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 127550328602672) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 8264898028930557345808) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601153092) (lf 116007603929096) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449976939) (lf 1099008066416705644) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401540) (lf 3318163) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381381648) (lf 98967321215016) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 64327672045637) (lf 1062965520066510862) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856946281) (lf 8707718961494147710984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235077) (lf 918841536031588368) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542185) (lf 138552290541646) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 116009483042852) (lf 1827037) (lf 1827037)) (node (lf 17249001705) (lf 1044923084413141012) (lf 17249001705) (lf 17249001705))) (node (node (lf 8191210140627843104918) (lf 918841536971112478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 9298167911833444024360) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 127557509644336) (lf 1925315) (lf 1925315)) (node (lf 141304358772929) (lf 1071961175657136190) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 90163711967268) (lf 1204359)) (node (lf 303139) (lf 1008905283517022260) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 8265006135112823734324) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 116011227922488) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 3359035) (lf 140749434191922) (lf 110511187370117)) (node (lf 89464347790445215167578120) (lf 98966247473176) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12322848423038629232654) (lf 1004380791624548364) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429788193594314358860) (lf 738678308946083848) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 113810124955783) (lf 3260781) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557187621) (lf 16912842876) (lf 3557187621) (lf 3557187621)) (node (lf 581655) (lf 1004407180440879124) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 1044923083876270092) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546503) (lf 11275624488) (lf 10671546503) (lf 10671546503)) (node (lf 173731159212084) (lf 9371702681051725103134) (lf 173731159212084) (lf 173731159212084)) (node (lf 8389369941) (lf 116009617260582) (lf 8389369941) (lf 8389369941)) (node (lf 17114816747) (lf 8781695095570539806740) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 91263223595046) (lf 4630618117)) (node (lf 125905692598437) (lf 1144021520621748288) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 9298077853035035983936) (lf 15638012103) (lf 15638012103)) (node (lf 16040911047) (lf 1044951124778221630) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885902347) (lf 3408201) (lf 140753863868472) (lf 2885902347)) (node (lf 95119232770189) (lf 819749700382408728) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079631) (lf 1004407179904008204) (lf 16175079631) (lf 16175079631)) (node (lf 9298240007368016167084) (lf 8560027915313891016712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 88520417992841) (lf 3228021) (lf 88520417992841) (lf 88520417992841)) (node (lf 134152566751396) (lf 116560447045686) (lf 134152566751396) (lf 134152566751396)) (node (lf 2023575) (lf 122606956314666) (lf 2023575) (lf 2023575)) (node (lf 139104664576213) (lf 8781695091172493295628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119307817394325) (lf 13691543628) (lf 119307817394325) (lf 119307817394325)) (node (lf 17114341567) (lf 7379562407478526738462) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 116009885630506) (lf 2089183) (lf 2089183)) (node (lf 1139548161054703836) (lf 93469226237994) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 882798990016839722) (lf 2617319431)) (node (lf 11342766215) (lf 100065222246416) (lf 11342766215) (lf 11342766215)) (node (lf 5302214667) (lf 1004379691844468744) (lf 5302214667) (lf 5302214667)) (node (lf 128108608430249) (lf 140751649931332) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1207006482650996740) (lf 3391829) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 16040583335) (lf 98966650126366) (lf 16040583335) (lf 16040583335)) (node (lf 1080987069697327248) (lf 1004393985898496014) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 140203907735759) (lf 140746615554056) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 130856850292846) (lf 14564270233) (lf 14564270233)) (node (lf 8523800631) (lf 1153025967741452302) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960965571011592206) (lf 17046683715) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922720) (lf 9371765736944066543656) (lf 140750441922720) (lf 140750441922720)) (node (lf 942183) (lf 1098994318964588586) (lf 942183) (lf 942183)) (node (lf 9445881521099197104318) (lf 1071954578587369522) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40134925950981) (lf 3309867) (lf 17180327984) (lf 40134925950981)) (node (lf 26940786663433) (lf 810742500590780432) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906480331) (lf 116007603994632) (lf 15906480331) (lf 15906480331)) (node (lf 16040960235) (lf 140753462091886) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794827) (lf 3473761) (lf 43432789794827) (lf 43432789794827)) (node (lf 11216124835161333628944) (lf 112161460944936) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762974726248130400632852) (lf 1098994317085540366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171752) (lf 1153029265873731592) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 954846693886673028) (lf 10939990040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94298575369917379513745432) (lf 138552693194836) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1810587) (lf 950367284521107492) (lf 1810587) (lf 1810587)) (node (lf 17248887001) (lf 738671706507608084) (lf 17248887001) (lf 17248887001))) (node (node (lf 88521357598865) (lf 1135014319085289502) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115943859833552900) (lf 819754099771097140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 130856849883184) (lf 1597603) (lf 1597603)) (node (lf 141304224686305) (lf 1062957274937262148) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 90119) (lf 17248821441) (lf 140753058922600) (lf 90119)) (node (lf 123708011454623) (lf 900827139132686376) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 954875282731991116) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 116010422566962) (lf 7047258149) (lf 7047258149))) (node (node (lf 79790579942186610048679940) (lf 3309873) (lf 1062957271447273520) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 1135001673762045968) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758931085) (lf 950367282642059272) (lf 13758931085) (lf 13758931085)) (node (lf 16040943819) (lf 7010393326728413020168) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 3195235) (lf 87420906365067) (lf 87420906365067)) (node (lf 133602945179827) (lf 138549740404776) (lf 133602945179827) (lf 133602945179827)) (node (lf 9002984002601856041108) (lf 950349691261059092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 1153051256106614792) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 878300893584719896) (lf 2080579607) (lf 2080579607)) (node (lf 516139) (lf 138554572243056) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1062972118612672548) (lf 2056403) (lf 2056403)) (node (lf 140753999036632) (lf 1044916484390125588) (lf 140753999036632) (lf 140753999036632)))) (node (node (node (lf 1597579) (lf 3195149) (lf 801730897383931940) (lf 1597579)) (node (lf 1368227) (lf 918841538581725238) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 7600923349557583544374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 127558314950712) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 3440961) (lf 1153055656971763762) (lf 110512261243017)) (node (lf 128104447385737) (lf 113259898847256) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714439) (lf 1004392886252634124) (lf 16040714439) (lf 16040714439)) (node (lf 130307900154029) (lf 87970057486344) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 3244399) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852204085) (lf 112162266251316) (lf 7852204085) (lf 7852204085)) (node (lf 1777863) (lf 1062965520469164052) (lf 1777863) (lf 1777863)) (node (lf 16846348531) (lf 747674507178983436) (lf 16846348531) (lf 16846348531))) (node (node (lf 31337759285257) (lf 1597612) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356211743) (lf 1008900885134966814) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 1004410480183771174) (lf 14832804045) (lf 14832804045)) (node (lf 8389566573) (lf 90170691354660) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 882796790993584166) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 1080980471888609364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 9372081002112122585152) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 1071979319612260414) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3375437) (lf 1153049060707205182) (lf 13624254603)) (node (lf 129753983303844) (lf 1135001674298916888) (lf 129753983303844) (lf 129753983303844)) (node (lf 13758963857) (lf 1062972117002059788) (lf 13758963857) (lf 13758963857)) (node (lf 62129856929871) (lf 8560036922513145774088) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930803) (lf 109964048269376) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288969) (lf 14161281080) (lf 6510288969) (lf 6510288969)) (node (lf 16443547861) (lf 1044923084010487822) (lf 16443547861) (lf 16443547861))) (node (node (lf 972865490711134356) (lf 14228676692) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17114325151) (lf 9298023791147809767454) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 122606955462698) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 10737877040) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 855781789896425520) (lf 11208302727)) (node (lf 12282290311) (lf 116557896908816) (lf 12282290311) (lf 12282290311)) (node (lf 13893197963) (lf 122606285029384) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 1071984269629177960) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552868493) (lf 3359063) (lf 112711552868493) (lf 112711552868493)) (node (lf 130853293572238) (lf 113260301500446) (lf 130853293572238) (lf 130853293572238)) (node (lf 942163) (lf 116008006647822) (lf 942163) (lf 942163)) (node (lf 16040943823) (lf 1044909887320424456) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836929063844724740) (lf 878288798419763216) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974220062870) (lf 116561923440716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 950350791846445092) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 1153049057485979662) (lf 17114783987) (lf 17114783987))) (node (node (lf 88521357615255) (lf 878300893987373086) (lf 88521357615255) (lf 88521357615255)) (node (lf 565315) (lf 9298077839840896450600) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 122607492284464) (lf 1876163) (lf 1876163)) (node (lf 141304359002337) (lf 127554087092280) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 140753461575790) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 112163273670732) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 1144027566593523790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 950367285460631602) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454791) (lf 3424567) (lf 140753058463792) (lf 92918464454791)) (node (lf 57728185999397) (lf 9371765723749927010320) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 1062972116733624328) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930661) (lf 639585917635510280) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671497359) (lf 3178857) (lf 10671497359) (lf 10671497359)) (node (lf 1089971177462849698) (lf 12886310976) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 974937) (lf 1004396185324437524) (lf 974937) (lf 974937)) (node (lf 17248952559) (lf 8559928838321111941132) (lf 17248952559) (lf 17248952559))) (node (node (lf 3691241495) (lf 918841536568459288) (lf 3691241495) (lf 3691241495)) (node (lf 352283) (lf 6715371534432717832222) (lf 352283) (lf 352283)) (node (lf 2056347) (lf 1099000915631702052) (lf 2056347) (lf 2056347)) (node (lf 1024123) (lf 9002812830075578630164) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3326221) (lf 855774093315080228) (lf 1089541)) (node (lf 10773132748219717271556) (lf 1144021519950659638) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12101532535098123534404) (lf 9371873831031705026614) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047274535) (lf 130856849883192) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793297612932) (lf 3178821) (lf 1044942872669356088) (lf 7379454317793297612932)) (node (lf 127554691580040) (lf 138548666662936) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893214409) (lf 116007872364556) (lf 13893214409) (lf 13893214409)) (node (lf 139104396091565) (lf 1062937482117349384) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1224988445433233416) (lf 3441009) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7852171285) (lf 131953475846196) (lf 7852171285) (lf 7852171285)) (node (lf 2023635) (lf 1099000914557960212) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 882782497342357516) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252196339615170568) (lf 13087719478) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8523341879) (lf 7084360459103108497438) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1062972118746890278) (lf 1826911) (lf 1826911)) (node (lf 139105067245805) (lf 91270202982438) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 1153029267886997542) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1144046259834699888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270217) (lf 9298113889528636407886) (lf 14564270217) (lf 14564270217)) (node (lf 13282160193960349040680) (lf 140752455188542) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 1153051260133146692) (lf 7453250302387237781643)) (node (lf 12819194023) (lf 7822284261949826400280) (lf 12819194023) (lf 12819194023)) (node (lf 16175079625) (lf 140752454778892) (lf 16175079625) (lf 16175079625)) (node (lf 69826438291535) (lf 74770549178376) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 123158187999296) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368585) (lf 116011631378500) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461493) (lf 8560054940210190172174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 9371900839435329765406) (lf 4362592305) (lf 4362592305)) (node (lf 15101304993) (lf 1004410480452206634) (lf 15101304993) (lf 15101304993)) (node (lf 141304358985975) (lf 129753110380592) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 140749434142768) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 139647641436176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625468997) (lf 1004393985495842824) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638012073) (lf 1071986467847127148) (lf 15638012073) (lf 15638012073))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 138549069316126) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728659) (lf 950367283044712462) (lf 1728659) (lf 1728659)) (node (lf 17114718415) (lf 140746615619592) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235091) (lf 878301992559493136) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558569) (lf 139651667968076) (lf 35737953558569) (lf 35737953558569)) (node (lf 614427) (lf 116009482977316) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 87970862792724) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014166282391) (lf 864780749256523806) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 9298113868637915480104) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 122608297689136) (lf 1892547) (lf 1892547)) (node (lf 17249067201) (lf 17181179960) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8560036937906308562980) (lf 1335429)) (node (lf 1008911880453079184) (lf 878301994975412276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 7084369478396991160372) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 1062965522482430002) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 3227961) (lf 855781789896474674) (lf 84122371432581)) (node (lf 57727649128457) (lf 86871619387416) (lf 57727649128457) (lf 57727649128457)) (node (lf 43435743043599) (lf 1099000913752653832) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749317144652) (lf 720657313366704136) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113810124955787) (lf 3178861) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 14228488276) (lf 1482805) (lf 1482805)) (node (lf 679959) (lf 116008409301012) (lf 679959) (lf 679959)) (node (lf 17248952553) (lf 87970325856268) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282175639) (lf 1144021517937393688) (lf 12282175639) (lf 12282175639)) (node (lf 1024065) (lf 8264898036627138740254) (lf 1024065) (lf 1024065)) (node (lf 6510321741) (lf 1004396186532397094) (lf 6510321741) (lf 6510321741)) (node (lf 16980599027) (lf 1153025968144105492) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 140748494667812) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 1008913531800387648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532535098123517960) (lf 7822320312737077985344) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257863) (lf 17181696056) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3293509) (lf 1071984262045827128) (lf 1006739467)) (node (lf 11611234443) (lf 7084306412609045069848) (lf 11611234443) (lf 11611234443)) (node (lf 15101190345) (lf 116007872430092) (lf 15101190345) (lf 15101190345)) (node (lf 130307497500845) (lf 6125057697579801018376) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 3359091) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 109963377180726) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826967) (lf 116009618112550) (lf 1826967) (lf 1826967)) (node (lf 16980549875) (lf 8560145011103226118156) (lf 16980549875) (lf 16980549875))) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 8855256897381701435422) (lf 106115691372703) (lf 106115691372703)) (node (lf 778271) (lf 1099000915765919782) (lf 778271) (lf 778271)) (node (lf 1153060609606975724) (lf 140748629737510) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 1071950177184907306) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 92368640737296) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 14965956656) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1071972722945146948) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797105876965343236) (lf 3490127) (lf 1153052362329145452) (lf 9887797105876965343236)) (node (lf 16040583339) (lf 9372080980121890029592) (lf 16040583339) (lf 16040583339)) (node (lf 1080987069697327304) (lf 950349690858405902) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16175194347) (lf 1062924286098276360) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 112163608428616) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 129756533358700) (lf 1843417) (lf 1843417)) (node (lf 2023543) (lf 855761998687174670) (lf 2023543) (lf 2023543))) (node (node (lf 10671579275) (lf 16913031292) (lf 10671579275) (lf 10671579275)) (node (lf 141300197744801) (lf 7379508369780556333096) (lf 141300197744801) (lf 141300197744801)) (node (lf 843877) (lf 1062972119015325738) (lf 843877) (lf 843877)) (node (lf 140204578824383) (lf 97867272749106) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1122313) (lf 3195179) (lf 129749620293680) (lf 1122313)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052438445024641036) (lf 122604673695752) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315742763) (lf 140753327775852) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 1369155863667154984) (lf 100066832859176) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 64327135043605) (lf 1062972117136277518) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 8781505937789120135176) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136316053) (lf 1008913528579162128) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 139651802185806) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 122606552809508) (lf 1810643) (lf 1810643)) (node (lf 17248985321) (lf 1098966279941685268) (lf 17248985321) (lf 17248985321))) (node (node (lf 8191210140627843104910) (lf 954870333990141982) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412128261) (lf 9371954888128416448552) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 127558314950704) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 1098982773421408318) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 855774093315014692) (lf 1335431)) (node (lf 319523) (lf 1144013272338382900) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 9298023803242437673012) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 122608297689144) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261111941) (lf 3391803) (lf 1153025970157371442) (lf 110512261111941)) (node (lf 89464347826477860678582280) (lf 100065759117336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12322920488879339945998) (lf 950340894631034892) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091627) (lf 747685508200841224) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706439) (lf 3309933) (lf 13892706439) (lf 13892706439)) (node (lf 3557187605) (lf 17047060606) (lf 3557187605) (lf 3557187605)) (node (lf 974871) (lf 950367283447365652) (lf 974871) (lf 974871)) (node (lf 7986896947) (lf 1062937482385784844) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282224791) (lf 13087604776) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 819749700785061918) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 122606687027238) (lf 8389369933) (lf 8389369933)) (node (lf 1144052860663513322) (lf 8781713109969049321492) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 2483200005) (lf 3227925) (lf 855775192826642470) (lf 2483200005)) (node (lf 99517145063557) (lf 954873085252239432) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512009) (lf 9371864829330008408128) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 1044957721847988286) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3424585) (lf 8560172060188781084734) (lf 5033517067)) (node (lf 130303739125925) (lf 927836091439497240) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101190289) (lf 950367282910494732) (lf 15101190289) (lf 15101190289)) (node (lf 8855504637150434525356) (lf 1153011673687425032) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731956873) (lf 3277173) (lf 9731956873) (lf 9731956873)) (node (lf 134152566751380) (lf 123157516910646) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002143725928598) (lf 14161281072) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664576181) (lf 1153049057351761932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280490633) (lf 13691805772) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200686117023) (lf 7527136360068471586846) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 122606955397162) (lf 1826975) (lf 1826975)) (node (lf 1153060609204256988) (lf 855777398426681386) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 1062942977796014122) (lf 2617368583)) (node (lf 15503532199) (lf 105562780467216) (lf 15503532199) (lf 15503532199)) (node (lf 13893214411) (lf 1004380791356112904) (lf 13893214411) (lf 13893214411)) (node (lf 16175145189) (lf 140752455237700) (lf 16175145189) (lf 16175145189))) (node (node (lf 95117487743115) (lf 3424597) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040386703) (lf 100066161770526) (lf 16040386703) (lf 16040386703)) (node (lf 1080987069697294480) (lf 950352989393338382) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17114734831) (lf 801715504221143048) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 107212584542232) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 131954818023496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777817) (lf 134154579869812) (lf 1777817) (lf 1777817)) (node (lf 2023667) (lf 8560172033800502018062) (lf 2023667) (lf 2023667))) (node (node (lf 10551960982613777399830) (lf 17047249022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922720) (lf 7379562412976084877352) (lf 140750441922720) (lf 140750441922720)) (node (lf 106994141370981130044981282) (lf 1099000916034355242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881518900173848766) (lf 1098976176351641650) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 882809985133166640) (lf 22541666230281)) (node (lf 57727649128487) (lf 819749699845537808) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980237) (lf 74773166489608) (lf 13758980237) (lf 13758980237)) (node (lf 16846266603) (lf 720652915320127496) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794823) (lf 3490145) (lf 43432789794823) (lf 43432789794823)) (node (lf 1466419) (lf 113260972589096) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 140751649488910) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171696) (lf 8707908112678497615880) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 954862087250813074) (lf 13087473688) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11511056563710617616424) (lf 139652204838996) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827019) (lf 1004410480049553444) (lf 1827019) (lf 1827019)) (node (lf 1153056760913527000) (lf 9002749779680795328532) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 106113677910169) (lf 1144001175226966046) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 900818893063913524) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 134154579509296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224686273) (lf 140750643003460) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 155655) (lf 141303419248833) (lf 1071986464424575084) (lf 155655)) (node (lf 106113677861009) (lf 1008913530189774888) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 1144026467081896012) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 122607492333618) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605864921497911300) (lf 3326257) (lf 140750642249776) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 1144008873016803344) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611405) (lf 1044951121154342920) (lf 15906611405) (lf 15906611405)) (node (lf 16040943787) (lf 8559919828922833928200) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 3228003) (lf 9731956875) (lf 9731956875)) (node (lf 133602810945683) (lf 139649252048936) (lf 133602810945683) (lf 133602810945683)) (node (lf 9003002017000365523092) (lf 950350790772703252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 1153052355618258952) (lf 16175194349) (lf 16175194349))) (node (node (lf 3691192343) (lf 878301993096364056) (lf 3691192343) (lf 3691192343)) (node (lf 516123) (lf 139654083887216) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 1071972720797663268) (lf 1728667) (lf 1728667)) (node (lf 140753864818904) (lf 1062930883168043028) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 1335443) (lf 3244301) (lf 8781451909986754379812) (lf 1335443)) (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 9298023804341949300790) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 129756532932664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6198790635083801870468) (lf 3506497) (lf 882809985133166648) (lf 6198790635083801870468)) (node (lf 92919873962120) (lf 116558433779736) (lf 92919873962120) (lf 92919873962120)) (node (lf 13893165199) (lf 1004393985764278284) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091621) (lf 855771899257929736) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854093) (lf 3285391) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864341) (lf 113261777895476) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023641) (lf 1062972117538930708) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 8560036924712169029644) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428896601853558792) (lf 12080930868) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956087) (lf 1080958479173025822) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980353237) (lf 1044951123167608870) (lf 16980353237) (lf 16980353237)) (node (lf 8389501021) (lf 1044925284241702948) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 1044926379994841126) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 1144030866671910996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906181) (lf 9371900862525073948744) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454227497) (lf 1098994320306765886) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403045515) (lf 3391821) (lf 1153051259730493502) (lf 10403045515)) (node (lf 129753983303820) (lf 1144008873553674264) (lf 129753983303820) (lf 129753983303820)) (node (lf 16175079629) (lf 1071979316256817164) (lf 16175079629) (lf 16175079629)) (node (lf 62129856897103) (lf 1153012773199069192) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715081) (lf 3375485) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 112163071557696) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 14966587448) (lf 6510288921) (lf 6510288921)) (node (lf 16443547829) (lf 140748226936846) (lf 16443547829) (lf 16443547829))) (node (node (lf 972861642219094152) (lf 15033172003) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019871287656606) (lf 9371810767442782191646) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 193520556818524) (lf 950363986388828202) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544365527102) (lf 104464342564912) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 1044932977064558640) (lf 13355786375)) (node (lf 15503646887) (lf 123154966773776) (lf 15503646887) (lf 15503646887)) (node (lf 8634004080183119200394) (lf 950349690455752712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145161) (lf 1099005866588143720) (lf 16175145161) (lf 16175145161))) (node (node (lf 112711552835717) (lf 3424599) (lf 112711552835717) (lf 112711552835717)) (node (lf 130854635782286) (lf 116558836432926) (lf 130854635782286) (lf 130854635782286)) (node (lf 1745107) (lf 122605076414478) (lf 1745107) (lf 1745107)) (node (lf 140203773452495) (lf 1062924286098341896) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981059645083369476) (lf 878294295977984016) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 1004393987374891044) (lf 1007699) (lf 1007699)) (node (lf 16577880247) (lf 738678309751390228) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521357615247) (lf 819744752982736926) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 8265069178910537269288) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 14160429104) (lf 1876131) (lf 1876131)) (node (lf 141304359002305) (lf 129753110380600) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 747687701318516772) (lf 1106053)) (node (lf 864779649745617040) (lf 113261241720910) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670170696942895236) (lf 1008922876307046484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1004410480989077554) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325703) (lf 3506487) (lf 140753326932016) (lf 92919001325703)) (node (lf 57727112224777) (lf 7527136352371890192400) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629901) (lf 1071972718918615048) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 8559928836122088685576) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124972175) (lf 3211625) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929043885775664726162) (lf 13423181896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729111) (lf 116008409235476) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 1152999579327774732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 954870333587488792) (lf 10268893331) (lf 10268893331)) (node (lf 1007659) (lf 7084306415907579953182) (lf 1007659) (lf 1007659)) (node (lf 9224371956932425629850) (lf 140751649669156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 1153019371074240532) (lf 1040507) (lf 1040507)))) (node (node (node (lf 872488965) (lf 3162383) (lf 1044925280483213348) (lf 872488965)) (node (lf 10773348927599102173218) (lf 900827140743299136) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12101460469257547055112) (lf 9371900852629469298742) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449927719) (lf 134154579509304) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399558) (lf 3195205) (lf 1062957271447273528) (lf 7379454317793767399558)) (node (lf 127554691563656) (lf 139648178307096) (lf 127554691563656) (lf 127554691563656)) (node (lf 15101190349) (lf 122604942131212) (lf 15101190349) (lf 15101190349)) (node (lf 132507057627309) (lf 1071944681372106760) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1225005488064806924) (lf 3457393) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 64324987297813) (lf 138550545711156) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 140751649538068) (lf 1728663) (lf 1728663)) (node (lf 68727329169461) (lf 1044912086343614476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028832560988168) (lf 12885426211) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341855) (lf 7527082316872943042590) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 1071972720931880998) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 1044926383753330726) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3522841) (lf 1153049059096592422) (lf 13221601413)) (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 9371900865823608832078) (lf 15638012041) (lf 15638012041)) (node (lf 108807456308923179341512744) (lf 1044951125180874820) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3408207) (lf 1153052359644790852) (lf 1155085)) (node (lf 11476983951) (lf 9298023787849274884120) (lf 11476983951) (lf 11476983951)) (node (lf 15101141137) (lf 950340894765252622) (lf 15101141137) (lf 15101141137)) (node (lf 13503584177088541573222) (lf 855758700152225800) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 131954281152576) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777877) (lf 122608701145156) (lf 1777877) (lf 1777877)) (node (lf 139104664330421) (lf 882783596853985294) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080595987) (lf 16107462768) (lf 2080595987) (lf 2080595987)) (node (lf 35738356228145) (lf 9372026940224896368670) (lf 35738356228145) (lf 35738356228145)) (node (lf 17248821465) (lf 1044951123436044330) (lf 17248821465) (lf 17248821465)) (node (lf 141304358985967) (lf 130852622024752) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 104457765847088) (lf 11208417415)) (node (lf 1384489) (lf 6198817656675055681552) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 950352988990685192) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855486620552901755048) (lf 1071986468652433516) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828891648401546) (lf 3440987) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62125695639569) (lf 139648580960286) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 1004410478573158414) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 7231979435594699227144) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136283283) (lf 878307490117713936) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558553) (lf 116562057658446) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007643) (lf 122606552743972) (lf 1007643) (lf 1007643)) (node (lf 17249001717) (lf 855771900063236116) (lf 17249001717) (lf 17249001717))) (node (node (lf 105014166282383) (lf 878307491057238046) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412161093) (lf 9371900844932887904296) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 116011630624816) (lf 1892515) (lf 1892515)) (node (lf 141304358904033) (lf 882809991307231294) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1153012775078117412) (lf 1597573)) (node (lf 8265006124671624741008) (lf 878307492533633076) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4899528711) (lf 7379562419573154644020) (lf 4899528711) (lf 4899528711)) (node (lf 15638241477) (lf 1071972721737187378) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454789) (lf 3277113) (lf 1071954575231483954) (lf 92918464454789)) (node (lf 57728185999369) (lf 92369177608216) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556239) (lf 140751649439752) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788193594314408012) (lf 666607515399782408) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13892706443) (lf 3195245) (lf 13892706443) (lf 13892706443)) (node (lf 3825639475) (lf 15033794656) (lf 3825639475) (lf 3825639475)) (node (lf 778263) (lf 122605479067668) (lf 778263) (lf 778263)) (node (lf 1153054011731837160) (lf 87970325921804) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 1024053) (lf 8855193846986918133790) (lf 1024053) (lf 1024053)) (node (lf 8389402717) (lf 122606686961702) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 1153029266679037972) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 1153025969217847332) (lf 1409392645)) (node (lf 99517413531813) (lf 1080971125838446656) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 8855337980866691924032) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 950367286265937982) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3342661) (lf 140753058463800) (lf 2885787659)) (node (lf 15772000427) (lf 9297915701458217795608) (lf 15772000427) (lf 15772000427)) (node (lf 16174932169) (lf 122604942196748) (lf 16174932169) (lf 16174932169)) (node (lf 139104127393965) (lf 738665108900970504) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520417992845) (lf 3424627) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702322458773) (lf 112162400469046) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 122606687879206) (lf 2023623) (lf 2023623)) (node (lf 16443662549) (lf 1153025967607234572) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520954929289) (lf 13423108168) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117047) (lf 9297978755151535980574) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843423) (lf 140751649685542) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975708) (lf 93469226172458) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1105927) (lf 3473695) (lf 140748897255466) (lf 1105927)) (node (lf 10847144912192639614982) (lf 11543904272) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 116010422886450) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 1098994320709419076) (lf 15638257865) (lf 15638257865))) (node (node (lf 1207006482650996746) (lf 3539279) (lf 1153055660998295662) (lf 1207006482650996746)) (node (lf 16040419471) (lf 92369580261406) (lf 16040419471) (lf 16040419471)) (node (lf 1008919579920498832) (lf 1004392886386851854) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 140203907735783) (lf 1071931485487235080) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 113263120072776) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272217) (lf 129757338665068) (lf 15101272217) (lf 15101272217)) (node (lf 8523800691) (lf 140747018272782) (lf 8523800691) (lf 8523800691))) (node (node (lf 86871821664394) (lf 17046683683) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953567392) (lf 7084369471799921393704) (lf 12953567392) (lf 12953567392)) (node (lf 876645) (lf 1071972721200316458) (lf 876645) (lf 876645)) (node (lf 9445881521099734106334) (lf 855781796473192498) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134925950983) (lf 3244331) (lf 130849266139184) (lf 40134925950983)) (node (lf 57727112241189) (lf 9297915697060171284496) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601153036) (lf 950357387037261832) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449960491) (lf 140753327874156) (lf 7449960491) (lf 7449960491))) (node (node (lf 17043571204107) (lf 3408225) (lf 17043571204107) (lf 17043571204107)) (node (lf 1369155862660448272) (lf 105564391079976) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 102762974726248130400632900) (lf 1071972719321268238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 1153025967338799112) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283269) (lf 1135014318145765392) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638497305) (lf 123159530176596) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 950363985986175012) (lf 1810635) (lf 1810635)) (node (lf 17248985305) (lf 140748226986004) (lf 17248985305) (lf 17248985305))) (node (node (lf 8191210140627843072142) (lf 1008913529518686238) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 9298239969427482083368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 129756532932656) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 140750240350270) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1044925280483147812) (lf 1597575)) (node (lf 352291) (lf 1144021519816441908) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 9371810779537410097204) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 116011630624824) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001391241) (lf 3277117) (lf 8707908135768241799218) (lf 92919001391241)) (node (lf 92919941079177) (lf 105563317338136) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920488879339913230) (lf 1004384090159480844) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057873069) (lf 765699906710355976) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892837519) (lf 3342701) (lf 13892837519) (lf 13892837519)) (node (lf 7852171315) (lf 100067638165556) (lf 7852171315) (lf 7852171315)) (node (lf 103367511432038938879508502) (lf 1004410478975811604) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111830139851395719213236274) (lf 1071944681640542220) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282159239) (lf 1409059) (lf 12282159239) (lf 12282159239)) (node (lf 4362592311) (lf 918828892587393054) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 950363986120392742) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 747687708834709540) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 1044926379994775590) (lf 4630683653)) (node (lf 125906229469349) (lf 1135017070347386952) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 8855365002464456196160) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1062965523287736382) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3457353) (lf 1153029269497610302) (lf 9597722763)) (node (lf 130303739125901) (lf 954857689203769368) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174932113) (lf 1004410478438940684) (lf 16174932113) (lf 16174932113)) (node (lf 9298240007368015970476) (lf 747672308155727880) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805715087) (lf 3252619) (lf 10805715087) (lf 10805715087)) (node (lf 1098977826827436180) (lf 131953610063926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 14966587440) (lf 6510288981) (lf 6510288981)) (node (lf 16980549861) (lf 87970460073998) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307817394313) (lf 13825761358) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819292319) (lf 7600923336363444011038) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 950357389318963242) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 1044928582776586282) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 140748897321002) (lf 4764852231)) (node (lf 100616656707719) (lf 109960827043856) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772262603) (lf 950340894362599432) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 1062977069569114216) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112709673787531) (lf 3473749) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040583311) (lf 105563719991326) (lf 16040583311) (lf 16040583311)) (node (lf 1080987069563076752) (lf 1004396184921784334) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175194319) (lf 8707664918298619166728) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074131) (lf 878285499884830736) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107989974220161190) (lf 138551887888456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 134155385176180) (lf 761931) (lf 761931)) (node (lf 2089207) (lf 8781532962685419290638) (lf 2089207) (lf 2089207))) (node (node (lf 10551960982613777399822) (lf 878294296917508126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922720) (lf 7527136365566029725736) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892581) (lf 140751649718314) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 140749435043890) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 40133852274697) (lf 3178801) (lf 1044939574134423600) (lf 40133852274697)) (node (lf 31338833174537) (lf 900814493138354192) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871693) (lf 122604673761288) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 6124949611188743929864) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961376916589078724614) (lf 3514795) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3691421747) (lf 116559507521576) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 140752454795278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662138928) (lf 8781695088973470040072) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954862087049461892) (lf 878288798956634136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511056563710617616408) (lf 131956428636256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056415) (lf 1044951123033391140) (lf 2056415) (lf 2056415)) (node (lf 140753999134952) (lf 1153011674492731412) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 123705863954585) (lf 1144021518340046878) (lf 123705863954585) (lf 123705863954585)) (node (lf 112713432342661) (lf 1008906383632629814) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 134155384815664) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 1062977066146562152) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 548871) (lf 9482770506746634698944) (lf 1099008062188847212) (lf 548871)) (node (lf 123705863905425) (lf 1144021519011135528) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 1008919577772163150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 950363986925699122) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869319544422404) (lf 3162419) (lf 1062977062656868400) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 7084360451406527102992) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738445) (lf 1044957718224109576) (lf 14832738445) (lf 14832738445)) (node (lf 9224444023324234301610) (lf 1152998479547695112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365063) (lf 3309923) (lf 87420906365063) (lf 87420906365063)) (node (lf 133602945163411) (lf 12081004596) (lf 133602945163411) (lf 133602945163411)) (node (lf 729171) (lf 1004393986301149204) (lf 729171) (lf 729171)) (node (lf 141303419363561) (lf 1153055654153191432) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080563219) (lf 878307490654584856) (lf 2080563219) (lf 2080563219)) (node (lf 1007679) (lf 139654889193596) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 1071979317867429924) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 1071938082557001748) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3260685) (lf 9002812838871671652388) (lf 1597587)) (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 9371810780636921724982) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 129757338239032) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3522881) (lf 1044939574134423608) (lf 7379382255801213173892)) (node (lf 127554691580068) (lf 123155503644696) (lf 127554691580068) (lf 127554691580068)) (node (lf 16040714383) (lf 950352989259120652) (lf 16040714383) (lf 16040714383)) (node (lf 132507057823917) (lf 882793497022201864) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854089) (lf 3342703) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557072917) (lf 116560312827956) (lf 3557072917) (lf 3557072917)) (node (lf 1777815) (lf 1071972719723921428) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 8560054939110678544396) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573011789929414664) (lf 13087703092) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 1135001674701570078) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353229) (lf 1044957720237375526) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 140748495519780) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 1098969576328593446) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 1080987068958376032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 9298113888429124780108) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 1099000917376532542) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3440973) (lf 1153052359242137662) (lf 11476787339)) (node (lf 1062944631225090188) (lf 7084360455804573614104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101173905) (lf 1098994316951322636) (lf 15101173905) (lf 15101173905)) (node (lf 69826572574799) (lf 765686707202113544) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 720655664502898824) (lf 3391869) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 34638441930791) (lf 113262583201856) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 116011228725310) (lf 5973286937) (lf 5973286937)) (node (lf 16443416757) (lf 1153011674090078222) (lf 16443416757) (lf 16443416757))) (node (node (lf 972865490711134344) (lf 15033720928) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1581121) (lf 9371873817837565493278) (lf 1581121) (lf 1581121)) (node (lf 193520556818520) (lf 1004407181917274154) (lf 193520556818520) (lf 193520556818520)) (node (lf 14093884494345342271550) (lf 107762877497392) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 1062947375842476080) (lf 10134610055)) (node (lf 15503515783) (lf 131951059927056) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 1004392885984198664) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 1099005867393450088) (lf 16175145129) (lf 16175145129))) (node (node (lf 774698310208405636) (lf 3490135) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130854635749518) (lf 123155906297886) (lf 130854635749518) (lf 130854635749518)) (node (lf 1728707) (lf 950363984509779982) (lf 1728707) (lf 1728707)) (node (lf 17114718439) (lf 1071931485487300616) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981059645284720644) (lf 94568939913232) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 35737953558581) (lf 131955086458956) (lf 35737953558581) (lf 35737953558581)) (node (lf 679963) (lf 950352990869733412) (lf 679963) (lf 679963)) (node (lf 17114783975) (lf 87970862727188) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282395) (lf 819741998096760862) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 9298086847040151207976) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 14965735472) (lf 1925351) (lf 1925351)) (node (lf 17249067249) (lf 130852622024760) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 747687701855387684) (lf 1138821)) (node (lf 1008894837821472912) (lf 131952939393136) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172895966150788) (lf 1135030262943416416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1044951123972915250) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 3522871) (lf 140753461166128) (lf 110511187370119)) (node (lf 31339370061833) (lf 9298023783451228373008) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854107422429315212) (lf 1071979315988381704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 8781289765007005958152) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892722831) (lf 3228009) (lf 13892722831) (lf 13892722831)) (node (lf 1089970077883973778) (lf 13691617356) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 680007) (lf 122605479002132) (lf 680007) (lf 680007)) (node (lf 16175177961) (lf 747685508469276684) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671562903) (lf 1080971123154092056) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532353863706) (lf 7600815249972386922526) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1810525) (lf 140752454975524) (lf 1810525) (lf 1810525)) (node (lf 1007731) (lf 1098959680723943444) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 1071946878650089508) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 918841539252813888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101532526851584983048) (lf 9298239977124063477814) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040927463) (lf 134155384815672) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399556) (lf 3227973) (lf 140750642249784) (lf 7379454317793767399556)) (node (lf 1400875) (lf 774706007527112728) (lf 1400875) (lf 1400875)) (node (lf 16174932173) (lf 950357387305697292) (lf 16174932173) (lf 16174932173)) (node (lf 139104127590605) (lf 1098966279136378888) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225005488064806920) (lf 3482023) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 99517816152213) (lf 139650057355316) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827015) (lf 116009483894820) (lf 1827015) (lf 1827015)) (node (lf 13724936101522781798452) (lf 140746883989516) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10330573028832560971784) (lf 12886237248) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823216672799) (lf 7084369466302363254814) (lf 69823216672799) (lf 69823216672799)) (node (lf 778319) (lf 1071979318001647654) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 1062940782262845478) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 1153051258119880742) (lf 11074183301)) (node (lf 10846928731713944436742) (lf 83572547584016) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107668906121) (lf 9371954912317672259668) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145191) (lf 1062965523690389572) (lf 16175145191) (lf 16175145191))) (node (node (lf 1206973497100812292) (lf 3440975) (lf 1153051262549065832) (lf 1206973497100812292)) (node (lf 16040419495) (lf 9298113859841822457880) (lf 16040419495) (lf 16040419495)) (node (lf 16174882961) (lf 116009215311886) (lf 16174882961) (lf 16174882961)) (node (lf 13503521126143666995278) (lf 882780298319101960) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 138551351017536) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 127557510103144) (lf 14564368537) (lf 14564368537)) (node (lf 134705544077493) (lf 1044913185855242254) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 253979) (lf 16107724912) (lf 253979) (lf 253979)) (node (lf 4362543153) (lf 9372080983420424912926) (lf 4362543153) (lf 4362543153)) (node (lf 17248821409) (lf 1044957720505810986) (lf 17248821409) (lf 17248821409)) (node (lf 141304358887615) (lf 134151156957232) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13356032135) (lf 3424553) (lf 107756703383600) (lf 13356032135)) (node (lf 26940786663461) (lf 7527028265980833103888) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 1004396184519131144) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1099008065611399276) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3490139) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446929) (lf 11544100904) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972254741) (lf 1044957718626762766) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 8560145008904202862600) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190661) (lf 900827137522073616) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 123159127523406) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 950357388916310052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896681) (lf 882793497827508244) (lf 16577896681) (lf 16577896681))) (node (node (lf 8191075032088930599054) (lf 900827138461597726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55531042054213) (lf 8855446054063609479208) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990891) (lf 122608700391472) (lf 1990891) (lf 1990891)) (node (lf 141304358904001) (lf 1044939577892864062) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1153014974101405732) (lf 1138823)) (node (lf 1008911880453030032) (lf 954862087988478004) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893181639) (lf 7822284277342989189172) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 1071979318806954034) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325701) (lf 3309881) (lf 1098976173398360114) (lf 92919001325701)) (node (lf 89462576903014139050622984) (lf 11543969816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12322920488879339946054) (lf 140752454746120) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13429788191944845590604) (lf 8559955857719852957704) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10671480967) (lf 3244397) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 16107536496) (lf 31339638579221) (lf 31339638579221)) (node (lf 974919) (lf 950363984912433172) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 855771899526365196) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 13087522846) (lf 12282159251) (lf 12282159251)) (node (lf 8389140533) (lf 9297915704756752678942) (lf 8389140533) (lf 8389140533)) (node (lf 6241820749) (lf 950357389050527782) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 8707908119275567382548) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483134469) (lf 3490065) (lf 1153055656032239652) (lf 2483134469)) (node (lf 95119098552453) (lf 1135014321366990912) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147973) (lf 8855355995265201438784) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1004410481794383934) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885804043) (lf 3375433) (lf 1071986461069115448) (lf 2885804043)) (node (lf 1053936882281627786) (lf 9371702677753190219800) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893181585) (lf 950363984375562252) (lf 13893181585) (lf 13893181585)) (node (lf 9298240007368016167116) (lf 738665109437841416) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731956877) (lf 3178869) (lf 9731956877) (lf 9731956877)) (node (lf 99517749035156) (lf 113261912113206) (lf 99517749035156) (lf 99517749035156)) (node (lf 1630359) (lf 116009886548010) (lf 1630359) (lf 1630359)) (node (lf 16443662517) (lf 8560172032700990390284) (lf 16443662517) (lf 16443662517))) (node (node (lf 88520954912905) (lf 13423370312) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575583) (lf 9371765731446508404766) (lf 12953575583) (lf 12953575583)) (node (lf 1827023) (lf 140752454991910) (lf 1827023) (lf 1827023)) (node (lf 1153060609606910172) (lf 801734202898137130) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1153019372550635562) (lf 1006706695)) (node (lf 12282306727) (lf 98965710602256) (lf 12282306727) (lf 12282306727)) (node (lf 5167996939) (lf 950336496316022792) (lf 5167996939) (lf 5167996939)) (node (lf 15638257833) (lf 1099000917779185732) (lf 15638257833) (lf 15638257833))) (node (node (lf 1207006482449645572) (lf 3375445) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12819161231) (lf 11544018974) (lf 12819161231) (lf 12819161231)) (node (lf 1080977173958426768) (lf 950350790370050062) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16175194343) (lf 1098953083654111240) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 116561655005256) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777865) (lf 130856044986478) (lf 1777865) (lf 1777865)) (node (lf 8523800679) (lf 8560145012202737745934) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 17046986878) (lf 1302559) (lf 1302559)) (node (lf 17181450430) (lf 9297978760649094119464) (lf 17181450430) (lf 17181450430)) (node (lf 876647) (lf 1071979318270083114) (lf 876647) (lf 876647)) (node (lf 9445881521099733975230) (lf 1044932980823097394) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 22541129293829) (lf 3260715) (lf 134148203675696) (lf 22541129293829)) (node (lf 31339370061863) (lf 9371702673355143708688) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758980293) (lf 74772361183240) (lf 13758980293) (lf 13758980293)) (node (lf 7181262891) (lf 140753461993582) (lf 7181262891) (lf 7181262891))) (node (node (lf 43432789811215) (lf 3440993) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369155863667154960) (lf 109962437656616) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 102762089264516544363790356) (lf 1071979316391034894) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 8560172030501967134728) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 810731505810817156) (lf 1144021517400522768) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953443865) (lf 131955623329876) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 1004407181514620964) (lf 2056413) (lf 2056413)) (node (lf 16443580633) (lf 6567779561946705330196) (lf 16443580633) (lf 16443580633))) (node (node (lf 8191210140077751713934) (lf 1080971123556745246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 9372080988917983051816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 129757338239024) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 1044942876427747396) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 1071946878650023972) (lf 1204363)) (node (lf 417827) (lf 878307492667850806) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 8855337974269622157364) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 122608700391480) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 3350935) (lf 8781695112063214223410) (lf 110511187435657)) (node (lf 128104447402149) (lf 109961363914776) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644899552838074382) (lf 116009215295500) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 87970057420808) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7600770206283894702214) (lf 3162479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639461) (lf 105565196386356) (lf 3825639461) (lf 3825639461)) (node (lf 1777875) (lf 1044951121959649300) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 1098966279404814348) (lf 16846332147) (lf 16846332147))) (node (node (lf 6715326495144419672198) (lf 1409187) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 927836091842150430) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 1004407181648838694) (lf 15101305037) (lf 15101305037)) (node (lf 8389615733) (lf 90170691289124) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 4630814725) (lf 3293461) (lf 140748628820006) (lf 4630814725)) (node (lf 99517413499013) (lf 1144024269602144328) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270277) (lf 9298113881832055013440) (lf 14564270277) (lf 14564270277)) (node (lf 15503777959) (lf 1062972120357503038) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3490121) (lf 8707908142365311565886) (lf 10403029131)) (node (lf 130303739076749) (lf 1008900884732313624) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101173961) (lf 1044951121422778380) (lf 15101173961) (lf 15101173961)) (node (lf 9298240007367613317292) (lf 747672308692598792) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520417976457) (lf 3449251) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152566636692) (lf 138550679928886) (lf 134152566636692) (lf 134152566636692)) (node (lf 5973385289) (lf 116010423418930) (lf 5973385289) (lf 5973385289)) (node (lf 16980549845) (lf 801728704132038670) (lf 16980549845) (lf 16980549845))) (node (node (lf 720660063086346376) (lf 13826023502) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17114325175) (lf 8265006123018195828766) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 1004400584847409194) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 69826975227967) (lf 140748898172970) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 1153025969620500522) (lf 9597689991)) (node (lf 127005875314855) (lf 112159850332176) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 1004384089891045384) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 1062977070374420584) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835723) (lf 3490133) (lf 112711552835723) (lf 112711552835723)) (node (lf 104465014505614) (lf 109961766567966) (lf 104465014505614) (lf 104465014505614)) (node (lf 1728595) (lf 122605076348942) (lf 1728595) (lf 1728595)) (node (lf 140203773485263) (lf 855758700152291336) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46730922074117) (lf 10939924496) (lf 46730922074117) (lf 46730922074117)) (node (lf 1107989974220161174) (lf 139651399532616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 17181597856) (lf 1007709) (lf 1007709)) (node (lf 2023655) (lf 1153029266276384782) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613777367054) (lf 107213927727134) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17181450400) (lf 8855301938875533361192) (lf 17181450400) (lf 17181450400)) (node (lf 1925349) (lf 140752455024682) (lf 1925349) (lf 1925349)) (node (lf 17249067261) (lf 104464342564920) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 40134926016521) (lf 3211569) (lf 140750239547440) (lf 40134926016521)) (node (lf 57728185999399) (lf 927836090902626320) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832738501) (lf 950363984107126792) (lf 14832738501) (lf 14832738501)) (node (lf 15906726059) (lf 630578717843881992) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593089371192508422) (lf 3539297) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 92487031301390908245950482) (lf 123156577386536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117540287063797563540) (lf 116009215361044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792527921200) (lf 9003056017858387312648) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 954862087250813060) (lf 878294296514854936) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11511056563710483300376) (lf 138553498501216) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1826971) (lf 1044957720103157796) (lf 1826971) (lf 1826971)) (node (lf 140753999134936) (lf 801722100888240148) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 106113677910161) (lf 878300894658461736) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 1144014372453990454) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 17181597744) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 1071984265401319528) (lf 17248952545) (lf 17248952545)))))))
set_option maxRecDepth 524288 in
private def p42191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4852922c7c3239e170a920c7fd2481490e3f192418b421742280c1730a010c9619281a6a47f030c014523d8f261ed291dc517086148e63b0877ea46f1e248e1522d8cb648b42fd52358a32069a919c39b07a948c603e81a6a45f0edc1ec522d8d361e543d852158f12485486e45c18a861702915c5a50a0148a64a7894d239147c6085821691f71b04172484f914222944a788fd109e23ec8f881daa44f15e42c587b8a2ff13948bf52258b7e060c47f81db10b322a442c5223865240a2910c853243f0d24445c93f111548760d4921b91ee211e49f8846a4331d7c3ad85faa42f1e349029215a1da470a471c51d1086253c4715213914222944a788fd109e23ec0ed85610b8546868d0894c927324f449c52118b720eec0f8858b0fad477e8ef884ea41f1e643cb85faa41b13a43cb8728a41713942d18500a4131394280520787f613f2902c18b2381480e7ef83cf1f894806229848ea3ff139427e51fd91fa23ea8fdc151061143d687a81a8a3f3060c8e051f78b720f0c36d87da815f066420d853a815b02b400680aea3eb16e41e187d6a3e716843da51af8cb646ba8f8c50d0b8547be39a874323db1b8437385faa3d71cdc3a285faa3d31b6c3ea51e78fce1d742dc87330e7a1e443ea91e58da21b542fd51e38ab6070a8f0c369069146d62d891b4a3bf253c47951dd833607c28edc7530f0546d62e188f3129e213c4a691b4a3b3156c8d651bf8b6a46fa8ebc1d3020607ba447c8a9111d475647d88fd1149471e2c891c6a3a7155c3328782a3a31e2486f91c3239f23cc8e6c94f1299472e2d386a90f6d47262d88759074a1f0a8e3c161237147160d68321034d470e2d88759075e1f0a8dfc54d0b3a46fa8d2c5b52349251e4a48946a38316cc1cf81cf03b546fe40185d0a37b10cc46cc8d92377252445c51b38ab646ca46dc93f11b546e6270853d09f2441486f51b791b2252442251b583b6146c3e151a58aa646928d9c1fb031e070a8d8c62f0fa946be3ae85b90c9e17ec3cc86d10fa946b60c981c2a35703dc09751a989ca1d0c34185faa34f1ccc39e85fa90af23f442b51a58b421fd42e851a3909e46864a788a0a33f1d748cec747233715343bf422f807e08ba8ccc5a307f613fa31fc63f0c7a14ea8cbc7690fad4586111863f22c146562f785f302ae0c3a8c9c6090d25464615a85fa909723f4425518f8cfe030415e82b6923b0bc4128c91d10b903c61a3862d04a103b6076800f01e146360d0837ea2df155c29d4355844e1c941aa916f04d5462e392853aa313156c3ae8780a307089c8c148738cea4602433c05b0432219c12985d30bae08b48bb918090cf086443388691282250c42d8873045a17548c0518780ce14ea44ec925113946163c887b4a30705441999124a30302dc158517f8b3a14028bec76122f7155c335878084a308641388250a2f30f8c23783f8a2ef0bfc42d48b391e222ca8bad13d10b511f623e848d0b191a5e3398696a2d71bc48b551738f461a428b8c3e309e60fda8b7c019062145b610c860d065208b28b5c6710d2145a60598125019d459e37786b6a2cb184c336516380a213ec0be516180de09aa885c05122151e1637b82f28efb1df42928784921f24f4487515f80aa00a28aec3cf05e5208e4a18822a2b71a2416251598dc617ea8abc7a30d2d2026404800aa2ab1fdc1eb51538dde0bca8a8c12505e1453e30e86b8910f18a437a864a881f0f94245840e909b0f8c30584f307f120664a088868f7706b440c884c8f671ecc2bb87baa29b18d4135806d00de1de43b8853aa2970f94207514980de14ea8a3c62f0cd94516458893b924a24ea8a1c69105e6450648e8914a27f208c48ec94310fd205640a891ca27b2504433486b8442014c31182489017202c433480f901e21aa484c5db102a242289dc6b7227319ec33e858ca26f0bcc89ac867128221f2134c5fb005209a42fd80290ed606741b1490b803e0c3a405c80b1216192a899c8692263250c439512f85fe2082896c3e500a6188c205487187ca014c311840c907f086c1284813902620fa17fc94110e1001610f800500aa0bfc1a0826aa2571a5c06b9129923620a64788828a24f2094457c93d115d4496390830ea24708840298623048d217e49e885ea243182401d8232920b203c48285da8d7f21c44a089128d7b1af42ef86bea23f087402d8252a23b253c427511b8a3a214c49f88e4a23301643158252917b24bc45e51178b6a13942a4853aa22b16d42a987ff0ba1111622284370a75444e6f78ded0a7532de65b8cb90a75444634186eca21f439c0fb910d83a600a2885c3e509f6187c20746838d061a042c651098ab20712883c559038d441647a910392922362239c45508e5118e23184a891a71d7c3ad87950bf51f2e2dc853b0f96163240bc81711a544061048adca1ff05cc0e245158a3614543e150fd9d463a6c1a28ea0a1f71c9c18750f99d7a3b2c13f8ed0a1ef06b487ac84f129e210a879c55b038d43c62d981cf0f1a0774877c7c321db215c47e895683931dac2fd41bf8392149c0df50eb8ce61a42874c6290cea1b3a873c19503a207da34fc69f0d5e17ea872c6a10d6217ea871c5350a4a43860518450a1bf16b429e85910b8543760c581daa1b716b42a285c68b7f15142df40c3817e030c2c650d9843208ba86bc04901d1) (q (ReplayFast.packedGroup 6 0x46a24a4c7e725c1250e2d7930089fb139427e49418446453249fc55b25c524f62d69212909f16b442740058446001249ac5bb221d24ce3f391ae925f16448dc4927875a43c2117c60f045d02be2dd80ae924b17fc8b5491f8436460248ac60722f1242e010890a92230a0488c49078432448247ec1fd220107762d981dc849f086c12745c78b5a171a129c21b04a5095610d82548563087415843f587c60fd21fbc3e307ed0fe61f183f8845b08641164233843208ca24cc5af093113e627084f889eb138427a45c58b5a17123e1c5b10f8507862d981e083b316cc0ec41df8b66077a3e2c5b10f891f062d887c08f9316c43e4449f8b5e127a24ec5af0939125e2d78496893716bc24d4231843208c2115c219045523a647e88e8901b23f4406483791fa20da45fc8fd117d002e49e800a907724f441d481d927a2072449c93d112523ae4a188ea915b250c456485d92862172481c9431229232649788c8906b24bc41a471d927e1c7228ec93f0a3921be49f886e91cb252447248c592922312477c94f11dd239e4a788e69133253c44c489f913e249a478c89f122122d644f88b4906323c4418481f91e2207a44ac925112920f6492883c8bb725042ed480992822022480c941123d20b64a0882c8e3b24d438e48ef92661c722edc9010bb523b648385da91d7240c2ed456f91da15ba474c8ef0add239e474856e91cb23ac2b7451d91ca1472406c8e70a39002e406800aa4eb1e340e792748b8316b42e053178316076e2d981daa62b15142e152078a96168c9035313831e07c23e3c5b10f8d46c62dc91b0a57f156c95f51fb844e47ea921c5b9248549062da924086ab18f41aa484d807a2132439c21d10e54496113912488c716dc23150fb844e43ea125c221049509261108248880f0f94203440d87ca1032394c4e90e5105662758158848b088412242478442091a121c221048509ae111826a8ba316d42e8450589ca141227fc4e509fd140e272850288cb0fa4232440987ca1022988c0bf21ad102e1f2840a88470f9c21142b7844a0ada254c5b709511f762dc87dc8fab16e43ea47d98b721f62187c227061d0c461138310861b089c1864309844e0c22185c22706154c3e0c990f283eb16ec0fa41ef8b7607ba0f8c5bb03e107ce2dd81f28faf16e43eb47db8b721f6a944c7912511493e1da924ea41b1d8c906518f844a463a873c5bb21cd4c362ab86650f014c2e3cc87970daa46bc8f5877ca613066c1de81f78b7607da983c3030bf54c1620c853aa6070fb4216530183b215ac24c52ff8d1a402297ec45508e14bee0c292f98a8a16fe2d681ad243616fa97bc54521be4bd63dd88fea5e7051405651b18ece46c2978c69b24ad4bbe2db84170a754bb63958780a5d7191c21851d78b76475a974c43d0a7524ae2798dfa91771bf449588baa377104c239842d23762312973c6170cd94b960c981c4a5c71d74970c77f0f061cdc8d752df91b210aa083c103020e00a22e1c5ad0b854b762d9818303b5492639f9248a5b746841e852d98f2a1e4c2fd52d7927e22ea94cc7f325321df296ad21b03494b3e35292cea5a7151c0d652818e824a02968c7e10f22472a53ec08114f94b3e34d85faa59b1f843c891e8a51f1e441e1928e929b253c2d8894d0f854aee2dc86db257547a62dc91e8a597253c4a692c2a5931fcc3c885b90eba47a2963c761258b1d043bf52c38f1a16c41d587590f8546d68da92c18a1a142c87752bf8ec21e0a95ec7410ef9480637c84970d124802280c54f0a01465e2dd83c1232d4aee1e187d8a573232c45b44f789c213da95bc5bb0b4215540fe85d089fb13f490383ff0d754ad62da85d12567134410651a38b66468a958c413086124ae49f892aa55f056c915c54d24554ab61b582eb07a14aae2ad877ea553088419c52a78f0618cc29d52a58fbe4a8e3ae877ea5430fb421552818fe64a0246fc33911be0cea408c00b11e22042912c5b3244914063a68500a53f18442fd529d830606a294dc26f1f854a6638087b2a1bb16cc1d790dca52f13840ad84f891bf013c12348a991fa237a41cc8a91071232e4a788caa52b18bc37641afa5261bf20d2c1af0a1a0692949d1cd12514a3e2dc928ea523211c451522b89ca48aa903c4e5240d46662729198a51f1f8436d87d8925b24bc496528d8a4e14e43bf528b8ebe193c3bd52898b721f7c3ae87d6a5031ecc940877ea4571cfc915501b9d9a40ec139901aa50f17ac014528591420f42280c4e50b4a140293dc18f0b7607e40f781c70386040c93d5283808a0cfa87cd03d052a43e2940c6a50d36486293fc7f3239549f62d387b6a4f705a4930527989ca140293bc78d24eb0eb4877c5b121dd49ce0ba816d005149c629b853506bd49be2d287b8a4db1fec1eb526b88b61632934c589091d491621d853a86bb16b42ca878924890d6e1ad853906b943be87781daa49f1da492752678a9e070a927c5b90fca493a8d1c1db23460f428eec5790ae24772932c09f220d498e37887a6a4c3024c0448028a4bf1fec1ef489b9292226a92ec4e107da13d2444c94f1111496e3709256a4b302f401452578ec61d9c2fd51d5a3aa0f4292ac56d2385494e18c8fa2914f22a4453525192aa234649788d0a49f1e443eb524d80fa06b2925c74d249316943da5247a2460cfa90ac5b3075e) (ReplayFast.packedGroup 6 0x2c6c923875d06de1e0c3358aeea48f06b485c807315de19ac9c651d18e561df48a6c7a3279d42d685a8b14a17301ec9708b08a16b2c2c58490df11e647343f58a7fa5862c6a4a0c0f703b10d2e6068b1521be23d48818a9706964eb4583434b962a0d2c585905921be23cc88e8941161229fc53d8b1b215b0ed41eb50ab876a483c3eb4a7f961641643f58b1b14f7073c9dd4941a0b20dbc8e88aef0cd62c6c3ae87eb0f050d2e58a90df11ee211c5859059030606b403988f5220623cc4448599069613d41f58a7b0cd64c748a684510a6a1e0c1e987eb055a0cc41af894094f7437c47a910311ee211c5859059030606b40d488f3239a232c53d8a7f208d41de3468b0ea08f0ec41eb4a7f95de166427a83eb00e641643f590470ee61144208841714fe130c58d8b11161e1b1c9954a7f950a29fc3c486c7075a1f12823c76102b641dc7168e2f06761e0413c904706a6410e21c853a94f72bbc86f88f7108e2c2c82c8183035a29ec85c8745208641e2852c3a91611410e1428279052640cc82490b5048e18d4006826a94f741643f589419612474458d434b835a01cc0d4815b0e562504335931d22fa1e043a9833b067e0aac17d9301049a130c1a58a7a92831cac4a087610efe1e041e986550cbe410a82cca5503fe2b5a821c72b02b613cc19d833f044e0c0c8918247214a00543d185fb215a19fc1c1905892832bbc39590430352056c2798941248e42ba837c28520f1410e0c2818314f607fc5cd49418e5606a40d6815b09e60cfc891906f1c3e387413c8293208625048554c0da8762af42a28c0ca877150429e8abea87323d4583910327594ce603d9338a86f01ec9705435846650ce45a88648dcb1b9436f85faa863186c205542f83a6044c0f753cd8d8e1e248e693cd0f8a03cc1cd81f4a85b108c29d542b83164d1aa14c0f726dd509e0e9811103dd50963ac851d12a54f769ee81d8a847187c20354218fd24a8aa0fc45f091d507605e80e6a837064c0e35419a5b21ec2a0bc08d03220702a0ad1fd0b894bc6046819127cd1a9635292f0a82711544735411809a1022a07c5390385503633392bca817187c206540981ee0772a03c413265550162ad94038cce1e0aa00c5910a7a0fb49b053ff8cce1df208bc111022e00a24a1c41312854ff69d387b8a7f71f9c3ae878292931d744a453f984b201c29fbc09d037d4fd63ef879127e71d743ea53f1831e4fbe04e81c6a7db063c9f353eb8eb24d729f4c6610bf54f9e2ad81c4a7cb188c8a553e38a72071a9f0c8d111f14f7e0c781c6a7bb146424c53db87524f660e79316a7af1d6c18553d58d124f3a9e9c56b03b14f4620b84d8a79f190c33586ff05da2bba9e6d1cd11961e2436387c10a2e12729e5c6e70dc2469a9e4c6110cf21aea9e3c063054d4f1639f877ca7870f040f853c18b0e1ee29dfc8d112aa1f1a8dec3ed0b2e46f427b53bd8d821f029ddc3ad25b920362d881850eb220344ab87c0a773125c92887c0919f211c46753b791ee4b5c21953b58a7207c29d9c19b077a07c29d8c41301ee4ebc4675339a67213e29d7d2d7086148d6219843109e648d28a6c5570a6e14e4228914d0f014eb62cc81610e5a13e29d5c73f23fd4ea621692d7119d4e9e2c3848ea74b097c3b58640a7471da41e087dca3eb1e448fa53a18cd619842055347839e4d1a9cfc4810f654e7602f80a6928703dc4a1539b814e4e6600c8176a72f13b41f6936b21954e564688854a7271e249b35391a5b2163294bc72b252d4e3e3c487c0a71b114429a8782a507010c941538b877a4cd29c4d385270f1a7c3dc53858eca0c0c39453838ad21f029c0c56d0f85495688e91cd21bb495486e537f8fc61e449bec769077e1f5a9bdc90312194de602180a6a6ef007c0bb53758866236646c84f4a69b065c9a648cf90a6233c4a15367875e4d9c8e140eb808203ac00b80a6a6e74a2c96c87b4a6e306141b481aca29b1cac8a6536f882612629b6c64b11d624329b5c04708114da61e181f6a29b0fac27a419d833a45329b3c95710ae077a9b2c7890f4d441688284f4a6c7473c2e148dd83e614e42c587dc91930fb427b8471119223729b0c4f7220623d42e152df8b2e0fb496f84f6902f125c37c881712614d7e0ca8028a6bb1e243e1535b8b1212a29acc10b028d4d5e34686faa6ab0f0c9444f6f87da3dba9a9c51d12a61f229a8c073034d4d3e3218780a69b0c040ac534b8c3e102a9a4c41309394d1e3c683a921dd094686c825105f14d162b58498a68706540ac534181e6126299bc3bd266d4cfe28288eda25a0cfa408c81111d94cf63b487d6a67718542055339a36e069a99bc25705cd4cd612b8362a6671a3437c533191060bc2997d11d11e6171a996c6d90f221f52995c455092d4ca6197829f06c14c9e2a6877d23fe48243309322a64b47fc904817508154c8e028840aa64346dc27b531f84ae0d6a98ec5570cd6114429a878088f311e42c6531b8d8e125a20ac0b3082a4bea98cc615080d4c0611e823b22954bee0058824a5c71d843c052e186de4bea916c72b0f4d484e021804709fd48060ce91af80ca14ea201c40323fd46a61418fe2a3030a2c7e1517982b6140a8b5c72b0d121e9a8a6c197005144862a68773088e47fa88cc68d221f11c424b88cb118544062d79200a1e3193c916494f8e6a))) (q (ReplayFast.packedGroup 6 0x428c81b54698eb2519ea2d85c2a8cb187415f824aa8c706140d444f787da13da851c3192145223e4478958a8c315442e8545f88523fea898d2c30eb20eac89851438ce21bcc8a1521f8eb244c690f89529e1344c443f4e899e123a240948f3ca8bb1d8420a545b929a23ca0bfc07b034905ee0bf801102f529f603d8a7ca8b34f8424e4ab9a7b62ae2985c75d0fae4c2c3ed54578aa648e2464c53f119149de3ac9276a753012c0735371818e00a294cc6110f6549b6308877ca3cf0edc1eb514f87764a2285cc45b20b304742544c0d8d1a11d21a5c67f229d0a6658582990696082c1018a5515ae2a5c58b8b13030615042658b0d00fa132c58684c509722c3c58883ed01ee104c9d448898ed24d1a345d39509390d2e14c8b0b0d162c5c444834b15ae0ecc936434b9112493c58d8a9716262c54606834b14f5222658a8b13152e303458481850b22268c4cf91e716361d649b89059075642e44448b06a1731fec3a0877d0cce42e457751e78ff61e448f3875d25321f52a2ac3b124d9511e86f9439a4aa23ca444c16106d20bf40d483491112210a9c9c3e90b191a2e606829916162a5c58b8b13162a4e4c3458b1b162a437c479911d100250e456b943b87660f5aa1cca7b152d1a2e58b83b50fde1da43ed89a3133e1f5c3cb91e516322c4c499877d0e8a1a2a9c9cb19162a2c4c6068b0927262c6c3ac83ab06b94e4e3f78b090eba4dc48fb8ad6a6e34f6c1a5d11d11e60d2a9a3c6db0fb54ce603f812ea4c720048234f0791fe20e409744159002474a1a5c5910b850a6e8ef90de85332c2c14c8a9716260a6c3fe85a10a82080c56b81831346267c1058a550aa60d2c58d841516121d84963877f0f062c1c395864302c23c1c586807d237a069c5878843095a4474465894316213c1e2a084bf0cd62c3c5778597267110560c18759268d0d2e3c8875d0faa4a943c187b70e7a1ccc317914c85372c2c14c8a971626080c56b820b14aa0a6c5848b190b32200c2a987610efe1e0c3958643082a0d2c58644158a82060c03e937507da2c3c25693b116210d2e58c86ef0cd612fc57786bd161e01ec346844d1e050a6e5858b190b322a5c2a08ad70306295414d8b0d00fa0d2c20a8b1a8697154c401875d28421e0c395864327b64dd442983ed25ae2c3c2188413095a2c4214dc80316322b5c52a86ef097e1af4587868d09662c4407b829b27262c6a14dc3b90752431214ccb15152e2c2c14c834b24c6303458985910b8623cc47b886f25ae211c5868b13181a1bbc3fb876126e2048403e820f0766066c1b1824d04ae099457780ad0c8e0bb414d8f01246a0dd43368f070e962c1a9b8d24f2875498e6068a970fee2c4c5868b090b22437c0c288f311ee511c96b884700fa42e40d3937115de056c58387410efa0cfc32182a3246a3c1a53fc6610ef90a6614c8b14882b1e240c1859914f6073c1d6885110a6215c877894725ae211c4ab8517034e1f14216843109e6498a14cc34b2872149c2928c0d16162a5c5898b0d133a26842c890df11e623d447b88ff223a440c43792d7108e20e453f9453163629ec82c8ad700fa0ecc1b1824d04ae2bbc32382ed053210cc91a8131006e0fb427c815d0829514e3f590ac94ff437c47991cd1612511c090820f289e29faa28c11d1621513e3f583bb07ad51261dc86eb0fb550fe88e93daa8732c645898c0d152e437c47a9103275a2c1c47f883911ee211c96b88f3223a0d2c5868591134226744d1899f161651243b0944d163629ec82c8ad700fa0ecc0cd943f06c613e427a815f02ba0fb420a9438a89b1d843f58907076a1e0c3eb87db0e8a512e317920ea8932a5c86f88f522064eb458388f3239a16444d1899f16162c24a2381212172083c5778a7f0fd61d7448383bb0f061f5c3a28657241d511e584911d27b64162a22c2630051510e3eb87db120e51063c187990f2e4e3631786130bf5105603e864705da4e34218812f082a04c2a1fc72b269e48d2a1ed20f0fa94bde1d481cf11e6447498b434b8aae0d2c58a52a3911a222c42b90dd92a643721a5cb0b06964a8c6068a971626437c479943b21be23e449688f522061644a1e84f902c24bdc3a08b06a87b23e4496872b25ed50ee88e8b1b152e29ec82c543984ae2bba9eac1cf075a1e348da53d384ae0a9a9e7c23d054d198e32c86630bf54eee12c82a4a5ef1fdc3be93d50f654a8e6068b15152e4a8c589859121be23d488184f902c22c1c3a08906a5471cac952517d8c32453633c85faa16b0ee43eb434b86962c4a483c7eb25450d2e58c8c0d06962a5c58a868ba872437a1a5ca97162a42d41a58599181a437c47a88ff11f2440c41c892d120e453427a84f9007a10943b087830cd64f3c577868d0d164e3489383f4a29b1cac91c4907869642d46068b0b07a6437c47c892d11fe20e447a8947220623cc8e683410626166421287eb0ec2453458d84f509f21e241f5803d0f4e1a3434583f5116222cc45a889510c620ac483938d15de0dec8be866b277601cc97b81810a360d8c3e0829d0de240b29ddc451055a0cc4938538d85da01ec09781310166035a980c8091042035a923c0f727a6126a8a6c7610e5645343c050b5a16a2c528e8c66b0f0542d685a834b0b32303486f88f311ea23dc47c91cd2206211c4968b09030a474427a92c307d6) (q (ReplayFast.packedGroup 6 0x337c05e8135046a08fcaad80e8940b13c45028bef046a555c6df955b028629bcaaec59327a9556e0718a52aab3142424c55578b72050c53b4dbf8b76050c5364bef940a13c411a85b5028629c2502cdbf082a0afc2788235044216dc2be857b0b6a16ec0908e05039e2adc1d6878d03ba21644ac8bed140a2f943e286c10d8e1a1c5f795571002084aaabc5310a422fce3c1877f0c9e47aa5f6c1cf075a077488e88f32aae249a55bc1cf0b7243fc5ec8ab711e644741c181dc956f16e42da8bf321be2fb42e38545156e542e3a3950aa1ff16e42da8bf3039e14cc29083a927b6215488e883511e604ac03990df17da55642a290ff156d55662dc85b517e616dca978be8aaaf142c2e3554f8e821ee2702c5bb046a2b526dfc41509e208d42dd8dbf027e381456a85b701ee2bea8b9c5b50b76084a702c2bf0b6a16ec8b982129b7f105405b82bf09e236fc1e3954f02423812aa7c4f1082a36fc1e380b7057e0c4c2da85bb22e6049c63e8c8b0ce60ac443a8893231a083a8b9c3c7016e38166ae82f10bae19cc33a8881101e0e0c88f91731c7d36fe11a85b50b7608442998521038a0cbc57a83cf17af0e247024415857e13c411a85b50b76553caa8841518de2f5c66e81271b7e55560a182129b7f374c2be85330ae2148410281c5066a376c3dc87a314e92f5e6e985b70afa14c429985bb0ae2148409a80bd023e01a46c98dc3038a0cd41978ddb0f7236fc1b087a3068a2f5a20ad551034208d411f83130b6e16d42dd813f0426370c20a80df2aaa554c66e55558b6e16ecaab955515f5555e1e382f11102224c1bf4415827e03a400b80a90b6a16ec10985b70a62105426c555581ee2b52aa9c05f023d55462da85bb0286083aaa7cdbb2a9b0ae4656554b972a1fec5cb4d2b9a561e8c692553b8f462c0a8b9ce6d05b236aa6b0c0b71abb54ec17844f1846a09042be85b90b6a16ec2b8852119420ae415f8d391aaa34f46a283cf22e63564aa586ef0dee35446b0862f0cda1dcc2208d5d0f7235348ff87a317e22fdc5cb8beb09e24f52aa5cd3d1a8a0f3c339954aa2e719cc37982f310fe240c1c48d41066235743029172aa970bcc43e82ff056202dc1c18cd105ba3522aa4c0370455550eaa18e231bce0a1c6b955478aaa1742aa2c55b0f05550eaa18df3051635b2aa1c283052235faaa0c287051a3b2aa9fc5570ab602aaa3bc1b328ed034601c83f5224e0342a9ec443225954ee78482b0aa73016c315953785ea44d412945d38ba6175c3495535816a0ac2a99d5331f120c9c811553386360c647bc548d876e5232a98c7f7258954be07b932f03b954b62aa8209038552360ff948caa5708141ea55298e420c32a69c0410266534aa93c6790d6d4eae2a685a527554e462d39390aa4b104436084a8aa47111c30a80470819542e2ad81732416542c28155218c2218643bd551f829e0314014551d8a865322a8dc5430b8d546628485190b86477c0ed551783360ecc0ff81f4aa2b1b1ca8987c10a16145c2e193e1092d544e4aa895711a247f424b85090b855446363931b0eb24efaa87c54328cd54363308780aa171d840c995098f020714a83c0470c2a111c20555058cfe187415d86baa00b40147e686f71ffd540e15c804b01dd5406a80902d202609f475c5501aa0209c41448ec2aa033b8c1399044a9ff24b447c54fd8b4a169c8a554e1802600840734ebd8c36187c3d94eb39d7a0a1c13d82931d653af6a70828d04ea3af2a70d4e11d6953ee00880e8a9f3010c05554f7867e53d60a88310a9e7003c00f8178a9e3003400c8178a9df122426c54ed836e0292a75c61d048d417e1c4905ea9d320e447f54e783f607c2a72c2092481538e05184daa9c30a0480654df803e05f2a6ec04902f9536e2ce85490ba153662ae85c2a9af164c2e141138232044c01454d5824e3d12a69c0bd01d1534616682a8a99f030407454cd809e014c27f5439a872170aa65c1431e5d488e91188f4a99316542e154c790aa234442985b301ee104c28e8563093153162b48496a98715242ce94bda3fe52f490454c1a1ca1edaa5fd20923fe0544a5ec05102ed52ee12d8640a9731b6c3ed87d90a4a1d9c2bb84ff2412187c90754b789b613648ccc54b233152d6024804d09fd52ce0458109028d041ea4e8106a9634b643db4107820e4436a4e81f503e6066488654afa4ae1f6aa56c105021200a2a55c095011600a2a32c04b28c9496e3eb925b0fb152a632688f110c952260ff9488a94f1e34a3354a59f820e247da54a38a4e14dc22854a185364c5aa4fc75906b952760e8819503e10d263ac8348a68707449a1549b863a0d22a4cc5a70d6a1edaa4bc4a709b1525602080e8a927115424d54918d561edaa47c6c70f8d4d7e0cc935ea6371154209931aa91b042c0f953b58fe24ed2a45c18503062b6aa44c3b7290f042c0fa53b5a76a1744292852724214ed62bc857707764ed41dd87d6a90b0edc0fa54838db61c52232c4650b1952061dc87da87b70ee41ed50f5831643d498b547f8f321f72a3ec85f104951ee29385d0a8f31aac1645477829a067a125c04f0c42092aa3ac6ab058551ce028914aa6a7104c9a954718abe170aa37d3630f8d51b62cb84f8a0871124821546b8c6618c429d52998b2213e2911c8c508e9428e3099298a06f40dc18e9222a06f) (ReplayFast.packedGroup 6 0xccc1c48e0c97d3122c2058be72216399ca838c9297cf317c2238d20979b0864440887d10be0bfc117822b045a0004018803b0bfa1754301860d0c122ec415e82b1178f372c6858ddb091613eca394bb19946397a538c38501f6105418982c917621bbc538888110be2e361158b8d045929c653882f297630c4c5d8822d10c62174459887f14e216dc2da82f10242136c26c8481084a119c65e803f07e92ec6301860d198233243b98cca971b183466486031982183c65e8031007631645f68c9c870b0e1407d8415062632b46f58b8d058636ec654885b227a0bfc5d88df905b20b746ca886719bd2ec633a88730562337c00182d7151636525c6c3851bd632b407d8313057a37dc304822d13f7216c89e82d105960b4c66f8d951bf2279e02d8a8a8f7f018c014471d87a634f2331c3d31c0113c602d824e870b32c407d8313195a0af46fb8609045a216c89e83851b2a0e1c1a38de6870f20fc127862d00b637e416a8cde870b0c4c15e8df70c1208b442d8861112a0ad443288151202030411282190b6e16e42dd82cf059a37e466f8be7171a095c1c28387178e0eac5d843878b6e16e41d683a918550e162dc8495070a0eb41d480f709e234f21c2c6711202314c1cd85b70b7216d42dd8385176e27ec4fe839d178a0f5c1ea8143070e1bbc37886c509b637cc2ed87170cc50e1e2dc85bb179a1b3438986291be50e161c38381070a19c42d585bb07561efc36586c713ce176c34986910b361e8c38e856e971b32dc1a0839b062616dc2dc83811bc60c046f383c906f206845c683ad17d2281c07b802901c229da5c6c5b50b762e344ee83d5005203841074cb78ce216ec13586270c6a37cc37886cd07562fde1d68b8a97cf37dc33885b70afa16e42b8801904c609641c08de306221c846fe87b90f461a445fb86c717cd32c61c18dba9953086429785310a661484117822b22da444c01d8dfd0916442c6874ca3991634947388e5117db13eca914bb380b6094a5cbc62f0b6e16e433c87010dd92a2e316825290db19d46ae40fb882a03ec6b4886d15152e5635185fa90db34c46c783d310d92a2e20a8a8b19452ad605e811e951716d42dd95551a6121b61c18d7681f7105465182bd1b0635b407d82b510da2a2c1e78d7295170af46c18d7f0bfe35b437b85b70b6a0bcc440887f121e203c4818a8b1b0e19c431486930c9a119c21284d501c2050463384291af6102c492861f0f46362a545c2d5059e33546b2892380b618ac129486d8b7621b46b282cf0596361c6bb86f31b1e1c4c1d683ab172a095c5d9486d8b6e16e44918cd510da361c31786ed0e0e363a436c6f30c5a21b2491c0c10b6e16ec16882d51aee361c1e586f30c5a0bcc440880f04a6015402c811f0266319a436c5b70b6a016ca9b8121024e319c22684db0e26363a07dc415194635b415e8d83018214c42dc85330b7603ec4368d8705a60b3c6bb8d6506c635cc1a38bb690db16e42dd86710de621b45e68d65059635dc1e582f3178a21f41eb8713120235fc31486cc81f703ec6b6486d8b6e16ec49140fb9b06328c2db85310b7214cc07d886d1b0e0b4c16a82cf1aee33546b283a90796016c127913d10fa0bc407b8363185521b606085b70b7619c4379886d1aca248e31686cd12462404407887d04a60bd402a805b0242047c66a486d8b6e16e416582cd04ae35dc66a83a9185634c407b84f182862a2a07dcd83194616dc2dc8be909e2361c33886f301f635941668cd501ee29dc0a18d3089e314c42dc853305a60b3c5cb8d76882b14c42dc85330b7608d4278841505760ae4aa6886d17322ad466282d3059e32e45cbc3a906c62f6255ac5b90b6e2fa42dd8b99198619c437980fb194a0b2c1668cb919320e0407b8cb114ee051455a40fb8b7216dc5f485bb173218b436689231202203c43e8253107e0bd407d90fe90db08d420a82b92a9a0aec66184f10b760ad44368ccb17da33045cb86f70e162e525f6c5b70b7216ec3898b950de64a546624b97998a21b466085ff172e32e41d08381228632c43d1833119912e5e2dd83d314e22e32436c52f0a6214cc29083ad196e0b4416582d319323294662805b0c5a094c33886f310da54dc44f80f70d9d29c61e78cb4940b18b43799536882b10545388415140a32a4278852f0a6216d429985bb0a422e5c1e38bed041e048409c8cad193202dc6ae82f10bae19d44408cc5101e447c652838305b232da5f6c4f1082a28145cb83c7193a0c4c0d08205058a32d45f6871119952fb62db85b509b2136c2338481084a113465e8cc1007a18041fa88b117cb22541bf4b978b6a16ec0a28212940b10546548235172e0cbc5024b97996a31642998521193a07140d18a9494e30cbc5384ab7838a084255accc318b215f429985710a420cbc1988c9d0f7233240e28ab5196929c66548a05871232c220ac4f1046a0afc20a8a05156e29c45f68bee94e316ec2da8b930b6e2f9409f8a7101ee337c05e9552956f0afc5028df7082a13c411a85b70afa16ec2b88ab717de0cc45f687b91bfa04fc3d18b9714ea03dc5f34bef8712378a5f6cc731bee15f429985710a420cbc1988d0f0f7237f46f381c5156b1e8c55a4ab7940a1054278823517de36fc5f68ab69b7f16dc2dd8b8f025a20cc41a88cb11f217142e3855d2ab12ad60d18ab497df)))) (q (q (ReplayFast.packedGroup 6 0x1cac19c44f19a8214c429983811a920e2464784f11a7132762ca93d4927717f404380cd062616e42da8c8b22e6048464e8c8f059232947048d771bd65524725886110ba24ec43f82f50dde324c4038e470f3a183438c872e994b0e842dc85bb073a0e7c5db4ca3a8fa033a64ec5fd010e0334298853306be0d8416582c0993338cc1e78e00992716e42da87ad100d323e2dc85bb0789322e69e83cf1a8931be2da85330b761484108821301120712635c01d0bf52fb66fc83cf1c552ec63c491b48bfb08d457a82350a6214cc2dd85fd17622b545f6832f06bd2ec611a8bb11c0a2fb62da85b90a422bfc58293d50b2a164c2c88b0315f22bf43a6920a978f04e493082b301952ec62dd8087019a08d42fe85310a660cbc1b082cb04ca0b1456a85310afa0cbc19a8729046a08842dc8b050b6a2bfc9ea899b0b2a43945814a8b8b224f522fec2350b7216ec56a8b05242e2bca278c2cb06c1111e29885b90a6616ec1e282d706c1105602c8a8a870f16e42dd83c505960d041c38d94870b16d42dd81210426318a15ec5b50b760484092821319a103ee1a3883e817302dc158408781f610541898385010e02e4018822b10b6217489e887f088e0af41648cc5172e17f466042bd882a03ec1c2808701720c4c018822b10b644f442e887f088e0af406084f094e315f42dc85b50ae22ec2278c57d0b7216d42b88a7105e20bd41e386ef09e239e45d8d54f100d29c62db85bb0242049c538811f05aa0b3416880551b5e390c12783471c5529c667b84f105e60f3c672444784320b0c1608a7117622f1c5cb8bed088e049c677891119b1111e33c8b970b6e16e42da82f50dde1bb431384471222122469a814309b12fb663582f50dde04dc5f64c6b82421c145f6c5b50912525a5e3c5b70b7216d42dd8daf00b2093c1a083831c860f141e382f105e604845f64bb18b6e16ec5d880bd00d2047c09082db05ae0bc41e58e42976316e42dd8bb119ee049c178838907060f1c70b8e43069e0f12538cdd7172e373c4888d9305b20b6c6e38cdd0796049c17840b9810e0e1407d8415062602e416182c1178e375c6478a71017633dc4338daf008216dc2dc85b50b762f9c7318603045a217443f83890706385c721834f078a0f1c1798bed8dde53ba5f3c06305422f3622680a8817716dc2dd80ba978f16dc2dd8b97178e373c6438bcd017633ba5e6cb9710ce369c16c83831c752f1e301822d10ba21fc5e38c6f179a316c4338c6b07060b646404bcd8b6a2f343778489026e525a5e6c2f307960b7464040bb817a02ea5e3c5b70b6a1224382814109b12ec633c85b70b7218ec38286ec8173021c07d831301720af46628b971982180c116885b227a17f62fe82cf194917f6315825300b60b5464c40b9810e0e1407d841506260b242fe885d10fe0c4c05c812105ea17f442d913d09e2323c538c13f1ab102e618985b70b6a02e417986ef0bfa216c89e84f1191e39b437b8e63089a136a278c6ef0b6e16e434282cf0dda0b54313862f088e1bdc6798bb31b55111e6d38bb319dd02e61e583c7062616e42dd85fd079e216c5e38e1b227a0b441e282d319ee0d042784087870a03ec18985b70b7629c45e680b9057a03040438be7088e0bcc5d8811f05a2017c1e58c8097630c4c07d838514e22f3405c82bd010e2f9c22382f317620f2c1e78bc6888f1bcc2238c8a97632ec48ba85fc97cf04840a082f50de6322a5e3ce1b0596366a5d8c6c10b7216ec126862d13ce20fc1738cf306821bcc1e283c705e517f610c822f045608b48b6803b0c0618245d844478b6e16d437786f30dea136c2268e5e810f0c4c018822b10ca2054431881f1166030415e8bcd088e109462f80870bfa048409b82f5010a1bcc02b8cf28bfb16dc2da84d90dde0bcc17a812707960f3c2d587131c4516ae67e82d11c95021e01885b70b76119c0718483010e0bd404286f300aa015c2fe4087806216dc2da85bb024e16ac109820f078e068417980870de601542fec11f19e516ae6aa8d4d0c120fd2223c5b70b6a16ec223846701c6136c37782f3078e084c6aa86712325111e2db85b509aa2fb426940b9862603ec1c28a71179a105416185fd10b6218c89e82ff1166207c2238bc7007e02e45f385aa985719d41584bed8dde048417a4be780e616dc29785b50a42109422884890e1e13640908143026e021402b8cd081732f1c01f860f0d122f342d5842518be02e22d5cbe7091216aa5f3c2f5024216dc2da848909a916ae2db85b50dde134a05dc1332aa502e65e3842507ee0fd427085970b562f9c33a82b1017602e423a88c3071a239a5f3cc6f089a373a5e3cbc70cea372a223c5fd06260134245861b081610945f68c5f088d17f6189822b0bfa08b2223c61b009a122c2058c2b0cea103c18985b50b76216c43082ff107a0ac40588001088e2f9c0b980e902420bc41e38211088235425f6c313084a317c615867500622fb48bb822a98bf180c37a8629295208b25f6c425062600c4115886310ca207c4788bed0c061bd4629c6290c992fb65f68c2b8882373a5f6c425009a0ac40588003010a2fa609080e8978f372c43982b1070633b40018e3715160b5c6d14447809a122c207840b09da2f1c63784471b9d2f1e158800902c917f630686030c1e17f4015803100762f1c5f48d1d1cae) (q (ReplayFast.packedGroup 6 0x4f541f2859109fe28c25dec0870a661484113834f0602316c5368331065e29dc0e28bbd2a4633b470f82771b4533a60438ca919ba16e429985bb0a4237ac1e28ce9044e0d3c1808c8714da0cc41978dfd038a343ca918def19db13cc5188bc699d316ec2dc8deb078a14c42998ce906c133762dc85bb19ba37ac6f38df3078a09fc6ca8ce985960d3c5f7cbef1b7533762dc85bb19aa0f1466c82cb069e2f5c1488e110712373a5ebcbd71b85336666c8d9b04f6388a66cc2770522369a66ace1b052238ea5e3cbc722e52e4e5c98d3c998b17ac13380289987010403180a504d6036c9434cc18c6a09aa65ec06300be0b8a654c4f1195132de1599444995316ec56e83ad195132c62bf857b0b6a14cc2dd85210422084c5e381c502de00a4159810501b6032a5e3c57f0af62f1a654c5b916a12f1e09f8bc6994b03dc6684bc587522f12647cd6d1b76337c6fc80370c1a21cc8bb8232990f316c6f38d6d04e2365262dcc5b1aca0a0c6cd4c5b84ee09bc6b94c439b3e3204620c635187f018c1354bc38ce60ac25dfd2d725612ef668a82771a0d2e4e69a82771a892e46298853306c529de71782771b65281653b8a05190d29de149828f1c45281e3388692940b0a441498c7c93f716d42dd8210870f010c05443859b561e8c6d942bd9e120bda043c38513f6021c6588dea810f021c06682bd070a0b04162823513f6281c120823f04420f1c2988533140a2e441c38105021229dc2f385f10cf200a4170826b06020d7a5c8c5310a42371c05a8d5d0cea0e247218e09172e2e3e1988780940f16dc2dc82df05ca19e431d86ed0e060f5a502c9fb010e03341c282c1046a090411f8221058a15fc2bd8125140a032c67482e50cf229da502c9fb010e03341c282c1046a16e42dd8a051b8e2c141d68ad4940b021c094812113f6033415e8385058208d411f82c50b6e16e42da85bb07aa0f5c1c18c8100be1c44a7694b7160a2bfc56a8a8b15f927ee04380cd057a0e141608235076216e42dd8b05171e2b521c2c2bd078e021c18982b3070a27ec11a8a0505a20b2c1698a071ada337c6ca8bbf1bf128165c98dea93f70e1415982bd010e0c4c5028b911ada37ac4fd954897230f1c1898b93140f2e445034b938b6e16ec6bb954910ba21fc8a882f119d20484094811f00be32025c8c3c705a20b2c16983d31721281e1ea8d3105a20b2c169954919a234d45de8d58940b0e1415982b5057a0f1c043823f04820aec50382d105960b4c5c983d31a7a33446aa8d351ab2049402d8a0497330d145794b939c022e4673c8cfd1b6e279c89a9150940f15f42b883d71c7e281c5c883310f7254ec7234b918b722c14298853306be2e3e5798b8b8eb250aa503ce1b044a16dc2dc85b50b762e4c5c78b9913ba281c5c592c312ae47f486f8b9114da38241a28d9f059e390c36385c50b2a552a536c5710a420cbc1989208940f14c42998a6c870b0acc15a8087019a0e145038bc30591281e1cd8385056a089429885b90a6616ec2908a07173227741d58c3f1715281e1cd8385056a089429885b90a6614841d483ad140e2f6461fc35f06c60c0c13285fb0c3218443c04bc3844a08fc1208a77873614c42dc85330b7629dc5cc89dd075629b45c54a77873614c42dc853307520eb45038bd914db0d7c180830304d10e1e2dc85bb14da0eb453b438587360acc15e83c7010e03342da85bb046a0b241eb83d5070e0e146b68cd522a2220443f8893103a208c5e1820f19aa02cc6b681250b6e16d40a282ad18ce1c340168057010a034c212846709a52f0e6b9831323190e1e2db85bb059a0a9409c9552870b0c4c043954910ba21fc4308895057a0f541eb8235019a0b2415983c7070e0b3c1c282ad178645446f3918d0b6a16ec0a2820e987716d42dd8c338242083a5e1ccdf19de33dc5ddc6f505e50e16189954910ba21fc431881f105200dc150870d070a2eec66f8c5b02520bc25ddc5b50b762eec1074385854214cc29081c502d205bc1c2877306712eee05985b70b6a048417880d318e6119c02b80850bfb10942694387854e2e5c17342bd857a13c415e85fd010e033418982c117760b2c16982d117da2f0c1e78d6d070e45d4aa44bc39ae633946cd8bbfaa922ef68ba89e697770af449dcdeb079e386a278c3cb0792379a15ecaf509e217f404380cd062616d42dd82c105660af48b9893b04210e16113825704b20e14a7a493b844e14cc290809d038a0a940a8816f04ae096418883858bea00a215ec5b70b7634c469e954910ba21fc178812102520af4aa9838489e324ec57a893b0bfa021c06682c9058219fc11284f10b6a28cc19c91eb0cae2ee612d82a689e3021c06685fd059224ec2dc84f11776310c35a8c3b0b262ee25ddc93b0b7213c42fe859517730cdc19c815b0e561d1c8dc8c4089e3021c06685fd09e245cc1648689024224ec18985b90b6a2ee43ce87890b2a2eec403870d06720ab4395874701421e9c4a591fd0b86437c2a18c32977738046c7891d923a55225dccbb927aa24ec2fe859106721d043a38c3e9773021c06685fd09e245cc1648689127616dc29785b90b6a16ec2908bc5177e2ef46478bc328f21ad45e08bbb0d8e164c22a85c511e623d447c88cb118a24b498d84710df22ee41f5864301421142647c7890b2a171447a89470f4e) (ReplayFast.packedGroup 6 0x29de02594ea9277185c025824691bf04fc1094447888e322a278d1772a91111e27888df078e2b4c62d8a7712762e5c1978446972f316c0438c6715de0b5c1524ad399ca0f3c66f4ab7850e2bba46fc8df193129c61e3917294db073c96e4a058cce201a4f3c61714e1237e6458ab1078e021c29885b90a6616ec50289e704421874536870d14e2324c53b832f11be4ca41e24a6d8c3a45cc04385b50b762adc0228a6d048d2ade298852114ee0cd43c04a778b6a14cc2dd8521156d279e6458ab1140a2e5c1e39173010e16d42dd89e714ee35cc01b8de7078e0c4c3868c931c5e18341198863105245a24f3cab1140a2e5c1e3917301e60f1c04385b50b760f3c4f38ad314ef550c53b4ad386262fbc3868c931bfa0b2c64749e79ada0f1c0438313190e36545779549054e216c5f7913d13ce2fb2502c3c7140a2b4a5cbccb5079e32b2538c2a3172d281653891730b6a14cc2dd85210e2605145028bb58a6214843c04b97808a091a569c3c714e2021c5698bb5172d2f3e1508c40976b45cc04385b90b6a16ec1e2834f190e29b45774b97878e021c5388ad30b6a16ec19b81b704212b4e6338713055a2bba558c4f1127529de57782ad14db02741084a05866a2ada4f5c4f3162524e615a82b3198a31ac135472f8b6a16ec09f820e8e3b0acc014438596720eac5bd42698c7609aa0acc03522d1021e2bf89eb010e09b429885330a42325c110823f04d21e043c18331066a056438e8de71be6378c13f82951b2a31cc1c283811bd51c76299857f02b21484298878304da33645028063070a33541af826b198a0acc5eb82910706373a1c2c0630afe15ec29983b107a60b2c16b826b23c6331466180ca84d31c741c2808704da27ac13483b10c6a09ac03182cb192e14c42908a7707a61dfc1988c6317ad1c761c2808704da27ac13483b10c6a09ac031801d05ae0b641658c97048208846398dbb1bf2337c05b887310ea21e449c88290e3a0afc6568123005a033a38ec3130afa15ec6fb868723d617ec6fe87170f4618143974385870a27ac134871d1c020e1604389eb179e09a664b89eb0a621484a9880870a660f5c3b9826906c629b45588385176a386c13b8d9e956337ac6fe8ad31bed29b615d8b9705c109a64f583d70ee6325c12082210a621484a98857d010e09b431a8cc904d209ac00c801d00d229b419787290bf60ad41728b9715622ed41c18c6e956337ac70d828f190129b604389eb07ae200464b85310a4254c42db85b90a66071419d83110bde1bb417282bb14da2ac41b78e271c5e386c569c7a317692ac62dc85bb18522ac45c58ad2985316e462183ab155929b65368c29188530be22a87892a2930a62dc85bb15b60eb45a04a6d8b6e16e45da8c2f185230c43638e4284d333244f583d7192e09043b983d5047e15f429885b50a6616ec290835f270a0c04536832f038a09a4aa882c5172e083c09e82e49993021c13689eb07ae200464b82410c6a32c6226866c9953549c1724c9793d6021c13685310a6615c4aa18c8718ce18d4031826b07620d7c1eb83d506021dcc19f81b7008602ac890817898cf325c6338d6d051231ca633c28f0506319a64bcde71ae60a1463e4c63851e325a5e7cb9307a638cc13b8db694ef35145c9828f00c6318a1c2ca77070a1e8c13b8e26976b16e42dd8bb518620ea45e74bb5875a0eac5da4c6f9bb61e8c6e94c439c8e1e8c71f4bbd8afa15ec369868684d308842be8571056a0acc15c82bb04d21ee44e98d2b0ae215ec1f2848f177a39c46648e5708de26ea5dec3e50f46394427989c293d716ec2dc8ca9177a37ac1e2808713d6550c643834f06721dcc7004bbd9952021c5de89eb18dd2ef62dc85bb078a310c66a49eb93d6322c6548cb1177a3522658c9eb1726021a5dec241044215f429885710a42099413182cb05ae0b64658877f270a33741f291ff177933762be857b0b7216d42fd86870d3a43944034cb1847e08842bf857d0af60cd43a3934d177a47ac0148687057e032a637cca9010e550c6438c4318de0b2c1a783390ee6363c1418bd698df386c1418d76978f00dc05989fb994608ca4f5c9eb13f52ef62dc85b50b7628e451989ed151628c24f5c9eb178e0f3c0438ca919ba310c4f58bbd036e32645f78bc718b631bc6f5834f0ee60cea637c0870af614c42998571190e0d841988a6d2a460b8c15c82bb091e0f3c687954d1bde37f46fb84f308de2d8a62dc13922e52f1e0438ca919ba310c2bf8bbd036e4d3429885331c36379c68a8bc7190e0d84110833114da29dca918e1f09e631bc4e18cb097df2e5c3838a70978f0d3c1658bd6977b27ac0438ca919ba310c29885330a4207145de8bc706be0b2c5f783cf17ad2f1e197834f1aee386c1448c80977b14c42998c87065e0d824f5c08719523374621852f0a6616ec2908bbd13d627b45e381c522e605a46588263021201c25e3c5bb13da27ac2bf81b7269a2f1a621c26d0b7216ec1e28c431bd52ef60438ca919ba09b42dc85bb19d22ef41e28c439c3609dc1478c42977b021c298853318b6089c1808bbd1c360d8c141828f04c635dc6408a6d06620cbc65895231462391c68c84f31c6d316e29885330a420d84111826318b607140b489b31961316e299853106c2098c111857f0b7216d42b88521036e4d346588a391466))) (q (ReplayFast.packedGroup 6 0x2ede1cf8bb69b0713842cb88e49aff27044e180289af726ac4d4802891b323642154d778d8e1f1c92894929ae7064c9f74d6d877e1da40c993349ad30cfc19b8721062127a608a846293cb27944f480289acb07cc0fa857928f5356636393b89aab0e841ce8b409a9b066c1de81f489ef165c27b45ed8bda088c11285f30dda0b825dbc39d07422eda62fc28718bd350613d95389a6b062c9b34d318a7e46f2695c53f25bd24fe3f3893e998b088c6624d2585165502690c7f3281923be27188ee997316e465c46818c3e1a0268ec789239134660c794e69a2b0184a3b4d0f8182540a685c80328ad341e2a9942099fb066c9e14cf78a824eb248ac039122933ce0b085450b2213e446b911d25b933be29e859126c11cbe2a4872e99db1554a724ce984064ed2125c335049533960c9952c99bf1b1ca6287c499bb1e241d391b499b3170447c892d0dfd335610494da8ecf1d9c3b1920f23ca1f62668c413092d332e22a910e999311542cd9118998707e40c781c723ae498265cc4e707ce156c65ac75d0a7532b63c695149943480c64cc3c907963f0a64bc3b92511324e3fb8c8f8e821eca643c80107bd32063ac950e98df15242ce91fe98d7200c2a9859f0ba1318e3ae87eb2a89316e1f485f10bea139c013802303aa310e3cd858c9883156c4834c3b836614ea608ceb32a01303e1f283e70ab21142604c3ad180f1f0c5fec51b03b52fbe03d92f881df005401180e7099203ba334c55907ca0f9c33490e097cb16e427383e7171b1da45c64ba9875a50225d3c55b258d2e960e78ac29747153427f4ba18ab6139c1f38b9f8ec22e360c9853a958b05844e14ac38536076a560c19b06c52afe11a82ac95771d042ad92a495632ac418a8319205d2ac6812831f21292abe5208a3f07da2912541c23506712a063f393f2924f549c35b867b0fa9247680e831f20e11cbe2ce84fe8d0313ec20646638cae4fa22d5c62f0d0217ea2b8c5530fd21d74a1087db28821f5a290d1cf258508be10783d48433021c2dd8ad715a608641ea8521010e2fbc577822f161a122e051866b055908be11785b7010e2c4407b85b5162a16e458d951b11e6447446589430a36249a10cc22f024208640438bef15de2b4c24583d31502328469e8125155e334438982d7054d122e04385bb09162b5a290cc3b045d122e1178219010e2fbc18985b70b722c6c58880f70736363c66585ab19fa55246ef82dd10b639e417f86c92a6908be04385b91636111c10c8bef062615c42908cad1ada379caa48861112a08bc24583af06f508be117866315a5148610c822f17de2b4c39783d3088e0c4c178888110be14846c7472f8ae208642238bef0626122c1d782f11102217c449852106f635ca2b8c5bb010e2b5a290d5491719122e22383131bd635dc48e8cb8845f08645f7844706263284698891d1a7908660438bef15de2b4c29985210e5e2a0c24582191562070c0e38173017629542db8b11045e16e42dd8ca517522e9c5d0853d158108be2db85b50b762e8c6528c0684332a0c3978bef15a6021c1e982051c02363c07684670432111c2db85b50912120c73a8e5b0c1200fc117886310ba22cc43f83f5084a454c26d448b8afa021c5698a8315761cbc5f78aef09160f4c557448b8afa021c5698a8303422fbc22383130ae20f7c6c78e330f6e081410c80ed0916396c1178be510c12aee3fd91cb07be08140764aaf8b6e16d429985211562538c0e34a838e5e2b4c55d8a81955e0e6c04385b70b6a2b146208a83157e301c5408c0f030603dc3c4936707622ff2541ca83193a2b0a541c39b0a8a2e7c9ea85610b2a54bc5414b9f993a3022562c5b70b7216d45628a851822302c0c1854501ee4cbc0ef4b9b8abe15b49124aaf810e14c42dc85b50b7614845d48aaf174615145609531174d2b061cd835d0eb20ec45cd4abb8e5e0e6c56980870b6e16e42da85bb02860f7c40087f715762b045d48ba3173e2e945d387890a8a165436385c31723473c3e24ac1810e1cbc1cd8ad302860f7c40087f70b6e16e42da8b15162e2c6458d8b9116212aee2db85b90b6a16ec5578abf158a2aec5608ac3172316543c495150ad646d2397c08717de2bbc569844707aa0f5c5c8872f055a0a9411182591886081414c80490ae214843b986610cd647fc20583e501ba49ca621c08717de2bbc56983d517221cbc152804904ae0ab431a83d70b6e16e4073941d01820b9438386ed0bde1dcca7a833897232b4c1eb83d5010e2fbc577833f172204fc3b982ac97ff2ffc1d68b9a97230cfc19b872115a60f540438bef15de16d429985bb0a42083c0e2804101ce007c18882571721310629885212a611cbe0db872e986320041eb4c298c320cfa5f7cc8718ce018c1368ad32a862f3c1d883d507ae11343b9833f036e53e25f6c773067d103e026861b081d2f5e04593ba976b1b5c36985fa972f095c1b04ad3810e111c5854ab18a6614849f74a718d0e17ea488c21b122124ee03180a4888f0f1c64591731916326453885bb0b720f1c55883c51276095c2238135027e0b8c5f782aa94e316ec2dc83c715620f1429985311276095c1b08301044e111c043852f01820b4415b8c8b0be229c409f8071054a012c014493b810e2bbc64583c7088e021c569893b18ce04fc8b94ad3aa86012c12386211769) (q (ReplayFast.packedGroup 6 0xbb4323812f086203cc9dec4110a2e4ef425455cd8fee1cfc91c4c09839e473488e878d1811572e1d386c70f8d566e0c5959a9ce303dcadf85c70ac2157428481dd272a39c2ae4c50d2989571e2b085c4a98b03dca62849aab8b4954ad855c388265362ae0c1dd03be15b428a55bf8b8a564c47955bd8dd212a290ed21d0b8d56ee36d8a80929b253445047c7a23a47343e287c70ada2ff249ec3a71142229449e91cd23fa51c428a55b98c8e3362adbc2c5204a0b02adac75f0f0556ce03f86471e0156c647985c4ab5f198c15655ad84b60aaaad5c6550f0556a630c8750ab4f0c8c3d34325864a06b2ad2c36b07a1568e3e3851719bd4c76039931cab43116c717559f8aae1e02acbc07b2b2d56768fe8857262a158496e54398a8a060c1d7875928722e6c2b090eeab371d64877520b8a9a482aaccd41512ad4b8604092e0ab2f0dbc0d655958cb61df2ac9c8cb223a03dc9a2c1df03ba14649a255918306077aac7c54529914b7e051958ea4431e449a392210dce4b7aac7c55929460712ac6c1231de9562e0799492ab13117c065539389ce4e4a9e8d1230c464f442065201a40202a26f1c2271bc5561e0479108ab0b1ad43dc5583907a22c2ac0c59109e955fe27584e9062155f612c8d8eaaf70ba4577526b8b6e49aaabcc40509fd389e08a8e26a2b30b7c172826522b1491e07b92470a321272abbc2ed2aeb01fc768557380fe10c2ab8c07d025d536642a911d11a223cca6c8498aadf164c2e188f3223a232c9ee556d8ac2170aab5c769076a1f6a9eec45501ee4f72ab4c791268d559e1318d8ea47f14b40c8923eaacb107429d53bf8d8e4efc995434d85f60d329f1c52527c5558e1c48fbcaac3190c37c555f8d8e2d1aaadc6b501c64252aacc013004a05daaabd2090a0a152c89655558c36452aaa8c1512a9f013c0be5541aa823faa340c0510d0155361c88b2aaa9722948fe951aaa830f3c7e8553b913a2462a9cc193078954de209951b2a5f23cc465932aaa5b062c1d181deaa2b089c1118364aa070e445905501a9fe1bf2a7cc74d22fd53de11f82c0a9eb09e420a526f8e9a49ba6f3c5a51bcd53be0b08b20a9db22f447c54eb8aee1f5aa73c41308595396034826aa9c7186c30c91fea9ab01240bc54c591aa21640ec54b79b3e0b02a59c3a92449461e0359186a44b165491254a980be00a2a4bcb8b167d51fe5bc8b5d07da2da2a3ec0291b3e04140a3547b812e05bc0df5411890650428d1c3a30316468aa3bc603046551ce5bb82eb15f951160e78ba8a8832a5c11a8a94a85752d4074532988e24ca43d35429a3da4d1a408c2570ed20efc1b140f981f22042a10c6db268d128e251853aa83b1bac9a3540f9fa23ac41428fa6a81b1a345be48e18826372a27cc4f9025a20e447054099e5e3b640918f50a7d31dac9824dcb81ee11546e553e589d21d9429d53d183264f1e05191088e971d2c39d85faa78725544689366a777033416053b582b60cfa6e5cdcb03bd4eb63b483bf0fd94d9e22a9428a2ff15248bf53618ff252429a8c833025d4d3620993b897eb375c5fa534b91460f429a3c769077e1f7299fc769077e4d1a99ec25705491fb63f693469b9f056c9a8450f8b66115407b8dcf03b2143c99dc8e510a14ca61f5872b18dd4c5e3b483bf0fb5097611a825ca5f311546c152df8f724e14872528784ae369a8c7c10904b252cc8c782e28d4b1e443f086a5259948863a5873b23d943d60c190f5262e0c6c9104071883e01c290bc0810359480e0258e3aa3cb0c9c81851cf8b0212a2759c5dd1d65310e2fa85f107d2310a72ace5508de39ba8e5c70b095146f60c98362a3730d8c1ad8765061d464e02993e4a31b01f4758456f8a3a15ba8bacebd080d45b60278248a2a708ec19f5143846a0cfa890d4f7067144660a8830ea21f1dac3b290e48bcb17942f986baa20b385c04882aca1ff092c8968c6ea1c315248bf934b0e5d4376221921308150976045825d054942de1108225058142c611a82c09c571f947155099863642626f3c74d1bcd418618d9060a12b08d4164502f88824cea812c61d04913c2633f86b69d67179c35b4e799d6253547e84e75883602442284e7181ee1262736c05f0149399e3f883b52679398e1d883109cb70d6c1b18197061d395e83990b10dea42da728c1831281392e12b82de9c8f17842f786b69c871cac4974e3f84be0aaa71dc621049138de42990dc9c5f107c2544e2b8f221eda713c11b0051385e70b82ac8ecf1d9c9a34e23847e0b2270fc69d0bf5386e55f82351c2f4f1c05347ef8fde0ee49a34e1187620f5265bc2e7196e0b92706c23527a522261da87ef11111a9635287b69c134f442284e0581e612a26fec063015137e61f691050b8537de254841709b937be30c8debaa4e51fc35b4de7a412152c99f4de384420cda27ec54b09f9377e2c993149bb70eb4a534dd785d60bbc53a4dd3830649d26e7c45501ee07646e5d3950931371e6d98fc29b870bac5774dbfa122173c7e74dbb839e0e7c8d14db78b9e3f2a6d9c5cf20f136be7ef83831f71239e47389289b5737d472e86f51cd5369e11a82a49b470f9c273853a9b3f036c07080289b37366c845870f2119366e3898711210d365628f852d0385364e292940e998b33141354d8f832201c26c5c41b27f1361e113822306c1) (ReplayFast.packedGroup 6 0x5ac6a35866cac6f063c0fc91d72c6e4982b57c12d0b895ab61dc855b28854f2e9e593f4ad570fb4a73534b908e4d2aafac1cf244933de47a910319ed53ae2ab92eea7fb06348f1511f8b4e1ad49fe502ba0564104137906c9f1f063cafa49118c4224427b0c75d29d657ca1adc22704460d6a7aec6011f1d000e31686750005247e89e82ff223e175c48f480b9016094a747cf611eba10a474756a9878604743ee85870b1612a429b81f6940b466c5028780ad4f028c88356a5831a05a48f156a385822c2ab50c11705a25272b4fccb914715a766c993e302b601cc69852d5a5aa170ab4dc74d0b4a1ff4a7c8c6f0f661ed40ba861b09021e5420584cb0d7502fe05f80e8ad3313a4187569788e21bc42154c37831e07ba546ca8d05da30dab4acf1302463a7ab49d12701ad034621480d0971b16e45c65691832246bab47c46f01a127ee30489faad1b10ec0328422ad17088c11282e2a47f063491f56898a8e518a8edc64323b55a1e1778fd0a4034c3c0c991e300861d842aa85b509a21ffc88a9405099615cc9004d738aaa081c6b956858c6251ac22296838a9a10328b7c66d0ec245baa8bc10d2a2d50d60e981eea3cb00fca1a83f49ef33de419591e4a0470ca48115681863a40c29bac3ed26e959feaa28613188159f62ad91d0a6af1b1c3c49357125259ee46591cd2656145c3e056798ec20d7ab3bc54506b959d60c9835eace74764987804302f959c640183deac9f154c40185a119261d04b27965aacdf0ec48aa566d876207ec1ea561dac3a07d2672c55b03261d842da8d0b10060824672962f2a8a4c3c8c185732086184ca358361054219b2a21c7eb288559ae3fb83dea503156c94056698d56599e3f98c8eacc308d433182a6abeb07f42aa96612be959960798d4cacc71d748fa493392661e5c5405661aa3e07c29c0c3bf251124f6b0488f2909f228449e884f239a142c9c0565f8a861bfc498965da3fa171ab2dc7b50efa1dfc31892d8acb306440479106acaf468496152c1a582595660488f2aca714b428f81c4aca3167490990e0ac9f1d14936564d81be0394014564b833647c60f891f103ed59263ae87da94e3139c27485810b0629c27b9d6491ed60c8c7b9564986420cac7f451458c16451205cc6730171591e2208406a28b13cc8b891450e6135266a48d470a7559162f3866c9f770e041c48fbaa04f18d47c5d16104d601b429d4a078576279a18cca07064e0ca418c8f8a940f281c18d832b204d281e7bb831d1ef50fe67e88f45024a3c82196c6f3140d05961fc816484631834196803b0461590e00782b3048d431e13882308007094c00182b09fe33fc42e790c6ac83066c2b3963f8b1607daa31c36d28c558f61039546a49b151c926563b875e5442b1cc78d07421f12b1bc13b2c6b07440f756339ed647ec7e95631823a085c6a6562f8412551aac1d0dd037d0fe6ac183f882c7052c0b1502984e60a1481f4f7dac5e3df418d9028ac5f0c9c18c8f8cac5b155c2a984dcac57118425456298dea1bdc8695627829e0752b12c6c72c11588e2c8859316c5588613c8f00ac3f088411182a4a353166c8d454e990d6092430b8450a447081404f81bea353115434692230b8904b6a74812ca30346048d44243a04a0b14121521183f6063c3f5875d242158762ad951f838e070c02f80432a3d586e02296198c2e0922b0bc4eb09ca05f2a42c18f03f65212b0ac7210615584e0c79488a2db073c0c583a903c1244619a916c915b180448883f5115a21a2b08d61105a20b02b08c04f204a0b44162560fa4e645fab06c50d0a3210c293cc54f24f1425e104829881f709dc07d5031a062409c18f9096a0630c5418c9030974b062c5d2560b8a362532b04c8cb239a1592b03c3b50ed21fac2a69442ab2b1d7c3ad85fb234e5652b02c6d90f222a02b01cba30ea1580601a80ceabff018c14e80aaabfb4064816827b201d46a67cf8fa305223e928c0d181050e46a28c0d1811f9157ee31f942cabf31e442d087e30f6957de5da8714ab93164c2e255c7925224c446591fd0b8a171c2ae8509092d49462d785932825491e2d287910f61446e0a781768adb139427487508acf1da43ee4565893a126c28b9382893f127c3e1895312ae147442b856703c1127e2b68565223607820efd24711e6571cae441dd83be077428c851b0ad615b424f92510f9155b6479956cabeb063c0fe81f49f1f10a41fa4f799f1e0ca47bc527ba4f6074466155f38aa61fa42e855f18eba1f9ca0255ef840a35caaf6c1cf073e0772ae0c3a72b8157ae3c887df0dd64fcaaf4c11b2b41579e0c995e58ec2361aaf1c72d125d57863f594498eba5122aefd20f2851577632f8655241d4b060e7878d2582171aae0d1cd223a5702aedc7f323a555b60ef81dd0a1a55b2923c8cb223a491a99cc2e9267157262e285c70aba5722aecc5950b8939c6ac988f31ce1100e3a1854d0805362e0488d8aa53314f494c55818a7a560227bc53f09ed24e61118938a46b151c91a5397884a4e5a878c7f321e133762ca8cdca6171f9c98553758a7e4dd2855c76921551fbe3ae87ee97df0dd45f74ba9875a073c07b8ba8a9b319543bd4ba997525464a6c55c38a86570aaebc5170f91570e07b95c2abab117434355d38e7e481a76bc7a31dad57362a695ccaba30cc43908750ab9f))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6420084f50ad11a960c2974889eb46943fa820303fa2c2c27a84cb09662a5c1b68a55162e2c449429663163513d68d281fd152e46941018b0b03fa1fd41b686a509ea2bbc9798a7d1dd513d69d583e50e7e2c2c2a987f50b421ec48cf932727fe12b427a8a11141e259c9428a0c8f634eac915805107ca1cfc2a987f50b42556427a94310f651a968d2820316160db40c28a55161a2c4c2a3807d249a212445e8db305de2c5c26284b9161e5aac5884569ab2e2c2227ad3ab0e7e100c27a84810cae506227ad3ab0e7e100c240877b11a61ec2200d59716325c9c56b84f519da082cb4d856908022fe22b4cced04165a6c2b48a7908031fe4200456999da082cb4d85690d491fe63fe8ced078e0a6426284cb04165a6cb94873f23f643fc81b46a5952e2c5c5838369099612e458688cf162115a63778401841633b4b4d85a10ffa0f1c14c85b52e524eac39f805108025c043d944f595ae5c9cacb8b1916161fe4090820d161215a43fa85550b420bbc1d189a3133e5af458986a5162212cc2568b0d161e13d492a95eb163513d62cb83ed0a7e267c4d188a111ae0f4427b84f506ce056c3958b07067e1ecc30e965a8d4b0bbc1d1972d2b262c6c4508abb07a20d9c58345698ad2131458b45698b422c2c58b84cb09722c44248812109ae2c3407b952d10b2256442a88d109220e8c0c5812108264d9c24c8a09141615a48e486a515091fe6b9387f9152e081c52a47f99632565cb938ad71616068410687f91612490c58987f50746133458684c709762c3c588951116361e449fa875d0d824f24b6687412e1d490e9218b8b1635490e2a48b0b0fc6490cba247f9962e068458c85a10ff25d1aba4c07d0a8e0db49a5d34b03594a1617783a52b464a12ba3c55325695c9e8d28b18ab2f2c64ba397271616565c1b98b072e871fd42a992c6ab2f1fd4ba397430aa64b1cb7f959702f63e42b93d1a5078e5d0cae68298ad370834b4d9726ae8f5d0c54b56d184e241c239dc73b2da15d161c88b06ae8733b458583910fea2e9c58357418fea4adab9fc3ed21095cf63b09734a8071d84a01573b876a1da43f597070fad223e44791e1830a0bf48f0573982e6140ab9bc1732d894cfe3f3933eae6b154c3ff9402ab47473446586c72b455cce40183dcae630e4c58c572f8fd24022b96c3a703b95c860c7810b03dd0776363856501ee077297fc8032e411726586972d097e4bfc2e49461096613348d28b0b161e2c4452a82ef16324d5c3f48b1a8b935cb437784bf0b421af458c8b0f0d1a1724804572d89962c5a97fcb0d097e2c3c2a89241163212fc40184cb0d7a4bfc58b572bad82167c26b50d38d8e1a3486954c783361d849c551dba3b6531a94ec37302c24a72b94d1a524565c9e10683c7053148c62a39230919f03dc2098183119e4932b92c54700fa4ec2923c22304420a9a921c5a124861d34923850129f205d48ff820d09021334a1857238036008408f968aabf74524afd48d98a7e0fb420988d8ae4308241dc8f60ae3f45fc637861500a240bc22084c50cd95c7603f864318155c6e22684dcab870ec41ee556d81ee570cac9956ca2171d7c3278782a1c714e487180a322164422702c4611c0943d61b490f4adff169427293ab0e7e48ac3be919b07ca185402895590a621d7c3ad911b0bf64b64b7f5253a4a63f4ab8cc1ff07b94e6e021939aae2f02f486b5715840a497ab89c20514a95c461f68b0eae1f13b4acb570d8c26512a7aec0331eb94fbe10293eea48f1d34923570b803a009c0cf8da2ae130ed41b157078eba155caee8782ae0b41141439038a8971d74b24944b0fad24ce3ae89332a895ab63ae96aca5a702049694ab9a3f22ae28ddc3ed23755c0e1428f9ca79316842a987b10ef61c042d085530f624f243bd440980a21022b80c4812861100627293ab0e7e48ac20087b3223644e427e50f7a1ee29ea87ac3af0eb243d2acbd701160d4e4e2a29375830a565a9b9d3ab0e7e169475e9372a36f008c01381d52725302e2cb9374980346dc0d54a85950a300460288e1181543d60e790f4a5674acca6d570182c22c4ab7fd1390f615bf6241902eadf7206c041425580b609528b8c03d22e124de89e8936adf30d041884ff989e63fe2405c62b10155bde0239430adeb14d43bd56f3884a029ab78c09d21e5569617495a4addf0804b6e56ed822e24d2b75d1230a055ba63b093348f8f0e9c3e3456590b2256442a88d101ee1b1c2b256e792a221443c6851523814d16466885126895b962ab876123a15b8e1d387c725095b8628d850b03595b36b6684f6a9231feca4856df99fa162c9d156dd82163532b6dd35f0a7545963b0855b257e45943bf56d9813a051ab6bc78d0f8924f649e90deaa97552c1e856d5ada637d2730c6f30dee3982b69c7a31bf55b463c99384a7074e0c66856cf8e82341ab66c8d71196501ab65c20b2d81041e0858107296a484c0a356c983fe0f52483c54d0e8e241a0f9c58b03e54a4694881a4ad8f15348ff56c58e8e482a704c66b1c115b0e3ae917aad83200c2a985d0ad7f49cc90456bd8b421cfc9d5922b02e24aac3be875f205e18542409418ad77081c8d256b9a1ca323ab5bc15b27cd49ee2ad927aad3b1df495586432d395ad63af875b21c95ace04b81c4a4f31d1c93c4cc38ab6330aa95c39b2a55) (q (ReplayFast.packedGroup 6 0x223c26884cb12c2029c4db83ed00fa0edc776488f93b6274c23389bf0be217ac2f186ed0d6e434c4e748558d8e0eac3ac87c88d1f12741f089b31376167cb60868b8406265a24ec3e1137e127434589b3234a16841f293ab0f3a075c2da820b236e1e1c3c8868f2eba11540e785af0b2e360c287885114f625da347c455039e16bc4c6895d1326360c42894448d171a2c4bd868f08aa16d442a81831006073c0eb85530b6a1d74b85956b0d8253144b048558046009c0eb81d5039e139c4ad8c430b1e143c4b0468fae96075cb6584d1099a15dc42a888f12b61a3c4c8488f8f161a3c4c6898f1312264c3638cc88d1f1a3c4ed48558aa616d43ae8e672e151a3e22a81cf0b5e29ec42888551b062344521931b14751a2e51b85af039e11544c3878b0b36143c4b6868b10a229ec96e8a3907361d743f487db0fda1b0451a974b099a4c9c518468b8f16360cba58a308a1f060c287449d839e075c1f089bf002a008c00e868b0d1e048407b811f137613144c18987146a28dc0c1878b1282127451c87e9097e029c44749838b3e154c2da84e7004e008c40181d518861d74856970a8d1f26ec34784c712d91a3e2cf96c104162582345c3e1234a1a2c34784c712c11a3e517820b12e11a2e4df89bb098a1a2c4e785a10b6a1a3a447ca2d00fa3a42347c1cf0306250407b81d7236e1e1c3c889db093b21644ac885511a21b1c1d695d709391a2e25f84c501ee16840eb85b5131e262420991b70f22264c363868b28890f8644783e10aa60e4c4fb868f132226143fa92c70722260a347c9f707260f842da868f132e0e7c1e389bf004600745d08a290b421fd4b5d91b7023e25ac3c88dd293ef0e4c1f0868f132e274c0c585b5039e16848db92770f22276a1f0c3e113951a3e1f0888f137e1a3c4bd89cb0b762e84ba6818f002a009c011801d03fa46944ed89cf13a635ec26284cb222a34744dd89b70af2255422a841303de23449a0495b8f1a1e2c526468f911e25ec37783e1137e17c42f5974d0dda1a3c4e5475783f22822347c1fd234a5d34347839314991a3e0fe86c71fce0f3c7e643e1937e0f843ab839307ca1a3c4fc93ab13e6437c47991cd12b627dc4ee89fd15760e444f149dd874243224adc015004e008c00e87f3259227f43c683a10f864b0c3a989e5280a2e845d389dd1c660dc44f1468f8eae0e4c4be895b197206048e0911d11e61a3a4bec39f2581256e0e7839f0b7a0f9452693ab1f262e84223839114391d5e1c9888f07c225f40e7839f07ca26449d592c1131a264c561928903160efc4c243e1911e0f84ba6839326aa26421f0c3930b76223c1f08a4d13222e8451492c312ae47f4347c5c507df1644bae43e1911e26fc1f283e12756516c4ad8993131a1e341d0853d0b22437ca34946711e626143ab8755239a565c86487c50aae263c36489890fe60ef485e83ed07de262c2ed86a912261a3c862545b8ab616ec0c78da30ea62e841f293ab2e9e28ac512878d0742516c86f574f87ca4eac00a8027004600746bf90df11e6473496189daae9b063c65c570f8eba5d34b87488faea2223c4df545fa8be400aa12c185284a4b0a864c78d0d8e1f127c9ca49148a52845154dd381ee0f147ac488f911e47e442c8959073e276c3c68dd30f8a1d4c36389cf07260e444d389d32eba1d043f997550aa61dfa447c015004e008c00e8393132e274cbae89db07423e4c4ab97570aa64694acb82011af625841b6888f250a269cba789ce9f2700540d0802707ca4eac0bc878d004600743e292c30d8e35ec4e783bd0fe642f47c98ac509e6269c3a090c8aea35d444cb839107265d6cbaa975d87ca00540138023003a35fc9d589d2aeab47e488e88f32ea95d6e3ae85b90342154c3f4970b13a64b1c4d3575987824a22babd1fd2eab437c4e557538eba5d4aba8c3932ea15d4e3f391f6aea34d544e9574facd2268aba6d28903d64692ba5c3e5002a009c3978c6f2e931d1c0bb57478ec25c3ab9cc54d0ec2368ab94c7a308e15c963a39724ae4f153c27f57258a9e5ce2b87c5b50aa6368ab80c3b3033659e2b0dc2a32c355bc63f583bb07b15af601385f5062200543a0833b02f25aae0fd83dead370edcb8c566383fe5b72ae8c1ff2cd556660408e94ab2f1d842dd819b1b4554b62c1857d0a7552362a192b0825b04b42e154898b4a47faa2cc1832e49387e3538e1ea83318642fd53c9913e21ea9b9c5530fd21dea993cb431993104c1f68cc8a4cf1884ae841c98e4258548928e5b004e0722921c6732a6946663608df6a1ff148486d503782e646626d9c0cd0589300629f8c0109ed2fe60928e7a950b3a741c48ea08933104c1f6845529ce4ae424c4a7da3fa576253cc17324cd1cb63969298941f283c1f293aa94235324285935c941f15349b94a0d8736527a484c545293d086e10d862d1211282e141903e9413063cb7848d38b4e49aa27ac5c108265162083cb1b080228245858b15020e0eac27a4107933e268c08583b7291a522427a94850af2149c3ac92c3152e1e3408389570a8a2c4c8fe94d70b222c3ca8788d29413100458a96dd16124b0c4ab91fd1412436c54b4a09933e268c1c8927b160d259e363967a91a7130c58648cf8756223e3ac888f25851fe62c987b1ab324b0a27ad6dd1611100658c840109ea15a610091a489eb) (ReplayFast.packedGroup 6 0x59ec3e088f30a16170a51ac60126d928ce2ab84509463164c6174a2fa3be5762516c7590d8e4e0a514c6472561287e1f28015004e15342d191ff2e92168c5d14a15adbe0b6c0fa41778b4a0f9400a802702ee13fa3f6c3b90fd927e60fc818f13f1280e1ce8ba482ef05dc8ff49f98786521a4fbc1f9290d27b686f88f725ae23d446285910a86104c22a83ed2d2e54da0bbc74d02ed27961b6924c93bf0f0c7fa497f930e25fa4c8c1f92db9262e1e0964087c30f048cb819b2c7d08661f082191365261e03e807b140508664c982189303571c37e449d8aae4742192c2db03ed086624e832513ee261c10c89df1322262c64986b51301277e24e832513ee261c50a89db0a8a171c4798c0913be274c1f293ab0fee50ecb5e49df93f227c44ef89bf8d6a324a24eca1513b616549ea8997142a16544ed8015004e008c00e87b11af6279424e89f70242565c1d985571862136a4c3ca15137e27942c9821907c228a44c3931511e6473424e89db0a8a2ea44f6846702424b0c50f95970aae1352514ca15137e276c2c98455195a273c23389e5093a04844008a290efa199426a4a2993ca0484233849d14521352515c53d1bf128a61928747093a08644f283e1145217d42f8879b1002119c8e98531145648bc2d491b69457479c6194a2987ca4eacb348299190d28963a3920694473eec7ea4a15893a272a192c3e1093a276c19283ef1396009c2fa830f27aa1ec41ca8a1513c65c045094325893a272c4ed89d3043225ec4df89e5093a0f841f789b307ca4eac51180270bea0c3c4d38545175200540138023003a2b148e38997064a06040c28d7b076e59e2192c72b262a23dc423854507ca2fbc918832513364c744db4a23802a009c011801d1afd28260e78e5093cb27944ed899313ef0f844d949e587c226cc4fb8a0912c22794b64899693cb00540138023003a0edc1d889e493ef27dc51183ab0eb215143c6849d07de519a511ca09093a25cc50089f4941327dc0e78183141249dc24e8a27075a28860e78545265e4b72504c9f714f621644ac849d137e0fbc82383ad10024f548648a46940307fc44749f7843225ea334c38920d10866334821903f6223e1db83d487bb2004b554219893a0fbc10c89f7140208644fb888f093a0f741f789bf12c24f6c42c8959258656fc5244a0193ea1ec44fe49f78cd2264e3f5898f87720f5a4c2c75d0fd652024c1d03120460c8c818488f87520eac4fe466987c226fc24e821907ba25b433489ed031e5a7c51983ef0f6119a651983a91ce108661ee855b093a0f844df8023003a08644b68a1f1742565c4f6811f0426329210cc3dd093a08641d8839b137e00540138023003a260c513421984320f7424e89bf002a009c011801d111e289c4b58985100257c433496ab145628844f283ad2ad926164df849d07ba08644478a2712d600540138023003a263c4f281fb031e5a9c26d488f83265ba210cc3dd0ab600542fa8027003a0864400888f2d5626140c9876128ba48e41af80a9061e0ccc0e249858bd60074500826b12d626fc00a80270046007408f89e5130a0eb43f78a2a930b03dc7a98f492b2609f413b9350911f086440083dd093a26fc00a8027004600741cd83b1144e25ac4478539031e474c4f2956d1441223e1ee8219076225ac24e8a27073626fc00a80270046007465c8a2b0f1a261405484c11446223c2c984550b5e073c07b93452ade141e28388e4930b156c00a8027004600740e381fb13ca55b45108665181d08661ee855b093a26fc27383e7130a291c4b98a27171a565c10c8a4913ea0e6c0ee498587ba156c4df8015004e008c00e898504322cf4500896b05da263c4f2921103f6063c9ef81f5145601cc07986c72c124d424c7ce7103be0eb43608a2b131b1facb244219802a17d401385e303262e843b0835f061e021c1238218930b0e6c4df8015004e008c00e83b1130725ac738888f876e27921eec3e11366223c4c1898507ba26241d88b3c9313200434743dd840a262440083dc9313156c2fa80270bd6178c59e81930ec247641af9265061e0ccc3368780930b156caf7895b1679260e1f089b3040a0f5444783e1136608144c18c870772292a4c1c39b130612741f7888f139e133c4c28543136d26163ac94a6930712741f089b3111e08146438a4692bb2004ae1495b9002156ca02853927dd0fbe1f789ca911f223c479895b130a437c4c1495b92ba12744ad8a48930b223cad8495d911e23cc24e89bf07c226cc10289cb21be260c2e08cad12ba11544c2819324ca26da4c2ca210986288a4c1c5952eb9257696186c70b82544c22a89bb098626da4adc3e112b626ca447c9bf07c226cc4ae888e87df16541f7495da39a54ac864495b840a0f6a447c3e1136608144ed83db8fd60f6a347c20507bd1a2e102966a893b0f844d9849d100658bc2bc859f0d161a3c4f888032c5e167c2da8ba114464bfc5c58a408d1f12744018ced0d1e4bfc268888e8d1f26fc24e88032c5e15e4345868f19da16d45d0899713a6073c22a85af0f16360c4668851039e4f6c9ee896a8d1f200c66a89f3100633542da8ba1144a4bfc5c58a448d170edc68c449d802a009c011801d2e9635fc24e83e113661a2c24e899707c226cc401855324821a3c4bd8015004e0f94011801d19d2565c6bd89db0756))) (q (ReplayFast.packedGroup 6 0x14b428f8d09038a4c9e0d19440a5bf36e496f913d29e94b7e02c8db9051e0c4c01f8d6710362244041837b03460d1496f8d088c97192c6e252dd9b722bbc1478dc097a736e4121803f1ace2f4c11f8b0b18270f3c6e04bd389ca13ac5e98179182530866e08dbd1b7214ac2968d9106c22f5613b834517a9307e09c8e6c98272f4c6dc8243007e359c11085850b02139c2758d091b820f3c5858a9d046a068c57a8c6d1a6e09dc6c880630052029409c80ca97f70e4c5c14bd397a634246dc8243007e359c272852d0a3e37040e283cf16162d2411a8af505223734a918dc909e64b746ec4bd3a64e00fc6b382431b7237041e78b0b046a31b41478af4848713a4275830f1b7a090c315c3811b89090e27484eb061e2f4c3158dc11b7a00fc6b3852b0a5a0c541b0936118da011414e82428c5736f401f8d670a5614b4025862b1b820d8418a8bfb053e58625fdcdb9079e00fc6b3804b17f64dea5e9c4e909d60c3c6de934509d213ac1878dbd26e6329c6e0862b18da00fc6b3804b1b720a3c609961917a5304e6dc83cf0c5600fc6b38bfb053e36441a28c13182b192c69b4bfb98da36e401f8d6728ca37442c185731b9a1bdc44a9383182a307c5fd9491047215b461087a31bb14e0e27285290a3e1144561c483232518ae6dc803f1ace51946e8804b2c36373437b8dc1079e0a449bd829d1b2218ac1a28ac2a6f700fc6b38e3b26594dce27484eb061e36f401f8d67019a4dcc636804504860a746c88dc1068a0c5458e537389d213ac1878dbd268a4d86039803f1ace14b428f8dc126a234240e281a315314d4627284eb2a9d2f4e6e68073007e359c294851f10d63724228842917a54d1618a8dc0a5bf0cbc6de525d8c421e02920c0472aa9431e21280ac956f1844387866c915b18bc55b489589ca4d422e9c4f308de300a1a1c42911590bc61c98400807f370411490c71b220c7c6dc83cf0506174c01f886110ba225443f834305e12f9e3c28d36956f13a4273861122991e16585864b87a637721a1cd371b720de41a18cda86f304840928127194e31b40208be686870b5c6dc83cf044613a42758dc50c9606841bc834106860c446de464b9b720f3c2728299058249dc9208c6d1a12068c1bf403f9b720a0c18f822b045a00fc3048dd08ba736e414183cf063e3734301822d10ba21fc2e987851ba1174e01f85d31a6d00fe272803f006e37242078ca68ba74d146368db905060c7c6e68603045a219447888150c96110c2e9464ba18e36449a28c6d00c636e4141831f1b9a180c116886310520f3c111822909ce13942758dc924ba329c1608ab70532377404b81b725be00a432580b101ad49768638d91044649dc020813f24ba34249b0842509124d046ee53619b720a0c18f8603045a218c45990c71b22088c27484e718be40c46ea8dd90c7645f29a2cdcd1b720a0c11484e500e60ab45779345058210a42078dc8a6b71d043c052b1a56237129a8c425085250446e4534580620c7c141822b10c6207c8638d9118be4d146ea82db19b54d1602b81270109192e233846f1ba205142e7871109b9174e02384e526d61034233861b1ba21bdc2e9864aa683160429485cf09aa472c26e532d8a56147c3c050c7863e431c1a28dbd09d20d042758310a18f09c48638861112a0dec1e78db8866713942758043066605f2993c1b71a6d4c763dc92ff8f462c62863d0c704e2139430786091b9237442079549194d4b763b98ddca18f431c0158031007631b468492c1a4ba34da958c3811b7949de02084e709d602f4a54525d89ca13ac0db8178a483139427594d4a423345c0d18c7ea3cf31a40d18d04a3bf14fc92e51d382b613da8d0d5c111e53dee1e891a10f89260eb4089829ef33de4190831f06463dea8e8c4ad0425468e2cf85a12a4d105633a8414a26719d405a8415882a44cc1585171900e1dcc3dc514582a205e289ac6e527e9443e03e8ef8a20b5be41bd464d8bfe18a4492937b0c99213e1d3884ea1f300f48a249fb806e27ea456c033115925fe136897e941f1fcc50748d98b2e2362869c593286d4316046957ca15b0814b6c50458a92594281ec75d2cfd28ae2c98a2a86970aec1a550398eba4dca7b0c7e91ec140c63059170a0470114aff47e18fc24cb2809c4bb043129de15f8a768807168c201500f895e0862806c5a7271132deb458cb6a00b00348824f9388ce4e5a7a9c05327a1310e2738c429193165c4644f498b424d82761c3b1179d3ad63af86352a89399e7f58fd1051e39445e78eb09ca33f447f582771f6538ce17791a307a21584a0a88a49bf343948878dd384ca0d8a68cc5a32af1335666a8d1921f20a441478ec29a33335475f90390526411266accd51a3209e413d8ee29a333354765828120e1335613b827f04fa3b4265cc77304eb32e413a95fd04ee09fc80e4cb999725c14141828b207932e6807900d0522404a13ac26f04ea5b42652c3ab190130be8028c2f0de61bd47fe4c2f9f961bc47e44c0f89b60ff42474bef81fa2ea641688209747066c8dc4ac385e644d441f4a4b846a19b2524c4250845291e37596a8948b1bac0c783c3023a5aa40fb853526b527de2ad81fb27bd13fe8ff833509fd261e0c789f692ff261c040896e92cb25fc4b24a4386da4a12520c84728c528ee148828b1d6928de2c984552a26) (q (ReplayFast.packedGroup 6 0x21060f681390419207e27484e722f9174e8628028881f103c6d0441584f635f21bdc037050608aa1bcc291177503ae02a83eb019a185c2c084e50ae603ac247837906f632242378db3048e300c02784f318b90dee06682c5019a15cc1f58581091e13941238aef009e0a3c68985d31c490de6075800500aa00e405a837902520dec712846f248644bc069437b800a0154075823506f21394296851f06f6056c27981a3038a2af21bdc0050c2e0a7c11a837904da182c395803907c608842c184e909ce15cc1bd862f0bf619bc20a931d1b51105609480b500b254d46ae8875101e2074127836d01050de63058c8908de19cc921887b102a455a075c00500aa182c1f180b504421394296851f115a03ac136829f046a0de41bd815b09e6071455e81a323ce3234630862d18560a6443a836d101e20fa1bdc29f04da001405a837b0cea30ac43d841518ba31a4197821b0e3231d220ac0b5025221021bccc791c5210546cc40eb844222b4002805501d60de4689832f10370e24701437980aa001411088ad01d602d440f881b02520de41978d2710830f3c436437980aa0884456800501d6207c40d8129016a0f3c43683789037206c002481f851e206e62e832f10330e2463a40eb8e5613cc28f852d02b6071405a84e506760e0c57e8aa501d631e471481290c9b30ac897960081d71394147921104ee0dbc634834f1671015600280b50626088402282a301d622b402a864d02cf13cc01c8005016a206445a9031084a206cb008825104220ec17f8167185606849798d569037048465e80a8903302d4415884110f645a40b38c2b1aae33d4409c1a1183d1e1601c80b50e611936279872b00721934398d69310991936344864309ca14ac28f846708da11343878ab716ae2ddc3bf8eb30fea33645ba405581d6182c1f1800500aa3434325c32f0bb30e246f040558c96001405a8c2b10ea224c15180450626088427484eb00aa0cbc68983cf089a2adc31a8d0504ee441202ac005016a03342c2858109ce13ac295852d00aa018c5e7802906be0b5c0654055985621d44078675043a19342ec87191c06365c1e78277089a3574129812100aa02a2326c9050c4e113455b464b844222b41bdc0051a4e0cbc1bcc3891c29090e0928cce81d736cc4f3403f8712384a002cdb9007e359c2c184e509d614b42b9851f0486001402580eb066a0cbc6ec8dc1079e0dec15f82351ba21ee43d192b106f2192c6ee83d3038e05e2325c005007e359c075804b25810dee01f8d67048603ac1978dbd070237146dc8dc1079e2f9a075cdb918260dec01f8d67048603ac11a8b0a81d703ac1bd803f1ace00146dc8a771ba21e8c6ec8ddd1b821dcc6e6862b85222bd2075c37b000a090c6dc803f1ace160c2b980eb1ba237041e78b0b046a0de43dc87b7066230843b98dcd05221bdc5ef862b270631b444a8bda8c5736e46e686f7007e359c025822109ce13ac0318d9f01521094326870b1ba90de66dc803f1ace088427384eb17c20a4413b828f1b9a3644636806324ee367c66d8379151d103e233919281d7001401f8d6714ee0dec1218db90a5614b46e083cf01d60cc46de862b053a36441b08345081e3092315cd0901d60dec6dc8dc1079e14b428f8c6d038a068c566840f8f5a3772075cdb91b820f3c00284e5081e372401f8d6714ee0afc1bd8d090a5a147c6ec80eb09e6182c565873103890dee684803f1ace001412184e50a5614b428f837b0662376431580eb0c963724279860b0f0a0afc53b8731038a54c4567473184da00141218313007e359c110927713ce0a7466d8dcd1b22248c49b87308f0b342401f8d6704860dec1988dd90c5603ac3258dc909e600146dc82210b06160427484e709ca14a429685730a3e1ee45678b19038a36540fd8205046a090493b8bc914c62fac66d80f705da312c6288bb50951192e01f8d67000a139456140eb9b821394295851f034631b40758dc92a461e02075cd37000a068c636813f0342376401f8d670096090c6dc858309ca15cc27980eb0f722c6411a80a517d6018c13b8d9081d700fc6b38005034631b469b813f0342090c18982bf091203ac21290f88c5737646e083c7000a00fc6b3852b0a3e1e8c6e88a770c56068c63682a30f0118ae002803f1ace1e8c6e884e5081e3724279803d14ee09b4121831302ce204c44b837e86f73054958400586f600fc6b380051b72090c11084e909ce370431582c50482192c3c282771b2218d470f8cb08f0b0014272864b2a4637246e0837b17a6090c01f8d670a5614b440c8d0915fa13cc6ec83311b7a0e043c28dc4903300fc6b38005008a4b023c2cec31b220d845cc464b97a6090c01f8d671a6e4cb41988dbd0702192a315cdb9007e359c4f38aef052237321bdc005048600fc6b3852b0a3e08d414e82a3171e36446e0852b0a5a36f41b08085868a2c22002cbd3078e090c01f8d670a5a147c002823504764d141978dbd010a071c3c2862a810b13942758178800b329c636802d1b7204a45e983c7048600fc6b3852b0a3e4b741628dc1268a0cd41978dd91b7a1e0401f8d6704820c4c11088ad1baa4b7c6c88635007e359c1108db9051e1c6427484e71c3e19b4212800510362244042837b00aa0d04660400590320014042881f26614d166368db91b820a3c121803f1ace) (ReplayFast.packedGroup 6 0x139c27281671a060a1c1428d1f18ba0b3431a9523199a346c05981250c1e08cc431882901a608a40acc67f253d021602a800505aa0212075c26f0829021602a8005010a0f4c0ac80eb02ce01540028313016604948b4882510be090c1678d6313f636a2121c225115a090c40f863b1ac60a1c6d242438626103c12143d3810a03ac0b38055000a0c4c0ac9169104a217caa48243859e358a0acc2cf19ad021604280eb02ce015400282250d0a056413783130456218c414916919c505660668cd322d2209440781591afa08f613d892282b3160c2b988ad01f60b243dc8d8125fe3622075c08502b2386402a800509ca0f2c07582d51616338c1ea81252e260a62075c2250d0a03ac71084e909ce0aec11a82411c4a17ec37b863b1b3209ec5da8b0082b30154169800481d713a4273862f0c2e17ea042c055000a0b3c0758055000a1a1411284e909ce02142fd823d0482185c1218aee810b015400282d300aa001416a862f0c4e177407582250b0a13a427384eb0a5614b41b181f70622056411a91ed07a613a42758311010a0d1c5ff4085810a381a0acc52b0a5a0d8c1218055000a2bbc11f846915de089427384eb02b20acc8af446989d213ac295852d06c60c441e9cd9707023672121c277052236920acc25310d2208c0ac834715e5056668b815919cd03ae02a800509d635a4295852d01d508a6691846f1a3503ee27484e7271903ae16782d306c5015602a83d301d61c2c1c182d91c9103ae07580cd055e0b041148b1681d701541e9863b01f603ac11382af019a13a4273833110da090a1e9c0cd01f603ac1138055055e0f4c19884690487089c295851f09e20abc066824309bd0f4e06680fb01d6089c02a82af06260cfc16085e5115a1dcc1e945e5854e09d457743d39b1a39cc1bd9177248508a637780eb044e015415780cd0a56147c11483d30662137c278c8ad0f01137e69485830ae6348c3dc82c525fd0f4e07d8055055e03341898d03067e0b041bd885b1a5a0bfc2788d2301720e0c66682dd1a2d08a607d80eb06260f4c114837b10c2218c44e882909bd13c633c86190f5a1ae226fc0cd055e0b0401a86ef016a13a42758383079e035cb51839908ce1a343ce86bd06220ec471e43d3819a03ac1138055055e0cc41e98469858a22b499643d381d60cc407d80550487089c05a82af043a1394295851f07060f3c5898b0b07a6090c3bf43d3961613a427284eb1c8a0f5418884f305323d4c71a424389ca2c4c4d08035019a16142c084e709d60f4c16e82431b2a032cb008a55152e20940a3815d008a457c0054229819a0abc1c183cf1aea5a8c6c683d31a5d03ee689803501d6089c02a82af019a13a427380fb058209041628679115a17ec71083830c7638646cc82dd04f6338c8b4891f104103ee07580fb1a2601542728d7107060cc470c8b1305ba22d4671919310e204942618a5481f703ac02a822901f5103ea3b82330c1a399207dc037016a0c4c1c18e1905ba338c092916913f620944138e2510be2274a3b80fa845308a415793ba82cf00dc01a8d0281f7089c4568679062638e4734870301f635f4115826f05b2369207dc3130c3a1ae4710879d079e0e62075c3891a2201541c18e07006a02d406680fb2c02209441082ff02ce384c05c80ea82cf22bc157870502ce103c23384811c1611a47078f5d18ea051469f44699bc622b2207c2af081e383c456822105821792207c80f10be0c4c20794771add103e33c84e909ce088430e85fb0c76365c13d892301d5059e33c84e909ce29544af82c1046a090445685fb14a6383c31d827b1b2d03ee09280eb85ba338202ac4f1071202d418984df09ca015462a8e151a2230ac01a887910ee0e2c1c68829113a035c23391931c16380c19d846908da11bc1e7872b11d20e644a587a680ab13c402a80b5055e0c4c272833101f608d411f80eb1a2638a46cc8e2d006a30ac43a8879101e20a4a7a80d718f2119c0b391931c3903ae02a84f101f608d427484eb079e03ac6d6838304ee39047318af481d7015427883cf066202d415784e5185621e417f882910fa0de444b8d051b62369401a80eb081e035a44bc0b5185621d440784e909d618b413b889681f713c41988055016a24dc6938d131a0a34b461583cf0c5a21d4585880f19fe03ec1e98d16926f13a42758383157a38a449b8e40957b13945898035016a0abc27484eb185621e4170882901ae119c8c988b5126f0f3c7318b0a916b38b42798e1c89e3015405a82af09e2340c6c28d8d070630ac6ba887905c620a4b008d2f02420f4c0f685cf042513c602a8313071222d405a8e151b2e35bc615826f09e122d601b88b510b60dec115826f1b3122d605a84e909d644f417f8c2b1c5236b414195350bae225eb7c883e80ab0e2402a83cf1a26380c1e78e29006a0f2c1e780b5055e0c4c2728c2b10ea21e442f88292c0245a406b812905d2119caa488970662464c63c8e2d1c3a0a740228166912f35d416b8cd2912b18341194055871222541c18035016a015470a8e07185621e4414916905ae338202ac313070600d405a82af09d213942758311069e38647208c2b10ea21e417f885f105221f41bd960101ae0de46ba812908ce38e41988c7f2326391402a8e34912b0e2427484eb1a220c441a783831a2d21b6120914d0589)))) (q (q (ReplayFast.packedGroup 6 0x209c4c687cd07ad210600880a8904f1e4440f83b91835207e3c8881387221c761c98b2c8e0707f4aa346b98c261e0a114c5b92bce2e84114460fa4c20702304c5fb04ca396a2f2cad503fa2bfa1e9c18f03fa07c217ac86b0c42580a128c04f2c3108ae1608b1884531e5c3cc85830b72064c2ad92bf2e0e24cc331946b22c9059e0cd810b03ed052e275969881e30ef47c740eb97fa4d72069c323064224ba042c1ed027a084a02ac0eb010a0154002822509d2139c294852b045219fc07880d30596190412840d381e20c4c06980eb02ce052c115886511e2021417a8e411c72180c44342f5810a14ac2c187dd07a6034c0758055000a13ac17a85e5068235a22f2c25b04ca161429682cd17b207dc5fb43d381e20214294852b0c820bd6075822900aa001433f822509ce13a4128cc290bf503c60758bed01e108a6078831301a603ac0b3814b0456218c4148085019a0b2412882f5045203342b9858109ca1bcc1e98b0f01b2123c094952319190bd606682c902ce139417a952306963224233812901b10bd62728b130ee6090a128c0d301d603341648aef0ae60c4c0b3814b0456217443f808500aa0014112858109ce139427582511cd639746d582f518be33c458980c729a2017c0148047091e5c44727425181a603ac06682c915de15cc078831302ce052c115885d10fe219440a808500aa0014112858109ce1394275852d0c12398417a860f1616094409085e5067e0ab403182cb07aa0a6404b93c70052502c063848f2681183e1e3860915de0f3c1e58e2902b2338c11284e709d6031ca68805f0052011c04b8d4b108238d2078c0850626034c075816702960154002822b10c620a442d913d1cee45a467d82cd05a236d472480f11c610f4e272846708de394c1a5c6152c8d052e0758d8d01d602146c2814b1afa1bd406980cd07a60d2c1648711160113c6221936a869703ac0428d85029635f437a816701a60154002834b19a6105616682a687a703ac0428d85029635f437a816701a60154002834b19a60b342f242f5824a0bd21a5c12507a5052e075814b010a36146c086f3019a0b246c682298e262c5a0a5c0eb010a034c02a80050b0613ac0a58d8d0e1a2c041148b05268e35a2114cd850b0214a43638afb095204741688ad5075a35d20a5cd030cfe052c1148635044a13a42739660845318442728aef06962c4c3298d8d0d721eb46c484f3090235e2075c41501d6021402a80050a5214ac11480eb010a13c47308daa89e3105411a80eb01a60214278858309ca14ac58989a1133a2c5cb9a8a810e2a2c5458d87f3100214f458c8b0b079e0f2c7128e2906ba17fc33886290eaa4db2278c415046a03ac7348b17100238841e78b0a882b03ac069808500aa001457782bb082a397473084f0882b021406980eb00aa001457782bb082a13c658087152cd2200426fcb0308d30e4c57a44158dee36aa1e9d169227e0bd2121cd231cde13cc7274229a9760f4a075c0eb081e034c0428415048608a426f84f11c9e183c15184688c1f3224b2993271c4913c623786f31ca5137e5808235162d11a62728afd07da113457b441581d6103c12184150e26396220ac46f0e2639ca121c0cd0ae603ac2c0840f091e034c57c8235161d03ae02a8005057619fc069822509d2139c3318aee81a7021402a80050a5214ac069824304ee09e4075841507a60aec32089e718f11056121826f04ee35c21a5c6110d761c346c640eb848609e413780cd0b0213942b9834b01d631946c09523091e35e423782c9161d0d2e121827b04f209dc0428055000a089427384eb1a2638a47128c791c4200d402289e7081e3874303815912360acc414802922d2017c67142438486034c272834b10e2103c6d28443052631a21a5c0d3069636a41218d05006a02146d6826d019a0c4c2c085731b42123c303846f02b2245c48d88af107620a44268db1066245a406c8b0f1b2e335c094823f02c631a44098d328697090c0698d0504da021402a800509ca14a429582bb07a6448c3208da11b6a1c341a587ad13d636c2121c0d31ac60a0c6cc41598de619c423786928297089427484e702b1034e069814b0c6a090c6be82911ae1090e14182871c4108ce5848b1b075e2b5a0a5c52d00aa00141668585059607dc042852b0b061f7406680d3067e052c58d8ad7075a35d41418e188297089427484e7056a506416440d380aa001411980d304da08940a5824306621884b21846918ea0e041658c7e84870f4c11284e909ce10542fd964308d2324415a824288d3139c27580450f7d10562b985830f7203342c084e50c4609042478b1316322c3c72a84f30f46393a10fc7a31cc9052e1e9828f0526105401a83311c06388410f814b059a103c67184691c39105620a8e2c88d302cc02b916907c64bea20ac5730b061ee4066858109ca3884207848f1c3a389445a87a308de311a207c4e5088221c21e9c22509d2139c33f861d0bf508ce31a8233051e0a4c71042338c6a08cc642829118f1090e2729123162613cc64142338bba09b402a8005044a139c275804500c61c7412340d38626015400280d3010a09b41198c5d051e344a119c225019a16142c1858109ce13ac295852d0ae601140318029059a0b2c15996430fba07dc68b91230c3a08a42478b9d075a3012069c22509d2) (q (ReplayFast.packedGroup 6 0x212c5a4839316f22224572888d251e2dea446c78d1a2122264258b490726345c5bc484b9b0a212c57283b3111a270c4e08b9890973614444884b193a2de26c8c59517ca4f545bd4d85911a36141ee8ae49b1b073c90a4d859672073c446884b16f2359c90a8b7a9acf27044e196ac911b212c5bc888d154a340c57283b310025174b8c8b5714c6546c03e88f725ae12bca638b6d15fa02b4a468ed905223baa681cd03111322245bd4d03839e0eb4912488d954a212c5bc8b39111a27044e188011ace0eec6814d67967215145bd8385293d2236552884b16f21f34572484b9b0a212c6b38aa4909751546c2914f16f62ce41c28759030a219c53186a919262c9c1b491e1111a212c9268d8989822d5a6c2d45515ca2ce45c58d81992e2dea6bec55b0eba1f9c26492cd04264fecaf88e6717b5359e0fd87fb245d2f962ad95e717ca359a6bcc19b102135d60948fc29a5f1d842d3900f0fe64b1c39d87410a4e361c6974d718b4e1ad47154d6f91e6546c2558b56827f04fc13a4d67876a156c3f5944d17b1358e0728e229abb185c92e4d3f8952086269bc0e529ed34be3f990f10ef934b635182b50589349e3ae87dc9a37120c1644d17a8724b445bd4d118a8a4724684d65d12ad0c962c583249a074c2c5ec4cfba10a10a476c4cf5a3920db496d4cf185920b04a718f0889ff44b427f4ce78f121d640c583af238625444a9894711161e9cad3949a8ac74ee42b1880c99c71b1c3c4859b0d1a1154b3d88c3128a4ca266dc20b237d33661d690c899af151c0408a2899a715540fe818f0381329e4e88393135d31fe3f98c638e3a2c7a60dc04b2c31209e4138a9c9417469c3d9491fac46170a440c54525a9219eb8a80ee86f709a416f40ef81de306c35582c50286497a17cc31506423e32077c0ef0ff60be43fd93c485f30f1c14c83de848f15d42bc80ca848b0a7c17c40ef8ff603bc1ef822121460f1c14c85a50e72268c2648247048a318c32992cf0f6d091e11090a32496379c0ba92d90ca6091a17cc63529c904e65da82e081df306c07794550ff60f1c377812107be0a644d185a50e7204fc5778c7f02722f3c65382f9202e40847a38a0b20290be61e382f920aa3d4481f831f10cd0be637782f9110221f442f82ff19a60dec43980b9123e4144380904e86f70dec7944cd39e1a0dee18f837a994f417483c8f552092282e17c891f10f904fe09f8ca7179e282c83c826f2091282e1388a0a827f40cc810828f04ee3aec5e7901481df1fec1e383df01de04fc14c85a50e7231fc5778cb1994e40cc810828f1d75329e6538eeb05063b62653c28920dd31fe8518653054a088c96794b098c7088463182449837497c60d83c718fe0a62646c4bd0431321629196f498ff08945074c6d8b2e477a60dc7fb0d561ecc11283d705a60ad438a84bd0432306a39cc5a50f261ce43da4bb58dba08645da4c69802600940bc8de298cb16bc97c4c638ca64b6262fcc5f04f609e47424c5f9cfa0a4c79242819cfe3c8c1408f2c98ab317c62a8f8098bf418462ac321062a3dfa628c013004a05f261dc55b2216469caca92aa837706ecb0b8c3a98970064006817c988f045c8864c41983e589a614d2190efd30961db8b988a0b16942824c2182ae075260fc00f29bd306e32791a6982b1ccc39e86672bed304e296852b06bd30162ad923898072cec57394c715fd232622a88c897ff00640a9942c88cb21dc88d846497fb070c0c68d6897ef3c1c86d4a158ed2066c50a836294eb007ca7d4a7394ea0c54539831f06463e844888fda94eb3f4c929831b063a3dac4888fe894e73f4c1908f6894df29cc537868d14e92fb65f68fa3064e3daa5f6c31f06423d925f5c5a72b092f9e02791190bc20922511ca231f760e0c7db4bdb88d22c0a3ebc75d0fad2f663ae85ab0fad2f4e1028093037d2f260c895869777168cb634b9d973a0a24147901c973b41c4142902c973307ec0c7961d262511a656a846915e52e3e3f5875d0b5642d2234c46915fe073c5c787cd152a0ea40e78c41072a2bc43a394a115f92e3e90a8b04959f1e443ef87b6959b0e94a344acba71e4a4c37c4ac382f6451419c46af8d5e123a55ecc6f264645fa4fdc1fd031e478a4f5c55b258926861988e3a868f181c01c83f4868b0d1c1a29062933b180c14690d8929f1ccc39449378a9a14ea499c7891a691d3e3a7920892471e5c3cc91ed295d23a67bc91191305225e006939885eb244417a4877801e4dda436c2210c4621c49f485fa90d3153442687430ef521961ca8ad890c30e5454c481fad0a19b22d5c5ab103e264c58f45ab872a16aa413c16116911f360e794b28d73095c57845ab904e1da443087910b562aac4e889d3103e2d3c3e687970fd65924b03973b0ae2396c0bd8b7916ba2dfc31d816121561ae4b3c90fb00320044432872b0efa198458180ab06ea5662432c59102c24a6488188f50b811ae629386b92519209e43087910b562aac40f8b4f0f9a1e5c1858b3f06d20bf4413817b16f205847c448278fd659243ae879113a2274c2dc882690c31e4440f83b9169d16ae3c8881f169e0ee43c8881f169e27444e988610f2e5924631903d0b55218e37581df16e121863c8881f0fd62d3a42dd3af11ed213630a861323fd209e2c585770a9a466c3c1862f129d1f3640f87911836) (ReplayFast.packedGroup 6 0xa271ec5730b02123a71cc5270a721dea354c6a92ccd38d63b096749c57038c88f4e238c724442710c7872451386616582a49c17063c703c3bd06be0d8c1808de784c65bb26ecc16f1bb137760c88089038d2f2e04e961f1795376611f833e9acb3594b484dd5817a0b8a6e8d297066d37369a786fe9b97148486f4dc9877a592a075d11d239a03aa12fc25f054d37163238432972b1acc5ca4d2b882634aa6e0c16f2d652b063b483c1158136f61e18dbd293a08646234dbd8786291c08e853903e91f663ed87d90a7258fa6dcc3c305c936ce23d84870b1936b61618c1b058936ae00c818d285936961619203058936762d595ba9b23410cafd4d89a796341a6c0c6eb043247b2114c22927e5359e90793f29acb16140f74cfd8af207ba5f8c5b9257e579c5d083bf2e1a3012234c46917e133968cb858b19f928561e18a1493871d743a2873723da1f7417388c184b6483a425c6470df90f4e381857907a50466a17811900511fee1d286a48ca7095c706931f0ca6197418185fb056a04e23ddc5cf0e291a6e2c48df6870b335c04087bb118103be07789c313820e146128ae4870b212c5b180ef1aca33b45ba8ce510ce298c3fd85931382270c0e78c3b0f2a1a6c6498b271b022ce46b3838503164f6c17e8b7b2a32214442c878d0eb2372c44d89590f920e3c5b686c1055e118623086869b033594a2a8ce49acb33946c08b39100235941ef4d8199ca2de40778d9112ba08245ba4d65a5ee03bc4258b63041257245ba4d178e564d3a672c1d719ca359468b4ce581de33945f28b751afb34bc5bd4d659ace03ba3b2c76506bd339e3468ce69a1708d484a8ce9a99e0b0a504c191038d247e0b78bd28ffb4d9c9ca944481df247c07782030ffa2226402922e8ffb247c5bb87fd1112200c48f80ef19d20edc101946123ba0e147fa4889923e200c425891f01de359426b47fd923e03bc6748b7b10962d8c25d96ef16da2ce41c284cd2a222d5a077cae51112342c077891f09961ff45044d0b96ee22246c08ae51a16298c48f8889154a060c4e089c314f6214c2b2884716da12cc5ab854700fa4714b278b269a17247c6b788889413298c5528b570aa6282425c8b6c91132b940e78b790f16212c5b1859b154a247c6be8a630a1e2db444484b916ed222653188891006247a444c84b16c61a3457281cf0f16166c552850f16da247ca248b7b111230246858945245935f648f84d1123e13345bb8b57123e082c6be84bb16d935f648f973310962d8c1cd83b107722ce4a888b7a9acb080c1db811d1ac935be2d096ca924f1d74a9089269ab3200c10595c282ff0dd40bf4d119bee1362681c84726e9313e12d8e1e989b190cacf4bcb846a2f5ca5b491f96ea2a942a2884b16c6164c5e58b79123e453c5bd878d2cde2ce41c29468923f2f2c5bc8b75154a15144258b630b262b9448f93d511e62dec88e8c4c97972dd4552854510962d8c6278bcb1672535ca2788f325962dea5e5cc4f154a2dd42a2832516f6340c4008bca9a070ecc0cd8b7510962d8c5bb868d29ae28c447c8b6d125a545c53194c7023a2bf40fb82ed0b12466437d4c4f96ea2a944258b630b262b949ea87cd16f6514c59c4c4da29e493c57293db16713116725931f250e0acc18094aa985b04746a64bcb9a0650ec5724b998efa1d6c3a84a0983062822568c62f0f0526361d896789097212c688859f100658ba425c99308ce212c4c68c6b16e92636233884b131a2e64531498d931a119c4258d5915a230b462781851006154c25f84ad040631146268bcb1413151c50491db28b135664c6846710962dd41018888931b119c4258d59131a2dd26acc76114c634442cf88030aa612fc25696c10f06080c3218aa515ca2d5ca2c8b6c9a23119c4258b749733082c5ba498d8b3e5b2a4c3c803208d212e5b18987109626345a4839316f22aec5cc4c0fa5ee171a4c6c9871ace212e4c68b39154a15140c2884b15ca073c1d4932f03b5212e4c68b3910962ddc6078b49073a0e4c1b68b7921b623fc45383d1255a2c4c177839115fa298caad8b26981f513c4c3498d931a2d244c389c113860e4c5bc83910b4e2c9c9108b12931b514c4c3432583360ed43b487eb131a465c1929708930f212c5bb8b7b0f1a261c59c87592586255c8e691fd1ade17142e38b6d0aba14246ac4987909635f46078aa51b1234445bd8b4907421e345bb83bd130e298c177855b0ec2531c57e8d9d16ae12ac5b686c72b8e3dec37e83710c864d6c5934d9d8a86546c323807f11e623dc8e692d724761f0a688cd11169136266be8c0f2cda2a92607cd7d16f61e344258b771382270c2de85451b12066c6ce8a6321b623cc47b88ff11f20ef48e692d7107224b43b094c715fa0bb403d8bf7026203cc06681f70af216142c48da516da1b1c66b86fb16ae1a242ab80af181e24d26d2c4ab277a4bac5ab4d9d9b1215145bd878d10962ddc6ce8b490742369468487c49b4b1b1c2588b6c9b3b598c6be4d8996f643fc59c4d8592ae47f486d4d7d96f62b94697cc0911e6171c286850b24e922264448ae49a2f2b945bd888997162ce2425c84b16920e4c5bc88891a5e2e661c88b269113212c5a48b9911124a3c688c39316f122265cc8b3911122a9442585bd1af92e664258b4916722dec3c691c912ae47f4a8d8d889113))) (q (q (ReplayFast.packedGroup 6 0x48ba665c41319954a762cb816107da4c8494e53038a8e01f49815399832636441b053978ec2064c1b048c18a7e01fc9d84525918214925dbcbb717894e2e0cd938aa72b191c74b5221a4422d323dfcd870f7e03629c6c7611a2d4e2637494baa22f0184032911686f739ac1bd8028a707167493c517d8aaa16740b9874f22f933660e78cd8893f1d6424f4baf81ee2eba9bdc5b1284922ee32388bb19ad4dde2aa93dea6e70e5452b4f179d3e3f241468f9e9aeb3f1478b81291d49309e7518d751e292f169b98bc5184d4dce1d69372988f52746235059a0b229ea9b9c3ab175d4db61e1810b26b239ac070910ca6d71b1c551536197162a4a9adc39715314d3e17582ef14a54d16a638b009fb70ddc7ed51bb8b2e46ea9a0c3b7041d03b687280eca67745046b352df8dd6086411292dea5e3378c8f54c29a34e30a2394d2d90e524392936c1952c6903b6a70869f01d9450630c926c82b3181c379812502b2450417b5023a5e211345e7961b028a408c8ec833518094bc614f844d008a37f234ccc4b25e11a5634a85d50d314cc606082b927514cbe3c89498a653109426e4d61824e358289bc6f3226d46be03091aea64b011471d523b808a328c22684db015248ecad05323a63a1eda98fc54d0aae21c298ec577274d1f460c781f68c6f1a0c31b87d10dd94bfe2478d1087b30ed41ec52f98c2e451a69fc5f507d2360469f52eba2420c2a973c0b52485072611381c8926f139449b52d18c2e4b4296fc2d312454b7624e84b504324862068c0b30246034296dcaad00fa2d7a96ac1bd036a14ea968c6eb04320894169944aa59708845f952c58e6a466a960c5bb2db54ac69af81f6a5531c9c188493b808a24ea06cc19d06c103560258053091d000606a800101b14a7e29585830fa9149629185250c8250f2381c1fd0e054a5e5a28b43168e236436c5293815202b42ad969083db07b410a400385fe000a89bd13729e94a3e21284d69a7f0f9c69f440b884a102a92fc1a302c544be05a912f01ad48ee02f923aa47311340318635015213243364ca3889a48e24cec06305422f32018c0311946267292ec6072d1d496e220912ca4731c2491c52538e1e5c6a5e6c04102822f32629c6f118a5490e01c969307e948fe01c846f068e449c06c523b827602a291cc62f05464b9a068c5ff08de0342874cc2b279243a2917ca53152a01f457b52298166048c06744d5884a1352912c54125391f661e186db0fb139b60208e6ca443557c5a84d559aaa2d441d58b308e07063c3815211954e233c59451f182c247b62a0946ca3cf2dac1f68b5ea3bf2e2c55651dd9702468c57351db97162cf28cad1950b19475e1cf83ad16a14716b378b3aa3472e2c59d4a8d951a2f7283bcb1720ee10028ccc1cf267546165bf940d16c944be8978c2a99b31e34632895119b145f639785490b3a560a80ac2792029374e3b58dd2a2f30544a6e5177aa3e07d20cbd4bf297a065cb3c437b85660dec172515f875e566a837c4e520dd456636394928ef71d843fa873f0ef5455e40094028ac7151c3ac86c70826158a8a9c19503a247c288dc22528e93c8e0b483012685174e79181d1021607e40c791d7223651ec29185d2a29b05bc8a951458f225072891c579242533f61d2948e88134dac2048cd28e0733f43814d8b9b165bb2822d39b2089446e0fc93f09acb1d14a8646af8b4e1aba5f3c3e71ac92d261978be6933b00c44ce434788de0d1a4a7c75b129d059e1de81668db303bc5a446d5809a5bf2368c6d50da21b6410c85faa20b4fd436886d52c0a08648d350fb9cd64562878c75d2885127e2d8849ea1db587cad750e38a6648fa85ac3ad2dcd3a2611296a097f33a24b4a812717f142ae2ce854905920b0c060942aa0df030ca154653877a194a831c1251d2141862d594208ec71d8c8f4505d8786248a68cc1751a3141668768cd8a03b1da452345afa03a16ba828c3730349413e1de818f02e205acb7682632371144e88e85af0a264702824c5b70ed6559281ec45526dd183e0c781f923ae183a6b2c5e30bea3592819d20f0fb940b61f383e91a7d248e491925aa03b14443e1477ba2fe31bc028855329b61dec10684c7205d405e3fa873f24564eac3be8171273e40ba7f4c7e90eba154ca9091a2903f111440f4fdb80f63a8a719c3a31c653d1e2ad874702e65cdcb9281bf1b263d1a7ddc2190b6e5ce27aac7471ea93e3e9238bb505b24f3a7c6c2eb20fd3e261df934706b636027aad28d1ea93e068f593fe957b3af455e4f7f844e4aa267ac3a519e903c60c797472bce03c272dc76103360ef4a8a87471cb605d48bf4f698eba291a6f3d5e7031e1d841de8de706c5390672091249ecb15343a396be9ebb01ec1bb81ac9eab1d1c0b997252e6e4f9ca83877c9ea748346c04f298a9a1d1c0b98f292e493d1ea8387809e535cdca84484d8e8e4c9442692e29e4b0e94a884a058ec215345024f2383f25c82783c4e529c644ea761c6550f0139fe3ef8791249139f61f591789ce71ad46474e6b8446089416f4e638b4e1f7c8c24e5b8336396a730c7612339396e3b08e06893314fc24c4e55843252b22d7c5af282537466e883389ca71cacb8e4e4982de08fc19b4bf3a4322fca722c6670982438a720d5fb023a439a6b2cbb507d2416410c4119831e16eca1781191aca) (ReplayFast.packedGroup 6 0x3f7c1d5948ea9c32aac55694df8b2a1ec2a6cd1df06de3f0ca4794392935477e8ef8a92a9a32bfc5818b05193a2b52a42c3b717b5303eb388e110ab6303c4e889d3167e317c6128b8717162baaa24cd8713ef156ca24877d0efe586c9f145eda36627dca42949d008604742f68116981f0f6c1ea83b7181e4772a5bcb8b17014ba697496b0997332e419c4c0f876e1654a5b8f4701de303c56d93d51681303e29e859507361e2ca348c0f15d921969ea8864a99f0bb47e1506b84fe3ea282ad06b07124152440c1611101531635090e52432536297ac54500f64bd486d4a2f945e4f6aa57d4af297f16549ea9490a96f16541ca94b3965e4f5456c5305872a2bc20bbc4e50a9a169439f93ab24561ce40bb9304a7271fdc3ce80ef2eba13942a685a50e7e4eac9158739260b1ed43d994bd2ab20144872857d0d6a50c40a69304a13715149c9921b0b8d417e82f909a9a07340c96154b18042004c1108225216e03a435682c2a95f2bb456c88cf15b552a652c82ed1679526e52882ed15d152461ca8b2ea91f29ac1768b84a90f295c1768b2a9a07340c4a95481970e2cfc59688cf155551d61ca8b1d15322cbca36c545208150dea1b8aaca0532cfc1ca8b1ca02b2dfc7d2c39516513c5e78b946d1d320a4c7d24ebb9d7651d48149014a8f7312c0e05477a0fe3bd40948f349d7751d475d826f1d8951d676c90292041346e2408d1aa46f2dac5c2868d170d487e5c38aeb155650e459f43af83160ebc90f9236a8db3c5c14382851d5150ae2cd87a69e0f50ac67840bf817e3c1a73ec33f1cfa0ceaa30ceaf0f463aaa2dfc545030616faa2dc219021e34fa73ec32f2dd521068c1912510820712730c0811cf9292e7308a4aa40f0ed4a024a4b810e13942a684030e8e481c3be8e6b251a51ac5259120a28f100c2a687472d8a34649f48c45240e05b48a38cb6832f15340cb5459832626328c8c2c9058a09048c8511ba8b2088488d54598d561ecc39e8bb50e2a199c6d682d1056a40b461d484180322102a2ad2ab2d6a1eca5d3c78d0f85279e5d3874113d61d6c890875f251a3dfc19d93e70622279c01396b8a8a754042e1544d8e561e8cab08780a66b0bb403f8647282a5494218525985da50526fec07f2b9d22d6a9687dc8273387c120823f176a17ec65b82b502720b14131925891270ad48f5437d810e2e840c98dd3287a0c043b0836304c600a415980b10eca4cd42ad81a127ce37f41be833f05860b048f58679017a0b921bec7610682357419885fb25c619bca9192e9000a0ac443a889306fa22d4689516b867e45ac16153878b4e4e1a69fc5e31a7d43160b79283037d046e08d90c4a893244499281bea887083c6435441840a064cb3991d902a22632a1ec16f047e4f9c19f804123d60ad4160542da9fe1be25d4cba901fd50963a2833e945301fc5144e459c8a59f2862c41f2189371603f8dc4a843357419f516d8ec2576a705c5bb174245b4791818f077a382c08b96ed0a6a023cab348ed82e61d1cb92973711d9506616582c29b47139439f93ab088a1e02057c5bb1b46045cb7681f70b0a02ba974c77125d133a667482c89bcf16ec5d08de6a82b1704323950082fb009c1f293ab02f9504e29e9040a82358440a353058ebe4c12a06ceb11fa204a4790540b81a63e428cdc07b05da2fda720c19b076613942dd854d0ec259e4a2e83631c82466aa02c7eb17b1207e30a881ea3d3038c8f453cf8e8e39ac3be89e722414f1e17d838e8ecb0c0c3b253b186b60cfc19d823f0602045c65b503384b60b3c8195377859e0b344c5536385325bc2990c72b276948e60909320a26f09e489b42a1854248e29a9c53f25412ffe2bf8bfea54f14ac95350dda1ba13c2914c02d2451314e2ff8c52a62707f49bb52c58fee4af249dc29d127539b60998e6c9cd71d6c9624be78bf22f9a4a7c793129d1196b0b8464938739ac4e14c158fe63052436c3e510d937e61ad8df88a27073c289504f82e6413a1c2c54707092ff68d68bfc996f40b465b4dab89d636aa0ddc043037530ee3f98c3a97ff13ac5ff52a78a3e1e0a8e8c14323a143c63af92a698bf0ee4878484d8a9a2132140cc5f0501045e08e8219022d49a611f833f00920b028f4cb95059145de29e8545154945b62ac93b09b17063c9e3816902de045c6c5484f874e213a820d363258540460c79177262535ae6f88d6b0516379228ec3ad0f1216640c5875909c216c428e93529b0f04fc61f8cb08adf20049ff451d831613840e7853f082614742b78853092a45b2603c57924d1213e450884f223a47342b0855f180d29fe3b08d871f763d923e9c11d14c11d9e3a28a7e8a4b1f9c3ae93cf0cce47a43a293fb0ece1f4c2924ec1a08240441448ec0a7e313a46c053d18aae4b8c1df835b0cbe57749e853ef8102191c91a53e98e8e4f762a692e2a7a33e249c2c73727094f3e3f393fe9cfb10cc73e81a691cb13842cc88e4a79307ec50a53c5852209dc7d653bb875252829dccadf27b62cca665c3ed0b2e332a9d8c19302de02640e253afa64248bc03f8a9ea633508c98c877ca7374e6c54c836715353e560b08f94a7531af483b9008a4bf00bc92f51bb8a7e46ea9d3c15b2456209a9cfd4c715e14a761cb8b20a0c7151c94e4c0b8c861cac6054e87a0c63a1a9cdc36d06e62c72990c1a100f6)) (q (ReplayFast.packedGroup 6 0x2e04553875907564b0c0c2895112a6440c423888b064a1dcc3a382a701de09342cc8541069a3742192cb3b030a0cfc19c912102b61c94918917b16b10a5e0968077076e0a2c1ea81fb045e0f5c11a8595052e576447a88f7128e4b5c4238325135226ac5a08789064e2a6c11a833f067244840ad872522f62ccc03e92312c1a190c8029379157d0c962ca82972bb223dc42388f5128e23cc8e6823529c215140c2878b2586275c4ed8325064f1cac3b987a7054e1a2412d889305850c9619f83392242056c39281a722f64b6a14bca5914d651b4527428b845e04b41458297167648445c04297845e04b4145859528e90a2e1db81fb0bd908bea27812c84570cfc0a88338825b01dc096825707621d841b18193045d04b64c991dd0b2a04b457687b115b506660cc8537083e24d20ccc46309521624958411582e62ff203bc077160606641d88c310332261c03b819904560c945828aff0766576447a8947260a066c6e987890ec20d8c5808aff0b2a266c4cc87651c0e045457c8a310d1a2bec3d3811d0e5607dc93482cf0d3508ae1ed80770332083c5f294d0833301dc58183db0332080c03b8af315aa1fc45c58b04833301dc5798aff2bb223cc8e6899325862c120bfc747233a1df43af971e822b2e546b140af8ebe155cad5407780ee261c0574077815e0ec461880af07620f6c08a820f0336374c1ad876106c60934131807713a629a45558b7f170601ec17690db233623dc47f88f901e621bc4238839125a07dc49a81310af2074c066817f165a1d94145823f14fe1a245ca822b2c461bfcadc82b50c862d748f5959e82ff01ec1ba817f064e0a5a03bc0af07620f6c08a820f03361d841b1807706b606641be89cb14ca2df470382ed08b204741668b6f1a6e4d5c5b2445983361d841ad89cb1c0e2df43b283631ba607dc2c4828b172a2d949ab8b6f1bee1b8c16791eb24d10df605783db022a083c0cd898d03320c0403b878d07621d841b1835b0b2a0df4aec88f511ee251c96b8459059a045c934823f230645aa22cc59503361d943b0836304c6374c1ad81f70af216240e98a7f22ee1164703828b0d122e543d3872b24d20b3c68844598432565c4e793350aae26da145c76103360a2c703437d8ec2066c1d8835b12c2293c5338e070a8a5324479837d03ee03ccb1287d286fb1514a6488f7108e4b5c47a8947001e25842ca83b10eca1d841b182631ba60d6c2bc858514fe03bc1458689172a1e9c52f93ef14622974a758a60851708fc16482c31ac64c4415a92f1067d06667d280af022a0f6c107819b131a0ec49b9828b01e60e540cc8a98851716540cd876106c607dc87385790b1244940cb80ef21be23fc47c8839125a0e54a438a99165601ec09880cd05161a24adc86ff189a2c82145c2c505920b3c43592fe822b02bc1d88c31015e0f6c0fd80770516405408a888e85170ec40c9876106c6098ca2c855b1ba60d6c82383c70626021ca858301174203bca1e837d00522d248c182b305820b0c971964d017a184465441158b2a219203bc0af0762264c1ed8077041e2ab46188b8717021514a6488f9125a23fc41c88f50762066c6e98a6b00f616b44ed835b170a523c8cd81310ec203cc066836303ee439c1318579039616240e996ed0f160e5459787651eca08fc07782c1059223941678689172a1bec6fb849516e501de05783b1186202bc1d881931ba6264c1ed81fb15da2e042d68b870b2a29ac4ed89d513b20d6c82383c7170a156c3b094592bb20d8c47988f511fe098c88e88390f16073ca4883132a1650f43b2830101de00a429e837d11ca0acc03b8b4923062dcc16192e3022a184487d4199a3362caa057c99307b602bc104820303322d0459f8a5915b62a6c3c4828b039e131459a859b0a1e12e459b428b94b22a6c03d8b3d2952200c1eb8ed9073602b40ee84b3166d06664c980af07b6080c1048199051624ec402936100f60dbc22c493b87b6264c057820904060664145893b06de200c83c8b8b293524ee1ed8993015e0824101819926c20a2e556807b06de0a2c40284599dd6132c056428b86de523c4019078833329445c58a6a815f264c1ed8459041e0edc0578b3b14ca2e04553836f03320bb46188b7c83332cec1d5906c815f0f6c22c820f076e30c41ed8459041e0edc4c9898f16822cfc52c8b3d29522a6c86d807b0a8a466c47988ff11f203cc8e68839125a04c406680af03321b04167915b0df5066652c8b3d1536436c47a8947233603cc2a2807b0f121654a548199166e1b1ca2990751daa0a2c49d901e8333458459e84a92172162459a962d03ee1a3429c81990f4e330497640afa1ce16544d589a905be0b9c15986c124b2514c9c78b330c861d4c2ab8cd504ea01149af80ae931f263c534909b1555263ea70898f0b2a51b24c7ca6b170e1654a1b494196824f6c1d4911d1ce223cc5b9951b096a2d7a22cc3db03f6264c22c8ae715b62bb4a6f8aea88b3264c09694b7167504b6096878d27aa15842ca915f167d04b65c38a2f168101de17680f72ade25048d58459025a06240c3807726010f6e70883da911f34bc57543dbace20f6a3f8c7f1131d0f6e1ed948507a90f6e60783db16762cfc5a0859527aa223c56d4c0f9fbe303c553836f190e2994a678b7c9fbf0f6c6078c8729b253841b783b71f86) (ReplayFast.packedGroup 6 0x201640285ec90c7134c077800d07aa0e6c1ef87eb2ce2218c708849389c22e045538b7f15ce2cec2d8878d291615049bd81cf27d625444ab88e510ae078424987ae90c7134c1ea839b07be1fac8bb841f10b717b41ea839b1c222016a4f856e8d374f5457144d38d36378c077800d07aa0e6c1ef87eb2ce25a9491193f723c647640df8bdb0a6e01cc402874f17022df45bf89cb167646145ac92610eb2191c2698acb0d8227a23a7c5910a7a1d3c29e8591170a2d7c8f38647276e1702402c1bf00e600341ef87eb07aa4764b3893f717b6488c077839b0e5e14765c08b7f15ce2cec5ac853f0a3a1ebe2588b6e8e5f00342c8853d0e5e1d3e3c6874f28d22cf23a7d4670a2e1d64599864710b61702397cb8516be191c2e084b111ee2efc5b9469b81de0f7c3f596710cfe4054343c41f10c21644a598cf7262919fe00683d50ab64fdc5e981bf038606340a08609a16e56dc15982d105a640b493045ed955a57d457645b3a7b62a4a2b7ca9b2bea2b6a26ec5f928b5122e32b8e3e88b3195c15543258cae56b2107d615247a0c2a0dcd533063e0c8418a8f76833f1d7c5684077810e08d48a18a83224206e40d8957f2315003603b966f001a067c64986b10e823dfc96296690fee1684b27848b0bd6086411a84b30cd9067e00680770e823dfc96289bf0fee0f5c1db839b2cde325c22c820f13d6279c28094550ea606dc077802321ae067c05f80f313b61e343e1895723fa437c4fa8d35144d067e535896b1716258a006c0770fee0f5c1db966f192e0c94399873f0e7a585428784dd0b6a33b42d0855302f60a2c59789a5093a1d7c05782970f0602b431a856f027e38ec0068011033e43c464a8dff051e38c22b7cbd117162e22287c01502fa17b226ec0770fee0f5c192873308b20edc107911b0ade169c28787af0b4e15dc2ba85b3141602bc26e45b3856a1a1c37184d88adf01dc3fb83d7064a1ccc22c83b7041e446c2ad873d0e7e325c2d98a570ade12743af80af052e551431984dd0d6a52646d285830afa157c16892d503220634b2680be8b6701dc3fb83d7064a1ccc22c83b7041e446c2ad873f2cde585439e828b18a206c424e875f015e551426e855f29310c9603b87f707ae0edcb378c9708b21df43d990a30d6a143c2d98ced0b42154c0bb83252cb605ec2f6c28b1426278c5c58a1c8b671ecc35a928d0efa083c2ad9455002a05f492981c48adf286c50c8a17151627822afc5830afa51ac96c450f8042004c07490b6893b4b64a604495a99a52d4164448ba47a4482231c55f22bd1166b35807687b70d6c304415f867e0cec120930682bb10c451a842c8017057c0ae800a876b20042b78667046a1cdc7c79247054e1c5416b825b0d3a40b47c042fd941a30c2096cc6d2642500208ac66b2d4e122c0519193294502fea048e87024e04a47864077825a045403b89d105fa200c05f815b208e0f6a05fc07705fa59c408a82091556080c575812d10060f5c1cd8a6d10a6211c4289103030629a411a923116ba132c25f866b16d202fc3be80ef0e5647b217ec115025a01dc5bf83b508b20bf43b087eb170e34bc9c58aea88b32dfca85966d17ca107e0778aeb15162e1a1dac11516fe04b403b8b3f076a2aac20f83df26820f5a20fc7eb21fe2e1a1dac235091623b45ae80ef0b220c9c1ef83d703f60e6c5d28aea864f1fac5c3878d19490bf61ef943b041d04b6096811500ee29a459682fd155659c4401820307ae2bac1cd818314da214c423888b064e411c59f432786d247849268753093a2d7217ec2092ce104b608a8b7f05fa04b408a8077170e34bca638aea85fb04545bf812d076a16ac2b38077022a35e453486c110c62baa096c115025a2e3ca40412d971e04545bf89d113a62e1c6978c2515d5045608a82fd208d04560968077064e08d420f811505fa11640ba8463149602fa231c235098a132c855870f1c3511662ce8549046a35a4397874f0022346c81790dd157d04562a482090229107e03b8327025a0bf41ef83d70412080c63485530ece0a5c1ed94f129e60df420f93790086132c25f8d0b21ae1adc33f90b0883f1cdc2a982350b6a2afc152876f05965c2c85882c3172a435a1eed1df15350f6e2a982970ece08d419b8d69060a007c00880270bf60ad485882c3172a03a21bec235158649a40218e18869b16cc8cc8a6c864f04b417e83df04061fc41ca8ad9163a3634597432586165854392877e85fb200c09642f9930647ec7bc40bf8b3a152405f800f1e0d0a5e32b95b485170be484c8f90849b2e643c140bf8b3a16d485580bf19e108be0468a08825b01dc096822f049a08d4400866718624ffc3b382a70e8e1cdc07782d910024ffc3958667054e52c438a86890d5a1a7496e828b1396313a145c59921be23d488189472b024d948f3424d825a01dc12688010cce4ffc145819b07665174b368e412cf2449493380111c2d0a2e03b812d10024ffc126822f2c2a0a2c5c08b2916760f7417e83ab154e0da41db9092851704b41178c310736524481493eb14fa255a126cfa500ee04b44008667049a4afca21424d80ee04b4117880127fe4dcc145839b2052321c107824d293e39149f5854312ae215c9dc428b986204b2126c94115d904b603b812d298e08bc09683b700ee0a2c11a83d707aa07ec14b8b3b14ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c4008867171e05ac0cb817716062cb45c38aeb1556060c2a2837521ea29ec59f885328ba211c90b8b5c82ef002c400819702d62e3c8238176832f5a6c0064177a95e21820b5c00d0016219c4008171040a584c4ae816a82e3002c268800c8017002c0cb8171001a06ac3fb8741137e324c96295d102ee1a3c1eb8f7f16ca1ac4350864315ce03bc55389cb073629b490c885110a654c488192d7108e155c5ac8c6d09ee48d40ad808122862bfa0d5c00b032e05c400687f70d1e4e4cb7f8b29154e05840bd8f9106d247120cbcd6f001905c6005966f02e105de3a68f7f0b4a1fdc64993ab0a9a1ac41f2965a82e306ac0bb8171001600340cb89bf2ba22b845498adb0b2651b20cbc1ab02ee002c4df93d51716164c59a417780160034ae88171035605dc0cb41ab801600340ec81ab2ba22bb20ecc00b03b205c40d58aad22aa0e6c536911d11e6377c4df8b6a83b305dc00581d903c20e6c54c8a6d223a23cc6ef8b2f1ae22c8a0f0d289165d07660bb800b001a1a3c3f28b2e8357325c0054197963a2b64a1c8a9882ef0c4c00581710fee4e4c0bb817b001a0f7c0ff85910a7a170ca0588f302c2447402e924f0b662a6a0b8c00d0d16002a0b5c00d040a2f6c4fb816b1d6a04fa0b5c00d040a51245ed400b801a2804005415fa36605ac6614115810210c2043c9670d8e24a437c400b810e0034005820b040a04545b28b7d154e2dfc573859b0306264c5c08789075a073c82c927514f62e2c5b7851110a2216459d834d1136256422987c50d82043c1d882e509520abc9e39270822b021c006800b040a264c08a8aeb170e55745b44115801a165402e8545299223d447b894725ae211c1ca94b3022a26545748aed132e2b843c5904114621a3456d869b0f4e0ec4087872b188a2b5425b8adf27de020432380ef2c1a153473041158b2a01741ca94b30a8a5324479811518120ec41ad876103061514a6488f9125a23dc42392d711ea251c479911d0b2a00344ed923716d62e143c581cf0f4e076439580f3188a2c140b880ef0a9a513436082e705ca099413182b5056649cc0af417198ca4fbc5b984b716bd045608a83ad287215ba043c00d0016082c102808716fa2a9c5738993170241643d74087810e003407190b7001608144c9817113a6107c90f854d2d8a34641d881aa82e30034102819702e2051494341aba28e05b4a5641978b2a01742a294c911ee4b5c47991cd001a06ac5768ae915aa1e340cb8adf0102335c32381e10d3506ae2a294c911ee4b5c2ca93d503550786218845b021e4ef20d5c00d160a2e140cb8b5f19ae12c45b94197898600320b8c59500ba15140b88aed20822b6a0b8c59527aa04565a083a90bd9021e006800b041640544c9800d0016038c85b82051a5a05c450f85a308064864043811507b905c634380ee822b52bca40408787620f6c39a819680bb2a4c9ea8aac801700341ef83d52ce2017408a81711c22002c11a8bd70356038c06d9627010e05b43a38f7f224217d46cf4087846a021c2d4837d29aa1dcc3a284eb054e44eca0c41ab846a42dc85882b305960b4416982a7205a1dcc939837c801700341ea8e1102e2045402e839b07be1facb388bdb06a2002c0b681750e8e3dfc22b854d09ca021c0ad81e113962cec5b2918517022df45538b7f15ce1d649f5836f2916254c1d7884705f60ce41c48241088a051c0398d1525d206ac3c085090a6a1d7c3ad9219277e464433c962b16dd111615f82b920b5078690f85950bda15bc222878d121212dc0f0400b801a002c0774351801a38440b88087022a01741ef80e31a5a42dc1a884e50a9a05b40ba8747143e100c22b9219028e1e0468a92e886a303bc00683d51c2204541cd83df0fd659c4249921f22ee216a193c747177505c6269811580ba0454276817302d605c419389d1072a2692193c00d0ab6377422b83271b3e5d741ca89a6864f00341ea90ad0c12051a08ac0ef0ab600346ee805d02b60f7c3f59671022a5a9448f832716fa272c4e38d9f1c2252b41a890ad028e2d6428e846900e6191c6988b64864f003408a891f2d4a021c2ad8ddd00ba0f541cd83df0fd659c47088327044e088c11082250bf232e45e58bda864f03bc006835108ae0c9c07180db1b3e16a4b138c4288af043c72a4327801a42b40a38bdb00e60c9a1a8c4b7013e0864a3e43278e5e1d3a08ac0ef00ba056c00683d507360f7cb38944118a2045480a87eb001a16441a8878d08ae2cfc1938b5c822b156c6ee84b7013e130c9328115043206346cf941088af16441ca8b1d19022c821a8cb870a7a1644597872d220623d4a6b85c116d6130c5af405d88ae01742a6800d07aa0e6c1ef87eb2ce219fc04396c50e8e140c19d833f225a0bec11a84b706a22f6c2228b3b17022a9c5bf8ae706de0eba222c805243e15bc48485ec86a313943b093e906a21112402caad15522aac5508a31154519fe22b84d387aa0f7c3f59671202a0e6c26983b10a8a2014a4044d387362a4c5568aab039e16545d8445780ba3d1c33f41e19536320454f405d801a0f541cd83df0fd659c407784d310c63844005c86509c204845c08b7d138a27245538b7f15ce2cec5b285b10f1a522c2a0937b039e4fac66c895112ae2dbc8818d8310ae115c0f084b700ba2d6407f84f7001620ba432d177083e) (q (ReplayFast.packedGroup 6 0x403c06685b7174217e4119824b1a7e03cc0fd81fe84970f144038bb71fe908ce4e583e5002a009c011801d27561ad42d38acf13b635ec6bf9447132d0826b1185c4840b150ca37420392e2298c4b9940112dd07fe4b096af139507ee4d9896105de273a0afc2c70019041e3a2942081a714f42c885c311fe229c17780d307a10036083800d1616057c1cf8ad682bf0034585810706fa07ec0af8201162a0034585810707360e8458d901d0216059c588898b0af2074c36086db0dc22c5c15b8e4b2b8e370c37d8689159e5cc20afd6dd03f500360fd800d15ae07fc9198106801b041c85281fb001a356458a41079346267c10181072d5a080c0838209162a081454b815f163257d4b788ad682bf080c0838209162a0034584914f15ae073ca508e7f1625041e1018209162a0034584820503f62c6c17e8b0d02be2c6408387f715ae092ca1c8a9682bf080c1048b15001a2c2458d859527d6255c8fe815f262a2a5a0afc209162a165414c8b1305fa2c3458d8203001a2c241028233162e07ec4d1899f02be3d1c2618ad7160e339c587429985fa2c341018209162a00345848b1b0eb214f414c8ad728722a5c12587f706ba2c62125c205040607ec04f93e3037e49941048b15001a59f4057928d15de092c6c342fd8406082458a800d16122c6c3ac81fb0a860a641ae8ad7163250e43458a96841308141198b17040607ec66d88030b9246946358b13099a2c3c35e907709760fb48658b1128460d2c104903916350a6610281fb16360d74083420583f6080c1028a9704162c540068b0903fe2b5ca1c8b1b078e0a6473f95f5163108ce10181fb10ce2c641198b15001a2c2417e820503fe2a5c3e68ad685fb321c101423389a207ea104c40119c61b1c6648b128407080c1198b1484072c2c10485450b8e23cc88e820316360bf458491f915ae5d64b9842fd83422c2c1a08ab9075d08261018b1b16160824ba242f18e561e8c6e64209952e2aecb98420383f6268c4cf820304122b5c178927b152d0bc62a285c711e622648e696d703f6042c36092c31612066c1de816703961e343b0835f05f60e3c15782e4841325f45854203ae8a2c2a0fdc1fb1636080c58a820915ae0bc4585800d1612495447983b285e307ec58d820915ae080c4be8b1483f707ecaf086eb16164fd4b98420983f608247b48b1a8413080c58a820916160034178420984120bc6584852104062c540fd95c92a362c3c2558b0c8413080c58a83c703f6047452a89a3133e531c3b0963103360ef4577957b0ab607dc3c683a10b0a16249778b0d0a86546caa588f311ee23fc1b88393239a4b5c41c8b07163237f49408b1684070bc458584010f3a07ec52a8803095a0bf41048203152e12cc25c8b0d0d7a41dc03e8f03208a411c9e742fd83f60bc458584ad100610043ce84b92751080e84b8b0a83f707ec101823385e22c2a101c1fb0466080c2e484252e56080c444423383f62c4452a8ad7069a08cc1dc8f60846717242098ad701ee2c6c2e48ad7078e200c8df95c305fa2c24119853f0316127a1a6cb1114aa03dc1e381fb0802268c4cf8209053215244018c5f16361e2469a9047161107ee5888a55162a0ec4585800d03f62b5c0ef8e710d82261411941fb87622c2c1db83bb16360f5458581fb06990eee58a83b11616003458492c312ae47f41d943b1962a0ec458d83b311e647349618a55162a2c441d988ff114e0ec458d835115ae268c4cf8b0907762c5c1d094c715de55ec1e8837106ee0e4c5838a9725022c621ddcb15076623cc1dad1cd13b90ece86f95d92a3657245898b19161a574c58743b19622295458a8351075f2b5c9aa973086fb0e74584436f87063ed21a8c39f1ce10d3658583bb0532241ca0242fd81de2c2a0f0d54d16990766578839115e906ae2588b70801b59bc0064197859e33520bbc6e32c550036006800b1631017622b82e4801b017400583c7001a05dc58b819716364f249b1419780ba002c006819b076603bc1e390df11e659b414c81f5279a51420bbc00d076630c2006c05d00160f1c0cb829902ee00320cbc00b15ae32745f28b1a82ef1fac1ec400d8016165400641758f1228da0b8cfc305263a8a006c00d15ad0176931805c82d715142a18a9e80bb002c58b816b00ba002c583966d00162a5c1d9876103360d8c2dd854d09ca14ec037835b2b2e598ca638a5515de01ec1768375233603cc49a81f722463b2a0b5c05d240e002c56b94bf00bb002c02e854d2b2e066c3a38f7f0ec2531c70381751cf901760058ad70b2a241c005800da7aa2c6a005c00b24c60034500805d02e22cec0b5800b001a2b9c0c58c311312065c5538b590a8e1fbc1da8b8115fe0dbc0bb405d801a28040058801208e264c005800d00ba219c4c4921e832f002c267800c80bb002c40090470b2a002c0068c31073626242b7899300ba17b42a282fc82d705c40b58b2902d600340cb800a82d70034005886702d62cb42ca816b001a264c597878903562c74b3194b2835705ac0d58a990a8a1d641d5946682d706ac0b5800d0016219c1ca8993170e0764b31800d0016219c5558aeb039e0eb440093ff22ae1cac2a68cf301dd0766006800b10ce0e544c9948103570034005895b02d705c40b58b29001600340b5819782e2219c1ca8b7e82ef020487b416b801a) (ReplayFast.packedGroup 6 0x1e02161cded1256343215bc14b23290a6600a910b1c3d0866166814683ff07fc0f642158f660816355800c804b00940098021003625e4af38d7a8407437c90d922483ff0e444d241fb8ed2088c11383c103360d920f6c00b135d069685b800c81cf0b0c00640a79482254a03bc015044a4dc2013d18322321c9c3dc4023aa42360200ec0150f6645042d085532cb500560058077043212c410c80e7139600744d995eb0f3a5d7486f88f3239a01dc4ed8219002a0fa401385f907ce115c25486c12c7100764d980e7014e069440385e30be21adc4e583ef00ee08641f28015004e008c00e89cf1376276c4e9868d0f12423486584b705d626dc4cd85430b820fb456688f51afe26ac4a3922d1409069626e807682573b4c214908281cf404c03b40a7991a01de03b89cb01ce12e410c407781ce069400581ed00ee25b40fd8be712c501de00589b303da002c2de8077002a00740738205014e06940fd812b17ce08548c689ee825706942a281ff03da53240fd88ff1072039c102800b00ee2f9c10c83e907ce472c07985bd002a007405383e5042a27bc03e900f02563a9c4f8871108de3aaa0f6c1ff001607b42ca80e7040a069410c83e907ce28fc4bb8a3900fa547447988ff223a20e410191cb01e655c45f389fd0b7e0f34ac84203801607b44bb80e7040a28fc0d285bd00ee005400e80a7053246320f6c1ff0b7a01dc00a801d01ce081405381a5001617d42fc85e30fce1b44816964903da080c8c689b684070e4c4b641ff81ce08640ff820312ee58144ba420383fe16f4073900f00ee005400e8205014e069410c83e504064eacb0287f3155e443c51f420380ee005400e80e7040a029c0d2800b0bea17e42f18a4d147a1f9c368918d205a07b4b2441ff81ce086425781ff09da5d720ffc5bd00ee005400e80e7040a029c0d283e503fe25bc4ba897114c6080c1f687f302c23be44b4897f1a4225920ffc1ff1375092eb34800c83ff07fc073824b17ce27ca125c1a50b7a01dc00a801d01ce0814053800b07ca092c03e83ed1d4e0a665f382148497039c4db8205896a08620ffc1a5001626cc0fdc545074e56745cd89570f8a1b0481680f32342171a0d2c07712f5039e03b80e712f505f60b0905081cf002c03b83e5002a009c011801d12c2039c0ad81a51afe05f42a98557042e029c4db807d231a3a9c3ba84f31d5d05f6005896101ce056c0d28ac5134e009c00e8015004635fc2a089b3001a01dc12581fb1396085c0be88f7108e07fc4cb81831eba450c4cd41ff802a17e4acb89ab1b9636f44ed41fb8496002c4b080e702b60694013801d002a008c6bf89b303f601dc0ff8299041a565c4d582050b421fd4b8787b513b61e1c67a42999376273c1f285f10bc646944e986b70d1a3fe4803424b8016258407389b302b6069456289a70e8208161c989d2834b002c4d983e509da1534281975d0e8e0e5c4d340e7801601dc10c8015004e17ac2f1801d01ce02944d989cf13360ddc03d81a5108e23dc0be974b096605e44db866d272905f64e583ef2629039e03b82190b6e005427383e7003a039c03980a70aae12cc4e583ef0a8a170c47b8847034e06040c2853b0ec226aa073c00b00ee086400a8027004600744d980e7042e0834ba585530966565c6bf89b7135601f41b68185180212b44dd40e780ee08641f28015004e008c00e80e72e9612b425981791afe26ec7b789b681cf002c4d9807704320f944e583ef0a8a171447b884728c626ac0be89b70aae039a0bec015004e01f49188e9303023eec0bc40e78956382203bc00b02fa01dc4d9839713a501de4d9817d00ee156c10c85b717420f9400a85f10bea009c01185e3003a35ec4e989a72e4a35fc2cc80e7095a12e44dd81fb139e1adc346972f13b60e949f5878912a225544a3892d0f4e003439582f127c6364c2598387046a4482073c027003a005401183e52e4a35fc10c85b7174235ec4e580e71406265a0bec077234a05f44e5879d043216dc5d08015004e008c00e89611af626cc4cb975d0746511c4ed875d0fc22aec4e780d3134d05f603b91a513960fbc3ce82190b6e2e8400a802700460074ba68d7b02fa276a03bc2190b6e2e8400a802700460074102807682fb504cbae40e7802a008c00e82190b6e2e840138d7b2e9a276c1d283e5293e0e5c29e89a72e4a35fa03bc0770017002c0064077842607fc10c85b7174200542f885f5004e17ac2f1801d097212cc2e585cf04961adc35d80e705760c448db87910f56260c03b826b015219b460892bd13fd01de2fa8027043216dc5d0831107ce01dc28740e781ce08642db8ba1002a17d401382c1053208d4186817d03f631544d34299802a17ac2f195b70cda4af2125c21901ce12e42db8ba1002a009c119824b159e1edc3d992a90e822edc1e2817d056e40b41668298856f0b3c14cc1fb207641b462a83451425092e11985f9049634fc10c85b718b5092e10c85b7004e008c25382d12c9207546214233858a00320ffc4ad0431039e10c80150046039c074800b03fe474410c85b7174200540138023003a0816ba681fd07de272c4ed87b11af507fe00a802301d2039c005855b043216dc5d084e707ce12b41f789cb03fe063cba690b9095614ec36089db136e35543a9820483ff005401180e7001603a410c84ad07de))) (q (ReplayFast.packedGroup 6 0x8ee110823b08d2163c55290df154d163e3a48b6f16b22bfc45d851d97021b1c5b740dd8992116426180dc88b3131c40340dd8b1e08842dd85a70d6a038c06e848f263a160422e845f093e1ee471d877506fa18fc22c851d028a04ec936474982d6171a06ec5a70e821ee4913931d026e050c06e849f03dd1cbe59d836d154d182628f84e9105d163e2c780dd0206168e0e982b32b11163e2648871098e201c110849f0b1e1cfc98f85a30c460884240860910d649bc20180150f01182600c82350eae52f22c7c22110e2132426388070e7e482c98f85a309ca188c2dd8609005209240e88151129e20bc1ebc5e708ba0f5a290cb3116a22a744678b1e888f0acc06544038eb61d7c0f0c3b1068a1ee20d4c55b058a4b8c9eb40a780162d345c289cd0a42299c43283a103c21e342c78aa90a8a25d405390410b862cf447988f7239a211c28a87c517f61b0455485450e824d141bb81a902b60ef44b440a78a8a111c2c885950b262ddc5c18b672456056c1f28b3d014e4b0a1f2c4030e8e1534272819b27d20054a3583e48b1f11a457493d50b1e164493c8b768a4320042de85210e5e2cac1b38371167a2c041cb8b8310c22222397cb85074214844008b85139a1d2459e836d15521cbc7aa8b770a7a527c5c187410f7d1cbe290836d155220045c285bd0e5e201c92a88f310a11d265c288010a4227344ba876103ae066c9c583bd1ba62c041bb8aa90e5e382c8b2452190022e142908b3d07421d241e882e91602531c4bac97d15d11d2645088a5239a47f44288a1117051486aa68b851002148455483a50b7a27343a48b83100e527c7aa853d16ed1d262908aa910a21d0447992550e5e1efa290c3a50eb259dc5c1852110a113f63fa84fc801b1d2400642998532003224ac495001925cea58800c8fd71fac00649719ac600324b7cce9001925b668d800c827304e400647cd8f9a00323dfc7bf001925ae84a800c92d34ec400647358e6a0032394c72900190dee1bd800c8ca7194c00646e18dc200324b2d32f0019258e724800c92c342ac006495da162003233fc67f0019256e715800c9293376400649419ce6003249fcdad001924ee6d2800c8beb17d40064939a932003249acd2d001924ae69b800c9247450c006491f9b4e00322d9c5b3001915c62b8800c9213447c006440188020032483d55b0019097612e800c91db3d2400648e5a50e0032471ce0d0019226665b800c87bb0f74006489395060032447c9390019222ea3c800c868b0d1400646a38d460032350c6a100190afe15f800c846f08dc006423f847e003215cc2b900190396072800c85770aec00642b5856a0032159c2b30019037e06f800c846b08d4006469d8d3a0032356c6ad00190b26164800c8d671acc00646b18d62003211cc23900191a9e353800c8483090400642c18582003206dc0db00190386070800c9113531c574486397d6003235ac6b5001920060058b7d10022e0c5a6954d139a1eae3fa87aa9003002c1c98b4c8f571d0400e47498f261eac43147398b621d640c288e3246113f62ce854924561cfc9d587390e9247cc3d980510f2a1204a18880109f9127624e800c8e933af43a48c6e90df33c400648678e7e2af49d545afa39a16ba432cb7d10a62e145338bfb0ad22ba41c88b2b2e86476a071c0e300191fde3fb800c90c71ac44004349874a0d22430cb7d170a5954428485380162d32397c85315d21cbc5fd4117831e37040e1822f02d2045c42dd4350051215e08880ca8e5f27343fa855b16fa214447991cd25862cf41de872e90a71ef41e38ae903fa201c0068ae903fa2df41e3885111e647349618b3d03c21d047918dd91bcd214686f95c92a362ddc5b395d316b520be1ed88058bc61e02001d13d0005200e34282fc8abf1d840ce8362802b00542af449d802a1272400c01529891fde00a91908fdf00547134199802a06623f5c0152c991f9600a93868227005408947e1802a577a09cc01502711f3600a943c8f7f0054a2a47af802a381a3a7c0151b15149600a85248e9b0054819474b802a4f4239ac01523d11cbe00a90108e5b00543df4729802a4db2372c015188d0dee00a837a8ca7005432946e1802a1ca2076c01501d91b4600a933a8d7b005497846bb802a30a235bc0152595036600a80d88d570054960469f802a359a34dc01517e5174e00a85d28d1f005482e460f802a183a345c015209d046600a81188d0f0054b76467f802a2e52331c0151cb5182600a8f648bf700544e145f9802a36222fac015188917c600a8a0a8bdb005461d45eb802a30522f1c0152431172600a89228b7f005489a45b3802a37e22b8c0151c3d15be00a92ce8a3b0054a55450f802a5c1a281c0152895139e00a91ee89bb00543a544d3802a58da24fc01526bd124e00a8e8888d3005493d4445802a438a20fc0152501100600a966087df0054afb43e9802a583a1f3c01528510f9600a900c87bf005487643dd802a367a0cec01503390f6e00a866287b300542b843d7802a4e421eac01529710f3600a910c8777005498543b9802a4f2a1dbc0150dc90ece00a893e8763005496c43af802a25221c3c01523d50df600a91a686cb005492b435f802a483a1a6c01512690d2e00a869e868b005487242fd802a17ea014c0150051082e1059670858f109433642c58ab6) (q (ReplayFast.packedGroup 6 0x14440b381cb24a213245914515953215142e388f311ee473442383a10f1a14547ae939e917b0334164484989722ca425e85bd078e58c41b4c3691025146e94883d0835b0ddc1e888a1239a228c42381ad0a362e9a0d6c07306ee06b42858ba685f308ac17c460f8f32183a304c54325410f5e2ef83d68abf1dec304435b86b6157a402c77b100900763fa801c908b0c4c47444f1a02e13c212fc65704bd0c5e18b925e826b04d4b8b4069844601a23e2c2250f891dee7bf81fe8e73378c0ff46e1844e1c8417e46b78bc21ada2f5c26d1b0d165e35886e08adf0a8c91d44f1ab9a1dea24cc3ed1186235cb948c6c8533132c43387ff098a154c25c84f1154225e44c48aab0ade0a6424c456f8bd60a6614c935a89e3132c43387ff098a1ce42b785eb2e7a165c03e87fb1db22ce4278973e8bd704844bd80ad1db1165eb9e8b330f1a33d22b7c867099612e439c84992e7a154c3ff82990add12661748af715f625ec24c8afc8adf219c39c84b9078e05ac2b7807d0b2e2cdc24c8b388adf219c090897305d2132c3ff8af7253a2d742b782050bd5165e0c283a50e72219c2a38767249a210c42288491196473446288bd27d6165a39cc8670972154c26587ff098a2d4c5b18b610826151c270898d05d22be4b9e8299166a2c8c0b08738931b2d4c03e81210ff62cd4a0180ad15f20ddc77549898aa616842b787330e7a442c4c4486789a2132c52e895f098a297c3ff898d149e0e4c534886722ea15bc531874107da295c0bd8f94931b13444af85530ffe442c4c68a690b4215bc399873d1311263626884cb14ba131452f87ff072e295c9c18a6326320fb485783cf21091e4e1c98a688adf154c8f987b325161e4c2b749898ade0ec43db476780fa151c0c2836d035a210c71088ec8933126409291ba8533199c3b393ff0e6e491c14c83ee930f15c43fb459796f2165c26284b909962dc45ae947f08aa4dbca73812308e525862ce849521c113fe2a4859d098a134438884cb09fe25824b4c0e512d12616147897f879e2bd24bdc121275d25de7bc898302f60544a6148039b521e8c6d8421f8b06160410f880292eb017c03b4969846e0b224adc72b164e2c846368b22928750cc81842f991d20be41838982919f406c7608277205522ee7f68f6d09e63fca137ce9b1d3e09bc74c486187262c0a034c0bd00d200a2428cc5718b21632401ce5f1cba1632400c32506f91f1631788028e631d0419f46978ec20b12341d1ab1066447446589428c1f16e434193f28bdb17b4307907320ce0c5c7c2460f8c1e1a5c18b8f870de23e0a34bd0710de241d2307d0690de241922f6c5ed0de61bdc7cc909f062e42ca2f6ce570bda0c5c7cb86f51f3517b684e86f5214102ae21280aa8b8754fc971458f836e085a269c35f0fb9128e1418ed082eb2d445a78b45169605d45a344598b56465a146cb9d08b20a3480c448580721cc223cc5b7094511a6242847888c30b941a782e285c318bc31a82e088b30a4c5ce4369840a07fc3b087f30ab645b42f692ab2a8a442c2ef8795056a1b4c2308bbd14e236ac892939883570ee4952417da1be2c9a0b5d39b153a2c7c1b48b3082032dfc1c98b4a81bb05f4264800b01ba12c41c9922081bb131c264800b014e03745a58b5102fa165425884c3168e2d0c2e088f311ee232c8e692d7145a2cc44c894c7153a335c57a40dd82fa132405384c70442075c080878901c603741d087c512a64b5c25884c316de2d640b58aa70ac6335c601416b83f2134c9ac40dd84420374005817d0202130c2ca8789021604840eb846701c605ac9ac95d911e647343e283cb1db2532c7a8805701662fbc000416b89a605140b596dd0b8635545c8410181ba1324053817d021604840eb846701c606ac49a810083570bac5828235072e2cba0bec17d09922e1c05384590d8e06aa22cc0e3021603740be84c900162d3c053812103ae119c49a810105d62c0c11a8813169d0406797908f1ea200040598821105a040407e849100b61bb431d903e8477181c34b417d81ba1ad407187b312724c742618681245621c206ec00b098e132422c80dd014e130c02993ab096220040be86d916962d445a38b4321be191c4798af51196473451694c7166105f640084c908b20374029804b09624eac261804f014e11a411080110b1e2144430823702fa08ec47991cd0c1e2d7c4ee8b548c1f191c57d89dd1609163e2ad860e82fb2224258858f155a2a8c55286c702f92226590864715e1163e4ad872b0b1e471c5b68b5715fa1b1c45d445396be1b1c5aa417da1be23dc42388f5220623cc46585a70df61a24247931d08a61ee439592992b0205f4a778a9e82fb33442148aa302fa2c92430c4c901ba029c40084c316b2191c444485185d6218444448018992116406e8053009612c49d584c3009e029c2348011044220044288b4b05d6222611b8afe90a3014c02584b10992029c42884690b4e218436c8b432442437c20993e122012186029804b096221442d382eb0d6a08dc2478afd160a114c2c88cac90a32d1c175823715f5200622c85a7014e4eac25886ff0dfa1a2428e931d0f721cac3a087750c1e163c3638b251546471c5b6458f965e2ab48e38b7a88d324a48e6846916962e044ee8b6e88d324c48fe89291196437c5bd8b6d16ae1b1c2e0855d19a1) (ReplayFast.packedGroup 6 0xc4c27286d9072608d45bc82050ade37ec68690f91bd9212611084e90a56147c76183448ca30b0c02a86508ff7160c2b987b909ca1fec5bc83930db11fee0e388490ca21fec0e34849998e1fee02a82c28ca3326c2798cba838f1944b0d8045038e0884275852b0a3e1fec310856d264a1e0c73a87ad00520acc11947fb8ca2586c9964785856600a2328c00b0a3e14a42288617044213a42b986510ada1dcc32a849c8ca34d4428886511a520c84716465186460cac689456fa8e61b6211dc7090ca229c20e3c00b009614a428f81c708a219aca7441c7a8ca160c29585732c3605040e3823901464cb42b68acf2bb61edc05387f5042e354c69d86f71a9d071e02582490a56147c6ae402f838e4d442c08573005e123c35a84e509d2071cad4823b057600142338c9f1a96356c3c28cfe838f08ec2c08573005e123c11084e90cfe0aec00584bf0982130c21285290a5a147c49581c723c619543fd8450838f1394275852b0a5a147c0bc8335038e15bc162458f852225fa11dc5810ae600bc247822109d219fc00584bf098614a428f823b0b1e1954228423b8986002c25f85810ae600bc24782bb0d6a08ec420c51107220e545a7423b8016084c10b82210b0a1604275892b1792215c014402f8986119c212822109d614b43f5802f011e442400582b9000a0afc27284eb0a5214ac296851f29ba0cd41978235108208ec8898c83130a387211dc607047521066fa8e25130a322211dc23b122e22bc1fa8033103108ee339800b04761a4cb69934f14b60bb457a402f8572001415f800b097e13042618467084a139427585290a3e085ca6a87fb1aa6352c67f8c6108a2181c01783f51166246c11d87a31ab61dcc6af47fb842e352c233822109ca13ac022856f02f2353c67f8601007a0fd445582ff0ff60afc99892771aa6001405c8cce8ff7352c23385810ae6123c64f82bb25ce00123f1c6a5045605443b3c9830a291c760ab814f06751b7e9b58aac867b0cf418c851484cf099c32046b9852a28ea352c33f1ef2145230cc151005117e66a58cff09e6356a077c0ef182d15a638782c88abb01cc0df4515801614460b38b1e88b303cc98443d3874a0f4445088a5239a47f4a3891c8842b0ddc969417d86da47520b3c17d03fe059c59485f91025059e10a8a5702fa059c56c839f1ce2204caf58b24842b05f410a8b2907262cb4afc81ff0771085610a8b23078e05f463183698fbe259210ac3d3164e16440be821502ce0da447988cb223a1b0456c81ff073e073c8fc83932a322a64596932b0ab6067c59243d382fa39fc38e421582fa16ac0b38ad9268e2c740c591c1223a23cc10a8b2906d3546cae48368842b05f42d581a98fd24fca0bec16702fa2cbc6978ad882fb1c74594817d16562cbc0b38ad903fe06a4592972d14ae13f42638b2719b22c8a0d4cb2902fa059c56c8b2f216a440c0ff84fd003a12cc256895a82fb2cbc0b38ad903fe073c0be8b2927aa33742c88b2d141e2c9a0bec16715b2131443384cb16462c8425c87fd1649059e1e38167035231fc59541678e3a05f459481a91656059c58e81ff141e2c9c86f88f3239a4b0c10a8b2e82fb05f40d484d116550856882821482fb295c0be8b2f102606a45958167163a0f4c59484cb0ffe2c8495b876715310f4e0b38b1d2586255c8fe81a916565724a8d8b2309822c820d4c3d3165206a454c8167163a15142e388f3239a11640bec3c302f9126e3ac8cfc88b34b0c59743d387a62c9425d8a570352059c54c8b1d093611642598b2089370bbc54c8b1d09662c843fd86a5165e0e6c5ec445985de1fec3f48b2e87a706a454c8167163a0f4c52b8a43165e204c2d581ff0b421f8cafc87b70c321a3a1e9c5691025067e3ef93f5254a067c36f837c8353059c58e81a9165e4b0c4ab91fd07a62c9422c8b2903fa0e4c8d28b2c88b35724a8d8b2309562c821e9c1a9165e1b1c0b38b1d2586255c8fe878d07a62ca44098a372a36437c5918b212ba62c9a1e9c1fd234a204a0d4c3c32512204a0b3c3d302cd05f6944871c82cf0f1c24d8167165611641de819b0b762cbc1d085111652085c3b0855b1c6a052c1b181a9164a57ecad18c6311e6368c0be41a989360f1c0b384590a22066c3b083bd042e38d40a594c70ab616ec1b1863f29d60474420916503ee06a42bc858b156e45c2288c49b03fa2a64597878d0742059c595845914ae0bbc1de819b0a2207dc87385850a2a3dec1e886c71142228c59291cd108e1d84a6394eb0f8648e4b704515877a0ddc35c8ba28a230f1c59783a102ce2cac24d845914ae0bbc1de819b0b76079408e8b250d8e3fc463185a11bd2374c888449b82ce2cac1de819b03ea03cc08e8b250a222cbc1d090c90d8e58944aa88f311a2126c9a494930aba2c8459185c5097e2ca2288c19b077a07c42c581f502ce2cac22c8a5705de4e8c16a836f86de3f1222cd6dd07a62cbc3c683a102ce2cac1de819b040207e45948a990a8a042c0fb858508b223cc47b91cd25ae27743e18b250ea6145ca7594c71642222408a8af088b3546ca6b836887a711641e387df18c5059e0b39061165d059e1de81671652132c26287ff10ce2c841e9812115320a64822807d1dea0f2c76c43699646130c59041678f1a0e844248b2506d2145452b8a990a8a171c47991cd0f86)))) (q (q (ReplayFast.packedGroup 6 0x11140e240fb8046090c683821b00d21fa494f828b0c2603ec2b6821f046a00bc97c428b8fd21d74122c5530f05008e683821b00d21fa42a9828b00461224122428b8fd2154c3ae95211a0e086c03484ad124e1ccc2df42458772249a011c28b0582008c3f48553048a57cc3ae87f10416086c2dc878307b20b4c0d486d128d607ac114c5ab041a08a40c681b11ad10a2e01187e90aa60914af9875d2a421fc41058d07043601a42dc82bb0f060f64321828b0f221e5c3cc835f0a1e0f6ca3582f502fe06040f5833105860d1c57a8a5b05da2b745a38b4300fe1a0a1a3d34f20a90b0e5808b771706299c1c98bc1186a230461e428b8aa61d743f487830352328c10d85530eba1fa43c191b11a0e06a433c838700d2139c1ec83c3004616e4a9086bb124e11a462082dd0dc202fc3f487f104160a2c5448393150d091603485771fd206a2011c7e9253e154c10d84e90eba008a105c24504160b0a122c55300d21fa42638245124e341c2dc859d0e8e1334b1e8347097616ac4b08233035212543428464868f050caf942c38fd212ec2a984c7048a341c395875d099a1e0c321929707262dc45b48b7911b22d72122cd0704360ee2121c5a1159d087e342867901cd086e0ff96cf038f002c65340699b3a071c03484d112bd071e2a983ae824f0e4c065c00b14b501a6ba981210eba36743f684b90fd2154c0348a810aee4ad4b9183b280d31c242a993fa80ab017c014403f8bc60b1201ac375070900be017803509ca464c295851f0986103c22184bf007e24443c0403f801614b4884803e806b00d43ce802f09ca188c274852b046a1d448bd403f842e139401791930982120402984eb02f234ec6a18c611a9e33fc6a981a30dee2aa201ac02f088200d4272802f2326188c274852d0886130c25f80550ea20cd49f3800b046a00fa02ac4e5005e464c25f84c3088614b402a83352212002c10b8d4318c2353c67f8295264d0156272802f2326110c241822110d624d4400403f842e31845818a6900f62aaa01ac02f0a56147c2078780805f00bc0e38035066a0cbc02a803f00d237b46f096d316d211bc65582b9024d01a6212802f038e00d419a832f046a015401f80690d120904110858509d215cc065821b05220a3c13b821f100618d417e824504860ad453842458f463242121cbcf05b2304a10dc0cb00aa00fc0e38235001600d419a802f0a56086c5ee868d261a2f7a10dc425005e071c01a8335065e08d402a803f079e01a2065c425005e071c01a8335065e08d402a803f00d2002c06582b9000a2c0c148828f0712383c2268c7481970f3c61c8be105220a3c0658e4d089a320a065c46f197e113462b40698016379470e8e2d1c061e8c1c48005057232cc2378c3917c60ba491f40558b06071c01a83350ae621243dc403f838e00d4197852b0a5a00fc609836100aa0b2c0024055838e00d419785d91036071c01a832f007e0cd4295804f0442147c1e783891c260afc3c082af0a5614b41b08c130b0a160427588ad1c2a0b5c33a80cb0e5a086a01fc1c7006a0cbc034800500aa0afc01f4069838e090411a800b006a0cbc02782bb1bea389470983cf00d22f546d4406989d213ac4474055838e00d4197881b044200bc0e38035066a0cbc11a8055055e08cc120800b0a52147c034824308a230fc759897f0e220a447344243844213a431a8245179e0bf433783cf0712086e63a8ce1051e3582034c1c70c9600d202ad32d055e08cc00588ad00aa32cc70e8e2d1c06366471480b507c6182c38c8675043621ec61540558bb201541c48d9680ab09dc4bf403580aa071c0348331006a378415d81278712001201ac055038e01a41988313005e10940058235024e001442b8de51a1a37b46f08df5195600d4237834715f22d144588377107a058a093c1c700d2015419885d880ab071c0348331024e01540028235089a090c1c48e0e8487002c1c4858f1c05015609381c700aa215c65981c7046a002c1e7844d0c5632fa093c1c700aa16142c185810a5a15cc884812710ae32cc64d8851051e0f3c0d1800b046a2aca11dc70f2a09049e0e380690662001402a8127071232ba093c1c7000a08d40058069066214b4884851f0a521144310802f04420afc11d81271032206c14783cf04862acc0d18d2284870a3c1e78bdf151a1d043468242824f08d4005814318c226146a1406980d237ec0e38235001634a4296812719224424716828f03460f3c559412780d2194442b80051bf60afc737822124ee33e405c82ff10fa113473286f71c5a0a448ae40698ca201a4161858309ca15cc15f87b90ff637d2034c65110ae001402581c7005e08842c18573024e002c15f823504821ee472786050f4615bc2fc824321d6244c17f80b900d233aa121c6ef1bae22241768be080d313ac294851f24ee01a42288c831b4208ec45141278c16194442b80050096071c01782210b0615cc00582bf046a09042b787b9048613cc3d186730bf2049c93b8ccd017221ec40a86910dee113468f412789d614a428f845118ba08ec4448127199a01a468288a384f22fd45f0488994de2a3c1758a908bf3050c2fc4857805e343a2b7c651038e088415f82b9046a09042b7844d265915be27285290a3e114411d856e8ff71e8c5bc4651838e10943fd88570586194402a8cc690af) (q (ReplayFast.packedGroup 6 0x212642484de842f002c54f8211042e09764608b5911be15143c6839316ba092c12e8b5b12362ccc8208cf50b260bac5a989070019246e460824b16b62d641d0819b076a1cec2588b532b9223cc47f91cd114e5b5c1e886f3077a16cc854425d8e8223044da836d06ee2ccc006873b046a097412f822b07ba0d1416449159182540c4608a9f12362b7c5c58914923723043c6820114ba0bbc67a891596665d0c26f48e9918223a40fe8adf17162cccba1950291d326d45ac88df0a022d5c2c8853d1516410456f8b3311671d8445948df801614441c888c0883f1fcc20f86d29093212446048d98786349a460c00b1685218612586d28bcb14045ab44538cce08d415643b596aa2d6c22988f3076a2d7c1c9975916b9114e5ac845309bf0e4c5ae445396b6437c5ab89b50b762d54bac8b5f08a61e3451b8b5307ca540a26bd4c700190f4e00582168453191cab941d986da0f4a006c4df0016003411484d7160a0e842f28af310c223cc6048ad5239a1e343e1875313320764459c1930f5e1d044a4400d8452137c430800d15fe437c1c88afd0a02059a430c00b001a08a454a85e515e6135c5828393160621844798c0915aa0ef46e4819b03b21d043b285b3244d218600690db15fd179611484d7160a003457f92c312a6255c42391fd0bca2a542a290df28c6137c9578afc8bcb08a40068aff09ae2c14961895723fa0e4486f816715fa140443044d789ae00342f28ad504522bfc54a8865873e28822f2d35509bd135e26f800b15760762114c00b15e907ae3a38c6e801b002c0068af9098a2c0426f8af50b7a008c3fa91a5095a2c1426384bf15f6294c9a7972d0bca4bcc1148ed8801b137c3fa800d00462c12006c00d0972002c26f81eb257a07620f5c00b15ea137c00684b308ce266457b84fd22ea2bf41f68e59234a154c2da90a30cda51ac00587bd0742076485e92c703d60f12006c00b0f7a2bd42de8afb001a219c5298865099a1b1c57b940711a225544ee400d8016137c2338121133207642d085530e82092c00684d6916306144f248ab8ffe1b4a26fc00b09bd228e0208045059122260058b4e88430e1c3be42678842099a440c00b11bd1b5e00586d30fe621020fbc2cb03ed1b4e44088890e2a1b5c0ff86d30be2215a444c00b110207fc333864f127e0ad42f888409103002c102884090df4134214904a90af002c4204851a24a3df2427c2cf01cd20f61d3883c90930e441258514907b213c1e8430d83260634186483580162d122bbc577067d206e0c89148903306340b481c490070e84b2b95a49003002c38c47fb95162de2396c00b0e591fc683e8ecd085241ea3f6c3b10f691fa6515832b28011f6e2ef96448f071df43c1875f070d00fe1ed803e86970ec41a5927c8fab063401447c585821224073479b883a4e223b1c4210a7601b43204751925e1b62340c6b501cd0f1e3cb8762853710943404127824e29a43c88a65149e0e440b3924b14c60f1c528829b23f10f1e1e3821719ca29641ce83c7042e277a396c3970a211c661c885108dc306448d781c48ac30ef4372428d851a1582368cee51dc211bc74046bba7c2546a02ac041017a015215ec2bd01711a6e34d90d1219e1bcc84544158072245489380ce81bb084406e821683ef063c20a81f68d3758a484686f10dee423a342c21117d91a0e3fa86b50f6519be2f485e10ca30ec4431464b870e0c0c19c462ba696582c1e843af8fea075485183ae8c1f1984312421b8dc2086a126c5530499181614b837c8bf3491494945d988ba03522dfc06b0a75163e19795508aef2eec561456f8a8a48722b0cee31a4a3ada1d9c3b31b39118eae2856108c5147e04682a48a1f073c56e45038c0e11bc3499129000101ae0359043094a108a273c14f29b912560c79538810700b404144658ec20d820afc0390c0e11bc89540878f121a3404340c7818e02f40af440f892649b21ecc55b052d00363d9800d0f690ee649c86b526390ebe2d08553052e0074399849c870b0bac1768a5a86eb088411280e6868f05ec7b942f58fde38bc01442c383fa155408b428b8e760d12122c86f0f5a0b22121d68d25a908a64bd8a4f14ba0204917421b83720cdc28a420b8f521e6a0eac761048906a61b287d481f74f9c29c82c481d3156c34d40c3826220d447c95c8815f16444404069975e308a011cd07043602bc2bb81a901f602bc2bb81a90fd21f5c0118d0700d20b4c49d40698aa61fa43ae8783015e167c1058577035201a433586eb09ad02be0118d0704361fa405780e7018603a407dc7370e8a3602074c2d317b1030e05780fb2be61fa42a987f10416341c10d875d0fb606a41e187990b7216ac1c3822921e102be3f485530eba1e0c683862101f657cc3f485530046082c10d80690eba16e428180af0cae19ac34f835f25a208cc02580c301d2135c23d858d03ce2ffc0ea40e9895a03a2057c0af1a0e18843f4821b0046090c17a893f0bd24b4434f40af9a0e18843f4821b0a0603ec2a995f300461fc410580690e8e1cdc19a828b05fa46c43178633015e161c43882c305a212a426b9331091d0b0e68387e90436188439b855304161fc401195f301f60cd414582fd0a0618bc1e185b928d618d4119804b041a06440c68dd500510a2e28185e70f32183c34f81e719461f14119804b041a) (ReplayFast.packedGroup 6 0x87c2ce835905c916761c2804100460f122b8c5b50b3a41ba230c6a301cd0e1607386a301ce1a7433e821f1a220b040208a7506b3039cb8b8d691335029e2f385df0cda1d8482140418bde179c2ef85f30fc2087c16080e708c2010465e899f05c60b9412b835706b20034a9f8571014e268caa181410bf20e146b549a3933a0b024cfc6a329a5118699e899f043e0b0407389a3067208ac19f8461134b01242f785f30bce02f422b867f21ad268e4cd80e6933f128c00687731961266e2f785f30bce0d1442b4999856a039a251c2ad001a0a3614686b9173a128c75c499782820b221ddc2a70775250e3a08e38918328cc08c48979182225c51088708e9b0b2c3a6412b8256421a437ce911ebe10a47b1480b90de3b12118c9430461114622881188983130408c40598bfe0164405495f8086476244ac711100d216e16882c0828f051c42d421984320b3442dcbf90195149e293819d204d21360c787d28fcb5a9436b44cf899e04623e9d26d10b51e4e19488948d530b2478482c08123024408c4437842a04621f2d1d521b5049e20b81188197032c1c88167072629a44af87ab0f26032c4008437109a046409380cb14ca0f94531853d0b22265c535878d0742257c3a086a910a61704a878acd11e6145c52c88cb239a337c0cd873b0fa60ef49848dd30b161f92426c127019629941f28a630a7a16444cb8a6b0d52214c4268a4f083e4104530894914b121360938a6507ca298c29e8591132e29ac4af90411c16296221bc1270196297c53283e514c614f42c8899714d61e341d090df208223cc47b8a59239a4b5c3a087c30a2e10dc08c86090c861df497187f32c5910de3b0812714d6257caed885312ce2984705894887cb265c493812714d6299428085a5149e15141f28a5f0b26410452c819b0ec24fa442693ab086e24da1f2c1270a02293c4cb892714d6257c4cc88f3239a4b0c1f28a589333436c5324997824e29ac5328a5127aa3024545859311e6298c52f8a252a360462093c1270f26032c55d8800824f1e4c06587df024d15462a8811893270b541604991aea6214e42980a725120e6c4c88b7d014e214c3c883c3077e2ba459e81cf29422ddc3ef924890a72fec42949918046029a06ec2d50465002e00580dc931f002c631450f8016143a24ac00b09291a160058684931b002c5e2438580160e12034c00b00d105d600581748a43002c2904101801604020b5c00b02d526260059172930b002c9d3497f801648824bdc00b176d25e60058d5492e7002c8eb49658016454a413c00b104d0216005808492c3002c8b8495b80164aca4a4c00b2c6124ae0058dc8924f002c56942138016084a108c00b04210836005820c9237002c5a5491580162cc2483c00b153923a600589b09193002c4d648c18016306244bc00b158d201e005880690ef002c56e487180162eaa1e2c00b078921860058c1c9093088c11082a998220aa4006479380161e4c52d4841859e0a92408c19d0ec913962ab9682805f139401788708de31fcc430451180162d4204fc09f02310c8646496cd0de234aa027c00b1fd6013c7d3831f0a21013e02783210a29013e00581ff1eea225c43b804f005205447ee83150a211f5e1c392e28f6b15d42c387b68f2f0df43da47578146046238cc4f7065631b225fc4bf023117ee16682c088574bdcae443bb84ea00321dac02300164d541da851107760f861ca88888777002c38c83b580164d5465383e107860eea0fdc3e103f60ed21f0c3c107c1108ea76948c87c34d5408c885307c2002c3ae8f690e620f0c444878b0202210465385430b2a532447988f51196440c4a384230856190c3238af5046a0a9c15682590bf64a0c11587810a4e1a1a2fdc72b0bf61e9c07986f1269110ae0058543299223dc96b8f690e62104c1e1843100e61d5c57a8235055a1dcc215475780163da4398808114522a744fc8a5a8857104c2a194c911ee4b5c21583eb11f224b447988cb0eba448419f879702b61f7436086f9280e1e8c41a8bbb0ea1108e8cf87d70b921b643cb874504824bac6e843e19ed20f8408584da87c3002c7b483c30336374c56082630846214c08c8811001a191c9bb876903f64d542dc83e126120d342c2853b0ab61dd43bc8a9d01021d2494188408e933bbc1c18ec88e63002c5a345e580fe003226fc23f05910f061c983c100464d545bf43c18232150c2de83c30eba5d4c9aa8a4717062dc4a8d88f725ae211c1e0800d298e2cfc26d875702162aac4009689046a17ec9da43c199ae28a455589f914d10466460811909bd0ed66ce83c1077505f60be90da84bb08d439842179ada003208cc11916be1d743ef821723ea2b7a10bc11916be008c5ac8e7f16ae1f7c3c881d721be23cc88e937d2771046610b88e9023246945ac411980160ed44608119034216f420f8b550bca23cc8e68c0925862b7c599825d2c61179608c81a10e91107e6c289dc876b2d6c42488c08233046447489b5153e107c5ad41199182179454f8adf2a0623042de855b07421e344da86ef11d2085c28096a50e822d5c9ef90c50b2214f4820946716661d4c08c83b48bcb23042f283132a05179600588e90a222a7c54585e491d3137c46048df8b3a445228dc16106e6146a00ec7410ef6007210bc21711820e4c4748b5c842f230410b891516b6))) (q (ReplayFast.packedGroup 6 0x200c1c88cf5001a14541618aaa820f028c07ac02316fd02b625981188147222405180ad076a2bac1cf80a30232546c479911d015a0ed4575888901ea481459f40f591122e0c17780ad00820efc7e240ad970616f444482ef008202b2051c4ab082e2e0c44482ef13a22da40518aab01ea2e1c083836d06ee0dcc59f800d0a2a1da42ab96c30cd635949f4872b0e6e2de449783b702b6068c9d286bd1c0a2fda083d5c911fe229c44482ef07a2041c59f83a31ed22baa083caab0b7a0484444894910ca2baa07acaab0a8a16f45c1888905de04843de81d9100e2cfc07a883d12922baa07ac3772dca0032051cb8316d257242de888905de010405180ad900e3f42051c8ff114e23cc88e8889148a2bac051839f07a1028e20b86eb13d2010444489d12cb202b40518099001a00a41b893fd02d21452056ca4515d60104444910703024702020c041167e041c5c380ad15d603d42318b7e81eb010459f80ad15d6062c07a8107170e22241d28867099612e4262811916e223845b440ad80822cfc0838b87015a22240fe8b7f040f0e44961851512ae47f486f95c92a362de45b490370231057e10380ca81eb041c0208b3f170e02b4444949707224b0c575851512ae07f48fe8b7f100e437c7aa8b78808302b402080cb040e2dfc0838b87111207e44be8aea80831d84056855b051a04640c988890242262402080f516fe084ca8d88ff10720ef4a638363001a57ec99c858508b103d6146811900822dc43b080ad020e2e1c44481fd15d60e9c07b972d2b262e0c419973526720032020c761015a156c0c98107170e22244e882d103fa2bac1d380f5001a1e345cb81cf216a0bec40988e311360e3c6b282350606195c157804105f903d6146811905a212e45c180ad03fa2bac323807f11120bbc0838b87074e1e340e78c09116e20cc494960d267204c437f86fd21de03d4338850b02be10ca168c28d0232041c5c380ad11122dfc2a1951b11e623dc8e692d705a2003403f878d07421f0c28b8813045210b4a858b83095e51fa168c121298e084a146c0ad051a2bac0838b8705a2032c1038b7f0632542c3fd431990022222168c889020e2e1c1468aeb0242084c2658b832e5a12cc5b8428d9112200405689d11c15041e056888913a20a3459f810715d60f047058812820f075c1468b3f0ed202b40c9888913a20efc2ad80231ba62dfc10983910a2a542c3b28b790fc21d140838d5d0e96056c08c94010e6a2da2146c0ad13a20ecc0118b7f015a22244e88b83051a2bac0fc83c30196063c1e082ef073a0b44452875d23fa437c5bc8f2910010b46ad283d1001a0d9c3a78514851b008c5bf888903ae084c10d911d2409086e47981fbab92546c5b481bd898604620d6c4b108562da2056c0ad167e22241ce8aab035a2dfc10883910a8a14540de8b870eb21e3468487c2837b15141b683c3132225941f285c705d623dc0068847046a518c0ad8d68835b008c55580ad167e06144448b870eb21e3493a91c919ea2bac4a98201108e032c45882ef0232132c5c140ad955622244e880ad16fe08441e98545035a2e1c3c683a112560ef408588570bea00340de8b83100e3e320dec1cb099212f45b48b710b26535c2d788f2835b02b410883d3033607ec25b8b710ed216ec5558b7f0a8a24ac08584c30aae16144c58b690a761b04a6b84112a5d02b60118889170e02b45c18aab035a2bac106905909762dc20d6c3a104020ef406582ef298e00341bb807b035a3b7a056caab111227449d68b8710ce132c3ff82990742048408c895b00fa0ef477a88570ca602b2024c2b50091031e1ba88a302760a8c226939d0592039c0638055017649dc15a82d1037a1b94aa984a527fa589c0b497171b6606ec39183da837b0a8c16480bb114625d409d844d273a063427582b3056a06f40db946b051a197410d87e2851b04ec451939d00be525414684ad03fa2ad2146c13b09b604744404259a7d22de210fc23510ad06562ac8118826f1b4c2ad877d026e1e0a0b6c2230da609943be8421026f1d142f7869d07dd03b612086a701cd0176a2f8eb080930b042ef85e70be6087c0768049008201741728db90d3e05040a1839b0046128c3b981bf0d0a0cfc146405d858204dc076404181ce1a742f785f30bce0cdc076821f058204dc1718141028601042f983dd04b2003402e84cd063101760068807281d010616085f301da010410f8457002200640ca810b02861f4a024c0e700ba13ac0a780492272249c4cd40498be617bc07385e705820174246834506b20064024814d01da010410f816d070a115e1e2813705c90e1608582010fa50d662f385f30bde039c160805d029e13ac33d85b908fa0d1433e858d004605b60b685a8851b059c44b416d82da266a02ec5f30bde087c073867b00820b0402480ed08ae0b8c02e83dd197a01bc0368259001a16e43ae893727e65374146877322410cde1a280e680bb039c2f785f30bce0d14073869d0582012402080ed043e17cc02e83c5066e115c17185e7100e0f7412c85eb00190cde10f85f301da0b0407384d1040205041ee918f099a003418cc7db051903b602080e70cf617bc2f985e7058203b41c2846114ea0d641888571063201244d28179262207f461b431981ce0cdcad48319131d15c62a4857086b30b042308a750082) (q (ReplayFast.packedGroup 6 0x17ae36e88528207040c3e945df89a2214a2e9c61f081916be20d853a8b53063c2cb459d813e063c0fc90f28b2f0f0c08581f48a1702740df43d18c560f44285894c8adf11f41d192e282cf127c014841b27f103d61b68185073a0e4416181670ade05f40ad80f48ae30bbc1ce817c8ab30474984412d846a04b423e83a30f010f9e9c283e682430484b7940a9824202a22abc121251d135609084d48a6f048499444ab824212aa052c1210149136609084d8823f048408f43d38242431a109c1210425083609083d2837b048410640cb837a032a25bc4b70195133e26780ca81430284065409f813e032a071c0e30195132626480ca898f131c06544b18962032a25ec4bd019512ee25d80ca827b04f406541438286032a268c4d1019504ee09d80ca828b051406541418282032a04ac0950195043e08780ca8217042c06542018402032a045c08b019504ce09980ca82130424065410d821a032a081c1030195036e06d80ca81c3038406540898112032a0fcc1f90195024e04980ca820b0414065406b8a6e01aa297c52f1c4512662cd8498807f1dec01f454b8bee192a292c73f27b913f6189897688531d84214434b820e0d2a26dc5a72645082e38f820a899b164c97e43d78be60f5a265c5251b390f861c883e0881f00442074425941e13f2054c425015112ae21284da880f1094203440d884a103208cc4ab023112d625a81188883110408c4443888604621fdc3fb02310ff61fe8118896f12dc08c443b8876046221ac4350231130e33281188143028408c409b81360462259c65902310ffe1ff8118894b195408c443d887a0462227c44f0231126e32f81188893112408c443988720462226c44d023110fe21f81188897112c08c408f811e046204cc099023112362a581188837106c08c44198832046223ec5570231118600987cc88b317bc35b4457805e21b221bc3750fed10a60cd87ae88431dec3df441784461d32204c1d51816515a1f7c41d2b79021e043804087bb40247e88fbf057a3d121e0d40f0e263c5a1dbc81900510ed68d284bb04190ec629491ce875f248c00643a38cd604621c7c119099a032a1c2c3af2e8607fa1acc4cb02310d463788040813b027406543458f0e1e244768040866f1e8c02043198ab6067a168c68911790b0e1c9804085333cd4ac68f5884bb1ccc0ff849c8437086c7e641e7a3261cfc12e805303ce4e8443541e7a326014c31194fd2aae09748968221065e079c3dc84030caa165a0f3d12d04ba188c11081e684bb464c896854b00a6188ca7e82210e7e100c3c04259846601dc0a3421b9d5a04a478e42078436081c023899712dd086eb7b92412a0e152c358821a840f541c3119193225a152c103821b8d421cfc4024207a25a011c31194fd2326541c39f854b0f721e544024165807a05920f1c2cd017d068e0f181a283f73354155800c83cf19541d841e5986e241a0ecc219055106b68678f030852432a0d1c1e503ce0d32083c221044a1a0207ac2eb04ba0032051c3b310a501060518041170e03d4ba98aea808303d457580a3008222240838b7f098a132c3ff94db05321024a3f8ffa820f22240838b3f0346223455541a39112041c1038b3e81eb041c07a9497170d03d607a80a3111227441d988651555041e0d18aeb01460104444933f170e06b45bf8a8b16f2041c555819314f2215a083c8890082028c0d18aeb267e2e1c0d68b7f27aa164c5b48a8b16f23024479884303060e4428a8107144a10dc00641ad91be480414c41a3808222241de8ca0820f028c02088892a821ffc5bf90df0cce0962051c0410346032c0d68b3f01465b7457540a3835a2cfc0d180cb01462dc45c18107170e1b1c02088892b9624a40ec800d05d65b8c1bb8aab03264994425811883b3028c5b88b83020e2e1c44480410346032c0d68b3f2a82201c6b99059155506b60d180cb01462dc45c18107170e222424d91cd03b22bac10d8b7f098e2da4b1d81ac83b3041c5c18b8711120e940518b710936256445392ad001a068c06589d10f1a0e4428a85d31556107c2b18b7f035b133408c41a3820e2e1c0518b711706010444489d12e5a2bac0d18b3f14864a14555836b06ce003428a855b022d068e0518b71170622240838b872e5a2bac177804107420ef47e241079112068c5758b83020e032c1778041142a2cfc0118b7f11120f0402089d11b7a0e740be8aab031e026487941a381462dc408380cb1112008c1a88b7e820f008c5bf810715d6068c59f943f0435068e051802316fe041c57583bf008222241cf88651a8e2aac0c9855b261e2e346e9968c820f010408396dd167d041e444839d11120f0408384c316d1041e44483c100462dfc5c180412b9223fc45392ad001a028439440a38146032c083802316fe01044448f6915d606b459f83bf1941041e05180cb0976041c59f8b870146032c5bf92c312ae47f40fd4107970e028c0658041111230b4575876109762dfc4038813151646745bc40a39706222417780a316fe041c0d182c303b22aaa161c041185a2bac44482ef13a2060c6dd881306ee0a36006825f84ae08d4024840104be192a0ecc889020e2e1c0208b8305de028c5bf81a3185a2bac0208555095a2da40c988891812235c4098a79235a2de40ad84f70159068e5c3888913a22cfca4b8aeb0f1a) (ReplayFast.packedGroup 6 0x1c3c1508e46800b00ec03680b90272267401d863500da185c11182fd04da02e45e780ef069e0a1c00283572c36249c4c380a681df288c07780050706351a09cd61b0c6a01145e782230572281c16582b3102210da077d61b124e18d45e7861704460c0c180834f06a604e4163843d22dd02e607780b9059a0b5c6d7828f1d3a0e0c75240b98076051c36a806d04da0ae453b80ef045a1bbc389826b1f7e40247a28ffb0ce602e430386bf0d2109ae1c98e790dde0f72116c26d1836185c53b804b019a18d442982c705da0bac23e84b7071e036c071822d00821cc441a91a9020108b6493822304da323c135877104f503be01d806d0c2e18d41368d3d1a7608b413f8f3d028e29dc15c86d51f963ed47e38673016e181c0778bc310f620541448691294a1bbc1aa82c708fa3e2a144c03b0f463f443b98fce84ff00ec31a826d059a03bca72422d80da00ec31a826d179e586c07782b9140e0b2c21b8fc5060608b2077cfb5294a0e0c1a78fc480db01b4136803b1f3e3f0c1448e9f0c6a2674077406d807601b40738611058209b431a8223133a1c3c42982c705da12dc23e80db01c2503c3b88c6704d609ee2938d9084d731841478d4280db00ec31a826d059a01b40a380ef850a1132036c06d0782267401d406d90a60bb4165822301c21b9416780c100760b3442982eb04f61784309861500da22640ce82cf059659e4422822b02a2215c43885052ad203bc43083ad117501b601d80e104f61784165826d0c6a458461f826b003201b4188940f007609b43b88779045a352213dc223056a0b3c165826d00760b3431a82fd058e13a42f1847d04f630fc6338f8a84f718d444c83070a96253c42b422d870208b2134c219046507ce1a8885282e31bc44294069897a214a01dc26d230209ec0348fc91f860a5474f80450076018c13f8a77204a3c4c15d8fb5016a05c41348fcd0cea0ac443c88292c023d9c19781f282e301142e189a1294901a61368069230205c4148828f1d5201148128a771e320aec7de827b00760af47b8832f050d0af605a9601070620847f782ff05b230ac7ff417184da46040348a7704f608847f18f1502e2011401d8063057640941b782bd0dea3f9c31d82690cf20e1c2e142bd90a60af417b436f9f7202d4136887f104658041438b491ed50af6388954084f70af49e28fe304f63eaa15ecfc920d63f0a01dd18104da018c02280a50152065401d82bd00d20bb44298045032a1a74110836f134224441d98a23092a478a15ed181008a09b403180a50152065401d8fb5057a0e0c7e2436f8c3a201215ec26d008a018c05280a91f6a3f2411082d705b23cf47e6862910e621d4221843b121e22bc7e38601057a0afc8128f1300720fd423386490dde3f44b52802913d213643fa802300820c7e1c9897e857b3f347e486291f9630bc1bc403b84da460415d80691f920b2c02280631f8a00ec0c9818d059a0dea01dc1c3169200ea13fc0691f923f0c13f8fa9057a30bc0348fc91f860a5474f827f1f52460415e81411e263f2c7e6867110a61324a9e85031f8d0af616c82cf06dd01a68c0826d063e01a4148827b0dee05c47d583cd09de0b6c16c82cf1e82328415e8fb889df214c7f38141099219c478a953d0a063f821e6d18104da01a41488171008a09ec7d580631a86351418f86f70bfe02940548195079a17742f486270c7618fc7f38193031a331444780b11f7230ac43a83f7921e19221e6c26d00d20a448c0817104f63eac0318045014a02a40ca826b0326070c48892e280d30c7c8c083751fc60f3c14782771d523eb4031804500d209ac1e680a50152064c0ca81c3122240041918515065e05a47eb802907120acc7de43cd9fc60f3c1e682d9059e3fbc1c18fbc879b30bc7ff83cd10a501a6022863b185e3ffc4298069079b04ec0a084c91e863c64a9e81591fed01a631d8fff0ce230bc42986270bd217740318d4f1aa20294054844308960d6425a8ff70c7e181c0c9818f031a06cc662888f1ee202c41198fbd007a30ac05e887510f63d0c17288af102a227c034839b07ee1a4436786cd09de03dca4f8ae686f317fc324431f9fca0a447fe428794460b5c0f9826507120a1a0f9c1f3294a0de4542828f063d0de65e7956305220c7e1c48fb883e7288ca5282d7050e18d40f98fd6850f0b2c7db8f3f05b23f6443982ff10fa3f047e983cf06f23f5c0068fc1051e0a0c7508fa10c2e2674119844d0e1e0b1a116c2cd045a3f5c01d82cb1fa908b6143822d00190a1e31a899d089a0a1430b90230e260b1a142c2c90ad21844163422d9f823a840a3828505723e8201dc3811f8200ec12b800d03e70a447e9403b87023f041cd8a23059e3f6437a8853059a088c01d800d05260a1c7508fa1008a30fc1e6863d12f607cc9668040807700ec14e82b9043100ee7e08fa10c0600ec42e887f07963f4c1bc82cf1fb100ee13690d9045a00ec189831f2c6507ce1c9891512f20ea43ee81f310ed130e26188528ccb056c39589228b5f06742d742158102546c32388f725ae211cb0682148cbf1d8429d40a18746095c05082aa8cbb042c6a645978216165c1e188dc8cb3018c054465587f64eaa329c54314560fb439584330c861a5a325d193284a452a315c4c7205d17e63d5804088a7114c42945f5899e214a2f9c55b25c9))))) (q (q (q (ReplayFast.packedGroup 6 0x4494008861f0e7e1032182c01506461cfc1828014864700548c1814b002a24e43b9873d06d249fc4298721056e169c35a81ff11a612ac071848f08ba0df41808233039230bc0a2800b061a4f9a0e4c63b05a60722180c6b501c60b2200cc015056e006217cc70b094e12aa00cc6b50eee1dd439f873d0ab6449400c8011081a136c0718121041a017200ac5a70d6a07fc3378027061e0c2c00c80110a2a005423e82f903c213942ad8909108a038c1248121091500560ff866f061e05542d386b510c615f4185814b244e398c15b80150196046426088530ec214ec21c852f0d2e083461740158b4e1ad4013920903fe19bc187815500220064431857d0616052c15b82f903c2103400a876b0c7e242429d80e30c720c0412482b9055604848de91ad010a0b8a180c2a9054e02a217cc51500220064180861705f10c0628a83010472188c006890901c602a403f83071dfe0cac74b43078c8e05c2180c6b512da189215bc6b5060207fc21284bf056e0c1630f840d0022449215bc5a70d6a0adc3fa820f09b60e1490142b78b6a169c182845d0f2a0ada182c4bf098e169c35a81ff0aa61fd41be820f09b6181489280e5001a006413280a91d750c063fa87b285b71e7442b42d780962fa215ec15f2a8d09be04c826e854345343908962851708d402489230e6e1af41ed8bb88513007402042878ffe214a141c0e109bd09fe12082fd0aa6116213ec4b910a5059e8d280408123127c873834d0122059a13dc7f5128109de0c781fd13f643cc0b7826f811e00a2135c5dd0bc2261a010c02100262fa40d2426985660ad4014838705fa0c1419d422d89d616042c28447005108763878635058d086e11780288253064404490f281bb5a94014816f012606fa064d5690dce1da41df81930f221cec1458f8906c6090442740778e8219bc43191210f2a090400a880480d715d49e040598f5a08ca00fc2b312b9001e31c8a48800701ac002800704d2007c10d800300ee3f2c7d486ef281a1c4c02c8fc880ef001437781291e363c3c89b95410e2609aa035c22d00070874429940d00d60aec001406b800a0034003801f0436214c13b8fcb043a08e4617806b281a06941d187730cae14dc7e78651066d01ae42980dd003e086c10e8005001a001c0a385b5281a469400182bb185e09dc11a823707461dcc3b886571a7636dc6df8c2700fa01ac29d91870f460c8c03b818d1591000e00f821b04d200140068007019204a4177826f1e223c3c1d187730006309c03e8f1f11220c8c1bf4279a30e047a13bc1290de63c6a064c005019109ae02c8f18845b1c44a0640dd800a0034134940d0ef20aaa064cfb51f5244cc789401f84d20874002800d028e069406e861d046a08dc15d82dd1aea0b7400f40678e0a187424081e72a4d007e511801f070634e200fc4a700ce032400f822c8193052c38284a7061e00a439380c5019211a42c695270b421362033c01900ce46e418440dd81ba051a134c14705b650340a38005001a087414f8007043609a4166871110a609bc7da814705ae09aa139c481081509be09486f51e31094e34d871510a508760a382c1059a0014152800c800f00140068007054a051c002800d0bf6001e13b82731cf609dc15d8e9d016a087411b8235000a0a7c74d826f043618b433a8c2b10ea203c129883f000e0d0487e82791d4e0c2c38b8721120a182c7574279890240ba137c26f028d09de7588eab04663a7c0a3827705aa1c4c10d86f310a509de1198219055509ce7548e9f05763a7475881470e22214c37a821b04df0b74135c3831ae908b6a4e811e844718bc16341c3813e4c3a09cc3a3001904ce333800c81df087c42d40b991ce1be2055c00d000b02ac00280b904f20a3c7d540b9815600147d4827d1f8502ae077803b04da04cc42981c3017202ac07382330c2e05045e6813905da018469d92e91fa102ae13680ab14ee08b4002827b1f5502e60028b92815700ec30881c3026603bc13682c12c36011449382231a7602ac05c83d3058e02a42ad806128d502ae111803b0c22070c22680ef1f6a3c4c05a8d3b038604cc136803b058e04e431780ab1f9a19347b342238076070c07782c1194604cc42982ed038603bc002813b05c502ae01d80ef0582586c4938045015606cca3541c3800a070a099c0050266070e74f8e9b04ee3a8a099c26d01de001401d82230e1a1c1c11981331cda0b8a099c03b01de09b4386893f114608cc1ba8707000a0b8c65e813300aa02a40c68169089e070a077c005007603bc13582b9028e09bc74f82bb1d560b5475686f310a61c4c758426f81de00ec002826b0572051c1378fa905763ebc16a8fb10de6214c3898fb284df09f413c8fc284d709bc135827304f23e7a135c0052e063ea2077c0ef04d609ee116929b1f4509c60608be884d703bc11680051f5508b6002822d1f520a0c7ce422d84ee09c47cf40ef800a04e40778d331a7609dc6a14223800a394209cc00500761de472840ef8076586c4938045000a02e405580ef235a0cbc9cb40ef807609b4022961b0c2e249c05c80ab014e03bc16385e928d606cc188833b0ee6399a077c03b0e26399a055c03b04da02ac8d787610ee2399a05cc44d0075029e0b4818d038501b68d780aa800b00ec03680b92c3601145e786170272001439d899d0466) (q (ReplayFast.packedGroup 6 0xbfc41288af101e217c05987010c2218bc01b8ec70582496c1588ee10baa175c01c83f5058e09b414f8bb31d7d00de3088701006e549a05cc70110a618443448ecb1d021b04233952704163a2c107882510be02e401bc23b1d6e00dc3c98ee90f5a3baa05ccecb1d02119c107882105fe02cc3218c7718f63b1c160925b05620e2c1c68ee10cee11b405c420b85aa0b0416e820a841f05ac8b48ee1005640ba105cedf057607061c18ec683730e0c16c8ede83671c4c7754197801a0834176817b86b2214a0b5c03922d105660d88c3282ab19c4281414d8fe242fc85390c121763ccc7ab83cf02b1052e403847d0f9503663bc877128d616fa048c09120bd035637a885280b3089c112805901230e0c1c0905680b3089c112905e807f15442a4840c8033215c00ac6b5002a006401f851500b20034378885301220ae4488932510d60ee43b981970bd902963fa83b881230c040488059001a145401f8019002a0da439f894f0e7a05ec05289390696160c2be875f01aa05ec2ad8c4b183e3ad48789397031e053424a81b312f2047ca6e829881ab10740dd8cb0814b0da442982ed0ee6029408c8307123902960528ab1059e09d2052c39112fd024600a81b90a29016602c87f30121016601f873d002a253c39f80590a2a0d2c1ec817b0371024601f873f00b2145400a85a70f521dcc3fa81b902f6024407180e509ce585c156926b09561d5a048c6b50591016628a803f003200542d386b503fe0ae4310833b046e016406584c910a6024439f840d091e507c1dc857b08ba1dd43b9837d05560b3c130863f0bda0534014409180b2032c11b803f0c42006415c809d028a0a7428a803f002a169c35a81ff0e7e10340bd941f07721db406c816b0295016611b8019057200fc00a85a70d6a0294247941f0772116c02c873f0de21fd425587570391016635a80190572169c052848f08ba0ee401f81ff012203540ca805906f9035635a80190572169c052848f08b60ee437887f50955024604885cf0005029611b8019057200fc31086b5014a0354915840c81ab12fc21f8443012203549f6821281ab505c0e0818d04b1029623b801905720cec01f85a709f60a6c8b1817b097e10fc221814d029e05543d4858d0b76084c879404f832a153c206403f803200fc02782b910d62422027c0150ecd00fe35a87b30fea07fc3378019002a145402789830196218c3ca82b90472242401f844301230834001404f8a2a1ad443187951cc607fc337804f01c6242416489690c4610341ed803f0a4a0e44290404f8a2a00544c185a70d6a01ac06a823900320ae4484840d03fe19bc0f088630f2a283c10540198b4e07fc3408019009e19bc4318795014a08e404886830de207fc0f0820b8956100c1ed879a814b169c35a8681009e01ac06a8019002a0924b0c886b0d5e038c28a800d060e02941768170814b422418e9064809f1ad449d804f0d0218840528019046e103404880150b4e1ad40ff81550f521dcc3fa87f30eda12ac429845b091e145406f81c90d3211143f584eb24d611e427385ec839314540ff817b041a052c0b5819d04ae11920aac1ff12721e54302404f8122154c3ba855b041a013a052c54d0149052e7e9831b1ed5029635a873f2912120c11940918d6a038c11940198caa006202cc4190966114200cc47d0b4e1ad456780190d02005425f80cb023213040488911014a24e42d386b503fe25840a5837d2baa016424194dd02f64d440a787570a5e11420a5c0190d02005425f80cb023213040488911014a24e42d386b512c21064119848308a21d5c0bd40a583fe1e543c8820b0c09024634086b503fe024200cc4c10232032c34080150d6a07fc00c80918cde398c431806b0f2a024411c882e812314542d386b50d020354429800d04920bb42ee86ed072225fc3349052803312fc06580190f52130442981190d0200542d386b503fe0da4052837d2baa17643608e3b0466037c28a8c5505de246c36c85110e62164486f93d5127a23cc43b80f32b460e6c04840a58ee61a0420c80a500a6011422840a58ee61db426080cb0d02005471d851506d2214c35a81ff18aa17b411982ef0c76037c19280d90eae148200cc6810b4e1ad40ff89390f661ed43ca80d50c0a38ea00ac015014a44940aa89390f2a169c10780190d6a07fc0a587610be21064a96414b803211f2052c01908fa00543d4801901960adc05283230a2a1cfc8bc832e814b005405281552249029635a85a7014a123c22e857b0b02005400c81ff029610641be414b8e4214ec3b0830a814b0adc052801500320ff421a84430eda052c390890b03fe1aac2d386b5004e58542f986850a29029600a8337014a0c141a740a5866e0cec00a86210032032c39086b503fe15ec23b845d05fa1064119876d0ee6072429d84510c821d8c1868045053a02921a7c33b002a1ea400c80cb056e169c35a80d5091e163471d8441088616ec35a823305560b341a0c213028d0cee2d386b50b0200bc2474337802a1ea400c80cb056e1454191873f0b1e0cbe197814b1b650cbe2dd85330426478c64589851a010c8e07280df03fe16142bf81572a521fac3b085ae8033005400c830582ae449200cc019002a0adc35a81ff060a160c3ca87910416585489281550646136c07186f1095641241be4323802a) (ReplayFast.packedGroup 6 0xb4423840c18e8e174a037c6ef001625b40b2861b0c2a0b24073804d01822fa403781e7828205fe15482cf185d0596205804d0d5103ee16782a880df050c164861b0d51014e48389150ac61442005c00b00a6215a036c77d2312201a029c01503cd013e25a8852806f1bac288400b8016464c3a3803724f24e0c7a381730c46014c205848d0442013c109809f27ce206407d8191094a00a413480db020a091a027c00b232600dc0b9862300a6102c246818f2a7a071201bc00b00a6079c11a8221001a010401b804f120e246c2a2802f085201b43a9875d12f20d74288406d8016464c3a380530c46102c24684410f01013e00581e7058500de01b800b0c46014c205838e806f002c8c9823502fe1ffc429802303ce01040068037007e013c671883506ee2a82027c00d0c46014c205804f015a1cc2027c62300a6102c1bb80ad154500fe2888377155900de1768dc6805f0844002400b801612fc00584c50c46014c01f804f046a249c017840d00de0b1c318827b02fe1d1c036800d0082131c03f803680df002c2628853009e08d4006864700de0bb41e9957480df131c005c04f02ca040c108810b263e013c081800b0eba01ba0e9c393120d01be02781030422059407185a300a600bc0278235124e07ec0368103042200340b28221093e1aac10581a300de335426481d28417014c02781030422088424f9369001507ee0b280ca83a7014c017881e820708d40554017802e040a0e0c91106624d0a0b2c2350156013c10640d981620032027c04f01b2110a0acc42f0a1210ca05cc7a32111013e027862300a602e425f40c580461442027c0d90c46014c0278235018a24440df81c5031e084c06540c5818a162c06c81590a7205920dcc101072606ce36c891510ee143c9dd416588820b120b1c807058a12941af415987f60fac09c862300a6013c493802f044219bc1eb845700ed04e6b5b8138818b120c06c83fb08fe188c029804f046a00bc1f580c5032207140ad891110c604e60208101072633bc36c40c5924e088440c802908be163406281d30682032a06cc62300a602e206ac41b076d02e6b9b840c816b178c8d740b1841a001202dc5e30a75012e42986df12fe0bac1bb934b07a215045bd40378902173ca30402b9dae3b4a004cecb009600dc77380091dca1bcc0d9885280133bac1078ecb00961c3c429802b05da00242448537027100260048ecb00963bac0158c7d18f23a0461381251d1603640f481588013012c7758e9500b6119c24484811d023b843b98ee90656121430584f30012059202dc05b1d2a3b2c02580371dce1c3c4298eeb00560bb429b84411dc202c475b823b057e3b1c74080b5185621d44579031041502c6118820a80cf54ec1cc404b9dc63b2c01584a30162012c42982bb0dea3b1c15f8ee71dd63a046138067024a02d42e78ee11d16180425382f909b2119c92140b189463b8c058805b007b3b2c1368ee50dee214c2ff8eeb0e163b9c314803d098202e449283f7122d02e63148ee50bfe1bdc3d18ee90c922434481832d01723b6c198886b24061b4205cc9111d2a0c6c1c485151d8e08fc3a382b90c961b4201ecee51d961bdc4298eeb0e163b9c338862900560ba413685ff007a135424886cf1242240c3488ee50f463ba44888e950f42240c19686711dd61f9c47488c912361444475951d14561d5447986d911de1d1c18d8514807b3b9433884670d26244c48b8919120220ec44e86cd00320c4c120823f07321e8c77487471222268420688e91192246c74a8edb1dc2176c01e816307021c6cb3b40b19d963b8c77286f710a617fc251800d046a145405883971dd61c2c77380d5124902c67658ee31dca1bdc251800d047208dc429802b00b63bac3858ee7017206e426a840b106a124436882b917d23b1c05890e8837319c42ff86f708ce1a4c06ac917121e221a05ccee51dce3b2c37b8c5311e22214179405b841e3baa025c7111dd500ae0158ec700963b9415d84a300b63a040158ec700963b9415d8eb71dd61dcc774860d06522f1c745813d1d45012e765804b10a61bcc37b8ee7006e3b8a025ceeb0e26016c74080b9000220ac40a802b1d8e012c15d8ee51dd63b2c77185ff065a1c2c77340b980563b1c02582bb00b6119c368862300a6102c267404b80b60b2438784a2805700ac01b81fb037200ae773805b1d960abc74082c1046602d430e8c2b10f220a40678001005600e42338ee124b6102c77184cf01a900de3848853009600dc76582ed001a0a9416c82cf03823b7a01bc05b006d012e01b804b00b7050c751404b9d961c2442982ed001a0a7c01b82bf1dca0ae43848853009602e436a805b1dc1083e2e78ea2817b14dc1d1405b9d7e3b2c17782ed1d8e3bac5f48835016202f42358bc31d160b7c43a805b0f9e203c751824f0a22173c3d8891a81731c2442980371d96122477280e31dd60bb400680b9046a005402087a304171dcc77440b990821f1201bcecb1d0200dc77282330592185c317870905aa3a2c09280b305a63b7c1e580b9041e496c4148ee1110649748a8826d058d02e6092846701960004163882904da220c8a84037806e082c745403781721c0433c86111d963a043178125000220a44418037019612c4163929504da3bac8a887cf07963b7a01bcecb1d0202e409280011042))) (q (ReplayFast.packedGroup 6 0x22b418f8d5681fb020c2748001097e004c2e78d95008614a429585b5037603fc33f957f06721dcc07e863b077503fe00d822512ba02a207ec5290a561904a5d865880271a8c35a84bf00020f4c00980fd09d219fc12d8401012903f63518001097e004c2f180fd07a617342e785b502fe004402180450f8a008c15393d31ad20b2c650852081fb12fc00083d300260a8c3e282b303cd020e00085b5097e167c018848f0b0203f404180ff0b9e155422e87f5021104a68d780a88213071c2f191af0152010c0228bfd10ad03fe2628083097e03f42aa859f0062123c22e85810b6a0ee4aa381b7036a5c9c39c80cb0f060932041c083059103f625f800107a603f44b5801481fb12fc00080d107a5004e00d80130241038e27483db254d032ea3582c680bb14ac02e40b7898a12b42e786ed04a501762988db28003042400080b6803f1cc448d84232a39000600f800101c6011e3ae80d10d66215c11a895d082e0eea016c0470551000626484c7100e038c016801f10a612c406584671fa2400c79086f50002402c0188935104a0174376880f0276096c7a2823d1f65034610f82c8816f0034016801f007502562b6855e805b025406584c910a600b4323800d010708d400c402d812a00c40a181a50992131c25880cb005a0aec98e8083016e215c0208853048208d400682eb02021cc4a8d859511e623dc88e92d719ae241c0fc887727aa4f6c28883e7122902de01881430209020e04a802d0576119c065801f0286051409e803102563cb47688f4f210200040598825082a20ec276810500821e8c844926720e2419418a83170a2a0cd47c1402d88ce032c26484c7003e050c42982330d121ad40168033acbe0402016c143046600c409e8145005a3d8c7468f0b1e963d6c44a8033225e0e0c74787cf1ead00b6020814304661a24018813d028a02dc79b8ef7000200b41c98825104223a440e8082816f01040a182330d12051442980ff1e4e3a1479d80b7084e015c019889501a204a44398879106203f40eb821103425bec1478f3082533cec79c86f90f9e24c479991fd0796547448d40d1816e0bfc41680d081ff0f8c0a182330d1204f40a2800100722094410881d05fe020c7808ec9112a21cc77e87cf0e91020e41680b310a6015c07e81d70422068404182eb1192246c404951b039a061c47988f9223a24b40ed86f9073623ea068c87301fe0ac433b8816812b007c0a284a28117422c8428f2f01a23b6200fc10901c624d40d284b10992032c020801f0c5e4a5409482c90f8a0a1430882b325be0b3c3b982a50d4a025404541298212010400f84c90196185c111823505b5042601880e3020b24243a08014803f038c49a81a5006212c426480cb098e007c98e82c90466185c159810506ca4d1c3ee81a907360f0c3b98bbb0f3a04041c989150a1e21dca5086d881bb04a406e41058c2e1e743218807020a040442b83930f461e94493823505061cc44bf90d5058e178c27a8e770eee18d431980f328d61aac0b2401f8c86132426384b101961a2400f81058f3a214c08083932a3a25fca16401f8c22038c49a81a50992032c26385b906ca04fc3b981050cae0f6c2af80db06be483423483c3077e055c610801f06110416308800d043a0b1c2f48105108a14548908ac1077e46f40174105801a0aec17082e3078602140848105027600bc06e8251037d04fe30880e3034a24d41b284c703521a7c34793170b1616ac31a86330cae0034017855b2a5a04fc0c8818d057608fc0fd802884331de4974420f805e00320fdc1052b11079e3b986a509fa010c28a81d9222e0fa20eccac30d49022e94a862f25be0b1c3b9808b0c323d4a0bfd1af024105b63c683d082cb0b9c17182b3033a0f120a0c11105660b9206dc36509a5030641a873126ae1442037c6792c55013619e833f0e4a0c3a018c00b0062110422184a2808f08641604031801603040238143028a04f44b682c1034a0b2430d80e1080e014402685690e220aa416583d5006205b44bc404d82860b24070805101b5011e005896d008e01bc29b84070d4e083a023c04700de0304109800b04620134202853709aa04747b482c91116225405f4047808e08c2060c00b0182050407080e682830304005804d0581036e164861b02ca48ac20340c181b60304429801101c2002c4b682c9041e40bc0f340c181b600440bf806f0dae103c3f280c1005e0eba06dc00b01b6013402381410ad207620a0c0db008e0134037800b12da051c29b810f0bf9036e11280db02fe002c070802912da07ec164840b205e05042f0861f0552098c188833c81b7003c070800b0462036c164423181c2083a0bfc05101c205fc107c00b12da07ea0bfc00b02fe1b540a084a282ff0144070800b0591038630d8272806340d479a8f5921863bd4059803080df002c037820f10a625b4103823103f60b2407380e10c56050c0bf423792e621da118c06f001625b410785a10c36102c2038011009a01442a4917f29f209144288514844f09ec00a420f80de002c262820509a207ee16480e7009a09c2037c06f10a61344262800b004207ec105c0490dae154c3ff86670f0507ee037885309a212e4262804100160fac006807f0ffe0e4c41a87310b3607ec46188c711964b5c9b3903d29ce21dc07985470e06241a0fdc45508e6) (q (ReplayFast.packedGroup 6 0x1db42dc84a31222480cb2986e1076d011601f8001006601b4058403f8002000c01980b10ab6214c176804109120dd4072848701be00b403f8119093610e4252803f008a201c1af84452daa006a022d08d0f46424201fc7730ede38046ff86ab04f2084c73c40338006122400084c5097e214c03f864705da55dc1138041005b00ac3b98ed88027004c020801504f6000c009804109120dd407280df000202c4016849f002a156c2148076805b22040024013800612241ba80df00620004233879d002600cc26084bf089a112c21d885301620bb413784eb031a00b48459085204219141f091e48067004c3e2804900061e74136848906ea039400083d30cb202a403080650776156c019885305da00fc2da84ad00464a5402287730ee25b5429d4045863e423a01fc00301ca037c00084ab2bd21bac169880720fe0d6c4bc40338cb61c4c07486d680330e4c00f401384da1e74009800309120dd40728001057200641e9865901520b8c0308065194600cc38581368067214c17686471be2421c8458df30172156c3b6853a8033000c15c879d09120dd407280df0002130425f844b0876214c05882ed04de13ac0c68019005b201c00dc5b9196900660c684eb04da423470087a30a76424490189a10ec21d740e083c50121004e001848906ea039423d848701be000402a80bb1cda49dc02f818d01522f3426084bf0232112c21d8853023e14ec0e8805d029618dc34d400380061acc164800304820062001c031020a010400d8013006200040d2802d0006051c1fc844d0e2600fc255877308b63da41f78bbb06be50740dc40038036004c01880010066000c257811d10a600fc7e882ef1236144469788768007000c0164033805a00cc001c01b002600040018005089a003425586ad018d00ce49a81a5003600043758003000a0034151885b0cae036a016c03300360004009802d000a003406886ad10a601144038fd120060bbc37a891b10ee402c0ef84a70e61011600d8001005a001400680030066017c0d28045008e047c159895d10ad011e02f800102321fbc09096a510ad011649a81a506ca006c000800300be0014006800f008a047c42d89930f36036a019c01b000a003406886ad003600040098005001a00c41fc8047007d00b60d2801b00260004019802d0f8a0b2435680590956010c6de8493009501667b4811d0097201c1fc40438132026c06c403390ae040c00dc0130062000410682130b76063c01984c10d5a38f416481a5126a010c389804b0bc6006c42b404b8d5a00c498e927e8087000410980310d5a08cc60384c1095e08341dc804100861f4416a87150c8601041c980d10bca007a021c233010a0b4c05f8715072601cc321801e8067000400982130062010c1dc8041009600cc1de839302021444a6f8914806700c402183b910ae010c01880590002004c109804b0772214c10680950956116c08e83ef0fa2301c344867f012e003417686470065025e08e90e7031e046c1508686812b00041068095001a1d5c4ae81e3123d0256000820d023202540ca80590c8624d43c140958002214c1768095123625fc4c08730812b00c41dc82c280971a3c1e18058808700640098001041a084c018803f1ed212ac0ca83c3031e16ec55d875d00861dec03681630872349c9f8853a8087004c000820d006200fc3ae82131ed212ac0ca83c3031e1cdc0d289351b020bf420c88b4807f0414403401b8ab600044b882c5046a0cd49f386e10151004e01880010026006c01f85cf077202fc02180bf10ae03bc472897928ed010e0d280ef0b9100fe00980030001006e01880a500021314429800d05da12fc03f8013095a167c018801b007e173c76c403f8082214c006864700fe008c2a985d11d52214c00682ed0c8e01fc3b982230ee247fc004803f1d5e1e241788931117e5834756804b079225fa00dc04100021314429800d05da12fc32384ad0046006c18f86fc8037155400084bf001a01fc00984c510a612b42cf85b50086006c64a95b32a8e06c4065401b8002131425f84ad002624a401185550082214c006864700fe173c987800927be3aa43b98eaf239a1e7c00d80838e62144442a8914808724a40118cd30be6010c2e781be8087003403f88532b66088c782800912fe006e1b583c9166e564c56d4013898a214c25684bf0b3e16d4000846700e6020c34486a30026006c00683d30c8e0bb42aa9547036e06d437f8739126222fc41b8159025e04c4059803901ae209440780230bc6551406588ad043a0b1c73b8e311b6a189c4bf836b04a9006e00980830d6a1a8c256859f0b6a06942a980e30bc6174400d83d90485006e2a981a5097e16d4000817f00860a2c42b40138b6a020c35a86a30b9a025400d8013016a025c2e78857034a5a943c2895c816b16d426286b50d46173400d85cf00821a2442984ad097e167c000800d0c8e0bb437f89291262473445f802301fa28a429f80ff0152484c36c8b391a3a2dea00dc01b016903fe8ec8761008604a207ec041137a1cc45b985e31a3a46bc59b895f0151025604186a30d6a12fc262800101fa011415d80ff12ba025207fc853001a02a432382ed197a088c6f840fd804613a4294852b0a5a020c00985cf0d6a010425684bf098a16d40008d95008606ec07f867f01fa09941b08333058a) (ReplayFast.packedGroup 6 0x8cc00585f510de094c0d682cf011603dc40582351a825884006402b80be051409e80e90053002c015401f828a03dc00f8849005202a4076824101f500a609e8145003e212407b802d028603640148095008100a607b814502860b2411a800d04660acc2f38849020601a405a82830062178c1338029072600040a482330bea20d446488e912361cc42cd85430b8e104c22a88f311ea23dc88e88cb118a4b5c9b78033007e0a04165826521ce24549ed8876807f11bc059842d00ae48a403c92fa806717d4095847108ea0bdc89f816a805b00c4015c00101ae010434485f500d2177c02c886f0726040441a87310a86171c2ca845511ea23142388475007202cc067882911060bdc67d8070803f03dc0238143034a036200cc5ef0bee03dc04a80410096003401f84c30c8601a402e801901b602040e940158a2221dc48d84631229004e3e7803680130ddc03d8008800708347ed8aa680030004009800c8003005442b800309120dd4015801f097e03940188001046a0c9c14589990aee53c439b812107bd00ae00a88570006122400a801f0056173c01183750aaa0a5c11a84bf051626640db802d016d00ae001801f0aaa122407280df014e08bc1ba8028803f00c400f83270055007e00a804107260004001801f042600cc0ad80150082039406f803103da246c36c892f2bc61cac28a82350aee08ac2ad821a803f00cc0ad801f0006005402080e501be00c4000806103da246c36c87512bc61cac28a82350aee08ac036802901fe0e8a030c01500821cb4019815b00c2271c3bd8e4313810186000801f05de00cc00180150082033407280df0062127c03085950b8a5abc47f80f3107204c4039806300521f4c0b4820c80c7018ca7840618006039406f849f046a000400f82ef0066005402080cd00622dd42cc8061005205e404680638ab6018c07fc11b0265018e1d1841b08a101860ad816903a208ac1068aa703de1cac2a080f309f100ce00a80410e720e541458514803f007c015c01510ad007e2298003000200ac10680e5002a018411a80ff008201cc0908063054e190c02e9541003d00ae11a87c5000612241ba80e5000200cc109802b011a068c02581f7077500ae11a80ff00560ab2019c2350f8a000c244837500c2039406f80010066045c083800301be03942448375011a5a940144117859a147c08f4107855a017473c403389261b9408b884d0596148c0468d8e802b000c2448015046a266408380330bd2096c20040cb8dde032a0a5c20b10a501b6377806c817b1bbc05e4147868a214a09fd2c910a504ee37782c6826f1bbc29b41338dde12aa094c6ef0bf904663778556821322ac42941058dde1362081c26b10a503fe260885281fb09fc42940ed81da214a07bc6d710a503be1e3885281d3520c42940e389fe214a06dc0e910a503664c3885281af081442940d591da214a063c6ef043102fe265885281771bbc4bf40b98fb2214a05ac7bb10a502a65da8852814b4aec42940978dde37ba04ac24b10a502469008852810b1bbc8b7407f8dde37aa03bc6ef1c8d01c66cd885280cf1bbc8884065a3ee214a030c4af10a5017e3f3885280bb1c4c42940598e22214a02ac70b10a5014e36d88528097199c42940478c9e214a022c6a710a500fe32d8852806f1bbc403402d8006010401584ad002604cc429800d0912121c06f80010046154c01b85d1005a4c4c01f82ef0e62144447e823703b900fe2a985b51bfe42343d18dbf0ede09e47a883930e6203dc47e402d8c8606f4a63802d00fa241c55686df15360bbc3ac81af271d00b60168f0305de1e840298730806f00ac2a9800300260034244837501ca037c01885cf0ee62eec01b81d9046a0d1c28a4037a1e608bc3ea402b802604cc001800d09120dd4072847b01be00c400084ab0b6e00ac03e80370cc2195c01f8773100e1de45dd835f0dd60bd42758db302ae053c38e8153038a072201fc853000200fc1069687120d00fe0018013001a12241ba80e501be046c2ad80291032215a01bc003002600342448375006d00ae0098133000212ac001800d09120dd424380310056010401bc015046a012432b8033802a08d400184890062137430786508057214c32183750f3a00b4177891b0b2a17042a188f311ee473496b84310a2e198432b802b0ee6201c3bc91ff06be3da4a0e81b28057214c78186f30f423c143e080368027000c244800108ce004c015879d002a0c4c02280330dde1304389807f1e0600fc76c4033802600ac0228015124e00040018033016212241ba80e510a60bb4023807f095631c476c855b0ee220643f587ef0322206c0384047802600ac022800309120dd400a8741094a126c3284045802a000401980b10062011442980470c8e065422885350e820b12023c001000600cc058848906ea039406f80312aee065406a8450808b0054189879d0006122400084670dde130403f83071da23bec01fc2e900ce1a52015c0010006004c01980b109120dd407280df008200fc25784c100fe0114321813700560a44004402b8ab609b41ba8c7318e200ac3b684a319aa480c40d83b6808b01fc00f82e91db21c4c768403f8002214c1768003006602c4136848906ea039406f803108ce156c01f8045008e56cc76c908b257e4214228834322c240fa023c55b100e)))) (q (q (ReplayFast.packedGroup 6 0x3bc2808514803b39fc1ce8111009a012c0698abb0a29004e07b83910082007428a400980120104009801901ee012c027937f0059013eba08029032615542da80a7009200741c287f50a2a02b400681d52146032c1b88e3080270064020800900964e04009403d8722032428a401381b200b44be802900260134345922a802725f401483a101b2034c45985148013004c020811f020a00c49d5804d0032002401e8515040603da01ec1ff2756013423e812700ba02bc00683a3033e1144971872b009e531c01e404f80e6471c28d83a1009d02be1bb807b01ee02bc28a400988fa1d04971856f089a0024006401380320104ba188008023004c008408381060042065c0cb002104aead980108183597c008400180220004060406d80da004205ec011000202f2094cc0d0021048609d8010823f000409b8010823700440008128823300440008118820b00440008104804300040104087810e004208bc215002104462b8801081eb03d400841098002081a083c41f0021040e114801082030c840084035806a004207fc51d0021034e069801081fb000410440fb85e2004207bc00116c903be0009622818f031c00840eda82a0042075cdc5002103a637f801081cf466c00840e5ab72004205dc0bb0021038e82c801081bf259c00840db800245f206cc0011371035e66c801081ab456400840bf9e4a004205cccd7002102de6718010816b58ec00840b1a666004204bc0110002025a054ce330021029eb968010814b159400840a393da004204ad35700210216042801081234ab4008408dab960042045d3bf002101fe008800100fd01de0008077002101e66bb801080cf019c0084071995a0042034d5110021019698d801080c71b1400840618d86004202fc2ed00210176177801080b30bac00840578d8e004202ac68d0021014e00091670021013e0008c48809b00045b1404b80022a82024c00116c1011e37c8010808b1bec00840438c8e004201fc001106900f60008bac806f1bf40084033806e0042016c00116d500a60008ae08033000459a4015a1461ccc252849c8023000400a8011003220d4288803d0e6200a448a803f028e05ec01688772786470a016c03f003200cc48381fd005900ce00880190a2200a448a92c312a6211c96b803d0e6200fc0bd841300661b2c36488e9119200542a3807d26f64dd4271815c805b00fc002802d001900fe0008019106a00442888029122a1fe448d403382e2000400880190a2200a448a8759106a00f43988455008205d43c4934d02f500a60008019007a1cc40088511106a005401f802910ee084c3fe817a805300040088019007a1cc4021803f002a20d448d95c911e600cc360820d09aa0ef40cd8171098638d495f86971ba601640a08029056a215c8c186bc8087000401f8019106a00540bd81fd0b9e241c03e81090cc6102436c403f8002006401e87310022144441a803f1a9a4ecc3c680f30396162c021817b01aa40f402088cd18ca0e5436c851501c6536a021c001003207b401f8561007a005426a8043261e005401f80b109ad00fe00080110032144441a887702e201042cd803f27aa246a01fc01902f600fc0488906807f000400a8019106a00f4398887726ce235442c801114f6144201ec00100220064288803f002a00f413e820d106a246c2c993d5185a21da01fc27d0032013c48d951b11e64734008802f0a2100f6027801904fa246ca8d88f3239a004428881ed0bd605c42ad803d031e047496183b1122a0ef4824819908c2215a01ec001003220d448d8593002214449ea88768067000428888350f1a59ea017d2c3122900b600080150042042411a814a8053000407382d70465004602f8001002a00840148065014a1a3c05c83c30a72162c2d5811103e20114081824101d204d45f4861300220132014c053262e04fc020802302020e4caec891525ee21da00ac01500330e4c0f94015800200640148835122a177c48d85ad0b2600b40d080690e62115400a8877005e14443ac810b03ca4b0c4bc878d0396254428394a6805f00b400c80150b5221da00ac5df005a00a40f680a303ae0052016c5df123600a448a81ed120e00b443b802f2872003405f8510805b00042ef891b120e15140148915106a006403485f529ae1cc447984550826232c8e684970d824b0c2cb851080571aec81e402983da00642ef81711236010401488770a1e00ac987809f0146546c288823701d623ca015c87702e2010448d81ed120e00bcafa800d017e25ca014c0190bbe246c2fa951b11e6232c0148c2d0e6100a600088352cca40f200fca2b0db100660158033003208040168029028a03dc00f80ef009217a4025854b001a25e41e288ce8067006411080f7003e17a42f780fc803300a400c801e805b00a400f802b003203dc00f84e9124e012c3ad85530e6e515c813402b803e00a4143801880530514251814501ee08d40068cd50bbe051409e80290286007c015802d00aa03dc11a800d0466002c2fa82cb00660c0c4bc814d0fe20a44149803c8067177c0a2813d0052050c015802d00aa08cc16580f7046a003411f82b3001617d4110804712f21fc4019803f1d063bcc0aa8eec808f098c0ce834d1c6a084201fc5f50fe20a4c79990c102aa42ea019c033052642741c090be80673b741c08ef0805b) (q (ReplayFast.packedGroup 6 0xbf43a18c6e802f001c0f686d907da13dc0ac88270c861e0c28a4015800e00543de801b122a263400c804100aa166c3c493eb12a2254c8e688c5128e211c3d380070e56166c02a8017002a21dc0c19215126615ac23a847107d631bc36c854109e612640d38123071d006e00b91a5002e01041ca8515006207ac00380410062005443b8017072a14540f681a10db2035c12f8731015a12ec03e83ed07a63a9a00cd1a5002f001c00a88772aba246a00ac007002a246c2a294d711e647343c6801701be1cc200bcc2d005d005600381a10f7a005425d8c2d122a25e43ac816726ba14844a889532206251c96b80210e5602b42a3803118de1b6427b83ed0cca03ac00640158f1a1cc400a8915000e11542d893b31a9a072c07980d5119a360c36c80b702cd005600387310f7a02ec1d58069071e001c1d5875900f21e343e48951118a059c004c00708aa166c04a81250251001e01f8017001200a408580290092006401e804b031e07e401a80d9002e010461b85790b0a162c02d804d11e64734961802d010a213404980310ab61d743ef93f3003611e40038014810b02242ad8abb28f5016e01e808500950126014803d0092012a026c0f721be0132024c1f90cb900f601e802d006a03dc00b804100525d6402d403d807a00d407b8107096e012201ec03501ee045c006803501ee00a4a63805a806b00d400b8166806b00a400b8009040100a6014803d000603dc04780350095023e00b806f8082057c8d24035807a03dc8fc885912b200d400c8023258600b201ac183007a03dc00181a1002e01041c29743076a003428a8049006a0e3a01ec03d10ca00a201ec06f002e010406c802900960064042804d151600f40164085802e0104280880080df005c03780410052280c73f804c80df00a45c5802c80db097c1e24017872600fa007c00f031e005a029c06f2282014a000c023071e02b402f800080bb3da4288405b81ea0062027c10f09510096011891a80431e2c1c9803f00aa50aa001c80100060e4c14440158042005424d84a50fd900860088450803b1eac28a4011990a10643a0873d04b9000e02e8003003a084c2dd820d031e00840088025036e013c02d869700da462408493ab01fa25e48ea405b85861d04400404f819241e46f280c6804b0074109820d0022021408f804f094a126c0828127031e16ec0128e310a761dbc1c98421008100960c785bb0ee61dc43bd853b0ae613a40f08f690065004602d8643009e0084006805b052a010c321801d041a156c1b8851503420dac0128213031e16ec001805d0132023c082803108765c9407e88f311fe473441c812f01e60d341e4809b0f02551496a874100220ec204dc7530ec21d745d38b4080b700741068021001a0dc428a81a106d60094109818f0b76000c02e805b00e6156c082811f006210ec226972501fa23fc47c8839125a04bc01b80e901e61b04344962b09520ec43c185750b0e4b5400d80330eda1ee202dc01d041a0084006855b06e214540d0836b004a084c0c785bb000601740e2881902de05cc07e88f9125a00dc3608105023e013c09381130762126cb15805a810b00742ad820c80774eac59c4021823e0074053820c803b047c0108195003a02ac3ab93de803b047c010803b0156065400e403b823e00840ca8105024e00c401d87570746114201dc03b000600340428019000600ec00680851352047c0108105024e5724479809b13d2032c1378003020a00ec04295c911e6026c47c892d223a047c0108195024e00c402e84510c8603a43448055008202a425480f32bd902a603587730f69026e36086eb0f8e2d02042c36b015100ee001811f0042065408281270b6e017401489952b9223fc4538839010a01cc3ab8099011e030c097800d019a03cc1168b9f00762b6a042c0030052572447f88a7023e00840ca8105024e00c42288085261e2b6a042c11f0746003401dc39d2b49008601d8031023e041402e80211fa202147b4811d072202f4019926d0a2a013c9d5828b013605e2042c003007602140258a932b9223cc88e80af240a2a6a057cca1077e25f455640858042000c08f805d0a8a436c47b88471f860dcc28a83a304be0a2c027948b1b9d00ee001800d007602141b580a90052434c5494085823e04140938003010a1bac05780e706ee4bd4079948b0952161ca0e40af953655a41614085800602145568d2f15250216001805d06ee4bd41f2818307422bb201dc003001a041402e8f69185a25e401d8a9b06ee0f9201dc003100604445564003800602bc042803b0019032eb5293fd02a229cc28a4085810a08343b08213077a46f4131818f0006271c082811f009e047404c834c810b084c057800d167604147b488031701000e057800d00ba021408f844d0892000c879941b031e060459d8ae706d636ea042c11f094a126c10989c7010a14a427482fd020a04740bb4085815e047c252849b042608340c785bb001a041421c8f69010a2e044018b3a8193185c30986a4815f02f4057820d023e029a057c05d023e013c039875719322a9c13680af1f8a2b9c60183c306da05b45c040af954e060c057872f1b7502be4718800809f047c02740a787461d5c027c1050062049c460401d8eae506a009c6890089002602080130012017400e802d074a05f402587b10722) (ReplayFast.packedGroup 6 0x2e00a80410b4a140428a93ab0e7e48ac005898300a2038401340038006000200ac39300010026ae480068003001c00f8009002a000428883bf004221dcb6f819b1ed207d401486c12b161cc2010c01f03ae00240008511002a07b400d8731283a16ac12f800d0012001200dc491020a046c05081c3041d00260008511004a001c004801b002a000428885bd04220834010898b0d8254dc0164021800e03cc086802b0e610026003801b0042057c48d80150ab60024ae488f725ae064c42b950b0db20fb4329807302710086003801500021444010805527020102010c0010a220054010801b003e246c0608043042d008602f8216803700042888023000e00840208055002a000428881ed1236572423e88f311ea23e446588c5128e24b400d82130422027c0c984b70e6213341f583bf1ba600bc208932b0d82159c2d5879906be126c3eb402f88fa1da42dc93e52a5a230424d8f88805b3da43984021800214443ef80010a221e449be801580021444011802d002a00840178077000214443ae83c310ae025c03f8241224100be003804100aa1cc422a891b0b2600bc483958f11ea23dc46292d708ea033401980b901a20032019c8f511f224b44a3801b800214443ae847d0066006c3c04033800e000428881ed0c86129424d80b106be1b0446c402f8ab6046c082809f03f24f7a016c01500024d542884029800e246c0008511119623cc86f94d70db2151473f89071e8e215a010c0150002017200fc00101890056000851100460052004c0010a2200249524011832a1d5c0084015923621dc48a80138856001a000c0070f7a1e34009891b0b26000443b82370a1e46d2000c0070026246c00b8731003e049c2db8593002a07b400089070f7a063c010891512f21d64a53853d0db2169439f93ab126e0ffc20140218002241c0c780131236005c398801f024e06542db85590b0a197a00fc0070026246c00b87310b26000448385c111e647349618915003e21dc616811f03f1007e00380131236164c2e088f3239a4b0c48a88f725ae23d48818543002a00044838ddb0a2e00c49d5855b00321b62009c7bd0002241c00f81fd046e143c47e802903b6146428680150f3a004c9ec891500421cc460488b7015a040c1c2800c8053001c00a879d0026007c000890711fa008439881fd0a1e1ef411b855503da1e3442c895922be1f0c48a8753070a10943fa95450efe003436c8e53015900860529444803f469400ac001120e1ef400a8033003e4734961891501e2302443b401f800e0004483801f0f7a0054019885701b61b64b5288d703da00840c789fb02b613dca1382768043001c0008907003e1ef400a803310ae036c36c88d70f1a21dc287915f01ae008200fc0070f7a005400089070ab600cc02080550b3607b43c681fd02be23f4287915f1812245449489450ec21e9c07d885700be0a3200ac0070082166c02a8001120e1e3400f801503fa23f4287915f181224544a2922d18090056003801f0002241c3c694db0db200544a2894b239a037c45492c300431cc448a80ad23a6476200ac0070082166c02a878d0029007e48d80070082166c00089072b921ec447a8915128e301400dc72b004100660038c6d271a4d4a00bc0070b26115403840158f4e1cac3be928d2d3a11348794013800201bc483401180621142000c007002a0684000820d123608442a294d711e623dc46591cd25ae005c009800d00321e3406f87311256162425b93bd00210066003801500020684106821112361514a6b88f3239a232c00b8013001a164c3de891525c21e3425b80828027001c48d859304da004c36093370f62245200bc00701e6043406a873080271ef4b6b84d712f1004602181148013001c395873f003d000600387bd002e02ec39880010a4614d4208932b119a251c00480070b42104499588cd220607b43fa84250db2004434487b3191e1cac8f885148023001c208932b119624a40238ccb0c860042004c0070082021c02a859b0f12345c3d34001802a173c00387bd002e02ec2a98731002a068400080f3027a03540de88d10f1a07a44aa87c101061d4ca63952d00260032000c007002e1cc43de81ed002a06840008019003606f43c694c701be020c461895511a2035429080090bf1006e00b8731002a080407188768033001c00a85cb002e1cc43de80bb0b6a068400680130b061e1c2c5806701be22dc419892901720e3c0cb807b008a00c4098846f219900060038553002e1cc400a81a10f7a1d7c14b800d00261e1c2c5952d01be22dc05c838f000212940de80412612250c2904013800e005c3988013071e019495c80b88027001c00a85cb002e1cc43de80bb0232017c3c6800101be010449480130f6d005e00a81a1002e173c2e584bb015a06f42a3807d023a006c254962b0b0e16242ac8915003200a4681800c80531d7c32b879a8033001c05681ed0f2e006402080530db201547c98f02803710740038015034206f429a807d0a8e006ca63800d07a604ac01881211df221a41f686d880372454208853503421ef4290937b233a138436c4017800e1b042a986e90dc607b400a85cf097602b425084a70a8e1e3400c86d909c2005c45b88b9239a440c9de8c6d101a1caca2b8914802f001c36c807d0342005c98188d7239a4ef200cce6b0062))) (q (q (ReplayFast.packedGroup 5 0x56c00d800d060e15740ac401b808e056c001850a8017004c573800300162b94023804d00de056c3958ae3027a00640068923004100660208031006a546c47b92d7006600b418380ed01ca021c84086c10d12104405484a88027010400184b70042004c5738abb0021004e001859c80232bb400b8ae2800b01040468003000a006c00989c716de156c0088b3b03562e0407f805d116e235c4948019013e02842f9800d005a00dc03486430d72244434b40198ab6104c00c800b16e900465b7804100222e0455d802080230ea403c805d0eb2228400880548027002447f88a711e6232c00f802900b2004c0338b73168201c4028801180be104400683a30021004e014803900262d0201cc46300ae2cda014c04100624eac697802900060024479911d006627544ec8b7316f6018c030806f013e17cc0ad8cef007e00f403e804500b61e3c0c3818901f100a600488f3119644740338b7300a21464022401f8082002447988cb0fbe004c5f8804127ea1b04944839b00662cdc02881cf2a31006e002808d03ae2a9c1088aa3001223cc88e801b27b62a6a002c08d012e01040188099275600146be8003096e011c026815b0e5600a40068923003e1452014c041000612dc026872b2a3623dc96b8033005a010c07280ed010e1a24360841100d6013a002c0410062000c25b93ab09222dd401a810f0052003401680051e9a050c0a28f2b1d9e00e40598075175100a60208003006212dc04c93ab16ea2e042ad809d014614540148b3b03261d84972933d0b1e2e5a014c18b1c6e4a8c01488db01060c7403b40a391ca468a04cc041157607fc18c4097811a2a9c04b80131535025e0209145011a2a9c6978aac811b010400185a1097602343fa82bc811b010404a802303ae2ab4551807900922a6c466974309e2440c28a808d15490256001838e807302cc91480cf00723b3a00ac01502cd001e09680068003045c000409387a20002048c3e50001010600a8040811f2194000408d8e32001a045c101000d0226aa08000810f182400340858e5e0002041c349000101fe0009063000d01f60008513000d01ee00380bf000101e605a800680ef31b400340739ef60002038d537000d01be051800680d35b8c00040678f8e0002032d4630001017e048800080bb0234000405babda000202cc39f00010156045800680a732840004051a656001a026ca2b000d012e6dd8000809301940034047a802001a022d1c1000100fe1f98006807b0fc4003403587da001a019c593000d00be1bb8000805b0164000402b87220002014c3670001009e1d08000804b0e9c00040219002000200fc7e9000d) (ReplayFast.packedGroup 4 0xd428a90bd2e860f12005c00501c600260208001000a001c011803113ae2bb49d58b7b00fe0072001c00309760002003c00f00030084002800b0082001c0008b3b030a021400a8b81002200343a0889305f644c2003c021000a010400488f7108e23d488188f3239a1514008800d000200543a0892302b601944bc809b0062001c01d4011800200544bc801700221e345c04001808200040cd95e5000600ac28a873b077a10a42d9828280230014017802d002a2e040018073012603fc04084b68003002c00a8001002200ac009800d0422271c28a806d00a5004e0028183002500465738001800a000c00a808f0022265425b802b00020a3428a4017800a00b40178090802b0104005875d0fbe47d41088088802700b4017804a80170684002c0410016000c00a84b71546004c55380051526005c9aa8aac802b01040058013154e001454980032a3623cc46591cd002a2ab40248aa3021a00c49d58aa50032009cb6b92c3001a1b0499b8a9a802b0104005800526aa2a4a009c00b000a2a4c007c00304020052005c0050006002c0af80148017000c009800b03f2006c4e3800f138e000c00f401b8082063c00181f90236006ca1780312756270400fc0dd0041002e020800b00262b9c018801b27562b9200dc0412a3623dc96b8035008e)) (q (ReplayFast.packedGroup 1 0xc00280070082000400480312756002c5728ae30116058403d85152e862b6a005c003000a0104000800700624eac3fa80090f7a00940058b6d00fe) (ReplayFast.packedGroup 0 0xc04a80008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42191 : (runProg 6 (evenMask 217) (s42191,get4 s42191 0) p42191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h29 h30 h64 h78 h87 h88 h92 h93 h104 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s42191 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3308 124),(R Z7390 u16 16),(R u1 Z4 1)⟩,⟨Z812,Z4268,Z812,Z812⟩,⟨Z1772,(R Z5480 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2525 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z161,Z3547,(R Z7668 u88 88),Z161⟩,⟨Z999,(R Z4808 u22 22),Z999,Z999⟩,⟨(R u104 Z1981 104),Z6000,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u113 Z2718 113),(R Z6721 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3765,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1283,(R (R Z5084 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2204,(R Z6172 u16 16),Z2204,Z2204⟩,⟨Z2867,(R Z6877 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z512,(R Z4064 u22 22),Z512,Z512⟩,⟨(R u30 (R u29 Z1467 29) 30),(R (R Z5186 u14 14) u78 78),(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u109 Z2322 109),Z6334,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7228 u88 88) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R (R Z7433 u64 64) u88 88),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4480,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1830 107),Z5623,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R Z6550 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,Z3614,Z7727,Z186⟩,⟨Z1025,(R (R Z4913 u14 14) u78 78),Z1025,Z1025⟩,⟨(R u104 Z2025 104),(R Z6040 u16 16),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2769,(R Z6768 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z353,Z3820,Z353,Z353⟩,⟨(R u30 Z1319 30),(R (R Z5118 u14 14) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2227 107),Z6216,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R (R (R Z4131 u14 14) u22 22) u78 78),Z565,Z565⟩,⟨(R u29 Z1576 29),(R Z5216 u22 22),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2358 109),Z6374,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u30 Z3167 30),(R Z7296 u16 16),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,(R Z7523 u92 92),(R u65 Z62 65)⟩,⟨Z927,Z4648,Z927,Z927⟩,⟨(R u104 Z1875 104),Z5778,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2626,Z6618,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3660,Z7809,(R u65 Z226 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4962 u22 22),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u104 Z2087 104),Z6084,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2787,Z6798,Z2787,Z2787⟩⟩,⟨⟨(R u104 Z392 104),Z3866,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1360,(R (R Z5137 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u43 Z2246 43),(R Z6252 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2985 124),(R (R Z7058 u16 16) u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z613,(R (R Z4166 u14 14) u78 78),Z613,Z613⟩,⟨Z1617,Z5273,Z1617,Z1617⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6410 u92 92),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3232 u64 64),(R (R Z7332 u16 16) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R (R Z7633 u88 88) u92 92),(R u65 Z116 65)⟩,⟨Z972,(R (R Z4761 u14 14) u78 78),Z972,Z972⟩,⟨(R u109 Z1930 109),(R Z5966 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2669 124),Z6678,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5065 u14 14) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6126,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2828 87),(R Z6841 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z475,(R (R Z3980 u14 14) u78 78),Z475,Z475⟩,⟨(R Z1410 u92 92),(R (R Z5165 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7164,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z750,Z4202,Z750,Z750⟩,⟨Z1678,Z5380,Z1678,Z1678⟩,⟨(R u113 Z2508 113),(R Z6450 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3292,(R (R Z7355 u16 16) u92 92),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R (R Z7394 u16 16) u64 64),(R u1 Z12 1)⟩,⟨Z822,(R Z4338 u22 22),Z822,Z822⟩,⟨Z1779,(R Z5492 u22 22),Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z6504,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z172,Z3572,(R Z7680 u88 88),Z172⟩,⟨Z1003,Z4836,Z1003,Z1003⟩,⟨(R u104 Z1985 104),Z6014,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2734,(R Z6732 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z332 87),Z3774,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1301 u93 93),(R (R (R Z5090 u14 14) u22 22) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2212 43),Z6182,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u104 Z2872 104),(R Z6885 u16 16),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u43 Z530 43),Z4088,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 (R u29 Z1471 29) 30),Z5195,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u109 Z2326 109),Z6342,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3108 45),(R Z7238 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R Z7443 u64 64),(R u65 Z34 65)⟩,⟨Z883,Z4508,Z883,Z883⟩,⟨Z1853,Z5691,Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z6558 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z190,Z3620,(R Z7744 u92 92),Z190⟩,⟨(R Z1038 u88 88),(R (R Z4917 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨Z2774,(R Z6774 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z365,Z3826,Z365,Z365⟩,⟨(R u30 Z1325 30),(R (R Z5122 u14 14) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2232 107),Z6226,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z6970 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4142 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1584 29),(R Z5221 u22 22),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R Z2381 u78 78),Z6386,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3185,(R (R Z7308 u16 16) u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3436,(R (R Z7530 u64 64) u92 92),(R u65 Z66 65)⟩,⟨Z933,Z4708,Z933,Z933⟩,⟨(R u104 Z1880 104),Z5831,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R Z2649 u60 60),(R Z6626 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R Z7817 u64 64),(R u65 Z233 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4989,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 Z2091 104),Z6096,(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2801,Z6813,Z2801,Z2801⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1383,(R (R Z5151 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u107 Z2269 107),(R Z6264 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,Z7087,Z2989,Z2989⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4171 u14 14) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u30 Z1626 30),Z5301,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u104 Z2475 104),Z6422,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3237,(R (R Z7338 u16 16) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R Z7640 u88 88),(R u65 Z126 65)⟩,⟨Z982,(R (R Z4766 u14 14) u78 78),Z982,Z982⟩,⟨Z1950,Z5974,Z1950,Z1950⟩,⟨Z2673,(R Z6686 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z295 u78 78),Z3733,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1218,(R (R Z5069 u14 14) u78 78),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6140,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2832 87),(R Z6846 u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z488,Z4000,Z488,Z488⟩,⟨Z1416,(R (R Z5170 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u45 Z2309 45),Z6300,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),(R Z7177 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z755,Z4208,Z755,Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5402,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6462 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3296 124),(R (R Z7360 u16 16) u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7403,(R u65 Z21 65)⟩,⟨(R Z826 u78 78),(R Z4366 u22 22),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1784,(R Z5502 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z6516,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z177,Z3581,(R (R Z7687 u64 64) u88 88),Z177⟩,⟨Z1007,Z4899,Z1007,Z1007⟩,⟨Z1996,Z6022,Z1996,Z1996⟩,⟨(R Z2756 u22 22),(R Z6747 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z340 87),Z3800,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1306 u93 93),(R (R (R Z5095 u14 14) u22 22) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2217 43),Z6190,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u104 Z2880 104),(R Z6919 u16 16),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u107 Z547 107),Z4116,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 (R u29 Z1520 29) 30),Z5202,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u45 Z2330 45),Z6350,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3134 109),(R (R Z7256 u64 64) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,(R Z7451 u92 92),(R u1 Z38 1)⟩,⟨Z907,Z4568,Z907,Z907⟩,⟨(R Z1862 u40 40),Z5707,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2603 113),(R (R Z6566 u64 64) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3637,(R Z7759 u92 92),Z194⟩,⟨(R (R Z1065 u22 22) u23 23),Z4935,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u104 Z2079 104),Z6060,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2778,(R (R Z6778 u16 16) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3831,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1342,(R (R Z5128 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u107 Z2236 107),(R Z6236 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2972 u60 60),(R Z6996 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z592,(R (R Z4151 u14 14) u78 78),Z592,Z592⟩,⟨(R u87 Z1603 87),Z5251,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6394,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3205,(R Z7317 u16 16),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R Z7565 u64 64),(R u65 Z70 65)⟩,⟨(R Z958 u23 23),(R (R Z4751 u14 14) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1887,Z5858,Z1887,Z1887⟩,⟨Z2660,Z6640,Z2660,Z2660⟩⟩,⟨⟨(R Z269 u14 14),Z3684,(R Z7847 u64 64),(R Z269 u14 14)⟩,⟨(R u87 Z1188 87),Z5046,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u104 Z2095 104),(R Z6108 u16 16),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2815,(R Z6824 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R (R Z5156 u14 14) u78 78),Z1398,Z1398⟩,⟨(R u107 Z2273 107),(R Z6276 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2997,(R (R Z7117 u64 64) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4182 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5340,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2484,Z6434,Z2484,Z2484⟩,⟨Z3248,(R (R (R Z7342 u16 16) u64 64) u88 88),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z139,Z3517,(R (R Z7647 u88 88) u92 92),Z139⟩,⟨Z991,Z4794,Z991,Z991⟩,⟨(R Z1964 u40 40),(R Z5982 u88 88),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2682 49),Z6696,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3756,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5075 u14 14) u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2172,Z6154,Z2172,Z2172⟩,⟨Z2841,Z6859,Z2841,Z2841⟩⟩,⟨⟨Z500,Z4020,Z500,Z500⟩,⟨Z1424,(R (R Z5176 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R Z6310 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3083 124),(R Z7183 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z773,Z4224,Z773,Z773⟩,⟨Z1748,Z5410,Z1748,Z1748⟩,⟨(R u113 Z2516 113),(R Z6474 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3300,(R Z7374 u16 16),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R (R Z7424 u88 88) u92 92),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4450,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),Z5612,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R Z6538 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z3589,(R (R Z7696 u64 64) u92 92),Z182⟩,⟨Z1012,(R (R Z4908 u14 14) u78 78),Z1012,Z1012⟩,⟨(R Z2018 u40 40),Z6032,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2760 u22 22),(R Z6764 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z344,Z3814,Z344,Z344⟩,⟨(R u30 Z1312 30),(R (R (R Z5100 u14 14) u22 22) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2223 43),Z6204,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R Z6927 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4126 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 (R (R Z1545 u14 14) u22 22) 30),Z5207,(R u30 (R (R Z1545 u14 14) u22 22) 30),(R u30 (R (R Z1545 u14 14) u22 22) 30)⟩,⟨(R u45 Z2335 45),(R Z6362 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3145 109),Z7284,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R (R Z7502 u88 88) u92 92),(R u1 Z42 1)⟩,⟨Z922,Z4588,Z922,Z922⟩,⟨(R u104 Z1869 104),Z5766,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2613 113),Z6610,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3653,(R (R Z7768 u64 64) u92 92),(R u1 Z211 1)⟩,⟨Z1127,(R Z4954 u22 22),Z1127,Z1127⟩,⟨(R u104 Z2083 104),Z6072,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2782,Z6788,Z2782,Z2782⟩⟩,⟨⟨Z384,Z3845,Z384,Z384⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5132 u14 14) u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2240 107),(R Z6244 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2978,Z7028,Z2978,Z2978⟩⟩,⟨⟨Z604,(R (R Z4158 u14 14) u78 78),Z604,Z604⟩,⟨(R u87 Z1607 87),Z5268,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6402 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3209 u94 94),(R (R Z7322 u16 16) u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R Z7590 u92 92),(R u1 Z91 1)⟩,⟨(R u87 Z968 87),(R (R Z4756 u14 14) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u45 Z1905 45),Z5956,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2664,(R Z6650 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3708,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u87 Z1192 87),(R (R Z5060 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u104 Z2099 104),Z6116,(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨Z2821,(R (R Z6828 u64 64) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨Z1404,(R (R Z5160 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u107 Z2277 107),(R Z6284 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3018 43),(R Z7151 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4187 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1674 u92 92) u94 94),Z5362,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u49 Z2496 49),Z6442,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3261,(R Z7350 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z157,Z3524,(R (R (R Z7651 u64 64) u88 88) u92 92),Z157⟩,⟨Z995,(R Z4800 u22 22),Z995,Z995⟩,⟨(R u104 Z1972 104),(R Z5990 u92 92),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u113 Z2708 113),(R Z6708 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z315,Z3761,Z315,Z315⟩,⟨(R Z1227 u22 22),(R (R Z5080 u14 14) u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2178,Z6162,Z2178,Z2178⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6868 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4050 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1434,(R (R Z5181 u14 14) u78 78),Z1434,Z1434⟩,⟨(R u109 Z2317 109),Z6322,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3095 124),(R Z7192 u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z808,Z4248,Z808,Z808⟩,⟨Z1756,(R Z5431 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2520 113),(R Z6484 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3304,(R Z7379 u16 16),Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3309 124),(R (R Z7391 u16 16) u64 64),(R u1 Z8 1)⟩,⟨Z813,Z4280,Z813,Z813⟩,⟨Z1774,(R Z5482 u22 22),Z1774,Z1774⟩,⟨(R u49 Z2526 49),(R Z6494 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z162,Z3550,(R Z7669 u88 88),Z162⟩,⟨Z1000,(R Z4811 u22 22),Z1000,Z1000⟩,⟨(R u104 Z1982 104),Z6002,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u113 Z2719 113),Z6723,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,Z3767,Z328,Z328⟩,⟨Z1284,(R (R Z5086 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2205,Z6174,Z2205,Z2205⟩,⟨Z2868,(R Z6880 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u43 Z519 43),Z4072,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 (R u29 Z1468 29) 30),(R (R Z5188 u14 14) u78 78),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u109 Z2323 109),Z6336,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7233 u88 88),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R Z7434 u92 92),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4484,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z5665,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z6552 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z3616,(R Z7732 u64 64),Z187⟩,⟨Z1031,(R (R Z4914 u14 14) u78 78),Z1031,Z1031⟩,⟨(R u104 Z2028 104),Z6044,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2770,(R (R Z6769 u16 16) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z354,Z3821,Z354,Z354⟩,⟨(R u30 Z1320 30),(R (R Z5119 u14 14) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2228 107),Z6218,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2930 113),(R Z6947 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z579,(R (R (R Z4132 u14 14) u22 22) u78 78),Z579,Z579⟩,⟨Z1578,(R Z5217 u22 22),Z1578,Z1578⟩,⟨(R u109 Z2360 109),Z6376,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u30 Z3176 30),(R (R Z7297 u16 16) u92 92),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R Z7524 u92 92),(R u65 Z63 65)⟩,⟨Z930,Z4680,Z930,Z930⟩,⟨(R u104 Z1876 104),Z5788,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2628,Z6620,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3671,(R Z7811 u64 64),(R u65 Z227 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4964 u22 22),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u104 Z2088 104),Z6088,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2790,Z6801,Z2790,Z2790⟩⟩,⟨⟨(R u104 Z394 104),Z3868,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1361,(R (R Z5148 u14 14) u78 78),Z1361,Z1361⟩,⟨(R u43 Z2247 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2986 124),(R Z7063 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4168 u14 14) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u87 Z1618 87),Z5275,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6412 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R (R (R Z7333 u16 16) u88 88) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R Z7635 u88 88),(R u65 Z117 65)⟩,⟨(R u87 Z979 87),(R (R Z4762 u14 14) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1931 109),(R Z5968 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,Z6680,Z2670,Z2670⟩⟩,⟨⟨Z289,Z3716,Z289,Z289⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5066 u14 14) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6130 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2829 87),(R Z6843 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z480 u14 14),Z3984,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1411 u92 92),(R (R Z5166 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),Z6294,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3037 107),(R Z7166 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z751,Z4204,Z751,Z751⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5395,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6452 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3293,(R (R Z7357 u16 16) u92 92),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R (R Z7396 u16 16) u64 64),(R u1 Z18 1)⟩,⟨Z823,(R Z4340 u22 22),Z823,Z823⟩,⟨Z1780,(R Z5493 u22 22),Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z6506,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z173,Z3575,(R (R Z7681 u64 64) u88 88),Z173⟩,⟨Z1004,Z4848,Z1004,Z1004⟩,⟨Z1988,Z6016,Z1988,Z1988⟩,⟨Z2745,(R Z6738 u92 92),Z2745,Z2745⟩⟩,⟨⟨(R u87 Z334 87),Z3793,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1302 u93 93),(R (R (R Z5092 u14 14) u22 22) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2213 43),Z6184,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u104 Z2874 104),Z6896,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u43 Z531 43),Z4092,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R u29 Z1474 29) 30),Z5196,(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨(R u109 Z2327 109),Z6344,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7246,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3380,(R Z7445 u92 92),Z35⟩,⟨(R Z904 u22 22),Z4512,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1858 u40 40),Z5692,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2579 49),(R Z6560 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z191,Z3632,(R Z7749 u92 92),Z191⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4919 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u104 Z2076 104),(R Z6054 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2775,(R Z6775 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3828,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u30 Z1326 30),(R (R Z5123 u14 14) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2233 107),Z6228,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R Z6975 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z589,(R (R Z4144 u14 14) u78 78),Z589,Z589⟩,⟨(R u29 Z1585 29),Z5237,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2382,Z6388,Z2382,Z2382⟩,⟨Z3189,(R (R Z7310 u16 16) u92 92),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R Z7551 u64 64),(R u65 Z67 65)⟩,⟨Z934,Z4720,Z934,Z934⟩,⟨(R u104 Z1881 104),Z5841,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R Z2650 u60 60),(R Z6628 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z244,Z3680,(R Z7829 u64 64),Z244⟩,⟨(R u87 Z1185 87),Z5015,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u104 Z2092 104),(R Z6100 u64 64),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2804,(R (R Z6819 u88 88) u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1384,(R (R Z5152 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u107 Z2270 107),(R Z6266 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2990,Z7102,Z2990,Z2990⟩⟩,⟨⟨Z618,(R (R Z4172 u14 14) u78 78),Z618,Z618⟩,⟨(R u30 Z1627 30),Z5302,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u104 Z2476 104),Z6424,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3238,(R (R Z7339 u16 16) u88 88),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R (R Z7642 u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z986,(R (R Z4767 u14 14) u78 78),Z986,Z986⟩,⟨Z1960,Z5976,Z1960,Z1960⟩,⟨(R u124 Z2674 124),Z6690,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z296,Z3735,Z296,Z296⟩,⟨Z1219,(R (R Z5071 u14 14) u78 78),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6142,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2833 87),(R (R Z6847 u64 64) u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z489,Z4004,Z489,Z489⟩,⟨Z1418,(R (R Z5171 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u45 Z2310 45),(R Z6302 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3045 107),(R (R Z7178 u16 16) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z756,Z4214,Z756,Z756⟩,⟨Z1731,Z5406,Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z6464 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3297 124),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,Z7406,(R u65 Z22 65)⟩,⟨(R Z827 u78 78),Z4424,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),Z5588,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6518,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,Z3583,(R Z7689 u92 92),Z178⟩,⟨Z1008,(R (R Z4904 u14 14) u78 78),Z1008,Z1008⟩,⟨Z2009,Z6024,Z2009,Z2009⟩,⟨(R Z2757 u22 22),(R Z6748 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z341,Z3810,Z341,Z341⟩,⟨Z1307,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1307,Z1307⟩,⟨(R u43 Z2218 43),(R Z6194 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u104 Z2883 104),(R (R Z6920 u16 16) u88 88),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u107 Z548 107),Z4120,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 (R u29 Z1523 29) 30),Z5203,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u45 Z2331 45),Z6352,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3137 109),(R Z7271 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R (R Z7452 u64 64) u92 92),(R u1 Z39 1)⟩,⟨(R Z908 u22 22),Z4572,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1863 u40 40),Z5755,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2604 113),(R (R Z6568 u64 64) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7760 u92 92),(R u1 Z195 1)⟩,⟨(R u87 Z1071 87),Z4942,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u104 Z2080 104),(R Z6062 u92 92),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2779,Z6779,Z2779,Z2779⟩⟩,⟨⟨Z380,Z3833,Z380,Z380⟩,⟨Z1343,(R (R Z5129 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u107 Z2237 107),(R Z6238 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2973 124),Z7011,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z593,(R (R Z4152 u14 14) u78 78),Z593,Z593⟩,⟨Z1604,Z5254,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6396,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3206 u94 94),(R (R Z7319 u16 16) u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R Z7575 u88 88),(R u65 Z71 65)⟩,⟨(R Z959 u23 23),(R (R Z4752 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1890,(R Z5906 u88 88),Z1890,Z1890⟩,⟨Z2661,Z6642,Z2661,Z2661⟩⟩,⟨⟨(R Z270 u22 22),Z3686,(R Z7850 u64 64),(R Z270 u22 22)⟩,⟨(R u87 Z1189 87),Z5056,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u104 Z2096 104),Z6110,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R u87 Z2817 87),(R Z6825 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1400,(R (R Z5157 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6278 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2999,(R Z7129 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4184 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1661,Z5343,Z1661,Z1661⟩,⟨(R u49 Z2490 49),Z6436,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3252,(R (R Z7343 u16 16) u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R (R Z7648 u88 88) u92 92),Z141⟩,⟨Z992,Z4795,Z992,Z992⟩,⟨(R Z1965 u40 40),(R Z5984 u88 88),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u49 Z2688 49),(R Z6698 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5076 u14 14) u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2175,Z6156,Z2175,Z2175⟩,⟨Z2844,Z6860,Z2844,Z2844⟩⟩,⟨⟨Z501,Z4032,Z501,Z501⟩,⟨Z1425,(R (R Z5177 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R Z6312 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3089 124),(R Z7186 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z774,Z4232,Z774,Z774⟩,⟨Z1749,Z5411,Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R Z6476 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3301 124),(R Z7375 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R Z7426 u88 88),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4466,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),Z5615,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z6540 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z183,Z3591,(R Z7711 u64 64),Z183⟩,⟨Z1014,(R (R Z4909 u14 14) u78 78),Z1014,Z1014⟩,⟨(R Z2020 u40 40),Z6034,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2762,(R Z6765 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u87 Z345 87),Z3816,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1313 30),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2224 43),Z6206,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2908 49),(R Z6928 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4128 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,(R Z5210 u22 22),Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R Z6364 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3153 u93 93),Z7287,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,(R Z7504 u88 88),(R u1 Z43 1)⟩,⟨Z923,Z4600,Z923,Z923⟩,⟨(R u104 Z1870 104),Z5767,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2614 113),Z6612,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3654,Z7798,(R u1 Z213 1)⟩,⟨Z1128,(R Z4959 u22 22),Z1128,Z1128⟩,⟨(R u104 Z2084 104),Z6074,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2783,(R Z6792 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u104 Z386 104),Z3847,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5133 u14 14) u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2241 107),(R (R Z6246 u16 16) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2979,(R Z7030 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z606,(R (R Z4160 u14 14) u78 78),Z606,Z606⟩,⟨Z1608,Z5269,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6404 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3210 u94 94),(R Z7324 u16 16),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R Z7593 u92 92),(R u1 Z100 1)⟩,⟨(R u87 Z969 87),(R (R Z4758 u14 14) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1918 109),Z5960,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2665 124),(R Z6652 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z276,Z3710,Z276,Z276⟩,⟨(R u87 Z1193 87),(R (R Z5061 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u104 Z2100 104),Z6118,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R u87 Z2822 87),(R Z6829 u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z459,Z3898,Z459,Z459⟩,⟨(R Z1407 u92 92),(R (R Z5161 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6286 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7153,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4188 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5373,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3262,(R Z7351 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z158,Z3525,(R Z7660 u88 88),Z158⟩,⟨Z996,(R Z4801 u22 22),Z996,Z996⟩,⟨(R u104 Z1973 104),(R Z5991 u92 92),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u113 Z2712 113),(R Z6715 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z318,Z3762,Z318,Z318⟩,⟨Z1254,(R (R Z5081 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2201,(R Z6166 u64 64),Z2201,Z2201⟩,⟨(R (R Z2864 u40 40) u64 64),Z6874,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4052 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1435 u60 60),(R (R Z5182 u14 14) u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2319 109),Z6324,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3099 124),Z7200,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z809,Z4251,Z809,Z809⟩,⟨Z1768,(R Z5434 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R Z6486 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3305,(R (R Z7382 u16 16) u64 64),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3310,(R Z7392 u16 16),(R u1 Z9 1)⟩,⟨Z820,Z4296,Z820,Z820⟩,⟨Z1775,(R Z5487 u22 22),Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R Z6496 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z164,Z3551,(R (R Z7672 u64 64) u88 88),Z164⟩,⟨Z1001,(R Z4812 u22 22),Z1001,Z1001⟩,⟨(R u104 Z1983 104),Z6010,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u113 Z2720 113),Z6726,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3769,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1290,(R (R Z5087 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2206,Z6178,Z2206,Z2206⟩,⟨(R u104 Z2869 104),(R Z6882 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u43 Z522 43),Z4076,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 (R u29 Z1469 29) 30),(R (R Z5189 u14 14) u78 78),(R u30 (R u29 Z1469 29) 30),(R u30 (R u29 Z1469 29) 30)⟩,⟨(R u109 Z2324 109),Z6338,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7234 u88 88),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z7441,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z5670,Z1837,Z1837⟩,⟨Z2574,(R Z6554 u92 92),Z2574,Z2574⟩⟩,⟨⟨Z188,Z3618,(R Z7741 u92 92),Z188⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4915 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u104 Z2029 104),Z6048,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2771,(R Z6771 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z356,Z3823,Z356,Z356⟩,⟨Z1323,(R (R Z5120 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u107 Z2229 107),Z6220,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),Z6954,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4138 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1579,(R Z5218 u22 22),Z1579,Z1579⟩,⟨(R u109 Z2361 109),Z6382,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u30 Z3178 30),(R Z7302 u16 16),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R Z7526 u92 92),(R u65 Z64 65)⟩,⟨Z931,Z4692,Z931,Z931⟩,⟨Z1877,Z5806,Z1877,Z1877⟩,⟨Z2641,Z6622,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z231 65),Z3672,(R Z7814 u64 64),(R u65 Z231 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4965 u22 22),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u104 Z2089 104),Z6092,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2793,(R Z6805 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R u104 Z397 104),Z3873,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1362,(R (R Z5149 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u43 Z2249 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2987 124),(R (R Z7067 u16 16) u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4169 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1621 u93 93),Z5276,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6418,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z7335 u16 16) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R Z7638 u88 88),(R u65 Z118 65)⟩,⟨(R u87 Z980 87),(R (R Z4763 u14 14) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1939,Z5970,Z1939,Z1939⟩,⟨(R u124 Z2671 124),Z6682,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z292,Z3719,Z292,Z292⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5067 u14 14) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6132 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2830,(R Z6844 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z484 u14 14),Z3988,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1412,(R (R Z5167 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z6296,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3041 107),(R Z7173 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z752,Z4206,Z752,Z752⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5398,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6454 u88 88) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3294,(R (R Z7358 u16 16) u92 92),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R Z7399 u88 88),(R u65 Z19 65)⟩,⟨(R Z824 u78 78),(R Z4342 u22 22),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1781,(R Z5494 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2531 49),Z6508,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z175,Z3578,(R (R Z7684 u64 64) u88 88),Z175⟩,⟨Z1005,Z4860,Z1005,Z1005⟩,⟨Z1989,Z6018,Z1989,Z1989⟩,⟨Z2748,Z6743,Z2748,Z2748⟩⟩,⟨⟨Z335,Z3794,Z335,Z335⟩,⟨Z1304,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1304,Z1304⟩,⟨(R u43 Z2214 43),(R Z6186 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,(R Z6900 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z542 107),Z4100,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 (R u29 Z1475 29) 30),Z5198,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u109 Z2328 109),(R Z6346 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7247 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,(R Z7448 u92 92),(R u1 Z36 1)⟩,⟨(R Z905 u22 22),Z4556,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1859 u40 40),Z5697,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2588 49),(R Z6562 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z192,Z3633,(R Z7750 u92 92),Z192⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4920 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u104 Z2077 104),(R Z6056 u88 88),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2776,(R Z6776 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3829,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1327,(R (R Z5125 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u107 Z2234 107),(R Z6230 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2965,(R Z6977 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4149 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1588 29),Z5239,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6390,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3195,(R Z7315 u16 16),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R Z7560 u64 64),(R u65 Z68 65)⟩,⟨Z936,Z4732,Z936,Z936⟩,⟨(R u104 Z1882 104),Z5842,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2651,Z6634,Z2651,Z2651⟩⟩,⟨⟨Z247,Z3682,(R Z7831 u64 64),Z247⟩,⟨(R u87 Z1186 87),Z5019,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u104 Z2093 104),Z6102,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R Z2809 u23 23),(R Z6821 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,(R (R Z5153 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6268 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2991,(R Z7111 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4174 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1630,Z5309,Z1630,Z1630⟩,⟨(R u104 Z2478 104),Z6430,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3239,(R (R Z7340 u16 16) u88 88),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R (R Z7644 u88 88) u92 92),(R u65 Z128 65)⟩,⟨Z989,Z4768,Z989,Z989⟩,⟨Z1961,Z5978,Z1961,Z1961⟩,⟨Z2677,Z6692,Z2677,Z2677⟩⟩,⟨⟨(R Z297 u78 78),Z3737,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1220,(R (R Z5072 u14 14) u78 78),Z1220,Z1220⟩,⟨Z2155,Z6144,Z2155,Z2155⟩,⟨Z2834,Z6856,Z2834,Z2834⟩⟩,⟨⟨Z495,Z4012,Z495,Z495⟩,⟨Z1419,(R (R Z5172 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u45 Z2311 45),(R Z6304 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3079 124),(R Z7180 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z758,Z4216,Z758,Z758⟩,⟨Z1742,Z5407,Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R Z6466 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3298,(R Z7370 u16 16),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R Z7410 u64 64),(R u65 Z23 65)⟩,⟨Z828,Z4432,Z828,Z828⟩,⟨(R u43 Z1793 43),Z5608,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2551 113),Z6522,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z179,Z3585,(R Z7694 u92 92),Z179⟩,⟨Z1009,(R (R Z4905 u14 14) u78 78),Z1009,Z1009⟩,⟨Z2012,(R Z6026 u64 64),Z2012,Z2012⟩,⟨(R Z2758 u22 22),(R Z6754 u92 92),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u87 Z342 87),Z3811,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1308 30),(R (R (R Z5097 u14 14) u22 22) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2221 43),(R Z6196 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2888 u88 88),(R (R Z6922 u16 16) u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4122 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 (R u29 Z1526 29) 30),Z5204,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u45 Z2332 45),(R Z6356 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3139 109),(R Z7277 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,(R Z7467 u64 64),(R u1 Z40 1)⟩,⟨Z920,Z4576,Z920,Z920⟩,⟨(R u104 Z1864 104),Z5757,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2605 113),Z6602,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R (R Z7762 u64 64) u92 92),(R u1 Z200 1)⟩,⟨(R u87 Z1072 87),Z4950,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u104 Z2081 104),(R Z6064 u92 92),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2780,(R Z6781 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z381,Z3837,Z381,Z381⟩,⟨Z1353,(R (R Z5130 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u107 Z2238 107),(R Z6240 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2975 124),(R Z7015 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z596,(R (R Z4154 u14 14) u78 78),Z596,Z596⟩,⟨Z1605,Z5256,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6398 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3207 u94 94),(R (R Z7320 u16 16) u88 88),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3464,(R (R Z7577 u64 64) u88 88),Z88⟩,⟨(R Z962 u23 23),(R (R (R Z4753 u14 14) u22 22) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1892 45),Z5911,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),Z6646,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3688,(R Z7852 u64 64),(R (R Z271 u14 14) u22 22)⟩,⟨(R u87 Z1190 87),(R (R Z5057 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u104 Z2097 104),Z6112,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2818,(R Z6826 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R (R Z5158 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u107 Z2275 107),(R Z6280 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3011 43),(R (R Z7136 u64 64) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4185 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5353,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2491 49),Z6438,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3258,(R Z7345 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z151,Z3521,(R (R Z7649 u88 88) u92 92),Z151⟩,⟨Z993,Z4797,Z993,Z993⟩,⟨(R Z1967 u40 40),Z5986,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u49 Z2694 49),(R Z6700 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z302,Z3759,Z302,Z302⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5078 u14 14) u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2176,Z6158,Z2176,Z2176⟩,⟨Z2847,(R Z6862 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z505,Z4044,Z505,Z505⟩,⟨Z1427,(R (R Z5178 u14 14) u78 78),Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6318,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3090 124),(R (R Z7187 u16 16) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z775,Z4236,Z775,Z775⟩,⟨Z1754,Z5413,Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z6478 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3302 124),(R (R Z7376 u16 16) u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7429 u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4468,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),Z5616,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z6542 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z184,Z3602,Z7723,Z184⟩,⟨Z1018,(R (R Z4911 u14 14) u78 78),Z1018,Z1018⟩,⟨(R Z2021 u40 40),Z6036,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2764,(R Z6766 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z346 87),Z3817,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u30 Z1314 30),(R (R Z5115 u14 14) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2225 43),Z6208,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2916,(R Z6929 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4129 u14 14) u22 22) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1573 29),(R Z5214 u22 22),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2356 109),Z6370,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R Z7293 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R Z7507 u88 88),(R u1 Z44 1)⟩,⟨Z924,Z4616,Z924,Z924⟩,⟨Z1873,Z5770,Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z6614,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R Z7802 u64 64),(R u65 Z221 65)⟩,⟨Z1131,(R Z4960 u22 22),Z1131,Z1131⟩,⟨(R u104 Z2085 104),Z6076,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2784,(R Z6794 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u104 Z388 104),Z3854,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1358 u94 94),(R (R Z5134 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z6248 u16 16) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2983 124),(R (R Z7056 u16 16) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z609,(R (R Z4162 u14 14) u78 78),Z609,Z609⟩,⟨(R u87 Z1615 87),Z5270,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,Z6406,Z2435,Z2435⟩,⟨Z3211,(R Z7327 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R (R Z7596 u64 64) u92 92),(R u1 Z101 1)⟩,⟨Z970,(R (R Z4759 u14 14) u78 78),Z970,Z970⟩,⟨(R u109 Z1924 109),Z5962,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2667,Z6674,Z2667,Z2667⟩⟩,⟨⟨Z277,Z3712,Z277,Z277⟩,⟨(R u87 Z1194 87),(R (R Z5063 u14 14) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u104 Z2101 104),Z6120,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R u87 Z2823 87),Z6835,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z463,Z3976,Z463,Z463⟩,⟨(R Z1408 u92 92),(R (R Z5163 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),(R Z6288 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7155,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4192,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1676 u88 88) u92 92),Z5374,(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u113 Z2506 113),(R Z6446 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,(R (R Z7352 u16 16) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z159,Z3545,(R Z7662 u88 88),Z159⟩,⟨Z997,(R Z4804 u22 22),Z997,Z997⟩,⟨Z1979,(R Z5992 u92 92),Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z6717,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3763,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u29 Z1255 29),(R (R Z5082 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2202,(R Z6168 u64 64),Z2202,Z2202⟩,⟨(R (R Z2865 u40 40) u64 64),Z6875,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4056,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1436 u60 60),(R (R Z5183 u14 14) u78 78),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2320 109),Z6330,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7201 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z810,Z4252,Z810,Z810⟩,⟨Z1770,(R Z5449 u22 22),Z1770,Z1770⟩,⟨Z2522,(R Z6488 u88 88),Z2522,Z2522⟩,⟨Z3306,(R Z7388 u16 16),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3314,(R Z7393 u16 16),(R u1 Z11 1)⟩,⟨Z821,Z4312,Z821,Z821⟩,⟨Z1778,(R Z5489 u22 22),Z1778,Z1778⟩,⟨(R u49 Z2528 49),Z6502,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z165,Z3553,(R Z7678 u88 88),Z165⟩,⟨Z1002,Z4828,Z1002,Z1002⟩,⟨(R u104 Z1984 104),Z6012,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2731,(R Z6730 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z331,Z3773,Z331,Z331⟩,⟨Z1296,(R (R (R Z5089 u14 14) u22 22) u78 78),Z1296,Z1296⟩,⟨(R u43 Z2210 43),Z6180,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2871,(R Z6883 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z525 43),Z4084,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 (R u29 Z1470 29) 30),(R (R Z5192 u14 14) u78 78),(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,⟨(R u109 Z2325 109),Z6340,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,(R Z7235 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,Z7442,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1841,Z5671,Z1841,Z1841⟩,⟨Z2575,(R Z6556 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z189,Z3619,(R Z7743 u92 92),Z189⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4916 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u104 Z2032 104),Z6050,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2773,(R Z6772 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z359,Z3825,Z359,Z359⟩,⟨(R u30 Z1324 30),(R (R Z5121 u14 14) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2230 107),Z6222,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),Z6966,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4140 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,(R Z5220 u22 22),Z1582,Z1582⟩,⟨(R u109 Z2363 109),Z6384,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),(R (R Z7306 u16 16) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R Z7529 u92 92),(R u65 Z65 65)⟩,⟨Z932,Z4696,Z932,Z932⟩,⟨Z1879,Z5826,Z1879,Z1879⟩,⟨Z2647,Z6624,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3674,(R Z7816 u64 64),(R u65 Z232 65)⟩,⟨(R Z1146 u94 94),Z4981,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z2090 104),Z6094,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2795,(R Z6808 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R Z400 u88 88),Z3874,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1365,(R (R Z5150 u14 14) u78 78),Z1365,Z1365⟩,⟨(R u43 Z2251 43),(R Z6262 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2988 124),(R Z7081 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4170 u14 14) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1625,Z5297,Z1625,Z1625⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6420,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3236 u64 64),(R (R Z7336 u16 16) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R Z7639 u88 88),(R u65 Z125 65)⟩,⟨(R u87 Z981 87),(R (R Z4764 u14 14) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1943,Z5972,Z1943,Z1943⟩,⟨(R u124 Z2672 124),Z6684,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3722,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5068 u14 14) u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6138,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2831 87),(R Z6845 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z485 u14 14),(R Z3990 u22 22),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1414,(R (R Z5168 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u45 Z2308 45),Z6298,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3042 107),(R (R Z7176 u16 16) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z753,Z4207,Z753,Z753⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5401,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3295 124),(R (R Z7359 u16 16) u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,(R Z7401 u92 92),(R u65 Z20 65)⟩,⟨(R Z825 u78 78),(R Z4354 u22 22),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1782,(R Z5501 u22 22),Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z6514,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z176,Z3579,(R (R Z7686 u64 64) u88 88),Z176⟩,⟨Z1006,Z4866,Z1006,Z1006⟩,⟨Z1994,Z6020,Z1994,Z1994⟩,⟨Z2755,Z6745,Z2755,Z2755⟩⟩,⟨⟨(R u87 Z336 87),Z3795,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1305 u93 93),(R (R (R Z5094 u14 14) u22 22) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2216 43),(R Z6188 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u104 Z2878 104),(R Z6918 u16 16),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u107 Z545 107),Z4108,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1492 29),Z5201,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨Z2329,(R Z6348 u64 64),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7255 u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,(R Z7450 u92 92),(R u1 Z37 1)⟩,⟨(R Z906 u22 22),Z4560,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1860 u40 40),Z5703,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u113 Z2602 113),(R Z6564 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z193,Z3635,(R (R Z7753 u64 64) u92 92),Z193⟩,⟨Z1042,(R Z4922 u22 22),Z1042,Z1042⟩,⟨(R u104 Z2078 104),Z6058,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2777,(R Z6777 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3830,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1341,(R (R Z5126 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u107 Z2235 107),(R Z6234 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2968 u60 60),(R (R Z6981 u64 64) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4150 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1591,Z5248,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6392,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3201,(R Z7316 u16 16),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R Z7563 u64 64),(R u65 Z69 65)⟩,⟨(R Z957 u23 23),(R (R Z4733 u14 14) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1883,Z5856,Z1883,Z1883⟩,⟨(R u124 Z2659 124),Z6638,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3683,(R Z7845 u64 64),(R (R Z268 u14 14) u22 22)⟩,⟨(R u87 Z1187 87),Z5045,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u104 Z2094 104),(R Z6106 u16 16),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R Z2810 u23 23),(R Z6822 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,(R (R Z5155 u14 14) u78 78),Z1397,Z1397⟩,⟨(R u107 Z2272 107),(R Z6274 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2992,(R Z7113 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4176 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u30 Z1636 30),Z5312,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u104 Z2481 104),Z6432,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3246,(R (R Z7341 u16 16) u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,(R (R Z7645 u88 88) u92 92),(R u65 Z130 65)⟩,⟨Z990,Z4791,Z990,Z990⟩,⟨Z1962,Z5980,Z1962,Z1962⟩,⟨Z2681,Z6694,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u78 78),Z3739,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1221,(R (R (R Z5073 u14 14) u22 22) u78 78),Z1221,Z1221⟩,⟨Z2170,Z6152,Z2170,Z2170⟩,⟨Z2840,Z6858,Z2840,Z2840⟩⟩,⟨⟨Z499,Z4016,Z499,Z499⟩,⟨Z1421,(R (R Z5173 u14 14) u78 78),Z1421,Z1421⟩,⟨(R u45 Z2312 45),Z6306,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),(R Z7181 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z772,Z4220,Z772,Z772⟩,⟨Z1745,Z5408,Z1745,Z1745⟩,⟨(R u113 Z2515 113),(R Z6468 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3299,(R Z7372 u16 16),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R Z7422 u64 64),(R u65 Z24 65)⟩,⟨(R Z829 u78 78),Z4446,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1815 107),Z5611,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6524,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z181,Z3586,(R Z7695 u92 92),Z181⟩,⟨Z1010,(R (R (R Z4906 u14 14) u22 22) u78 78),Z1010,Z1010⟩,⟨(R Z2017 u40 40),(R Z6028 u64 64),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2759 u22 22),Z6759,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u87 Z343 87),Z3813,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1310,(R (R (R Z5098 u14 14) u22 22) u78 78),Z1310,Z1310⟩,⟨(R u43 Z2222 43),Z6202,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,(R Z6924 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4124 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1532 30),Z5206,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2334 45),Z6358,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),Z7283,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3397,(R Z7488 u64 64),(R u1 Z41 1)⟩,⟨Z921,Z4584,Z921,Z921⟩,⟨Z1866,Z5764,Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z6604,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3652,(R Z7763 u92 92),(R u1 Z206 1)⟩,⟨(R Z1093 u93 93),Z4951,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u104 Z2082 104),Z6070,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2781,(R Z6783 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u104 Z383 104),Z3842,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5131 u14 14) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2239 107),(R Z6242 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2976 124),Z7017,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z602,(R (R Z4156 u14 14) u78 78),Z602,Z602⟩,⟨(R u87 Z1606 87),Z5257,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6400 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3208 u94 94),(R Z7321 u16 16),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R Z7587 u64 64),(R u1 Z89 1)⟩,⟨(R u87 Z967 87),(R (R Z4755 u14 14) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u45 Z1899 45),Z5954,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 Z2663 124),Z6648,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3707,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1191 87),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u104 Z2098 104),Z6114,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R u87 Z2820 87),(R Z6827 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,(R (R Z5159 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6282 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u43 Z3016 43),Z7147,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z724,(R (R Z4186 u14 14) u78 78),Z724,Z724⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z5361,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2495 49),Z6440,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3260,(R Z7348 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z153,Z3522,(R (R Z7650 u88 88) u92 92),Z153⟩,⟨Z994,Z4798,Z994,Z994⟩,⟨(R u104 Z1970 104),(R Z5989 u92 92),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u49 Z2700 49),(R Z6706 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z309,Z3760,Z309,Z309⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5079 u14 14) u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2177,Z6160,Z2177,Z2177⟩,⟨Z2853,Z6864,Z2853,Z2853⟩⟩,⟨⟨(R Z506 u78 78),Z4048,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1430,(R (R Z5179 u14 14) u78 78),Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6320,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3092 124),Z7191,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z776,Z4240,Z776,Z776⟩,⟨Z1755,Z5417,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6480 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u124 Z3303 124),(R Z7378 u16 16),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7431 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4476,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),Z5621,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z6544 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z3613,Z7724,Z185⟩,⟨Z1019,(R (R Z4912 u14 14) u78 78),Z1019,Z1019⟩,⟨Z2022,(R Z6038 u16 16),Z2022,Z2022⟩,⟨Z2768,(R (R Z6767 u16 16) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z348,Z3818,Z348,Z348⟩,⟨(R u30 Z1318 30),(R (R Z5117 u14 14) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2226 107),Z6214,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),(R Z6930 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z559,(R (R (R Z4130 u14 14) u22 22) u78 78),Z559,Z559⟩,⟨(R u29 Z1575 29),(R Z5215 u22 22),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2357 109),Z6372,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u30 Z3165 30),(R (R Z7295 u16 16) u88 88),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R (R Z7511 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z926,Z4620,Z926,Z926⟩,⟨(R u104 Z1874 104),Z5777,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2617 113),Z6616,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3658,Z7808,(R u65 Z225 65)⟩,⟨Z1140,(R Z4961 u22 22),Z1140,Z1140⟩,⟨(R u104 Z2086 104),Z6082,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2786,(R Z6796 u92 92),Z2786,Z2786⟩⟩,⟨⟨Z390,Z3861,Z390,Z390⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5136 u14 14) u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2244 43),(R Z6250 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2984 124),(R Z7057 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4164 u14 14) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u87 Z1616 87),Z5272,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6408,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3229,(R (R Z7331 u16 16) u64 64),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z7611 u64 64),(R u65 Z115 65)⟩,⟨Z971,(R (R Z4760 u14 14) u78 78),Z971,Z971⟩,⟨(R u109 Z1925 109),Z5964,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2668 124),Z6676,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z283,Z3713,Z283,Z283⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5064 u14 14) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2102,(R Z6124 u88 88),Z2102,Z2102⟩,⟨Z2827,(R Z6840 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z474,(R (R Z3978 u14 14) u78 78),Z474,Z474⟩,⟨(R Z1409 u92 92),(R (R Z5164 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),(R (R Z6290 u16 16) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7157 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4196 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z5378,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2507 113),(R Z6448 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3291 124),(R (R Z7354 u16 16) u92 92),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨Z160,Z3546,(R (R Z7666 u64 64) u88 88),Z160⟩,⟨Z998,(R Z4806 u22 22),Z998,Z998⟩,⟨(R u104 Z1980 104),Z5998,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u113 Z2714 113),(R Z6719 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3764,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1278,(R (R Z5083 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2203,(R Z6170 u16 16),Z2203,Z2203⟩,⟨(R (R Z2866 u40 40) u64 64),Z6876,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4060,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1439 u60 60),(R (R Z5185 u14 14) u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2321 109),Z6332,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7227 u88 88),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z811,Z4264,Z811,Z811⟩,⟨Z1771,(R Z5453 u22 22),Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3307 124),(R Z7389 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42191 ok42191)
