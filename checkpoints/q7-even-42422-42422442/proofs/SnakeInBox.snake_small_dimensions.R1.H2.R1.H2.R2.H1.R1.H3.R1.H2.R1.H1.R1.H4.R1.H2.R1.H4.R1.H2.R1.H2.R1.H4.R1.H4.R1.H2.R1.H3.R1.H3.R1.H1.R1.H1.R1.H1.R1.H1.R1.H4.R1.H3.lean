import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 352291) (lf 864770299735310352) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 1004410478438940684) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 8707908141265799938108) (lf 1876069) (lf 1876069))) (node (node (lf 10268778631) (lf 3350935) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877763674252) (lf 109962840309806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827885064449117683724) (lf 1071972721200316458) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040943787)) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098981675319574692) (lf 136353669906516) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 114912791199888) (lf 8560226073697495678984) (lf 114912791199888) (lf 114912791199888)) (lf 13724936103172250681444)) (node (node (lf 117110136316053) (lf 918841538044854318) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356244511) (lf 9298113871936450363438) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564270233) (lf 8781451909986754379812) (lf 14564270233) (lf 14564270233)) (lf 17114816755))) (node (node (node (lf 1597579) (lf 3424531) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 113259898847256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893165191) (lf 1044957718626762766) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 1153035866970128452) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033271307) (lf 3440975) (lf 5033271307) (lf 5033271307)) (node (lf 34637770743823) (lf 16644472952) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 1004417078730031164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127393965)) (node (node (lf 7600842271574581174410) (lf 878307490117713936) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 93696104730989123407757334) (lf 927840489888661534) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 7010510422517748121612) (lf 134704738771093) (lf 134704738771093)) (lf 139104664461493)) (node (node (lf 12282175639) (lf 954873085252239432) (lf 12282175639) (lf 12282175639)) (node (lf 96111964126363120197550110) (lf 1144024268595511368) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810587) (lf 1153035864822644772) (lf 1810587) (lf 1810587)) (lf 141304224719069))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 11141415048) (lf 1116976278525444120) (lf 11141415048) (lf 11141415048)) (node (lf 128106595147913) (lf 1004406082002976804) (lf 128106595147913) (lf 128106595147913)) (lf 16040911047)) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 13825065018) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405666967695) (lf 140752455188542) (lf 131405666967695) (lf 131405666967695)) (lf 131407143362735)) (node (node (lf 5435957257) (lf 1597620) (lf 5435957257) (lf 5435957257)) (node (lf 1405189058732695606) (lf 12081004602) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 974871) (lf 1153049057351761932) (lf 974871) (lf 974871)) (lf 16712130791)) (node (node (lf 972861642219094152) (lf 83572547584016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019871287591070) (lf 918844281589432392) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832804045) (lf 1153024870108856362) (lf 14832804045) (lf 14832804045)) (lf 14093884494345342271550))) (node (node (node (lf 13355786375) (lf 3359031) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981860438154) (lf 1474732) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5302214667) (lf 1044957720237375526) (lf 5302214667) (lf 5302214667)) (lf 16712016101)) (node (node (lf 918828891648401546) (lf 3457393) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602945163411) (lf 116561655005256) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223439) (lf 7674476113383164837896) (lf 6510223439) (lf 6510223439)) (lf 893009)) (node (node (lf 10403094675) (lf 878301993499017246) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 9150404811357684154414) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076798002143725928598) (lf 8781496933888400261134) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141303956283609)) (node (node (lf 999903581552459918) (lf 138548129792016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922748) (lf 936823495659749384) (lf 140750441922748) (lf 140750441922748)) (node (lf 876647) (lf 140750239547448) (lf 876647) (lf 876647)) (lf 141304359002305)))) (node (node (node (node (lf 155655) (lf 3293449) (lf 155655) (lf 155655)) (node (lf 160535408844834) (lf 918813495263854608) (lf 160535408844834) (lf 160535408844834)) (node (lf 7822338331541218279556) (lf 1099000914021089292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 9003074060844199149628) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907717) (lf 3293509) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 11677728814) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 140751649718314) (lf 114912724082829) (lf 114912724082829)) (lf 1941613)) (node (node (lf 113810124972175) (lf 3473789) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675319459988) (lf 16912449632) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 679955) (lf 1153035862943596552) (lf 679955) (lf 679955)) (lf 136905641320661)) (node (node (lf 954862087250813074) (lf 1144021519413788718) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823350956087) (lf 9372080992216517935150) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 7674692301558441803812) (lf 1007709) (lf 1007709)) (lf 68727732084845))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 138548666662936) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874309) (lf 1004392886789505044) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 8781695128555888640080) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885902347) (lf 3424597) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943849737030778894) (lf 105565330604086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1071972722408276028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135037413930401964)) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 864777994169171998) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 1071933684510556172) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513076)) (node (node (lf 12282224791) (lf 927853686511222860) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 954876382780489806) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728667) (lf 1153014974235623462) (lf 1728667) (lf 1728667)) (lf 139104664527069))) (node (node (node (lf 13221666949) (lf 3195179) (lf 13221666949) (lf 13221666949)) (node (lf 15570600072) (lf 100066161770526) (lf 15570600072) (lf 15570600072)) (node (lf 119310502109321) (lf 1044957720103157796) (lf 119310502109321) (lf 119310502109321)) (lf 9076870068535266164902)) (node (node (lf 1207006482449645572) (lf 3490145) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 385041) (lf 16912449594) (lf 385041) (lf 385041)) (node (lf 131405532684431) (lf 1062972121565462608) (lf 131405532684431) (lf 131405532684431)) (lf 1076488969238724782)) (node (node (lf 114908697059465) (lf 12885450816) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487979) (lf 819754099905314862) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 7674512145478718750734) (lf 1777863) (lf 1777863)) (lf 17114783975)) (node (node (lf 3959676955) (lf 11543904272) (lf 3959676955) (lf 3959676955)) (node (lf 4362592317) (lf 1117009263874277460) (lf 4362592317) (lf 4362592317)) (node (lf 1826911) (lf 1153051258388316202) (lf 1826911) (lf 1826911)) (lf 141304358953199))) (node (node (node (lf 13356032135) (lf 3178809) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 13423181896) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 116009885696042) (lf 15772278987) (lf 15772278987)) (lf 1925227)) (node (node (lf 25840603766799) (lf 3228021) (lf 25840603766799) (lf 25840603766799)) (node (lf 133053122240658) (lf 139651399532616) (lf 133053122240658) (lf 133053122240658)) (node (lf 5436448841) (lf 7674584199774221926408) (lf 5436448841) (lf 5436448841)) (lf 7852679219)) (node (node (lf 7748434236364146507923) (lf 107214062059566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557138605) (lf 918829986595946542) (lf 106115557138605) (lf 106115557138605)) (node (lf 8120901717) (lf 8781587005880947834894) (lf 8120901717) (lf 8120901717)) (lf 1153058410315284696)) (node (node (lf 4362330137) (lf 819749699845537808) (lf 4362330137) (lf 4362330137)) (node (lf 565315) (lf 1071979315988381704) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 140753863868472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157564759124410560)))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 11543969816) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 1004393985898496014) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 8560226103384309628990) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268844169) (lf 3424585) (lf 10268844169) (lf 10268844169)) (node (lf 4228243495) (lf 12215287862) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323589) (lf 122608163455032) (lf 130306155323589) (lf 130306155323589)) (lf 8389501005)) (node (node (lf 113811198697611) (lf 3408255) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638441930791) (lf 139654889193596) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 7010402336126691033100) (lf 1728659) (lf 1728659)) (lf 134706483601589)) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 109963242963002) (lf 34638576148511) (lf 34638576148511)) (node (lf 679963) (lf 1153024869706203172) (lf 679963) (lf 679963)) (lf 14020088513050675216444))) (node (node (node (lf 2483134469) (lf 3178789) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 1116987275789402136) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 1044957719029415956) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1153052360450097232) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3408215) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 116560447045686) (lf 105015105904783) (lf 105015105904783)) (node (lf 43435743043599) (lf 140750105600060) (lf 43435743043599) (lf 43435743043599)) (lf 8523735119)) (node (node (lf 139279) (lf 900827138058944536) (lf 139279) (lf 139279)) (node (lf 1107989974220161174) (lf 9371810767442782191646) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9002984002601856041108) (lf 7674692288364302270476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298276040562678857908)) (node (node (lf 1677893641) (lf 1144026468625399884) (lf 1677893641) (lf 1677893641)) (node (lf 140200686117023) (lf 1144014369366425654) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956932425629850) (lf 1153024869840420902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513900345000124))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 10994520702000933650442) (lf 112160789856286) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7969930299079227113608) (lf 140752454975524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8121032805)) (node (node (lf 112711552835723) (lf 3178857) (lf 112711552835723) (lf 112711552835723)) (node (lf 32439284424723) (lf 113262583201856) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092566125265038) (lf 1099005867393450088) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449976937)) (node (node (lf 936828446616682632) (lf 13826023502) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638576050203) (lf 918833291707645998) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023635) (lf 8707610878401625505806) (lf 2023635) (lf 2023635)) (lf 2039929)) (node (node (lf 86871821664394) (lf 9664151568) (lf 86871821664394) (lf 86871821664394)) (node (lf 532543) (lf 1004392885984198664) (lf 532543) (lf 532543)) (node (lf 778271) (lf 1153025970157371442) (lf 778271) (lf 778271)) (lf 140204578824383))) (node (node (node (lf 9739988966106397196292) (lf 3359035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 1409120) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1004407181917274154) (lf 1679437) (lf 1679437)) (lf 7181262891)) (node (node (lf 81605370651179753903570950) (lf 3375481) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 99517816152213) (lf 136353133035596) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 7674647250169005228040) (lf 53331750363153) (lf 53331750363153)) (lf 16846348531)) (node (node (lf 1243006692703223812) (lf 13087637600) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105565801316524) (lf 1135002771930955822) (lf 105565801316524) (lf 105565801316524)) (node (lf 6510288921) (lf 8781713106670514438158) (lf 6510288921) (lf 6510288921)) (lf 2056315)) (node (node (lf 6510092319) (lf 94567664451600) (lf 6510092319) (lf 6510092319)) (node (lf 1613893) (lf 1004392886252634124) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 8781505966376422457404) (lf 1876163) (lf 1876163)) (lf 3162371)))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 10201022488) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 1004406080526581774) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 8781713133058793504830) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3457357) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 13691682892) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323533) (lf 1004407183125233724) (lf 130306155323533) (lf 130306155323533)) (lf 130307900154029)) (node (node (lf 113811198828687) (lf 13087408144) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638307581975) (lf 810743601041883166) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762089264516544363790356) (lf 7674584201973245181964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641205973)) (node (node (lf 3691241495) (lf 105559559241763) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705567) (lf 1116998272784728128) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 8781532974780047196196) (lf 1827037) (lf 1827037)) (lf 141304224768237))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 1116991673835913240) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485861384) (lf 1004396186398179364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 1153055660595642472) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 139650191573046) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 950373883335802942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773485263)) (node (node (lf 44531361882121) (lf 1144021517937393688) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023607) (lf 95669055127598) (lf 66524816023607) (lf 66524816023607)) (node (lf 974937) (lf 7674701295563557027852) (lf 974937) (lf 974937)) (lf 8523800631)) (node (node (lf 84628054252196339615170568) (lf 136352529055840) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 140200551768223) (lf 900825485033406528) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389402717) (lf 8781451913285289263146) (lf 8389402717) (lf 8389402717)) (lf 2089087))) (node (node (node (lf 4765048839) (lf 3309873) (lf 4765048839) (lf 4765048839)) (node (lf 129204361732267) (lf 136350046027806) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560262142083443753096) (lf 1004406082137194534) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136904835915977)) (node (node (lf 112711552835717) (lf 3342701) (lf 112711552835717) (lf 112711552835717)) (node (lf 11289920815357025861650) (lf 138551351017536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412365) (lf 1099009165928333422) (lf 53331750412365) (lf 53331750412365)) (lf 909417)) (node (node (lf 1204243) (lf 1597536) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 1135006073821823022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 8781451897892126474254) (lf 1826967) (lf 1826967)) (lf 13872496543862660726840)) (node (node (lf 105014032031887) (lf 113259361976336) (lf 105014032031887) (lf 105014032031887)) (node (lf 532537) (lf 1004406080123928584) (lf 532537) (lf 532537)) (node (lf 12986944728738600517712) (lf 1062952873400696888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099197104318))) (node (node (node (lf 9740205143287027277828) (lf 3277117) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130304812884109) (lf 12081020974) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625468997) (lf 1004417077522071594) (lf 59929625468997) (lf 59929625468997)) (lf 15906726091)) (node (node (lf 81605370723245044522893318) (lf 3473785) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134702859460773) (lf 13825212494) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858316945) (lf 1153024867827154952) (lf 114912858316945) (lf 114912858316945)) (lf 2007157)) (node (node (lf 117108257235091) (lf 878301994572759086) (lf 117108257235091) (lf 117108257235091)) (node (lf 138551150149804) (lf 9371846805035894243374) (lf 138551150149804) (lf 138551150149804)) (node (lf 14564368585) (lf 1153025968144105492) (lf 14564368585) (lf 14564368585)) (lf 8255266875)) (node (node (lf 6510092305) (lf 9297942718657935556624) (lf 6510092305) (lf 6510092305)) (node (lf 97926681115943859833552900) (lf 122604942196748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 8560226102284798001212) (lf 1990891) (lf 1990891)) (lf 3227907))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 90117) (lf 90117)) (node (lf 417827) (lf 7527172381168909221904) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 1004417075508805644) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 8781695117560772362300) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 3178821) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 112161863598126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1071979318270083114) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846250155)) (node (node (lf 96216999387271) (lf 3391869) (lf 96216999387271) (lf 96216999387271)) (node (lf 1098981675319574676) (lf 138552693194836) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 114912791167120) (lf 8707800026287440527368) (lf 114912791167120) (lf 114912791167120)) (lf 13724918087124272316500)) (node (node (lf 117110136283269) (lf 927848737299611694) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956091) (lf 1116988373153349678) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711884953) (lf 936838887815708708) (lf 16711884953) (lf 16711884953)) (lf 17114816747))) (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109418018) (lf 116558433779736) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486430125394151096454) (lf 1062972117136277518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 1153049061109858372) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812062219) (lf 3457359) (lf 1812062219) (lf 1812062219)) (node (lf 61027123585067) (lf 16912908412) (lf 61027123585067) (lf 61027123585067)) (node (lf 8117504253868195217548) (lf 1044957721713770556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135037413930598604)) (node (node (lf 7600842271574581174406) (lf 900827137522073616) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015642841255) (lf 819741997492781086) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206597) (lf 7674593209172499939340) (lf 134705007206597) (lf 134705007206597)) (lf 139104664330421)) (node (node (lf 10671546515) (lf 109964249792584) (lf 10671546515) (lf 10671546515)) (node (lf 96114251527134608856891438) (lf 927853685504589900) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 2056415) (lf 9003083054849314373668) (lf 2056415) (lf 2056415)) (lf 141304224719037))) (node (node (node (lf 11074117765) (lf 3260711) (lf 11074117765) (lf 11074117765)) (node (lf 15570616484) (lf 11544018974) (lf 15570616484) (lf 15570616484)) (node (lf 128107132035269) (lf 1004407181514620964) (lf 128107132035269) (lf 128107132035269)) (lf 16040911015)) (node (node (lf 1206973497100812292) (lf 3408225) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 14227767354) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532717255) (lf 1062972120760156228) (lf 131405532717255) (lf 131405532717255)) (lf 140203773255855)) (node (node (lf 663569) (lf 13087719478) (lf 663569) (lf 663569)) (node (lf 1405189058732695576) (lf 105565197271104) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 103367511432038938879508502) (lf 1153051256375050252) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712130743)) (node (node (lf 118757524684936) (lf 774702708455309328) (lf 118757524684936) (lf 118757524684936)) (node (lf 9371810785588483047582) (lf 7822347338732888768584) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16980353237) (lf 1153025969620500522) (lf 16980353237) (lf 16980353237)) (lf 115457101795695841518534718))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 128654404575370) (lf 12215222326) (lf 128654404575370) (lf 128654404575370)) (node (lf 13893214411) (lf 1062972118746890278) (lf 13893214411) (lf 13893214411)) (lf 15638241481)) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100067639189650) (lf 13422559304) (lf 100067639189650) (lf 100067639189650)) (node (lf 53331750412305) (lf 7010402333927667777544) (lf 53331750412305) (lf 53331750412305)) (lf 860241)) (node (node (lf 12013707411) (lf 878307491057238046) (lf 12013707411) (lf 12013707411)) (node (lf 173727132655674) (lf 9371765740242601426990) (lf 173727132655674) (lf 173727132655674)) (node (lf 1777753) (lf 1153024868229808142) (lf 1777753) (lf 1777753)) (lf 141303956185305)) (node (node (lf 999903581552427150) (lf 139647641436176) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140750441922748) (lf 1004417075240370184) (lf 140750441922748) (lf 140750441922748)) (node (lf 942183) (lf 140753058463800) (lf 942183) (lf 942183)) (lf 141304358969537)))) (node (node (node (node (lf 155659) (lf 3178765) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 927820694518611984) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412634141899923931268) (lf 140751649472524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1153051259596275772) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499205) (lf 3342661) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243499) (lf 136351119769646) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871749) (lf 140752455024682) (lf 130305886871749) (lf 130305886871749)) (lf 8389501035)) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 17046683744) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 1153051256106614792) (lf 1745107) (lf 1745107)) (lf 136905641320629)) (node (node (lf 7822230218758660702340) (lf 878307492667850806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823350956079) (lf 100067638198326) (lf 69823350956079) (lf 69823350956079)) (node (lf 761883) (lf 8560136017098110894116) (lf 761883) (lf 761883)) (lf 68727329366077))) (node (node (node (lf 2483101701) (lf 3473695) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 139648178307096) (lf 11745419399) (lf 11745419399)) (node (lf 44535120437257) (lf 950352989795991572) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1153049061915164752) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3473749) (lf 5033517067) (lf 5033517067)) (node (lf 105015105904807) (lf 109963377180726) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898083468) (lf 1071979319478042684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135037413527748780)) (node (node (lf 1140973581) (lf 107213927677976) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418983) (lf 1144001175226892318) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 140746884055052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298276040563618382004)) (node (node (lf 12282159239) (lf 954875284275494988) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117047) (lf 1144030865665278036) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056395) (lf 8781451911086266007590) (lf 2056395) (lf 2056395)) (lf 139104664395965))) (node (node (node (lf 13221798021) (lf 3244331) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 10603675678) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1062972118612672548) (lf 128106595131529) (lf 128106595131529)) (lf 1908841)) (node (node (lf 1207006482650996740) (lf 3514795) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 532497) (lf 17046683706) (lf 532497) (lf 532497)) (node (lf 8781650092566125297862) (lf 1071979320820219984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144045712696787118)) (node (node (lf 114908697043081) (lf 13087801408) (lf 114908697043081) (lf 114908697043081)) (node (lf 33539064422427) (lf 98967723917358) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023641) (lf 7674584203072756809742) (lf 2023641) (lf 2023641)) (lf 17114783927)) (node (node (lf 3959644179) (lf 95667175669776) (lf 3959644179) (lf 3959644179)) (node (lf 4362592317) (lf 1004379691844468744) (lf 4362592317) (lf 4362592317)) (node (lf 794719) (lf 1153052357899960362) (lf 794719) (lf 794719)) (lf 141304358953151))) (node (node (node (lf 7305658333200028598407) (lf 3211577) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 13691617356) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 950362886877184042) (lf 13893197963) (lf 13893197963)) (lf 8255283307)) (node (node (lf 43433863553039) (lf 3277173) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996995749) (lf 113263388508236) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510223437) (lf 1153011673687425032) (lf 6510223437) (lf 6510223437)) (lf 16577896691)) (node (node (lf 1220629) (lf 12081004611) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 927837185984905262) (lf 139101174472885) (lf 139101174472885)) (node (lf 5973385241) (lf 9002947934765865107470) (lf 5973385241) (lf 5973385241)) (lf 1121531563521933528)) (node (node (lf 6509813785) (lf 864785696119324688) (lf 6509813785) (lf 6509813785)) (node (lf 1614019) (lf 1099000913752653832) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 7674701321951836094524) (lf 1892581) (lf 1892581)) (lf 141304291885248)))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 95667712540696) (lf 12148056197) (lf 12148056197)) (node (lf 5302198343) (lf 950352989393338382) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 1153035866567475262) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 3457353) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154436111) (lf 1474618) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 122608297689144) (lf 114912724033677) (lf 114912724033677)) (lf 13429788191944845590604)) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772698647) (lf 783720903766032414) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 7674485122781442850828) (lf 1744981) (lf 1744981)) (lf 139104933028069)) (node (node (lf 2080579607) (lf 107214598307894) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705591) (lf 112162266251322) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007691) (lf 7674701308757696561188) (lf 1007691) (lf 1007691)) (lf 14020088513050138345532))) (node (node (node (lf 4630618117) (lf 3195173) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 783709904489005080) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877828) (lf 1062972117538930708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798631) (lf 8781713156148537688168) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3424599) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746027) (lf 12214599734) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197523471) (lf 140752455172156) (lf 61028197523471) (lf 61028197523471)) (lf 8523735087)) (node (node (lf 5435957263) (lf 954870333587488792) (lf 5435957263) (lf 5435957263)) (node (lf 1107986125593821334) (lf 98967724851246) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002017000365523092) (lf 8707709956493916209164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 3825410069) (lf 113262784675918) (lf 3825410069) (lf 3825410069)) (node (lf 105015642808479) (lf 9371810780636921724982) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810525) (lf 1153025969352065062) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212))) (node (node (node (lf 2617319431) (lf 3178801) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 113260301500446) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560226109437932765320) (lf 950352991003951142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7047258185)) (node (node (lf 95117487743109) (lf 3342697) (lf 95117487743109) (lf 95117487743109)) (node (lf 63225878470707) (lf 116561118134336) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092016033906830) (lf 1071986468652433516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7449976913)) (node (node (lf 114358941237388) (lf 14228676692) (lf 114358941237388) (lf 114358941237388)) (node (lf 67624193450027) (lf 927840490962403374) (lf 67624193450027) (lf 67624193450027)) (node (lf 1728663) (lf 8781397854696597929998) (lf 1728663) (lf 1728663)) (lf 66528306077753)) (node (node (lf 1302559) (lf 105562780467216) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 1004393985495842824) (lf 4362575929) (lf 4362575929)) (node (lf 1827023) (lf 1153052358436831282) (lf 1827023) (lf 1827023)) (lf 140204310388927))) (node (node (node (lf 9740205138888510980100) (lf 3391803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 16644407416) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 950367284923760682) (lf 59928820162629) (lf 59928820162629)) (lf 109412288176133265261412394)) (node (node (lf 81605370723237347941498886) (lf 3408249) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 138552156323916) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436416017) (lf 936823494652919816) (lf 5436416017) (lf 5436416017)) (lf 16577880243)) (node (node (lf 1243039678052057092) (lf 136352529481848) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1135012671898681516) (lf 9371810776238875213870) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8120901705) (lf 1153051256509267982) (lf 8120901705) (lf 8120901705)) (lf 8523849851)) (node (node (lf 4362280977) (lf 810743600102359056) (lf 4362280977) (lf 4362280977)) (node (lf 46734412161093) (lf 950350790235832332) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1153025970828460092) (lf 1925351) (lf 1925351)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049348) (lf 105563317338136) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15503794375) (lf 1004407180038225934) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1153052359242137662) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3490125) (lf 1138699) (lf 1138699)) (node (lf 7449468943) (lf 13825900622) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 950367286131720252) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590605)) (node (node (lf 6420178585566483398790) (lf 878297594512916496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 7084333437505344225310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 8781388846397831544844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641205941)) (node (node (lf 10268893331) (lf 107215269396544) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672815) (lf 918844287226576968) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810643) (lf 8707800041680603316260) (lf 1810643) (lf 1810643)) (lf 139105067245805))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 9150449835259330035736) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614661) (lf 1004400584444756004) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1153052362329145452) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 12885426234) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 1004417078864248894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773485231)) (node (node (lf 139277) (lf 13087522846) (lf 139277) (lf 139277)) (node (lf 66524279136281) (lf 1116988376643207214) (lf 66524279136281) (lf 66524279136281)) (node (lf 974931) (lf 7674728317161321299980) (lf 974931) (lf 974931)) (lf 7986798647)) (node (node (lf 84122707067016) (lf 138551552344160) (lf 84122707067016) (lf 84122707067016)) (node (lf 864796144030826654) (lf 918839883542921280) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 1071950177184972842) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902529118))) (node (node (node (lf 9597689991) (lf 3162419) (lf 9597689991) (lf 9597689991)) (node (lf 129204227498123) (lf 138549069316126) (lf 129204227498123) (lf 129204227498123)) (node (lf 1663051) (lf 1004407181648838694) (lf 1663051) (lf 1663051)) (lf 16712016103)) (node (node (lf 774698310208405636) (lf 3285391) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617462112403) (lf 139650862661696) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465229) (lf 140753462091886) (lf 5436465229) (lf 5436465229)) (lf 909393)) (node (node (lf 3422724115) (lf 16644595832) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 819750793585803310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 1071934784022183950) (lf 2023623) (lf 2023623)) (lf 141303956300021)) (node (node (lf 105014031999119) (lf 116557896908816) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744829) (lf 1004407179635572744) (lf 141300197744829) (lf 141300197744829)) (node (lf 843877) (lf 140750105313336) (lf 843877) (lf 843877)) (lf 9445881518900173848766))) (node (node (node (lf 84122371432583) (lf 3326269) (lf 84122371432583) (lf 84122371432583)) (node (lf 846771849111306380) (lf 100067235512366) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 1044951123436044330) (lf 59928551661581) (lf 59928551661581)) (lf 15906726059)) (node (node (lf 87420906365067) (lf 3506553) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460757) (lf 136353267253326) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912858284177) (lf 7674701293364533772296) (lf 114912858284177) (lf 114912858284177)) (lf 66528306159701)) (node (node (lf 117110136283283) (lf 107214061125678) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 9371864819434403758126) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 1153052356423565332) (lf 16711885013) (lf 16711885013)) (lf 17114833147)) (node (node (lf 1297071879068254224) (lf 864790094165835792) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 117111747322053) (lf 950362884863918092) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 8707800054874742849596) (lf 1925315) (lf 1925315)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 900799096754339856) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1044957718492545036) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1153049060572987452) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004103) (lf 3195205) (lf 13490004103) (lf 13490004103)) (node (lf 1062952877763625100) (lf 113261375242286) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 1098994318964588586) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15772246187)) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098977826827436180) (lf 139652204838996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912656949392) (lf 8781587002582412951560) (lf 114912656949392) (lf 114912656949392)) (lf 13724936101522781798484)) (node (node (lf 810731505810817156) (lf 954870335063883822) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356211759) (lf 1135002771931267118) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117012018828214424) (lf 1071946878650089508) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 1144052860663513322))) (node (node (node (lf 873778601320824964) (lf 3277077) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10847144907794593103878) (lf 10201333784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1071979316391034894) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1153051260133146692) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3490127) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810447) (lf 17047126142) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 1062965523153518652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135037413930598572)) (node (node (lf 7600842271574514024582) (lf 918841536031588368) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015642841239) (lf 7084369466302363254814) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330671253) (lf 1153012773467504652) (lf 121510330671253) (lf 121510330671253)) (lf 134705544077493)) (node (node (lf 12282159251) (lf 1117002671837872200) (lf 12282159251) (lf 12282159251)) (node (lf 96114251527134608588390430) (lf 954875283268862028) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1728715) (lf 1153052357497307172) (lf 1728715) (lf 1728715)) (lf 141304224653533))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 127554490237064) (lf 95668115193886) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912455598217) (lf 1004410480049553444) (lf 114912455598217) (lf 114912455598217)) (lf 16577781927)) (node (node (lf 9887797105876965343236) (lf 3440993) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664227982) (lf 786490) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 1099000917779185732) (lf 113813078204559) (lf 113813078204559)) (lf 1144045712696983758)) (node (node (lf 79724190736521) (lf 1597498) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638710399027) (lf 139649520484410) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 1153052355886694412) (lf 1777875) (lf 1777875)) (lf 17114783987)) (node (node (lf 118757524668552) (lf 6420151563962208682000) (lf 118757524668552) (lf 118757524668552)) (node (lf 1144019320927797406) (lf 954873078608461896) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16980353229) (lf 1153035865225297962) (lf 16980353229) (lf 16980353229)) (lf 141304358985967))) (node (node (node (lf 13355835527) (lf 3424567) (lf 13355835527) (lf 13355835527)) (node (lf 128654538793098) (lf 1409082) (lf 128654538793098) (lf 128654538793098)) (node (lf 15772262603) (lf 1071979318001647654) (lf 15772262603) (lf 15772262603)) (lf 16712016073)) (node (node (lf 918828891648401540) (lf 3506545) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133053122248883) (lf 136352864600136) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436465169) (lf 7674485120582419595272) (lf 5436465169) (lf 5436465169)) (lf 1657385143260479568)) (node (node (lf 12013723795) (lf 918841536971112478) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656265465914) (lf 864786790262194222) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510288981) (lf 7674728318260832927758) (lf 6510288981) (lf 6510288981)) (lf 9445854497302812360920)) (node (node (lf 8191210140077751713934) (lf 783720902826508304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17181450430) (lf 1044957718224109576) (lf 17181450430) (lf 17181450430)) (node (lf 843843) (lf 140753326932024) (lf 843843) (lf 843843)) (lf 141304224751809)))) (node (node (node (node (lf 548875) (lf 3195149) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 9371873810140984098832) (lf 12148121765) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 140752454778892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 1153052359107919932) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778629) (lf 3375433) (lf 10268778629) (lf 10268778629)) (node (lf 3154468879) (lf 138550143057966) (lf 3154468879) (lf 3154468879)) (node (lf 112713566560397) (lf 1004410480989077554) (lf 112713566560397) (lf 112713566560397)) (lf 7315742797)) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 34638441930803) (lf 138555109113976) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 1153055654153191432) (lf 1728707) (lf 1728707)) (lf 139104664576213)) (node (node (lf 954862087049461892) (lf 900827140072210486) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956063) (lf 864791196093382710) (lf 69823350956063) (lf 69823350956063)) (node (lf 680011) (lf 8707709969688055742500) (lf 680011) (lf 680011)) (lf 14020088513050675347548))) (node (node (node (lf 4630585349) (lf 3490079) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 900814493675225112) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 1004396185324437524) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 8781713142954398154832) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3490133) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 112162400469046) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 140750105501756) (lf 1695823) (lf 1695823)) (lf 1957999)) (node (node (lf 1140973581) (lf 107214464548888) (lf 1140973581) (lf 1140973581)) (node (lf 855784546461073558) (lf 7600923336363444011038) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8117540287063797563540) (lf 7010609501709550452748) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9150688575524852891828)) (node (node (lf 6715326495144419672198) (lf 112163273048140) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691307167) (lf 864791188308705334) (lf 106115691307167) (lf 106115691307167)) (node (lf 1663131) (lf 8707709970787567370278) (lf 1663131) (lf 1663131)) (lf 9445872513900345131228))) (node (node (node (lf 7231862348606289805445) (lf 3260715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 105563719991326) (lf 58827831894059) (lf 58827831894059)) (node (lf 128107132035209) (lf 1071979317867429924) (lf 128107132035209) (lf 128107132035209)) (lf 8121032807)) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 167130062766096) (lf 109964048269376) (lf 167130062766096) (lf 167130062766096)) (node (lf 8191291231262545068174) (lf 1062977070374420584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144045712428351662)) (node (node (lf 79724123619464) (lf 13423370312) (lf 79724123619464) (lf 79724123619464)) (node (lf 67624059232299) (lf 864790096179101742) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777815) (lf 8781388847497343172622) (lf 1777815) (lf 1777815)) (lf 16577781943)) (node (node (lf 10671579283) (lf 12080775184) (lf 10671579283) (lf 10671579283)) (node (lf 4362592313) (lf 1004380791356112904) (lf 4362592313) (lf 4362592313)) (node (lf 778319) (lf 1098976173398360114) (lf 778319) (lf 778319)) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3227961) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 13825835086) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772246155) (lf 1004406082405629994) (lf 15772246155) (lf 15772246155)) (lf 7315742763)) (node (node (lf 43433863667727) (lf 3342709) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995733) (lf 116561923440716) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436448785) (lf 7674593206973476683784) (lf 5436448785) (lf 5436448785)) (lf 16846332147)) (node (node (lf 46730922074131) (lf 107215270019136) (lf 46730922074131) (lf 46730922074131)) (node (lf 139101174472877) (lf 954858784151781422) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510288969) (lf 1153035863346249742) (lf 6510288969) (lf 6510288969)) (lf 1153058410315186392)) (node (node (lf 4362330129) (lf 918828891647868944) (lf 4362330129) (lf 4362330129)) (node (lf 1630403) (lf 140752454746120) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 8560145037491505184828) (lf 1925349) (lf 1925349)) (lf 141304291852480)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 12080840728) (lf 15369412773) (lf 15369412773)) (node (lf 6912860231) (lf 1004396184921784334) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 8707908142365311565886) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490069641) (lf 3375437) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 12886376512) (lf 7449468967) (lf 7449468967)) (node (lf 130306960662733) (lf 130856849883192) (lf 130306960662733) (lf 130306960662733)) (lf 139104127639757)) (node (node (lf 113810124955783) (lf 3473791) (lf 113810124955783) (lf 113810124955783)) (node (lf 65424767508519) (lf 94568603664414) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 8781289767206029213708) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028053)) (node (node (lf 3691192343) (lf 1135014320695902262) (lf 3691192343) (lf 3691192343)) (node (lf 34638576082975) (lf 116560312827962) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007643) (lf 8781505953182282924068) (lf 1007643) (lf 1007643)) (lf 14020088509751603462204))) (node (node (node (lf 2483200005) (lf 3227941) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 819754098428919832) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135164195684672269221896) (lf 1004393987374891044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 1153051262549065832) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403045515) (lf 3473751) (lf 10403045515) (lf 10403045515)) (node (lf 131403384971407) (lf 136351656640566) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 1004410481794383934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449731119)) (node (node (lf 1140957193) (lf 107212585041944) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220062870) (lf 819750801236213806) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729171) (lf 8781496932788888633356) (lf 729171) (lf 729171)) (lf 8523817079)) (node (node (lf 31337759285257) (lf 116561319559252) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551833775) (lf 1144019866924613690) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321749) (lf 8781713119864653971494) (lf 6510321749) (lf 6510321749)) (lf 9335178535360133824700))) (node (node (node (lf 2617368583) (lf 3211569) (lf 2617368583) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 116558836432926) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560262138234951729288) (lf 1004396186532397094) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8121032777)) (node (node (lf 112709673787525) (lf 3391851) (lf 112709673787525) (lf 112709673787525)) (node (lf 11289920815357227327522) (lf 12885688384) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1712209) (lf 1099008066416705644) (lf 1712209) (lf 1712209)) (lf 909421)) (node (node (lf 114358941237384) (lf 786467) (lf 114358941237384) (lf 114358941237384)) (node (lf 94902964506261946789871642) (lf 954862088726675502) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827015) (lf 6936741461720796839950) (lf 1827015) (lf 1827015)) (lf 13872496543863466164312)) (node (node (lf 4228112399) (lf 109960827043856) (lf 4228112399) (lf 4228112399)) (node (lf 4362575929) (lf 950352988990685192) (lf 4362575929) (lf 4362575929)) (node (lf 2089183) (lf 855787287454646328) (lf 2089183) (lf 2089183)) (lf 9445881521099734106334))) (node (node (node (lf 9740205143286557491204) (lf 3178813) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 16912842876) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1004410480452206634) (lf 44535388872717) (lf 44535388872717)) (lf 16040960235)) (node (node (lf 81605370723245044590043146) (lf 3424633) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 134702322573461) (lf 139651667968076) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223377) (lf 7674692286165279014920) (lf 6510223377) (lf 6510223377)) (lf 16846315699)) (node (node (lf 1243039678253408260) (lf 138551552737404) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 138551351550132) (lf 7600959373956556062766) (lf 138551351550132) (lf 138551351550132)) (node (lf 5973286937) (lf 8707709960891962720276) (lf 5973286937) (lf 5973286937)) (lf 8389615675)) (node (node (lf 6509764625) (lf 7379481334988652527632) (lf 6509764625) (lf 6509764625)) (node (lf 97926681079912863791333380) (lf 1004393985764278284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 8707746011679214305340) (lf 1990887) (lf 1990887)) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 1004410478573158414) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 8560226106682844512324) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3359055) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 14228553812) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 1004410481660166204) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573)) (node (node (lf 7600770206283894702214) (lf 98965710462992) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855654) (lf 98966650175518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 1153011673955860492) (lf 134704738771141) (lf 134704738771141)) (lf 136905641074869)) (node (node (lf 10671562903) (lf 918844288233209928) (lf 10671562903) (lf 10671562903)) (node (lf 69823216672799) (lf 927851486481334344) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810635) (lf 8781587017975575740452) (lf 1810635) (lf 1810635)) (lf 139105067245757))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 15637733513) (lf 954846690329395224) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 122606552809508) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1153055660864077932) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3440987) (lf 13624500363) (lf 13624500363)) (node (lf 131404458745999) (lf 13422362682) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 1062972120357503038) (lf 131405666967751) (lf 131405666967751)) (lf 140203773452495)) (node (node (lf 5435957261) (lf 1597612) (lf 5435957261) (lf 5435957261)) (node (lf 66524816023577) (lf 1144009974407479342) (lf 66524816023577) (lf 66524816023577)) (node (lf 974919) (lf 1153029266142167052) (lf 974919) (lf 974919)) (lf 16712130803)) (node (node (lf 972861642219094152) (lf 1135043458626453624) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019871287656622) (lf 927847082797678656) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8389369941) (lf 8707709972986590625834) (lf 8389369941) (lf 8389369941)) (lf 14093884496544902398014))) (node (node (node (lf 10134560903) (lf 3195187) (lf 10134560903) (lf 10134560903)) (node (lf 95669055742090) (lf 139648580960286) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302231115) (lf 1004410480183771174) (lf 5302231115) (lf 5302231115)) (lf 15638257865)) (node (node (lf 918813498284261508) (lf 3375473) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 112163608428616) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412361) (lf 5239505895649074839560) (lf 53331750412361) (lf 53331750412361)) (lf 7315726417)) (node (node (lf 82814444134824463330082835) (lf 16913031292) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124557991190806554) (lf 7600878309163263246382) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1630359) (lf 140747018272782) (lf 1630359) (lf 1630359)) (lf 141303956300009)) (node (node (lf 999886538786652302) (lf 9664462864) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953567420) (lf 936823494854443016) (lf 12953567420) (lf 12953567420)) (node (lf 876645) (lf 1071961172301299768) (lf 876645) (lf 876645)) (lf 9408965512754617893054))) (node (node (node (lf 9731907719) (lf 3162431) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763674276) (lf 11677417518) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 1044957720505810986) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846282987)) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 139651802185806) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 1153025967338799112) (lf 114912724066449) (lf 114912724066449)) (lf 68727329415253)) (node (node (lf 99516071190661) (lf 878307492130979886) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738356244535) (lf 927837187193028654) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 7674593222366639472676) (lf 14564368537) (lf 14564368537)) (lf 16980599027)) (node (node (lf 303139) (lf 9371765723749927010320) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 1004406080392364044) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 8781587031169715273788) (lf 1990851) (lf 1990851)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 90119) (lf 90119)) (node (lf 160531180961796) (lf 7600977371862391160848) (lf 160531180961796) (lf 160531180961796)) (node (lf 8412670172896167502018) (lf 1071979316256817164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 8781713131959281877052) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3227973) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 116559910174766) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1099000916034355242) (lf 130306155323595) (lf 130306155323595)) (lf 9224444023324234301610)) (node (node (lf 96217938927759) (lf 3441021) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 16643981408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 696403) (lf 9002947931467330224136) (lf 696403) (lf 696403)) (lf 139104933028083)) (node (node (lf 954846693886673028) (lf 107214061436974) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356211743) (lf 9372062977818008420398) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 140748494667812) (lf 761931) (lf 761931)) (lf 2072701))) (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 136349643374616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 140752454795278) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 8707908152260916215888) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033287691) (lf 3391829) (lf 5033287691) (lf 5033287691)) (node (lf 61026049777679) (lf 12214288438) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 1062972120223285308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1067481769849749676)) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (node (lf 135802505322675) (lf 9371765731446508404766) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007206549) (lf 855760899175546892) (lf 134705007206549) (lf 134705007206549)) (lf 9298276040563618513108)) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 106115691372719) (lf 1144026467618766924) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056403) (lf 8781415882289246978086) (lf 2056403) (lf 2056403)) (lf 141304224653501))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (node (lf 15570616456) (lf 12080889886) (lf 15570616456) (lf 15570616456)) (node (lf 128107668906181) (lf 1004417077119418404) (lf 128107668906181) (lf 128107668906181)) (lf 15503777959)) (node (node (lf 1207006482650996746) (lf 3473761) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 532527) (lf 16643981370) (lf 532527) (lf 532527)) (node (lf 131405532717199) (lf 1062965524495695952) (lf 131405532717199) (lf 131405532717199)) (lf 1144045712696983726)) (node (node (lf 114908697059469) (lf 12885426211) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638710399019) (lf 1117002670294368328) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 1153055654421626892) (lf 1827033) (lf 1827033)) (lf 16577880247)) (node (node (lf 1269787) (lf 86871082516496) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 927853679867445324) (lf 1581121) (lf 1581121)) (node (lf 138553297895628) (lf 1153049059365027882) (lf 138553297895628) (lf 138553297895628)) (lf 141304358985919))) (node (node (node (lf 11208417415) (lf 3506487) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059301) (lf 12886310976) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 950357389318963242) (lf 13758980235) (lf 13758980235)) (lf 1117020816129425608)) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (node (lf 133052988022930) (lf 138551887888456) (lf 133052988022930) (lf 133052988022930)) (node (lf 53331750395977) (lf 7674512142180183867400) (lf 53331750395977) (lf 53331750395977)) (lf 1990771)) (node (node (lf 12013756563) (lf 107212987695134) (lf 12013756563) (lf 12013756563)) (node (lf 173731159212093) (lf 900815587818029102) (lf 173731159212093) (lf 173731159212093)) (node (lf 5973385289) (lf 8781532962685419290638) (lf 5973385289) (lf 5973385289)) (lf 1153058410315284712)) (node (node (lf 2080579601) (lf 98967590404112) (lf 2080579601) (lf 2080579601)) (node (lf 17181450428) (lf 1062972116733624328) (lf 17181450428) (lf 17181450428)) (node (lf 942187) (lf 140753461166136) (lf 942187) (lf 942187)) (lf 141304291885304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 86871619387416) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 1004392886386851854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1153055657642852412) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 3408201) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468971) (lf 139649654702126) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871693) (lf 1071979318806954034) (lf 130305886871693) (lf 130305886871693)) (lf 7315693645)) (node (node (lf 113810124955787) (lf 3383707) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 139654620758136) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 6936615359831718608908) (lf 1990867) (lf 1990867)) (lf 139104664576181)) (node (node (lf 954862087250813060) (lf 918841538581725238) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638576148527) (lf 1116992775226589238) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007699) (lf 8781496945983028166692) (lf 1007699) (lf 1007699)) (lf 14020088513050675347516))) (node (node (node (lf 1409392645) (lf 3277089) (lf 1409392645) (lf 1409392645)) (node (lf 12282290311) (lf 918828892184739864) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 1004410478975811604) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1153051260938453072) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3359063) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 113261912113206) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 140751649865788) (lf 61028331806735) (lf 61028331806735)) (lf 7449960527)) (node (node (lf 1140973577) (lf 878301993096364056) (lf 1140973577) (lf 1140973577)) (node (lf 1107989974220161190) (lf 864777996316704798) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406036) (lf 7231970430594467725324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298262528114529304756)) (node (node (lf 1253401) (lf 1117004870861127756) (lf 1253401) (lf 1253401)) (node (lf 140200686117039) (lf 1135007169977466934) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056347) (lf 8781496947082539794470) (lf 2056347) (lf 2056347)) (lf 9445872513900345131196))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 58827831861259) (lf 109961766567966) (lf 58827831861259) (lf 58827831861259)) (node (lf 8560262142083443769540) (lf 1099000915631702052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 66527500755017)) (node (node (lf 112709673787531) (lf 3195235) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1071984269629177960) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372022478413690945710)) (node (node (lf 936828446616682632) (lf 13691805772) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638576115755) (lf 900818893198131246) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 6936723447322287325198) (lf 1728711) (lf 1728711)) (lf 9372063017957968363702)) (node (node (lf 10671579275) (lf 100065222246416) (lf 10671579275) (lf 10671579275)) (node (lf 4362592313) (lf 1004384089891045384) (lf 4362592313) (lf 4362592313)) (node (lf 1040479) (lf 8707709977384637136946) (lf 1040479) (lf 1040479)) (lf 140204578889919))) (node (node (node (lf 40133852274697) (lf 3277113) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884139) (lf 14228488276) (lf 130304812884139) (lf 130304812884139)) (node (lf 8634004080183119200394) (lf 950363986388828202) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449960491)) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702859460787) (lf 13690994764) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510223433) (lf 7674611221371986198536) (lf 6510223433) (lf 6510223433)) (lf 16443662515)) (node (node (lf 46730922074117) (lf 112163273670732) (lf 46730922074117) (lf 46730922074117)) (node (lf 139100905971885) (lf 95663954542638) (lf 139100905971885) (lf 139100905971885)) (node (lf 8120967257) (lf 1153049057485979662) (lf 8120967257) (lf 8120967257)) (lf 1153058410180968664)) (node (node (lf 6509813777) (lf 927836090902626320) (lf 6509813777) (lf 6509813777)) (node (lf 1663171) (lf 1004380791624548364) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 8707718990081450033212) (lf 1990885) (lf 1990885)) (lf 141304157634752)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 100065759117336) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302181895) (lf 122605076414478) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 8781695118660283990078) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490135177) (lf 3391821) (lf 13490135177) (lf 13490135177)) (node (lf 4228243471) (lf 13423247432) (lf 4228243471) (lf 4228243471)) (node (lf 121510062301325) (lf 17181696056) (lf 121510062301325) (lf 121510062301325)) (lf 139104127639725)) (node (node (lf 113811198697607) (lf 3506559) (lf 113811198697607) (lf 113811198697607)) (node (lf 34638307680295) (lf 1144008873956327454) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 1152999579327774732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104933028021)) (node (node (lf 3691175955) (lf 1144021519950659638) (lf 3691175955) (lf 3691175955)) (node (lf 69823216705583) (lf 918839889180065856) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608356753915930) (lf 7674728330355460833316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224768245))) (node (node (node (lf 4630814725) (lf 3260709) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 864790094702706712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485877768) (lf 950352990869733412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1153052362060709992) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3490135) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 138550679928886) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 936853181668393022) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826438094895)) (node (node (lf 1140957193) (lf 1135014318682636312) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558553) (lf 864786797510000686) (lf 35737953558553) (lf 35737953558553)) (node (lf 729159) (lf 1153024868095590412) (lf 729159) (lf 729159)) (lf 8121147447)) (node (node (lf 3825410057) (lf 1144030866671910996) (lf 3825410057) (lf 3825410057)) (node (lf 140200551833759) (lf 7527172407557188288576) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 1153051258119880742) (lf 6510321741) (lf 6510321741)) (lf 9445872510601273245884))) (node (node (node (lf 4764852231) (lf 3244337) (lf 4764852231) (lf 4764852231)) (node (lf 96218878664843) (lf 10603986974) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769480) (lf 122606687027238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13282196222757368004680)) (node (node (lf 112711552868493) (lf 3178861) (lf 112711552868493) (lf 112711552868493)) (node (lf 11289920813158002606098) (lf 136352327729216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 44535523156041) (lf 140753327874156) (lf 44535523156041) (lf 44535523156041)) (lf 7449944145)) (node (node (lf 114358941221000) (lf 786499) (lf 114358941221000) (lf 114358941221000)) (node (lf 94905178124558541550665770) (lf 98967724228654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023647) (lf 7674647253467540111374) (lf 2023647) (lf 2023647)) (lf 13872496543863466033208)) (node (node (lf 86441664369572064459407374) (lf 112159850332176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532541) (lf 1004396184519131144) (lf 532541) (lf 532541)) (node (lf 1826975) (lf 936852081955274808) (lf 1826975) (lf 1826975)) (lf 9445881521099733975230))) (node (node (node (lf 9740205143287027277830) (lf 3244349) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 17047060606) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 950373881993625642) (lf 59928820162573) (lf 59928820162573)) (lf 16846266603)) (node (node (lf 81605370723245044590043142) (lf 3449251) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915996881045) (lf 116562057658446) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858317001) (lf 8707709954294892953608) (lf 114912858317001) (lf 114912858317001)) (lf 9224480056519836713138)) (node (node (lf 99516071190675) (lf 139651064365182) (lf 99516071190675) (lf 99516071190675)) (node (lf 138551351550124) (lf 900815589428756526) (lf 138551351550124) (lf 138551351550124)) (node (lf 8120901657) (lf 8781505944386189901844) (lf 8120901657) (lf 8120901657)) (lf 8523833403)) (node (node (lf 6510092313) (lf 783705506442493968) (lf 6510092313) (lf 6510092313)) (node (lf 97926681115941660810297348) (lf 950352989259120652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1153029269363392572) (lf 1892547) (lf 1892547)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 3358995) (lf 1204363) (lf 1204363)) (node (lf 56628540137479) (lf 112160387203096) (lf 56628540137479) (lf 56628540137479)) (node (lf 15503843527) (lf 1004417075643023374) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 8707800059272789360708) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3408207) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 1474656) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 950373883201585212) (lf 130306960629901) (lf 130306960629901)) (lf 130307497500845)) (node (node (lf 7600842263877932630150) (lf 878301992559493136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 918833290633904158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 6936723446222775697420) (lf 119311307415701) (lf 119311307415701)) (lf 139104664461525)) (node (node (lf 10268893319) (lf 927851487487967304) (lf 10268893319) (lf 10268893319)) (node (lf 69823216607263) (lf 954873084245606472) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056413) (lf 9002947946860493013028) (lf 2056413) (lf 2056413)) (lf 141304224719085))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 15637717129) (lf 9150539907251877609496) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 950362886474530852) (lf 110514274869385) (lf 110514274869385)) (lf 16577847527)) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 13690830906) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858267791) (lf 1071979319612260414) (lf 114912858267791) (lf 114912858267791)) (lf 140203773452463)) (node (node (lf 139273) (lf 13087653934) (lf 139273) (lf 139273)) (node (lf 1405158271937331224) (lf 100067639132214) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 581655) (lf 1153035863212032012) (lf 581655) (lf 581655)) (lf 17114800375)) (node (node (lf 118757524684948) (lf 1144052856904466556) (lf 118757524684948) (lf 118757524684948)) (node (lf 1144019871287656606) (lf 9150539929242110165056) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389369933) (lf 8781496949281563050026) (lf 8389369933) (lf 8389369933)) (lf 14093884496544365527102))) (node (node (node (lf 11208302727) (lf 3227955) (lf 11208302727) (lf 11208302727)) (node (lf 128654538801323) (lf 11678351406) (lf 128654538801323) (lf 128654538801323)) (node (lf 5167996939) (lf 1004417077253636134) (lf 5167996939) (lf 5167996939)) (lf 136904835899593)) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133602810945683) (lf 113263120072776) (lf 133602810945683) (lf 133602810945683)) (node (lf 5436465225) (lf 7010393326728413020168) (lf 5436465225) (lf 5436465225)) (lf 893033)) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 819750796135940142) (lf 1548349) (lf 1548349)) (node (lf 2023575) (lf 8707709957593427836942) (lf 2023575) (lf 2023575)) (lf 141303956283625)) (node (node (lf 999903581552459926) (lf 136349106503696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 950373879711924232) (lf 140750441922748) (lf 140750441922748)) (node (lf 942181) (lf 1098982770468175928) (lf 942181) (lf 942181)) (lf 141304359002361))) (node (node (node (lf 110510650499207) (lf 3211583) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 105564793733166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 1062965521945559082) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943819)) (node (node (lf 113809185431691) (lf 3219847) (lf 113809185431691) (lf 113809185431691)) (node (lf 846776247694688404) (lf 14227865684) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 114912791199944) (lf 7674728314962298044424) (lf 114912791199944) (lf 114912791199944)) (lf 68727597867093)) (node (node (lf 117108257235077) (lf 900827139535339566) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244527) (lf 954858784957300782) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711885001) (lf 8781397866791225835556) (lf 16711885001) (lf 16711885001)) (lf 16980599019)) (node (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 1004407179904008204) (lf 125908377215173) (lf 125908377215173)) (node (lf 1089999768121016514) (lf 1153035866433257532) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p33438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33b4677820104e609d46708d030cda095442388490fe61fdc429883f16960c2c111822119e618c402a8d0519ca0af467d83cd02760b325a5c20d05c527ce67989f3041a026c48e8e6119da33bc1008e9119e20c3c5a58cf504ea340c33682551092212c3fb87fb107e217c11182210bc63a3a5a5c34916953a464f9820d0136007c48e8e6119da33bc1008e911df633d417182e7061617d4111883f0fee212476682550cde341277dc20d0136007c48e8e6119da33bc10082751a0619b412a88490fee20fc77cc22306160b8a748c9f3041a026c00f891d1cc233bc10085e104aa211c3f9886905c63a4418583d91da7391419f4ecd803e247467783d3169a2d2c17182e7068e17e467d83ab0d8d3a662fc86c69d2b1e2c6814e7b85e23a2c67849f3923a398452f49e985ae3a5411047f18fe2003a48eccf3123a27cc10a89e907a60f3467a8cfb1dd20be41758ce71a0e33c40ad86e9040639ec6768ed3061e0b5c42e87f7107e088c110863100aa341467282b31d9d39ee67989e9079a33ec48e82ab1e02097a4f4c91d1cf633ec4f48ced05563a6405880b719c20544672812d13ca0a6c682868104bd27a673d8cfb123a27a412e8263056627ae33d8e4293d333cc4f4830f19e23b4c18581ff123a007c05880b705d2338467285f9025a097c1668eb51df527a673d8cfb123a3a6405880b719c20544672812d052627944f583a713d13a6673d8cfb1d9a0acc74c8e429d9b247412e4e7b923a33cc76687f3107a3c0c67681ff05220c4477c8223044218c402a8e7a9e073c2c05880b71e053c2e11d8d01123a1b7c36c8d031a0a19ec15782609e07338411d8d01123a33940a88297025a3c0c4f24ecd90a63b3405880b719c2339414b8ed9825a0b32766ce991d9a214c4f98213123a098414382cd1c86049c15a80db19ca04b46704e99923a3a624f9c91d13e63c2c30d821b0086279c15a8e430cf63b624f3cce119ca054409689e69e1727cc68082471e070abc73ec6d91a0927ce48e8e7d19da08ec68089f304c23c0633d8ecd8d02390a4f9cf03123b09a41068ce1123a3c2c12d80b719ca3c040a8812d19da27cc14b829b1d9a33ec75f8d049e1724741358f098d9a390a783c6371db50b560ff830f05a92476135891d056a390a48ec28719e6099c67a83d304d23384106826b19ca0544096891d059a214c3f9883d1df633b41578e429df70a1c77c805519f63bec1124f05907a23f442982cc9e07004c74147f58fea003a780ce7d04d23bfe6708ce502a204b414989f290ef23bc43b4e7d9cfa2cca77ec1ff050e088c112831700aa33ec1588ce49df718c41598d049df30a1c0ff83110446088431880551a0a0ad46724ef78f0e1a9277ac6830b613bce0568ef182623392777c5130a2a33fc776c3eb081f12742074eeb87d2183c28a83f89dd3011c17b821a9047208c477880e9dcf126c24585b090b71fcc42d82d69dcb23f442d4ee387920d1c1b147b78f9a0ef23d7c7af0b3e1eda770cce1013e00bc09d80c29dbf0fac2074edd80d2158276dc7cd0d8d23ae46d88ea9db3004c1314ed7901a3b5647f88549da70a1c14a82931da334146728ecf816e1b32766c2870be6190c1328d05016e0a6c6724e7f9d2e39fa46cc7fd11b13b2e47e883c9d931fec4204ec78086086a762c2751d0120be46d882e9d87011c312821a80cb0fb403284c90c82108a760c66d04a53afe36387cd1a113af63518ebb8cee19e42d84eb987ee33fa75bc87f07461b7c36c87b91a06341433a86c69d23058c17180471d213ad641e88fd10a53ace0d583349d633ac41298ce10cda09dc6814eb1813e0942757c6751a053ab647f88489d570d1c1a78cf105d633d2754c09f06c6094474b88749d4f23f44344ea59d2e202a751c2eb1ced3a861f5804b0c4e102a74fc7cd0fd93a76289851519fe3a6e1f5804b0c4e103274cc67b04c53a5e47e88469d2b20fc749c8ff10b93a460c68185034215f40e14e8f80120b5a255c54d06691296255859d0949204e45f88129d1b203c443c8ef110d3a2e1878cf29d1323bc41a4e878dde0b9a742c6250dde0b9c00a821a9d07086c3108e818dbe340a73fc80b019139f614982951cf7339468280b71cf31a041304e7785c60b9400a85ef04351aae13c86a98d5217b43554e758402015414e82249053243c4144e738c6e199a738c6190ccd048e30f87ac8243048400c81228e5b1bbc179872c9cdf014c31782249cdb091c120861b0ccd39ae37786170e4d39a605b8e678cf60992732c6430cea1b3a731c8f91127238c4494e6199da0a246774e4f8ba6393a223c2af1cbd10f6223843d0ac1397e34086c89cbb19f43624e5b9c96079472cc1cf0049116620d841d046d114e22c854908a519fe1f585290c46103a33ec67f0cfa16c272bc581038539564618e53920a229a452c905118511fe22e847e8f9f17542b087cf0b61200640088a49ca3174c20c846309ee1332727c41909a11b3634082648d971b342f986ca9c9b160c0e141c5905a232c48b41bb838a15340dd4e4b834607340f24e49857608da34dc6170ccd1a5634a869b0bfd391e34b869d0bfd2e3e2bb833b0ead1b4e36b86d31c0128e651c8b99066e2e3a722cce7036633ca721cd050daa340a059c0af016616c2151c20105460d1c1294e4183fa082a71fc04101b9) (ReplayFast.packedGroup 6 0xe9c73b45e585d63a8c59983a716850dce1e383d319ea342417583730f4e390a127c21f19e624747308ced19de08041278d050cde1794112800704aa211c3f9885307b2247473082cd1c8609dc09d8ce08bcb24746778d050cde080441f87f71092095404f8ce104ee390a127c20d043e091c679891d1cc233b467782010c6e093c1858223107a20fc3f987f710a621242f28ce5014a09543368d0304ea09dc67a8ce11dfe05441e9812d074e27ea2f2c30b041a247473082bd0e5a0f645a6801b07563a64173424f848e24747308cef040217947588705049e2c4a382c20d123a398467782010bca0b8c0b18ce7048e18dc67982550cda340c13a827719ea338401783d30e0a235e1668ed70185203647f880c8e0b044448e8e61024e04b446b8ce48bcb091c10f891d19da33bc42487f7107e39d467282bd041a0b942fc834b9e0e342210fc24719e624747308ced19de08042f085e50c6234141a5870506160c3c10f831119e233ec589884710961fcc3fd88530ff227a41e98cf504e62d2c670815902c6027c007802f19cd2c4e106891d19de080412a809f014a0b946708ce50bf21bbc1398277057a341c67a8d031e0e1e2c3d78b5893d333cc6768705062233ec1878cf106160d2c10686311a0a18ac088891d1cc20b340938ef111af0af45a682e30036046c1d886c70bf20b92382c34b041a33b43188d050bc6091c679891d1cc233bc1008705000e002c04f80a504423384672883d107e09cc3f987f719ea214c424885d1d620b5c1a38cf119f6342415e872d1e0e006c2fc82e68e0b0d2c106820f19da18c4682862b0bca17842ed8cf3022224747308cef04023a3c12a8cf1108e21243f987f710a621a4441883f04420004027805519ca1cb467d83cd0e0a0d0419f8ce70ea206bc0b1818b1cda0094289842507d63ae2396c111123a398415e8b4907b20b345a681270752046a382c16b123a398467782010bc2095442387f310d233cc1e68ed2869733b43188d050c5617942f085db048e186c679891d1cc233bc100834b004e010c0258047042633844f38cff19ce2ccc04f82bd1d1e095467d8cf1108e0f3418887f310d2220c1a087511cda10941fb85130a2a1cb4683434b8bc6091c30d891d1cc233b4677820104360d2c3828cf505d63ba46788ce71d1e056c00389e88e0b0d2c123861b043633b43188d050bc233cc48e8e6119de08041e9870504a609547558007014a33ec1108ce5057a20f459b8b350fe60ea4429886916260b343ffc1e7067d1c1667983d30696091c30d821b19da24747308cef0402211c42487f30fee21a441f833f0442001c7478cf105e239121a5c2470c36086c67686311a0a18cc31585e30bc2176c679891d1cc233bc1008bdf17c60c3c1888e7b19e2339c17582f319ea341c1e98705069a0d2c46b802305be059c2ff86750cfa340c2d9878b0ffe095442389f38fe621d41b347ff99f6341468487cd123a33bc5f08bdd015602942cb8ce511760af43ff8b3d12221f0246bc91d1cc233cc123861b0bc233b43188d0504360c3c67882eb19ea0f4c1888cfb061633bc10082e90bf2235c3f9884704aa029467282bd1e0e0f9c59b48d799e6091c30d821b19da0c3c67882eb19ea0bcc683830b10ea3bca382c3d3123a33bc1008ea904a6338442387f310ea239c1b287051d29044674885e31d1633c408889f3002624747308ced19e6091c30d821b05e20bac1798ce719ea341c1e98ecd108e1fcc429887511ae239c16681271df23a442ed86311a0a3b8c672812d19c2039423887051a061e2c34947058cea3bbc77b87049de70f4c1b3878b05d2340c2fc8ef69dc7247467782bd1dc633ea748ce8b19e2004c08882470c36086c48e8ecd108e1fcc40582f119ce3a446768ef319dd3be60098111048e186c10d8ecd108e1fcc4058e8b19e20bc46738e91123a33b467785e11de739d467280ad1dc13b3674889f3013624747308ced19de080412882551d5617843378cfb1cea341415e8ce49d233a2c67881110136004c48e8e6119de080441e883f0fe61fdc40588e7109209542ee85e70cd219b4681862104360bc41798ce71a0e3bdc7708eef0e093a2e088809b123a39846768cef04023a2c41f87f71092217412882550692179c3368cf51a0618847748ce719e6056c18782d69d17026c747891d1cc23a2a747c91d1cc233b467782010bc2178c12a884910961fdc3fd8cf3107e217c7474111813624747308ced19de08040888cf10746212442587f70ff620fc42f8e910bc633cc747c30f1d1e0882748c91d1cc2026c0888cf1074621243fb883f1d1733b467782011d16088a1d1c91d19de08047588255069219b467a82751a05044604d891d1cc233b467782011d2204441d18d03050219b4056825519ca21fe4258ec91ce90e8e0888e9119ea08344f9809b003e24747308ced19de080413b8ce11df224746778201107a20fc3f987f710a621247588255068e19bc67d8d05057a33cc67283d31db104467488cf513e6026c48e8e6119da33bc10085e10c5618c412a8d05108e21243f987f719e6214c43f83d3059a3b3468182770cea33840968ce502220af43628cfb0f720d1c18883a29d9b24747308cef0402026c2f08255108e1fcc4298e9119ea33cc1e982cd0d123bcc1404e9193e6026c00f891d1cc2)) (q (ReplayFast.packedGroup 6 0x1b1c3dc81e7074925ae67983cd12d6279c67289e9016233844f9c12d13d70e8c4b682cc93d31b344f5826493cf02dc7348f0892db3b54419496b85320a5c76848838c7a220a48ec6430d8d23b605d85b081cb3bac67f40e181c2004c072487790ee20d2473c583038123460b182ed10ba0b9c2fc86f30d4a1e9c3b4488380c608da43dc5830e7e1daa14fc66f053d21e66828ce5054b19bc15280a504a90e8e07c8ce903fa0e8a424c055053a07f442482250bb6178410487fd0e5921260fe883d107e23f447f8831109208242ee872c874708241b982070c1a341c1d18d0290eb236c43c48698c6e1b1a42ec16305ea3a1a396c0a5053a095214fc29f0c621cb242dc743108315fc332876a8ffb3a5c41847fb917e22223fbcecb10611fce247849f0b611dbe5238a150ecf07ac54f47058cda1a4a33fc6390bfd18b620e802484a30a3405282508bcf17cc2fc823700360ba2151c66f05450bc614382f1081f006400f82370bea0ba2178c287081e08dc00d806305d233942fc828d05e1103e14385f30c860994682828f19dd0e8e30e80f919d2009c01b8035006233fc6738ce107d614a4207437383fa184410442f9813a0bde09680c284a307f412842f184ca33ba16ac5790ac1093e02485290319087e024867e81f32474677820101f208ec6798d01043e093c16a8cf507a60bc467d83471d62211c42487f30fee214c16686d90dbe3414681864304ee33840968ce500c60aec724830b1d6d0bc607c821f047634041788ce104ee3a02178c0f905aa087c11d8d01123a030414086d91a0a190c15c86751d7d0b5610f80f904763b14680424f923a0b54677421f81f22474677821f0cda19bc6818d050c42093c10d804313ce0aec599824d1681093e07c891d19de087c3378d050c8619a42f08cf305e233d41758cf105ee0c341278cfa85e32474677821f0cda340c31086690bce177407c823b1a0233cc1e982f119f60d1c3528d090f0e1e7c1b28d0710f61d4c38087fd11d90bc607c891d19de087c3378d050c8619a4127c2b91d7d087e07c823b1a02087c3168d0505f233d41b9824f05e233ea17cc0f90476340410f862d1a0a0be41d18b330576279c0218e8287470be4679891d19de0a2c3828cfa85f3247467782d501f233cc11d8d0105f2341c3a982eb19e2087c3168d05074633ec15c8b3b0bca0f6c1ec8b368bcb1d9c2a5876e874733cc48e8cef04020f34755830d04a60d047538846843f247467783a319ea087c67d828b0bca0bac3fd8cf08bcb03e4679821f19f62474677828b166608a459f830d1cee33c210fc3a319ea03e467985e519e2210410f830b05ee1c161ec885c85ef2474677820105ee0be46738d0702b61ba442d870490bb2d0c1ed8d08908303e41d18cf50bca33c411d8d010ff62ccc15c8e7c8ff703e411d8d01123a33bc10082f705f2339c68386e90c061c143f98847119a095400685e88e0b03e4679823b1a021d4c30188d111ce195c38184251d3917961918ea2874703e411d8d0106e6093c67d8e7d05e303e419182b90c8608dc00d82e90bf23afa10fc0f9123a087c677424f849e2474677828b1d560bc21b9c91d19de33c41a482f105ab0a2c16a8cfa85e3093c10a80f919e60f4c11d8d01123a33bc1008253108e1fcc43a83650db21b7c3c38d051a0619d435242d581f22474677828f1a0a190c143823b1a021b7c7578ebe849f2474677824f19e20d245a0424f81f233cc1e9823b1a0224746778201049e33ec145834704a6211c3f9887506ca1b6436f8d051a06188433a8ef6849f03e448e8cef05e20c8c10fc28f051a341467281118c86018c72440f9923a39846768cef040233cc123861b043e03e4678830f044620fc3fb884910ba044467a834905aa179c12941118222247467782011dd2339c0ad82d70bce1ba412a8d07013e0be47638ce08223247467782011d620e8c1a4809f19ea09cc67040f9843e33cc48e8e6119da33bc10080f919f60c44111883f0fee21240888eb1068e33d4139827519c2340c04f866d04a9044648e8cef040233b4730821f19e603e467d8311044620fc3fb8849107a1fcc43a83cd048e186c08882eb1d5633d41298ec106ca19a477b8d02822333cc67680f919f60c441e6891d19de0804730821f044620f43f9886906821d4441f87f71092220c123861b12d62ccc10d82bf004e010c02580470c6e338467f8ce71cda027c21282550bba3a141fb85151a0d03e6123861b19e62474730824f022203e41e98cf505d62ccc10d82bd0086279a07cc24f043e24747308ced19de179467a82f105e6341c07c8d030cda1e2c4f9872c85e31c145a140f997c6091c30d81110c6e19d412786a506e61a9c2e2891d1cc2179407c82f10f610dce2d5877d0fa217fc36386c507da0af426642f1848e18dc3e68f070fca1b1415e8e511cd903e612782470222186c33a86a70d4a171448e8e610bca18dc10f8ced19de2d0c4b68b370bfe0af416e86f519ca1ec405280551cea1f3442083bf0d8a1fec0e984ad103203e2088c24f043e33cc088891d1cc233b46778d050cde0dcc39687f31016214c166812713d20bc45a149e99a0a24747308cf3049e0dcc6778ced043e19bc39687f310a60b34093880b02221c14178c21305e2339c06d8ee08e5b080441e8847044a001c12a47059666) (ReplayFast.packedGroup 6 0x1a245a64be18bae106427d8be09def1cdc3ac4e458afa391214fc5d7076e0a7a779c0c109053bc606a80248a33141c28c4eef882610da679c57b19e53bae3ef8ee98e7e1da2771c3f3086539163918e448a5f142c2e1852e9dc3141c0b5851a9dab15740de48ad919622b244ec90f11393b4e33e8ed18c6e1b12679c50b19e52d662858b58869f142c1a748e191c62382766c54d0abe1da2763c5c50f5914ae1ff852a9d8b17543ef873f0fad33ce38a8cf29c8b142c2e18e449d7f06742eb81dd038606fc07d81771d21214647188509d73142c72249038eae0cbe19789028e4b3a543ab47119d6e0c0c38887250bfd3ade0c1817b00493ac632a84369d5f118c2d84eab8b5a12a2197c90511e50cb6196855f065d340668087549cf31d2c73c4ea983423a9e2be81be9cf317543f08e789d47141c37f851a966b16842cc8b349d3b024c72b4e959ca623ca748c08700f60092444c73511113a3e2c081be90e724144394e8b8a0e0fcc28b49e78ee6279a430c90f10c13a1635d8e7c9d0727ac4784e81882622be48788af0a8539f63a287490bfd14be2be852e9cf72454451c8e3114539e63bd87d69cef1c8c2e187b09cc30b3c0ca831e9c930dac1f34e45830214ba721c5731a1319543ac4b3b8b9e0e7c59d4d078ada13bc2ec4d0582123942681c0b30049340629e843699ff1d0c3b44cfb8bae0ea467a805b03c533d62eb83a9166e0e840e6802499e7170c2974cf182163942677c5af0f61219647b886499db2314413c8f7104d33a63a0873d0bfd23a647788e899cf17541d887d70b5e077a672c7830f0217fa670c50f0f021bda5f0c10909992f7e28585c10a5d2f76285852e96b30fec2954b4d88b612a25a5c50b0a55232646588c8865719d41954b4982c60b8a5a1c6bb0d7e17fa5a0c70b0e3617fa59fc77506c21e421f0c7e307620f8259ec583037d2cee35987be966f175c1d48b358352077a599c58310792c4e0e780fb03b927ee33d826093e723044f5c90f121927a62e7873907121ef24f3c5cf0e720e743de496b8e720e2444448d1920a240a454c8a90f2223dc48348a78872223e4538905111d21f62c1887c914b23dc45448898b9e1dcc24787bd1107240c482891090fb06740df48798c6e1f52423c8a5120520f60d081be906b142c38c867d0bfd20b638387130bfd1ffe465882c8c8f232446588fa8c8b06843a58330891f1dcc3c844798e7e0e9638e83a38af61da21d0c1cf03bd082e01b820a869f17041fd852c869702c41578e78865320f447e8802862f191c3228560861b1a04363429f8e961f5a07cc5f902ce0b9a006c31701f20a7c67d8287001a33c4679830d079a0e8c418883311fa23fc43e886b0ffe0e8218bc29f19f60f4414389ea81f30e8c14f8cfb001a33c41a78cef062e0ab4672832919c204b404e80f919d200c41578d05068a33d441a88ef101e031472186d908e219ec1378d01065718543534329853e33ec0068cf1069e33bc1958317853e33ec0068cf1069e33bc14380f919d207f467683170696339415a8d050c620ca4111434b81f233a4676800d19e20a7c67d8317050e07f402a832904410a7e07c8ce903fa0a7c67682ab05720adc6778d0519ca0a9442588ef106a0e8a14fc34b19de03e467483a3109220c467288fd057a0a7c682434b801a33c41598d050c623bf4194c83d11fa20c41d1400d81f2003412042f18afe1da2006c3a3106223f442380f919d207f40068cfb06460bc42f3840f01ca09946728cef054a34141a5824885e3003467d83a3106223f442380f919d207f415582b9056e21e4677400d874620cc47f8855106223f44238cf301f233a40fe83cd06520c2c17882cd001a33840968ce501ca0aec1568d0519de19bc04f825481cb220c124400d99e603e4194830b05e20f341d1883311fe2154166800d0492220c778400d86520c2c1788cf3079a03e467481fd074620c4419883911fa23fc45f884710aa2224166832b19de04c467282bb1a0a390c006866f05461b6412a8cf51a02342400182790c2a1d7c3d387631a0e1aac4688471093a0394673432b855e0e92194ccf3079a0ca4143832b19de0ab41578ce513e633841d2ce4306a319ec058827104c50cae194828719e60f341d18831106620e447e88ff117e211c435885511120d041668751001a0aec778400d81f233a40fe8d051c8619bc15186d904aa33d46808d090006003404f863d0c2a1e9c67086670d561094238849d19fe184c1fa432999e60f3407c8ce903fa2f8c4b58cef05160e8c418883311fa23fc423886b10aa0d041668751024e27a41948d051c8619bc15182a50db2095467a8ce51a02342404f8063023e18f430a87a719c2199c3558419091e132a194c9e919e603e4674896b19de0a2c1e683a3106623fc42a82cd024e21ac1a08751107222fc444883111fa21f442381fd17c22f7c5ee8be30d5a190c4f38d030c1a1b7c3368ec11a0209541a883530006003405580a519ca018c441811b06520cac0e983a50f721cd436387bb0bda24443338905084a10f445d8cff0b2e11e41fa49e78c8625ac677828b19e60f341d1883311fe215443582cd067e20c447e887d0cea279a4f4c96b19de0a2c67983cd01f233a41d1883311fe2154166886b067e20c447e887d108e07f404d82550cd219bc682864313cf))) (q (q (ReplayFast.packedGroup 6 0x40361cb8f92a01708a412150098cba198c2ff500784560902802c3af0fad3ba63f18ee8a0070aec36450019d1a0fd27ffc6650ed9222e445883a9ffb1af435c85fe9ff72f745a587ad02fe3fe630f840a9fef073c08781dc9feb108c2b04ff392021e3244dc89b122d145e28b8e959d2a1d527f8c77511693f9e44888b1086e06447f34821904223ea7f7c7391162244a7f6c5f50e513fae23384a89fd31bb43944fe780da070a7f2c41909953f8e0d081c29fc32c4c4664f138b822f7c29686f907e23c4a7efc2b51cbd3f7604b81ba9fb7024c0dd4fd988ba22d27ebc5ad094d3f562098ec09ecf16d42b284e707e63d9a7e9c10500490436086811300493f467cf87b49f9f039c59d4fcd812206ea7e5c7df0ef63f2639f87d49a0334047e3c16b00da06ea7e2c09103853b562a48ed49f871ce47af4fc190aa0b327dfc6610bfd340644888b91a013ef63138ede9cd70bfc73583089f77157c0e14fb99146231a7dbc19d03853ed626c8ec09f6711441f885189f631afc35d882c9f5f19d43534fad876e077a7d5c8a3122a1f02453c3f30b76229c28c47258e4a146a7d4c04508153e9e78b878c9f4b173c0ca87391042245c3dd4fa3896a39ec3dd4fa183521d2c1db83309f3f16ac2544f9d807e02627cdc74b076e1f727ccc05b01313e3639a8f8c9f2f006c0c2482b914620aa7cacf0b0b613b8637c8ee09f271acc3df4f918ee61eea7c7c6650bc93e3635887ba9f170ecc7a14f898d2a11942504f878e8e0b7437b4f858b261eea7c1c7731f031cd43dd481f8a0e115c229841107e2207c72985169eff185c34d8f7d8bea1c9a7adc1a51eb53dee3bb8f798e6a1ef2263c67d098e11ba77bc33b1ded3dde20c84cc9ad303ac6b44f7588ce128a7b9c413096d3dc601f84089a031bfc32a8d0091a702b407141ab8356234a7b7ce550a2d3db604a857f0cca3cc2455c1e10abe16bc3ee447d87e6146423e8899913222aa7b5c4bb1cf61efa7b4c3b91d893d9e28c8e5311861762447c5bb07e6223c28c4f65896a1b9440088e49ec7068c0124f618e6a3d7e3b987bc9ebb16b42694f5b85b605a27acc62308153d5e23184ca9eab104c25d47318d6a12ea395c7310bde1caa7a9c5b50dfe176472a851a9ea3068c0b44f4f8c8608da7a6c0e7096d3d161d98f449e971d2c3eb4f498c32102a7a3c6370fb93d1611482c49e8708a419a4eb3845e3aca789cf130ea93d0634886e49e7f195421c4f218d02098a789c53d08653be63bd87d49d83117425a4e5b8ed60fc4325843299f72d2c67ac04908152cee23184cc921f1acc1cd87c0890f121c2d849058d6212d247fc773167523f641c8813019523de3a1876a91eb1be43c648ef807600fc29648e38356236e030856091ab100c5a548d3834a0092467c5cd1df120d63848834919b15f479048cb8b723c4a45fc1a919e922f60d48cfa9177175c72d420b8c26082a396c1ff0e590b5e1008ec0844307fc110420384060b5a16cc20305b108960ff8224844707fc111425584020952129c20104a50fd61f483f487ef0fa41fb43f987d20fe2104c1fd041112de2e684b68a37141c28d45178a0e145a2ecc5cb0bb11ef62e787bc83af17440eb47bf8b9e1efa3ddc5cf0f751f0e2e787c28977173425d44b58b9a12d225cc5cd0971081e0fe82069043232c410400f91de003a403c8ef100d21b6477886c916f23fc45b47f591fe1fd2442c8ff110920ce47f88329133238c44c48b191ee22c20aec8f702b922e647b88f48ce7241433948b3920a22ca44bc905112d22d648788b48ff3243c3fc4871921e21c2440c88111a5222e440888a903b22fc40e4809917e2022437c8db10dd209646d88248bd323f42f447f191fa1fc240bc8fd102d19ce46a86728bd323342f448b7919e17a22cbc8bd0b2d22d645c8596916722ec2cb4543916a150a458c8b30a85208645b8542903f22c42a1415d904205723fcc81f02b9003e3fc800e9e7b18bc113c1ff044d341e2e58d0696b315e42e08b589e7706740ef47c18b9e1f025c7c737171d14ae2e1852a90f3175443c4efd8b063bf21d0c5d707410a9610082a4888f190c223440787d6101a206c3eb08191bde28786f682d314440b445338a1614ca296c50b0a5914c6285853088df0fbc237440987d61022205c3eb081513362e984cc88470fb421144cf8ba6133a265c5d3099513462e984d089a7174c26947dd8baa1f723eac5d50fa91f662ea87d89e73068472641e38bae078a0eec5d703b9077e2eb81de8faf17543eb47db8baa1f6a762c77b1d8939e61d58e7899c31d146704e4b8bae392a79bc19b03793cd60d483b303cb175c0f24f338836158221ac3f3086938be27586911c5d3cc620c84fb08ad3cbe22e847c9e5b2c4c01241e18bae0782795ce830ead3ca61db8b349e4f01b40dc4f25832a0c82295c50b0e3e14aa43cc74910f13c8e2af81be9e4306fc0e181791d212c4e2eb8b129e3f0fc42284f1d81263c6e0ce8e569e33192c3b6489b9196226a78bc8ad1215223e44784329e2b03ec08080249e2715bc48187909e2323cc3aa4f0f83023aa2786c4dd1ddd3c2e3bf877d0bfd3c262d085af0f69224647b88909e071d64478890d921e173c48687bc90bf23bc42f4f018e2e1da277fc7770b9e0e4c39c87bc9dfb1d0c3b64efb839a396277cc6e5096a) (ReplayFast.packedGroup 6 0x18c08e81470db6311a426c1b700e10d968a18287187217542eb884d226631041b28349077e0c8c61d484da2860a1c61a913310993146093811d00b604fc5e8484d8c6217542eb8c41229a0efc1858223187a210c43783410ea21fb46284365987219bc129884d10ea31042ea914d06ca1e1c8a7514d87a630f28a1c5d50bae45348a88c4122860f248a551518baa0dbc8a7c7eb18a145361e38369228730e42e985d704fa312c626866f051e450c0908c0f014a40c48a4c13321b2311a8a1c28f0cde174c2eb8127019a40c41668007014a215c6078ec9024a018c61a913d8c620892625c5d30baa1b2a624c20d2272450c6258c490ba6175489e8c390baa175c8a4914b8782310a8a4c28b07a22dca8a1c20d2272312c8a18c390baa175c61e83c118860f641458b6507322c6a8a1cc490ba6175489ec369048609f47329148989708345f8913d1896450c13c8c4904860f7415c91498db231328a3c6990bfd450e1068bf12286312a8a2c3bf1885450e13c8c41187a0f4c6248243049208ac8a2814b228545162eb85d313a604c460780ad0239450e3718c46a2830f6461e513f879a30f289cc20d17e209c4625913904b244fc2e985d50daa3b44626513984e2312c89c913f84e244f4625513b8ba6175489d513d8dbe312289dc6810c861b3a89cd1390ba6175434086370d9d44e636a8c4ca1ef1c7487b513780b6047289ac0a5051a40c681882cca2670dbc89751318062081a897c5d50daa1fac66b827904de09d46068c8b18a200c4147866f013e081c3fe8254a25b174c2eb80b700c60492895c5830ed92c561cb839f162944a65218a11063b07ac538431b863a150418d4261816e0ab4130512780563902801c6750c861304801512580623902891c4451d4140c681882549d6b3ad41125121813e0a2412a5063875a418a780c7e51e01447e35b87bea23b104c26e84b6a2371ad488cc4e1097126ae4d58024a00b17ec85890050d8942de01c8145216d445e33a86a2a22b052428251138af6170c38a8b4a9f2b17147ca51118896186401f840ca1ef160c0c08bdf21ee14c2887c6150c3a1d92886c56d09ba1762885c161016a0092884c56d215b16e42ec500d8eee40325b5c06321592d765ae8eff16d5441e0d483a903c5441627086b122061eec29c853d0bb23ee425a5103922a245c45188c9096a440629b85d8a1ff1ac448287391f5543f62be808702fe06f287dc56d09de063a12fc25f04ca02c414250f98cc21daa87bc74303421dac0e090f5807e1864225840aa1e719ec310826b0d4d43c6134804301c543be32a894ca1db2c1c8668a58a1d7170c2e28edea1d3109433350e78c3e188c3d750198d024062872c30921c7058c17450e18026007c0c350df8022006c0c350dd8042005c07150db937219544d150d98932140286bc1d10b6143564d984ef09d626724d9c9a309be26ca790c0b11e41434e1c8838f1631048e2e1871f02462d2a81cd0390eb143464e881ef1495433e0468081004943360f58a26a197007c0c650c98fc20f92863d05d02121b22862c0410319430e3ec87db0e923392860c5b70bb142fe3cb85b0a17b0ec478a50bb8b6e13ac2ec50b9822a043c01250b7815a037285ac0b101b942ce023804b0a5942c62fb85fb0d9142be2f686c8a15b08dc3a486430fb942ae2c684b4a153164c25a489b88ba1ac4241889b0f75428e5a590a317b9429e72387b2a14b2f745a58163214701240c250a1862e08da84fce4b213e079445d85ad0842133284fc55d034e133484ec46b0049426e2d681e4869f15e41a750998be6199a84bc041008a14b278ad0771e2a425683b81e303c2069c72c50939cfa1f6a848c0fd02060092847c08900fa0092821c043208542363ba8790a1173394742c7d71d0a1f62844c09502a9421e270818ea10b1ddc0c750838b561282840c54d0aba115283fc421020a133283ec1eb148d41ee3038e410fee089283cc1ef138141de0e681a303bd41d639c831ea0e7222c1fa4f51839a3d42838c5c520df1a843d9506d839a16c2835c4c10a0141a601c80dca0cf1364832c45d09713d8e0d38f62920b13a422e84131209418e08381e0a05f1cdc8175061832a064c524505f8e6e1cd455c505d875a041c0f1482190421d6282dc2851cd209ea82cc3b10fad415e1d681e29d03173474050558eea1a443c9501da03a075a829c7370e4941463c187dca09f0ad412e504d9d12203a31dc56f0c75412e0248edea093042c0aa50218f8228f64f985d88c7715a42bb8a3c8c7318ec31c8560979316d428d4a3f947e15c45e448778c2e4082100c20104150d9e104887706cd405680a81b8a08f16d427a818ea08b1ce40c7c18f0bb1410e31082770435410608481dca07f175c2ea83c493fb1cd439b89fca07b0fcc28c4f179e2e123a795c7731e561ef281dc7572073191c2ec49fb84e227ea392c5690dfe16f43925037971e40d67418efea06727ac77f50319d5a2152817cf2b1dfd40b604b890d8342395a0c7c90d118106260c78015031140ae7dc84baa0531bfc3ab50278c7a08da23ec56708f9409635987c0a04702dc01250218c2a1eba80fc4c10a05407641584baa037087412350198162098280bc3ef0b6140560368452a02719842f250118e861f8c77483ab0eda1f5c3ed871b0c6e3392807c55f03c9)) (q (ReplayFast.packedGroup 6 0xac10388311d9620cc42a820d1d2e0944138825317fa0a8c2e483650056081c4188ecb106621541068e9710722024128827104a60a1c41b88eb10de168c2ea85991956334c30683d70dbe333c66d8bd30f6a33643f3878b192a0c24180875102c60d04380830b0dce0ba25e9c75f04be17cc34d8425192a06dc03c42538b4617542cc813f059a0f1c3008cdb0fd61fb438b87b484a301b40fe827d04f62f5c5ec825117a6174c2ea85d7195631940298221044a0c2c2f08253068e32fc1df83c7059a049c0a08be484a3174c2eb8251015a018c08e8125024e0aec15b82cd19560f2465f42518baa175c5f38cab184a04bc12882cd06920d1c1e38c8f197e0c8c1df4bd98ba617546368c8318a231f47378c551cca0ae415d8c71182a0f2409782cc97af01b42e985d7050e2fa4056812500c62f5c1448bd319052f5e6328bd398a209122e4c2a306ca08342e985d70b9209f413d8bd9050e2fa40568353024a2f5c031828917a52fa614385d30baa2fa47328bf1182a0a246084bf1851a0a4c62a4be999060a346124bd997b2320c6558be906a630940528c09024e0f5c166903110ae17745f84c0986a630944248c650ba608f466786e317cb436466543538ba6175c1a94bd98ba6175c6288bd918fa2f94604835318413026628884917ce31825ecc5d30baa181c10488311d2e30245eb8bd9183a2f34424825117a60d1c73282b917b530762e985d50dc61b2c0068499028e41aa604c5d30bae2f9c60e8c0906a702b41a94c1d8ba612640a5850098131b8c63c8c1f1092317a5f3c6750ba617545e5c6430d89172615183650b9209c46038bcb18a23014303820910623b2c5f38bef97de2fd4157913a97df174c2eb862f044a013c02a8bef016e0ad40924be78ba617542eb82871cca2fd41498bef016e2f9a2e4c2a306ca08342e9828506e620cc42a85c917fa2fa466986df0dc2333c665844d0296140a601c3d319292ff60588bf9850e1b325f5c5d30bae2f9e02d81248b932f9c09382cd07ae17225f3c5d306e620c4765860117d2334c36f86e1199e332c44ac44d0a0518062e985d50d021b2c22386c5056a18ac31b86010dbe308c75a8c628c03318475a8c208b93174c2ea8ca719561b7c34086c50c6e328a151c36517f20a8c13885c90c021b5444a8be6979f31641558c988c03180436a8be686e707f4105820704120dcc01a86070c1a2ff2300c14b0c0122562e986d50db21804281844d19991ff61e483cd1921172613885c90c031b6c36a8cc88b9300ac1038839101202c413885c9084a18043fe8127028e01cc36a805118451ff62e985008c0300ac2e985d701ae04fc03986d5009e014408e8c228b93174c44a834d81ae140a151c36517f2300c106827d1866180441888391d963a5c3fd88090ffa2fac3098037069a1724604842b0546126444a42a38ba6175c63c8ca10cde0a941518255183e32ec04d8007227a2f3c62f4c099866174c2eb83f508e222546048127025e050460f80ad023a013c031913d18bd302603986db000e31e45f1c66f04a922562e984fe8b9301b42e985550a8e109422884990a02049c0a382cd00e601441eb8c18869b2fac01b86130d12172436c834c8b9330cc36d85c90932035c2e985d718f22f8c33782a504aa307c04d91368b9330cc2e985d70db613fc63c8be30cde0a9412a8c1f01360d4e0a29136869b2fac21283f707ea141c2dd8c330ba61724604866f054a094c12a809b000e02ac054913d0db6120c44a88b506a60d3464c8c1918b22f6415b814500b6047a604cbd718fa113460e4beb97d619bc63a47fd8c02011424e861f08161ff436c8c088c03081c3008208981330cc30f8045093a102c616866f10623a5c12a809b01ba049c16686db18120f5c6514c09a1ea110c5f147fd8db230b4337802b18121ff41034c09986600ac103883910121b646044c338ba6175c143828f052a0a6c618cc55182a30be03180ad024930266048c2d98fa110c60ec6db18f13026212804504aa026c00380731803049c06e4beb8ba6175c63a8c9d051e0a9412a82a3183a026c0038cb5227a31745e7c063056e0492300c6110c0e184c2ef85dd0c02009c0018005005600d4600828f04aa212c42f8bcf193a30bc66282f5191a0d2416c4bcf893a102c5e7821f19a243d45f54bcf979e112c6184c0383fa215c4298e891d2e082c1038209000600ac01a86010bba181c308860d17fa09c4600828f04a9300663a8c2d190e1274294904a97fb30cc6664bf986ca0834142827b22862ff46048209107220cc3fd885518020f4c5fc4c018ba60b3436d81271806140c2808491084a11c4600803707e9450e143829505362fd48968bee981317543038611180a3024606875f0f3e1f9a153c055054e44f266ac5d50bae0f02661d13b048530ce5f38c3319aa330c2949110a2731fac6454eb580aa0892624c0a510920954631884b0c1a2fc6744820886cb08345f8913918920d946268c5104fa0da48a84c518c6e174c2ea86750d890d968a182871872174c3378365078e0da4620827d229a310c6288c0f014a40c4093914898a30f1c33782870ba6175c05682b7186a18c46289031059a001c75a514d8d5a0a1c2e985d706f60a8c16182bf1d2e02b40318853023a311e09382cc86cb450c1b286ad0ba6175c16182bf015a) (q (ReplayFast.packedGroup 6 0x1e5c60d8c1d1f9a1eac2fb85f1003a074c1b68c1907ba199c2c0902d0a8e309411b8241041a2502612c36d002e17f4011802103a20ba4612818d041a090418082ab185b1e7c13e4c2587d60fbc28685c3217e2d2a3cbcc1b183a3f341f5801707de1434011802103a60924612893d180e06342e1857d03862d2c2ac879721ad30a64ad894312a6257c2b78737184f16d40c74c25802e17c47248c19043530863bb8944983f0fac1f6858108a91eae0e987e518361eac1f34c1d92b207bc48c47ab8b061f941f59113002e008c01081d10f560dac0c681be8f570fbc28685590abe1da43ce87ab0b61306e4ac81eb124d30661b683e69823097c13e49a98e9630424cfc9a909b2139c4cf49a9935213744ce4c1787d60fb4049858108a130562c1850d07da1d0c608c1a10ac1303e0d4833498130eac3224c07841a0922602c57f1ffd300e0ce8560936f1c5c2c18eea936326c44d383f3136d2ffe106830097fb03fc23584cc97eb445c35186770fa92fc62b285d88b2b16f47d3851a86af14a4206435586ae16541aa47958cb63efa3c7c78f0b121e525f7c56f1ea5151e2ac8547012a070a5f6c0b7209d2fae2ec8be993e61efa5f3c577206a3bda5f2c1eb14212f6e022861f1dd92f4e0028bd314cd2c5e1ca8b1697b307ac83c49fb816227ea0ffc1ff1cdd2f5e115806a97a700142eb8a4317a307c45384bcf8baa1faa5e6c839101201c25e5c80910712ed640b80f2975b07a45214b7383de2b525b2c15501b92cc65588ac307262c12594c7e707cd2c8e1d383dc941b00c404e8299853239021b9c373112b2b540f58a1a8e030f5c1ec8c908dcf009412b827a8bbf1fb43d843c195b60e6455d426f84de2cc217bc39917590a862ef8202824320c474b82a4818b19b412a40058e0203141e3800502420304106828504f61b9c15083c1226220cc42a82f7184a1b646108895059a0a54506823d182122562e98127026e04f45e68895183d283606085d30baa2f3409b86b50d66053450642f7813a0f048988839102600c417b41298252030a1e0cc4d181e0a6c1e042a1854202dc5f5824087830f1c76c8855101a04b41e089ca92db04a402880708e03048400287010182217e106827a8e03031414383c70242095c380820d12da0acc15582b1050e0f1c42f813b059a215c7448ec92262303c1538c3492db174c2eb8c43226220cc42a8ed9059a306c0938137023a016c5ed48d79d1244c242fcc4d184a44c44b68ed88ffb0dec1ee470186f600141ee80c48783027409682f9018e009c014803308e22f4462280951ff10a8e21284fe818b00141e087fd0e020f0410680050242030413d82a305560acc15880c511ae0f4c6208c1910be2f3a46bcc3d182e315c42fd1310fee0a9a151c2a307811c060028cd507821ff415146e798a2330a300c2290456438c2fe80248b93111c12243c18ab2151c1b98ad503d607bc50d8fc513a50dce2eb8a4c86cb295c0fc89c686a707b40f889dc85b30e341c4838316450a8e0028c9907a6324a14cd04d0185094640980c2818b300c6554005841a001406283690baa175c1288c4307820af48998c4c84a30da41b780c5000a094409080c1053209fc8998c4d18a20aec1214299856a44bc6264253873a0e4c5944251a27e09441458299052230e4626913b186909462ea85d716ca2c6c1cc8b72800b0484062820d181e02741b485d50bae094c09d8251000200140178c2922820bec17682cd189e30ec42b88530dd2217c40b820305b203bc18583912289094e06283690242303c04e813b04a2450446b42518baa175c1438297229503161298121040a0dbc1b480c104fe031412842a1855a44b213cc053227909be1c88bb484a70484898836f06d2174c2ea825304de0a1c2e4426f90623b2c34485d5225e18043f58cda84db0c441114253824244c4102836f06d20304062825104fe20c4765912f19a618042ea85d7050e0f0489d8cbd0522318a128c26f06a5031609091311072204c4188e97006208141b783690182092c04f827f04a603141458250818b0304102824b04fe44c441c8813006204ec897809f197e19d4062425382420304102824b04fe027c8988839102620c474b803106de0da42ea85d707820a1c128d13304aa19a409d80c58ba6175406284710fd61a8c2f586c519b504861b2812106d20dbc128825304f209b4150827904da17542eb82a30e010a8615083538baa44e2150c37310623a5c2ea82a106a61fac5f642a1854217543f58c26854321242e985d505420a94334866d19a62f2c63142a18542029412a425186ca00ac10388311d9604841b783690baa175c128825304f20a8c37387018e020f0489787eb19b6322c66b82bd057219b46248c268e0317543f58cc08dcf00ac103883310aa175409f82cd079a1fac64b45c9a25e1fac3658cda8547174c2ea85d7050e0f04151828b052e0a4461842a3850e174c2eb8c71051a0a2460d8c2f18b5094e2ea87eb18190946136826f04a244bc60342518c0217542eb828722760f045fa829117fd04861b2820d0ba6175415185c90056081c41888331d963a5c42a825102420a146038c51180a2fbc14386ca824308341b282a30b9200ac10388311d963a5c419885504a2174c2eb82710162094c14386e7024e04bc09086cd18491b9e15185c906ca) (ReplayFast.packedGroup 6 0x2cfc56251a3804a333c07e814ca34302440e182490482067c813519f811a46760be81baa33702440aa4ea382d63a8c57f51998dfe2cfa8cbc46309f2129a8cac6071c8142ce2ae81c288df08345084401816611ba026c40111de425c859804ca32703040a94fd589ae3f528c8cb4322d9463e114874b076a0cd2751c5bd1d4546361fd85790c5a01fc228518b8ae619542098507104146260f481f11449461e06b8156a30b15f464c4fe98b56167c5ac83fb1fd2187425051838b7240ee2b7903aa30312f42b0517f8d8645b28bec1f1153d45ee0f88b08a2f301942b04a3586720cf451a42f7873a0bda16ac19f05a945de28787470ac132d620c84fb19691c86390870f0bfd45d643c8666a2e7116c45945178ad2145a8b8cec9101d3b8e2748ee29de709f413d86891de540f632a85088c5b0fb43164b8d86762e32447c5bb0caa40f44478e530a7a23cc72151579e16455a8b7c80d100945b63a583b50fb945ae1148240a2d31cdc19c8756a2cf18543334485841a12128b2c45d1955458e37f8790a2b3456401251618e421c3c5a1515f8fde1f5a8aec71f17b9456e38f869d0f6945660d5822f00fa0414210806a9057136c07681d710561e3a8abc7b30f621c34723515582ae13040a64fed8bd63fb28a9c5a509a5438e2f590e28e9f17dc2fe874f1a1130ce2fe85fb07de30ca8a8c5f10bee199a072c0e5048125c62fb83ed0bf60fbc4b8514f815a016c08d432d866a0cb43a382e6a29b27ac3e0514b888a110c1248fbd80963ef2453c1b3036e229a2cbc8b10b2d101e8738406a2931cd43bb83991e05412627d9048a28b02541235143856239a28a0c20d061143968728300a27f02b408d513b82c60b9a05ec0bd04c90b5620e82d4a27301f4803448580fa08bc12044818902161c24250358fc240d234dc249048218f434d4e839d06390a899c20d050944be1f383dd07561f9a7a4c4431e913a8e2b48ea2a25b187c33c86a29d8716c433e8ec2a1e319ec35150e38be61a8a86ec78b1c6943662a5854d066140562a6854b202a0cca624c77318913d2e1d58f4aa1af09dc35450bf836635d27f9c623064f011476f4325864e0c942b04de78e961f6a64ec775193a3fca6f1cde70db2378a624cc491ec142762f785f90d4541e61d583dc993b174464e4bc58ad215cc5e2505588ba136435b91030f81414626c90c0a09f02c406f504d81fe3f4a825c42109a540d63bd87b2a063174c20c82d4a02b08bc012500b8b5a1332802c3f10a2a40527f8c397031d3f1619182429f7f085c14244ab8a9612aa7d6c6ff1e853e9e1cc8f7a9eef08348054f6f876204240f04f538ee6063a7a1c4e707e63dbc2ec4f37875e0f72791c4cf09a610642824ef78c3a3bb688b90510d453b0e361846e9d6b0ebc8644bb187324212595c8ef03792c9e1c38381176122de16c8b2716551e3e35a90648d1f1a443c7468d8d1e1a3445b4e6f8aee0cf43ac4e6588ba389e2098c8e9bab08341204d0987da14342b04cdb923207e44ac4cd98b6e341a66bc5d50a16170c3bd80b299a324ec0f88958999f03340698024999b15f40bc8f3686cb0d4c1b24169833605a2662c54b1e45330e0cf806a998310745eb4cbf87b20f5c6ed4cbd87b20f441eb8dd4997710740354b2787022c9a65ac45708a2186476f4a0b89da13ac26d8a0a9957141c2dd88b29947254c0124ca19286009203cc1811f9901de03b800100f1229e2748655114d32760e48ff0993306847e245958ad2165264bc3b50e9606847a14c9586120bfc37782e892c325840124c8d89d23232649c10b192313ec7bb4c8f8e6a1ddc3588fa2991b16ec1f985771c86195447988f91ca6224c28c81b10871322e1c1837d1571321e0d483b303c5320e2dd903c964f0df41c18b2698fb07cc0fb89dc98f316fc82a4c758ada3422453c567114d223e2b3888e84a70e2412943e386d20f8a487c739121d068e0d181dc947f18ec51f45098aee3bda0aec50902b91fe628487f898ab175462a4bf18b6a2fc21abc62306ad31c63b989e898db02c4878420b83523eb20fec1fd0415319637985f90bea1b2437a87dc98c70bf4761452b8af214aa630c77707063de262fc6b121521efa62ec4d1099e108484e42d58a160b5262dc4dd082612d2263c5b10172131a481c7351206123a62cc061087e108a62bc19d03862c4c7484c558a1a0fb42c18c518e7e1582627c777220931361b09054988b0fac1f68579188925d638b87ae92df25bc4ba48a98aca16f437f88a90a3525be348896e98932444468878c9137136c44d4c45812a1142621c6ff1c7131061b483e6987b0dec1f24c3b8e7e1f8c8954c39875e0f9261ac4fd182d1ca61f585fd0be215f42968b4b03021ca2619c7850b61165637f85948f2f17dc39f87e30f2d30c62c18ee8985f1dcc2dc856f0e6a063a614c26504f5309671386d51c51308639a908492e31b1c26947ab8b5e1eca3cbd0050fa9151e35a86b11311086e60e8c1b0122307460d83eb002e0fbc28680230042074c7e6821b1c920f9c0c685c30afa2d2c0e881c30f3a15642d8421b8a8e1e5c60d8c1d1f9a1eac01085f70be200740e987e10cce16048168c1709aa13ec27e90dd029a049410d836b1c8a0f741bd8971185230844af421b87d6005c01185f10436063412085c316960adc3d183dc8a8f))))) (q (q (q (ReplayFast.packedGroup 6 0x168483b90c91726331400b872903192e7e5c981de96a32e745508b51033a0ec40ef90c9173e25045518a9f15222a742dc87370dfe191c54b85811725191e2b786551a0e191c3aa4b9f833a0ec40ef85af0fba16a42d083a120ee175c2be8b2b0ac218b40324b9d833a1f8c39f8ce69737152c5c94b958b062e4e0e181bf00b600ec8854b918a22142c0c64b558db61b647154b5187520f9454f8b37033a0ea40e781cd03c60cb40319203240a0094903803b1f76070c2b18049008205ac45e85af0b5a071c2d092090fc22d545a884a90f4e0f725a8cba517362e4c5d385b50e6a1ddc87d8d07072e23045a889eb02323e043588ba296ab16dc5c88b95173e2eac27387350eee43ec7328397175204645aa4b918b6e141c7b38b9117421cd43bb84eb0bb2063c46083971fb22d3c08c8b9ca413482454c8a971ece2a72904c4a30952400c3ee87e6a40f2cdc0e781cd033a0ea40f1832d00c6480c9028025011a06ea902c5fd002e0b9c0c68cc50661480e0ce83a903c62cdc0e6832d00c616845958941117d2cae2be817f165548060ce8b1303ba05540e68e90a3ff07240cc839103ad07fe30281ff07ea221441f4eb98afa3ae27c2c89d13d63e123abc577067a1d5a08dc4cb099e108408d51fd8b061da28fdc055052608928fcc3171fe928d61e38a35147147de39c83209fb317342db8fd8a3eb05840c251f38e961f727c2c4bb097214f47c251ad833a078a896c42f07e93afe09389ff09e62ee2660cebf039a315a641c1f114cd22f60d08e57011e22f2624c5b90ade1cd47b0818f1892244c36e91ac91ab1c2c7fe47198e3215ec46a4b27810a33023c7c4db0f1d22de59388b6979315945e44bc58ade2f12342c48b2259179e2b38c82834707340d140bd8d0a02f2207c3230556103c2f382649fcf15cc7f34ffb8b863fea300c1630c0131362df8c4ca3e3119434346c18d82134a8edc6ad23b547be1f783eb095147b63b98792a3d704dc68951e98d86476a8f3c7c10a7a317a8f2c79504912e362bd8bde946f2e3451b514d91821acc8a64f3f87e63cfa8f1c0e720cd478623380bea02f143480b51df8b721e4a4ffc4ef09ea27fa8eec6550dc9476e08591d989f2475e23184cea3ab144428782e8a3a708ac6614eaf8ba63aba202c4050a594746106827ca39f1bfc3aa44f788c613dc7f246e78e960eac3ed40b38166473a259d091029902ce05984b30dce47245334e959d2a146a8e7c6e715293ece7298fb29a07154c0cf8d02a39b107c2b044b38dce12cc54a4fab8d623eac7605055833e3a720e2c1c503ad3f4e2db905489671b9c56a84b31fa602447e980b31c8a1b9c0dd816b159e3d9c56951cb8c961b927e0c19b02ee06f265ac6b115a112ce37380b31fa6472c2b485070ba22b3404985811fc62b3c56a8abb155216ec27581c903321cdc1c890c11182230c46288c7105222bc72988b911c2075c20884b30c9611547e683f102d61462259c6e71fa6024c2c08fe315521cdc0cc8acf128e25242b480b31c8a049c3aa86fb233e32d4568882b09661054372868d1f81472e7228ad2a3931a8406b836f2265471e1b791409f13025440f4c8d8b8a13f404a8b5907f61c34229865d1f124022453c8a7191947161f88f2e8a6710142994bb789de13ac5db50298c3e3b7a7e9c6e711292ff601589ad8c1a3902447c3f31359208626a81528dcf0f648c481f101661b9c41086550ae640a2410ca9f0caa25642b985d11c8a3f348cf817715fe05ac28391c51566066439b83391042223c208841315de2be427c846317fa3f4c26651c5992e470e1638a88a383333c0a6435780920d5a8dfc339067a285a8d9cab107e62ab280dd01b06413eee2a58fbaa32314b47ac8bdca2930e041c68acaa0532c2c8a48ac49e071cd47814fe98b8a035c35091969f5b0dbc5384f1f9f0e3c4e34a87b49cc705340ab84fb024901362c0817f00991b9e8c48d0103e22a7c0e98cd101663a740cf819b058e29c4544919f06de083466786e6964f0e345934d0183e22b8a486c70d2321207e27e91868aab224c46345178866398c72140b3a0522b647d691c1016615a42de90292366145c56684ef1a0e2fbc68088c48a2f15a437f85bd0ba213f40498581121a2aa40cc8737103e192c74e85170aba3c7a059d02923822b4c3a88fad016615f481491b30ade16e42aa88c511722244566865509de3c4c0c08a94816713f405945558bb2341c26a8acd01670d3c0bf81810afa1704285834f07f6024c7f4817908a2155431680b308ce46a28ddc20d23413eb67d691b2a36f068474e4fada0522b3c8db91bb237e40a45698fad012613ac5f7816b03753eb62dc856f15a63eb456651c1a36e46fe8148a1aa37746ec8148a94a37b333401251bba36e40a403c8a1aa37301040c3501d89be104c076901ca36f07ac8d951b58aee0cec39b8820a36740a456a4b3b89f22cea8d8cccf04f52f0e27784e1178546be48991ad91721d528d5c8c9221940761ca86b520391cc62098730a35313f41fd84a2a34f0d7c1ee51a592162324683488f89d2223a8bdc05b004940a6452917a9d4715a481448a5a31222940f88ab31d462bfc2b485bd0dfe45a447988d1234945f61b08ac49d47074c1b2807922f922968be91891e1e07c44528fcd06a522967518aff114a16f437f8907234b) (ReplayFast.packedGroup 6 0x161c88052c1a01a245c46492cb142206749608a60a59b13bc5f852cb8e724034489886511720654530836b07ce1f9453985090676192c32a832114d24b2610e9144a58f1ddc2db84eb0ae2063a962ca6324e6297a95eca7514e24af493992c3858e297a960ce4514de3a742da92bf9a0e29a295ed01714c6299477f89171192244c45c8739127a0f1c95e810714c2497c7228a7314de0ce47218bf114d2135484452bd833a24f452f83bd0d66078c78a80e7021243f45368a6f09c2484a95dc6b124594ae627086b124254ade1fe8a68a56b0e4c53252b383ba16b45f052b1922a228c7ea52af8caa3c0a956c6c31f95494638a87b0a153104c26f86b121523e027c3c70f1f0d3a0e39a833d1d064942955c5ad094114c60c08530a5530ee48d6c10723594a9e0c09264a54b0674951c0971c994a860ce81df03ba041c1de529f83521d0c7c5529d876e379a8fccedd23f14a6e2268504a3eb067c0e147ad875a0f922abc5c30a16444c38a8cf30bca0e8c1f586190092155c3a0873d23ea17fc78587aca53307d44e4529787520f9294ac5f50e9a0b9c1984e3f815a38fa949c1ef13913ff67e587071ff944b6016912ca5230ec41f241ad803a008c0d68d08a51f15ec3b6528d89fa129a774c73f1dd1405e0fb8a109ff312447fc4e758042008c0e890168f5b3aec3d6429d853a015473a928b81de2074422528989263d22943c6191f514a162be8b4aa50700fc7fc52818ab61d9204cc425013149fe0488e4ca4fb043445d527ba33e009293cc61307ee222e44581fc9ed7104c7b5527798ca0b9a93ac20b0b5e3e6a939c107190d49c67b18560a4df1d2c19a526d812205327b5c6b71ed549ae3bb87bea427484c5f852698aca16d4822511d8eee41127bcc56f09ba499c88e889d1146230448a85d90b123de2933c56f0e6a164c2c3818e9e571bfc39a8f2a9f0f1df47c348ef820e3c5484b88ef0299499638e8b8ca4c73adc5ee52618b8616c292fc5831981497604681c0a0af067482b525b8b06315a7ecc19d16263f647484ee9875e160c7744fb19f623f2a8d4c4f7057a39428c6c3fd0b5a168427e834f235201340b091f5019e463475b52598ab611421fec5ad0b4213f41fe80d50945495e1cb86b70eee1f0a7e8c5c50d423f4292ac4c10d9511062b08441038544b6302912ca4a7002c003830f0406178c113484d826a2132396cecb1d2e39d42f0872ca4a31cd43e0524f8c2a1a8a926c3b902321f742d585af09a615740f248898b7a1bfc444524b8fd60e8a72bc0971cad49260cd81771679491e08682b120ed49161b592438fca0f9a920cea504a948fe0ce81dca47b3a3406449a98baa26a2200c4010b6104ae04e812b0c1a0a6291dc1a1033a0eea355c4990d55340e0cd8d029d8717543e28ec28da71b4c6fc86d11bf548e60849106a46f025c78d5235839e07728d7c735235e3e9a86ed0dd1c7148ce70787531c0948c6895861718613ffe2c18ffea45f18348924e1f9c3e366c3058d969c3f184c3068e1ea45b22744f58ec10a7a1eea915c7350c8d48a63a18330a44f06841984cc3810208ac66182c50c8239b2912cb331e7200ec0c652238676390a910c36907b90e561ca8358a43f0eb41ee521d908e430290dc3a907b92e565ca81e29dd31f8c3ed8ee90fae1db435f861719c93e4e3b98f92a4330a7c90bc5af04154856106879504852e7e5cf91ac9e4f05ac79352139f0a2302041c19f0106395a807d00f0fb9484630a85e4a41f034406c802490ff21fc396520d8e7e1f6a236c46d0d0e16bc05f520b8c321032239c47308560fd2193c619064d2dce905835316e6274a905c365149948264e68a9f03de291a307c60f1c82145441b882502e5481e3748202a40b184401a8e40964300b45908072a40706a48f991e78b5e079287fc39d21fd46ee1d890c8a2972304869c9eb201941564f5889d0d623e140ea91e6a0731ddc1c187be9fb305240e681dc9f5704646434f75833e398e08081dc809b024c2c085c107f60d3c27e804d08a205e431680cf1ee9339e0ad8170985b33e42178df6979711a42694bab8db21b7c71d4ba989b63eaa5d2c2e3169205940de466382c207420c8c1910126160464c8e570376066c33180d3019a06341b48c41041a46ec1ee8241075e180415587e7185a0c02331c093103e06440dd8e57033e066c7dd8f1b0b0232640a68157229642043318bab17962ea412082b7055a0f945d2827e9797024c2c08bca9757024c0a68e57033e066c78d81bb0b0232641b683dd17562f2e8dd8e63002606325d5c2b704822ea6106820f03192e9e2da85b715d92e9677687e68323064403c894096432f2c0fe4191812633340c89055199d2c7e2b79038963302dc1324191974a024c0ab84fb09aa05340738ccd0a16207c72b81bb1e3606442ac819f034206040bf910b004a424405c8b2106be2c6458f8a930392434c53c8a9910562a6a58fca7b17520e545534b1994b62c6458f8b1d113e234463c4b21974e039c1ee83e706f61f1c2d885b315422c845248ba9955e29ec5568aa7039220aa590ca9f0ade17644608829113a2c648ff8a9296332c7c58c878f16412e9e3f383c507c92e96049814d199a0db42e1804d2122395c78d83dd07ce06843f083c4974709241218ba180be08da5a8cb510a962e740ce83b103be)) (q (ReplayFast.packedGroup 6 0x25444ac8b9d12be0e4c3bb84e30b06175c0ce8d090e661e5c3588b69031e245429b88a30976039c0759057127d1a9629a8c1d127516661e283dc8a8f14c44a5411d8a6a160c298811d133624844c58b3903de258a08ec5350b0625442fd850d07da17dc08e8599135230541d386cf0d4a140c2a384e113651a9604b8665183d151e2a38cca8b33254400b85fb004600842fb801d1326247c27181ef12c22e740ce83ad01c61b1472b811f0a8e2db208ec5351286160c4a883eb002e0fbc2fd85fd0a1a008c1f680210bee17c400e81a1135230543a18b3906620cd42cc811d05ce08a478080050d9e036c35284a90a0225bc6698c23095e33223cbc99712b114d64a8893711822564270853517e226fa29ac979126e23044a88531129613842ec8d0717e214d43cb8093186a3c6c5b3895f129e24ec618845d0d221be464e47978f2e269a4bcc937118225444ac84e117e226fc6838c4f12f211744c681a11d3a25324c6c98d186a263a4dfc5b916cd25e677f84e117e21ac4683910308ba254c4a7804d129924de4ac89510a62252c2708979126d265e2dc8b7892f327ac2fe80230eee3bfc5b486b1201a0dec1cc8f850f76039c399897903422ccc19882e705da0f724bcc0170046008400e897920ae258249bc5311296257c3cbc5830a1a0fb4010801d0fc630c45ce89a90f2e1dec0488fcd07ca0f9c1d782fb024a1a6c1bc8273029914c64ac8531126d26561c18b68926f07c449d453196c22dd45b08951126e249c3ba85d70b0606746848531118227ac4cb8eff12bd14c62dc910d0a622fc426a894d182e336a298c5d7182a14c249cc1f913b514c62dc836107d6005c0118021003a257c4a98ca112d61be42988940926f175c5b08939137e24dc60a89951dfe245c4648b7696f316d45b34b7792a213845f88b6692732d844a883eb22262ddc49c893307062de45f888c113d62da25bcc4e112a12dde4a885d7182a005c0118021003a32841f59113002e008c010801d19460df42b285b519b6257c3bb904509aa137460b894c96eb249c5b8c19d18a92dbe0ca8fef1dfd2db62818d6896d31ddc35887be932f1ccc3a1899707061ef25b3c3eb002e008c010801d1946444c4ae4b63876e3b125b0c1f712b12d762bd87431a112d6e38e853096af15f42964b5386d244ca298c57d0a612ce63a189f98bae06a468449f78b4e168c2b049f58ada3c32045c0d50116055a130c67b04c11eae2d087aa938b170c5a549878e861d2c3f6497b8cda4482181c49301b9038e1d68a89075a0ec454783ad01c6272c181837b075a0ea453e87750b7229ec39c81f521f6284c91b8a8086070c0c4bd80e3075a261c7228a7892f70eb45464303875a0ec45478303075a038c4e58b390eee0eb41d4837b09ea2a1c9348a7a86070c0c1d68b8517061f944bd83e68607038c1d483ad06f61cd44fc89f5138a27dc5af8b6f1dfe065419d8777122640bc7818b57104e219437c864b06d647dc18f821d059e091c793830293ef038c4fb8a3383ea276a4fbc73501c60eb41bd85b516721ddc0c784f5139527161d689c514f927d62b7856916fd27161d68a8706f61ddc39a80e3075a28cc4fb89c50b6a43ec0ce8e5713e928ce1bd8f7b122e23241d68a3317e22a22519c4f509e628cc91b8b7693f31cd45b88b8513f22e043bb856f208d2d3e2b38655239d2ce61d68a7c9313060475349879512260e50981f5139525fe0fa8a1292f70db459c40e393062d3c1d680e306d2297a071c97f075a2a3407183ad14260ec41d68a8f0ae216e44bd83ad06f61ce43b98fc3031e245c46490fb217613845408a831a0a2a124bfd243075a2a2c1d683b1151e15bc4bd873701c60eb41bd8a1314fa065419d87771dfe3c0c489864b0caa219454092c9064125ee1d483ad14f5038e1d483ad07620dec4c3897f16a6038c5ad8b6316c21ddc39a8569184e2d7a071cb53169e25fc0ce898716260ea41d6837b130616d42b280e30e7244744bd8b5d2582040490040e386f60ec41d6819d169e3a744bf8b531306261c2da856516ce2c4c4c48b871f9a467c0b5817717de3d9c0128b8916f6040472491c901c52d9e5bc911d16cd2d4e5a783ad127e497a5a7c3ad14f1261e1d68a87033a2c4c1d6893f1199260e1d68a8892ff261c0ce8b13075a3a745b4897f09aa480408089831d3a25fc0a281bb008200940bb8b5309ba2d3a5b4c4d5033a04240ee85ad039a13342a483ed18ad261e26a83ad16d204244c3920096d3067474e83ad16ee137c5be498389aa054c1d6819d02122a2474e84e109de2dd24bfc97f09ba260a5aec3ad18c6067474e8b1309aa0ea41bd818f0bb21ddc460897b16ce27ac7ec88cd0f8206ec5b686b102d63d9c5ae84f916d1318e0ce8e9d0ac615b40e1897f1fb11a6e12090270491038e3f2819d01223a747e6926d162607740f181550082038c24c85a10b5e0f6c3da8c630d354b060488e9d1f9a467c0bb80250bee08dc73652bd82121b2a95bc19d24fd4ad62e28eaea2374434209902aa20329dc53a92bd14ce29c488092b5258a0e5c5325101927a44041438107075a418c82e92c520ae425453285a10a9a1ce477f8a110eee23bc48b857114de232485d85b514d643ec95b510194be2994359900d122a245c45188c92582298c883923901ce29b4270911b0976) (q (ReplayFast.packedGroup 6 0x2f025c3c5d30a9e13142d84b85827201ca33fc7470cfd2e0e0b1818697032b5451ecc7d144a07e44e0497d88522692490c5b90ade28f47c1491b923625f4164892092370b1c165891a869302b40a384c100c60d22307c0350c1d04ae018812a83ff00b40ff4b7f8ee631224dcc4e91371269601b89a492db00a44b6499f857a267a045c4fd01152dee04091d296f300dc93c4b77834249ba239c60b08e52dd639f9230823b16dc08e49ab8c2626aa5b6c145229d2d8615986cc92e325c406d47198b821c624dfc5c51e3d26f62b59004937732648d049b98ad23cfa4dac5691d2926ce26d8e64936315f47fd49af8a1a30ca23ec5bb08f90bde1c682f6935700dc1fc4067a07e08dc0338edc8e5f17ac2fa87410cb64a3c39749a7841e092211ac23506692696309907303f9268e2c187ee93430a3405280c4933f1f3492a499d85de059c743499781f219f24c9c9e103ea2c224c8ca9f142a07d44e644058b8210124c7c013004202dc84a498d8726262e39c90fa930b16044c0c08f037925e64bc8db5053635424bcc295052635c242bc131059a215c7448ec912ef39042ed91fa92e70ad4767432d83520cb24b7c1b3067d25a608382c492cf1094211489592ce462444a4967949a283c0fb8a5692cb0e2c7c949638d8649324b0c6c3033a0ee408c924d03ca156c7ae49518b063eda49bc18d004a067c4664933841a39aa494c0b316e52286450891321511eee39b8195115d1d3e26c85b70a7214f42ec8fb91d811486036864b1ddd12e62db845d220648b43dd88c10a721762075c5b708ba1dcc88240db928a03ac06d895a835b232485d40db92b2254407580db09722574270856f0b7217644a0893d06d223044f5893312be17542fe80230be21d3c10690e5192a0f741f387270a4206041d887cb03591d3e4ac895101d6036c25c8941127a151e1b4912e897313842b78937118217645f885b30b12161c10d89530a8e24ec4af85d70d623e3464789150826228c4a684b9125215e4073819d03c60ea43a7493793d624cc4af8935a376086c49d45478baa151a499c7771f19151e8dd8546925315e42e183eb002e008c2968929169524be39a888e924f067482e488f8ade1ddc7f846cf87623cea271c6cf2331098e37f84e281b724bc06d894b12a2005c0118021003a0d344ac84e104c6328444791b7124d223e5b0894a84c7098c19c873707d60fb42c08093186a11544a7864b0b6e2c7a367c32f1d450d3666d894a81b70d3406d85f71c8a25022fbc94b12b2098e0fb892681b7036c86a84ff12960d344978bc501d645444a882630ef617dc35686b5129a0fac32a8e1d111e24cc85d83f3118a261445c916d0d9e2642499c0170046008400e89ab13022fc48b688c5131e22e4367c737067231d22fbc0eb0d9e435427f8bc522a225441f585f70caa387471487cd21621f24708838106fa223c4918965131e27e464b8584924742ec7dc8fd4911f223c4da45f781d61b3c86a84ff22a225444d189a1133a2fc42da845d118222747da90650a7a039c2fb8e29163e1f341e68e108bef268c4d08bf11186225c2da85f68d9f435427f915112a238ac86d8655134226745f885b508ba2304461889d112e2d5483280e70bef0b2c36f89232326120a131d0d509fe25441f585fb0bee1b143f68e311c421ac44d840db92a625344a5834d125e2f144a889590b6a13742ec88c1118e238449880db13d631844a884dd0b8a0fac1f7865504c612a406b893c84c717ec01086890d421b9413182c70d5a25a4367897681b717141f5801707de008428180da926333444a5492f81d6256a1a6c0eb12b617f42f880eb12961fbc1a6872722a224bc86d89bb188626d2497c95d12a203ac4a587ef069a13845e280170046008400e85b90bb2230c4688b3f125b1bfc65147298352463a1a6c0eb12a20fac1f78729137226944de84e122121dd41b085b9118623446268793135e1a244b985c123de0d34250472981d6454439485c112b243bc4cf84ff1c551ca65b080eb0e52249a495c195236924a63918184923f0e0c4444851820e48fa367c3b9020e0b0a352c50d07da15f44d445478ef639d229ac1c9203914c61db920289c71e444688f1081b7128c25086a101b512ee1db829f0352479a1a4c2bb023d04762b28f4281d72564075892703ea04744af854701d6249c4ac84e305531f8c948411d8a62252c1a48959055204744a88919002e008c010801d127632842eb92730352441c5ae80e709c21ac4909898486930d244ac83930e7215c43bb89510f2e421a1a4c0eb124d0aa60758c1a823b1ee407589510bf617dc14386b70d9e12ec49a85350bae047407382a903522ce45ae857f126624c426e921285531adc1cb82870bfa008c2fb801d05d224bc11b873924ae245442882a912560a246d58349125a0da46d742a98bf60084143826505521a946dc411d8bf6008414382650bfa008c2fb801d220e0ba44978237023a0a346dc8da70d4b0c3c6dd453581d6306c49444bb8f7217dc2fd82870d9e254407584bb09c6306c4b344e383d624ea25dc6b7072e12ec2eb8017004606a41d48b5d1bba061c0d98d768977250c4ac873924ae245c46483970eee0fac1f685710f2e44340c7894d09aa15fc332844e81d714d40758918823b35646ad830f1aa503ae2a386a5023a) (ReplayFast.packedGroup 6 0x1cae1a287d1152a1f8c3b38a47076237843b38a4715261cac53c838f242e2a42395c767148e1f4454a81af0b5e418c4c84345868a2a7a0f3c1e713b90d163e88a9520fa485c0f58a4715422a4419d8737035e22041a2877107621cac37c91a711951cae2d7859f03be41dc2a690a2868b2f8c3c082e50ef61cac440877115262a8454e8a910e6e0cec37f88cb1bd237343e383451bbd2f8e2d781eb0416291a423c8470f192f560f58a5a95571e5461d48a58c32185c5a548358b5e167c2bd83a30eda18dc41a48818ef62a8a3e8c77b15461f4453c888112de16bc1dc8f3a91032e2c54f47d18ef60f1c1ba8843110222943e8828712de1e0c2d78a9f1716067455587c71c1a077458c828f1b812e2e0f88a4692df28540fb8a9e914b0dfc1c28b8a910316bc105888115422294523488192de0f1c2d7820b110222524b7c3c70b5e1f1c105896f11292e464528a56970b292c0f88ac4968b286495b89d09103175460a8880962f0f1c44a4b1594ca0dfc52f4aab8ef60f1c1ba8cbc92df1e042c181a10c8a44ec0df47d18fa21f146f948818f021e0c3ca8efc90af07e44f0484d8352041c0f2484386c22a4a3dbd1f906691b1e58a8b1716891aae1438e688cdf04dc0654223852a088a1a1c2950685195e409813b019518465318a77073a290a2f1d17103fd09b6148826c8a1b2dec0124343861e088e3188222867f0b1c062431184420cdc0384237851e2f8a101c28f0cde39fc12a418b8a1e144417340018406062c0008c370aa215141068239047e31a463d823705e632143b5875314e508de6298c690aa2154c6338333061e298a101c18b000230dc2a98545042608dc0e18202846f2f54634818b000230dc2a98545185607040da846e844f04d414a8f04840b154c2a281c28317143c28882e7040a000461b85510aa60ccc0c5823917a90816287851105ce319c0008c3703162f5411c8c5318d20c3c548418b80da000461b85530a8a31a40c58c2b038206d450a418b8a1614442a98545008e070c0c542038a1614440c341ff8c5e47ea0bac03f205104d614a8278800300046344027885e07fa000c00118a604d463583d30406081411e8bd5004e06dc0ba4205840a304c09f813b17aa306c5fb4205825e08f45ea420398f6195c09a8c6b18f6181c104883310aa0f4c0008c5304062f5411b82051836304c09882cd0db20a1c14b8c81191231bc3218226840b04d430382091072204c102850d0a222fdc13d813b1392030c04d908e846f142c01b803118e62f6c5fb4203840a01b412441b38cea1b2209ac00118a60f6409a8bf7027644c44198855059a0a1c013823d18f61b7c36c86e318fe32246408c770c86400c33a8c130d8e0a5c3e68c6e804f2fdc09d83d9226220cc42a82cd050e20e4404883710de00c40008c5317aa06dc013833f00e218f4185804f046d04d61ec813517aa06dc09f817597aa00ac1028249036631fc5fe883902ea2024027807083670004629863d0056142c5ed861518e6184c7208837107221bc404834300ee1d448744175840a081c41b883310de215419f82cd06160a1c34d41358002314c11e8c7b0dbe1b8c63f8c8918ee1e9c355407580a204bc0394027840a0922000c50b004e20e440480010c261834308860718e631fc6428c7b17b644445fb8bd50062014c09a807300e210940da835718550006000830f18ce143c1858c1e80130a4c42b400180022fdc01388311d960874102824100ea088402a800880eb0a4c004cc1b18250006013807518e600dc41c8813106e21bc41288311dca3b2c0008205040600240ba8c6706220c2c28583d503660cfc61581af00762e0a188c2050002009c4188ecb1dca20e4409807518e600dc1018837104a00240ba91d518cd089e33a8eda83670f544b74175861e08742a88553059e0ccc0ba8c2b0076494c285851101922ac40c3809707e62aaa0bac35f0a2205ac64a8a90801331ac0048c850622319c0ba8c2b0366339a0bac03b05f62e42004cc6b043a15442a981751856178c1998c67061e481c0048227044218c41438c8119120f6c3db45e38a1e144417682e682eb06cc28a81748623143c28882ef05cd080e013807518e600dc41c880906222f5203ac839101201d45fb850b0406178c5ea9111088a3dc463d84910caf1b7c63f45e380620c46029884c840701d45fb803118ee080c01f804917aa30ac0298139182d080e63b8bf71072202410186e318f5080e285911124162f542128053170901d641d8881107220242858045062231dc1018c7b2222482c5ea84250056014c0db8074862301142859289092631ec7f984090c5e321421287530cad080e2858bdb0dba31fa013c2090a16080a000c50b000220fc41980270407184c3068c7318fe2f6c8988bf6804f0004421886f107e20cc63783110a1614447208027006a30ac1e7833f035e061a000cc6f0622142c1018ee51062000479e822718f6176c7208037005631cc8888bd48003142c00080531c8246545ea861318f64444639420398de0c4410182910445080e63783110bc6308c633820300123072611c5510aa6087419a91d4983f14441744c1d8522088260dc0390a1a1444056917a982f00ac0da8bcd979a39025e2c845103a03ca5e0c5eb0bda1b1a5c4c5671d1513b65c484ed09d628125c4ca0309ea)))) (q (q (ReplayFast.packedGroup 6 0x3786460882923fe039c53780d724d9377e49c8c678fc62e4a5e1cb031dba29ba5c9ca6f18822a72519c953033a46ec1d88f3b173a078c58185af16022a745c9854b0b021f7457086ad12e613bc88488c711c24774537868906d24742045ca231ae2378408f8ab11272254c8dd83b1160616e42a38b0106761cdc0fa89db217a022c58f84ef09c22b8457b83fd1edd022e4a9865501162b822a3c3b107c629ba08fc11f15a63a9c5198547023e24e478d8ef114dd28ce4ed811f03f22b4a2a3cf27023f24e44a98e79023e3a2c53785471539047e6b889391cf22c0c4a981a9023e42f4105905d220e48e41fe8a8701ce2bdc5e18ae10d6a104c8159108823f06a449c83ab0e96254c4ed81f514463cec93a8f2920ee078c1d085ad231e3acc6338ca3023e3a6486280490982128a49ccb051d9e28cc511893915621ce477f89131172377c56981f913b64adc58083391c862b847c48a6e9bbf2c1449c8b311d9e28cc511819d1bbe4adc5808e2701ce042472b8f3c9bbf2c1449c8ab11dfe24544518b311466288c76789db09ea3d744a99057075a039c08c8b9515ee2c049338dde92733d0c56989391ed70b1c54349399d9e28cc5118f4315a60ecc8d689389e873b3c5198a2312a60ea47a18b9513b63b6c7968f5d85922a1a796cb2306da29ba519ca331e5a37847a1cecf03522c143bb89530752417488392391e2a077c54380e715ee0ff41cb84e11ed62b82796c5711d9e2c143bb8ab116621ce40fb8ad3153a07d44ed8f2d1602491458185b9031e29bc26a84e101ae31ac57b4f2d9dfe244c43288b9032a1ce419d8be724460c8432592c915c13b3e5828a551e8635c40f789db1d9e0e643bb91b715c213bc7968b03221223044f59055201a1efc57b91db150d3cb68db8ae107323b945808f7b122a228c54e836b1e5a2c8c5434f2d9d2a3cb27a1cb0514aa0e643bb8ab10e723bfc48b8d7103de07c43ff89db15a647fc0738e2716023d0458185b921f629bc7348ae09c4f02440aa84d509fa13e49338ae11c4e2bda7a0c7e51e7f392454e4f3d95c23de457b4f2d95ee3fa45374f2795a607dc5114f1b876e067478d81e30212036a78fc5d7182a497a778c6a10ef63e6c1db819d0b8a035c58992a923de082c3668f150b5a3bc278dc3b71e2a082c04385af1e721fbc14f4ef189520ff4778487fa0ee04340f144b790fe12da788c59f0b56128a786c1cd01aa0092778ce9b04fd3b962c18c989dbb17141b686a120693b6e3f383e49d9f07c45694ea783e2295274cc19d074249ea74ac0ed0e613a2e1d585830fc6404463b4e7f81b23efa735c4d301b539a627e8093230d39962708f849c571a6412c82809c531cfc3ee4e1d819e3bc2045c08b1e2937a624982849bc307dc5694ddf8d6244626eec3b118ed374608c909b1e4536e64f98d06986f190c5a08c368b1f163c6dc4dcd89aa2c7a6e1c0911f6d36fe8d589169b770da46084db98b1a3e8a6dacfa30b1a3e925b4c39916d1222e44589aa9b672a54421c843154536be41687ae9b571cdc58f4da9a37644a26aacdbf0536355205fc59d0b4202fa6d3cda71b660a2c6d44da785120a446e144cb87da0fbc26580da9713152494045bb8b762e226bcc5c30efa1c343d84d778b9a45923a3c50b24c10b863a382e1004935c65118a5503d62bfa170c2e10ded35666ac8a5c9ad308f41994d5b803600440c64d5983d628aa6a9c10d2129354691c80db1e29342627483f3090133fe05d81dc99cf15bc2ec4b1d87260e7458e4cdb89822902669c16703a121a633a88689997025c332824899930e7c53e4c9d8026432a647c58319fd32265838ab315124a7c52b4c85828204bc8f54c818bd63df21f1c7e307c631da5bbc3ab16ed31fe0df819b192931f62d785a120dd31ee2fa8e988faf1cfc3eb4c778e7e0d143eb4c738b822d2e2bd8b4a98df13f435084a4972b06745ca8f3a8f8717047f541c58996133435680e7038a1f0a06ac5ad0b42035427c8109094600fc0a74c6b8212054a634c4eb1e81319e86781ba98c70e248224c5381c63cea4dccfc7137131268fc8332970706245c18300988707e44e44c398b86457261bc7950bc90ca615a805b098205241944c358c1600cc1fa4329816e047a13cc071065209e2619c4eb144930ae50986b51441309e5678aef03ee287a611c7070ded307e2e284a685bf0b7c37b4c1d8b823aba60dc57b0ac1290606d86c921161b1251fd0b719f118ee51f863b0aca15ac5204c17855a0532609c7810f062d0c8494bf780223e5a5f1c0d7094d2d3e27c84ca955713ac90e8c78910308c419a4835833a3dd47964345868a2a4a3e8c1ef13a10e560f789ce868b20d42d787d1068a28543678395152e29840c89208872b1f4454f8881106a2a842d78345142a1b3c52385b91282341c46088c5105221c445c8a61072a2a4439b91ff169e48240738a9d1f9a49b40bc817f019a24da1cac7d10b5e0d1450a86cf148e07243b883ab0c8a325c1ee82cf14f20d7c1ca48358fa20d1450a89410f021e0c55547d18fa22a523b3c92914991cbe3f183e48e5707ac5244345868a1f4454a87e318722a7c83e81af0baa0d143e88a950fc61cfc4a0872b0762483441a81890f021e0c3bd85af041629e44a08a9305ca2a441c78d791ba21e540da830f0bca33f46d9872f1741) (ReplayFast.packedGroup 6 0x28aa77ac0bd1de935de584869115dd1e16341878484c71cd43b9826296d31ddc6bb891116d1314e31b8246846b1d3411a41a5a14a428c0d29228937326e42f3492983a624a22bac5750e72314a6dac3971f7d314e35884131b6922863f28c188b1f1cd435888a10826163a450c7350b9e195445084131fcd2546143887d18a6415c4a88119022600ec06d910a9ebf41dc7434edd8752175c76e45398a723d7c48048818e9a2202823c54917b9243638f890ca06b08341b790349ebb1cdc19c875897ff0dbc0488dd517fe3d748e3860102ee095c31d431b97fe090c167821d0635411610e82429dab05ac76a497181b604244b8504182ee0b6c7a8450d90a20734083819d1626370c8cf85490a1940fe87e91bc9d73170475c424d8ef209341ad4e658d623992713c1a91626389a299c1830b8214ca81acb83238d3e4e22d8f9298bb2c9c93e44b989b212e2181c0450605138e2de84e28997132c62e50338e3643e2637c0d718dd3cae2b48f2aa05700ac8ca4c3588f630d2611c73d184521361d9884c88e700b42394b758fc62dd2813c60722492b4e2a38ad2880b15f42024d03808a4a22220c581088115662ac8d028f7715dc3dd49238ada248a14ec0a5053940761a782fb16b14056012810f117540460ce8988a00b0ee460948a5914a199a7fdc2cf17fd0746211801903a121fe0d083b310fd3fd62e9874d2399135e22e84d69fe333943ee4fe1833a3f827e3c3ed07de39aa742c77b0b8630e44868bdc9827304c7424fc19f82321a7b9c107077207842d088ee998b160c38e8181254e2d6c0dd8cc51f8d33ee34391f10b3a33ec5ee4b5d81b6174c5ae44d789ae3dca7f7ce91096510160bf84049fb715ec38e92629fa733845a14fc7a1ea1daa7e0c17902fe043242dc74324951ede3a1857b0a16216c3db4fbf8d6e4ac488f48cd982a23327d2c4cd01b53e8e2bd87151dd50e963a183a498531a646144f5f93d63d7a7cbc0db2121177e2d085af0bbd3b8677083009f27039c2674f8d8b3616942544f858b520792624c19d0bae160c62b8c49039a41027c1c743244d3df606b8fd09ee30aac1204f5d82fa3d727b7c19f00f6070a7aec36f042e0c225ffc36f17fd3d2e91a80249dc33b8417f4f1f8232475a624c19d0b061d0c78f8b33244a3c74288816318913c5e40e80ee8a373c5c28d4f438462090a495c1a1076e078c08480db12553d0634f9146879b37cc1e68dda9e7f05f492e4e9589be3a52713c3311c4e092279ed08f0481303e3a583b7181d3cb61dc8f2920ee036c6a94f298772258c08c855f03c5223e3a583b70fb71f6c44787dc9e4f0ee41614cff8d9a25cc67f4f238036066c7fa4ddd8bea37725a1c6c301b62d0a767cce51f913b1e1dc887e9c87067c8d14ddd8bf21b226e8c6a11d8d319e08491d8972b004410780890d352cee2a681e28e171cfc38d870b16861f74162822d19c92cc60848b3a94671d8c8fc49538d6a316a49cd155024904567fb8115004924ae64c85491f9a02440d08b13233e05dc78a9015004a0c8c080806a911f1dec3f747698b9a1cdc19d865509be390c20988f1125622748554547911e1da452a854712a62e5495b89db117b0b24071488f96021da452a8ac312722bb445e8b0323762bfc58285b70ade13ac3bb8735031e223c5988f2d150d22f62a3876914aa2b0c49c8aed0b7e1dd445e8ab10e6e2bfc519856f09d62c14598818e917b24e457685bf0a8e1da452a8ac312a622f457f8ae11ba20d7c90d476995861da47a08c668ed3319c57f893915da13ac2db8b010ade176446089eb0ed21f8479f4c679e462c0c56187750a8e3b3c49c8aed0b7e074c7938ab10722319c58289e70e7224444688c7906be0f741e28aff01d643ec57b8ddd15c13c9e2a38ee51d9f3b3c791c9db03de2bfa767cac3153a3c8c7678a6e9e473c8c5588f2716022c0c2a3893915da1a4457f84eb0ade42ec46088c714de20a4470819123fe0f7457083af23ba0a6c5434f27953a0da45374f2396063c8c1af912e9e47151c8db8ae112722bb42df8dd115fd3c062c18f0101223eea78dc19b21893bc685a827c9dbb30545ca4ecf8fce3102745c5ef0ccd3946043919c9bc308344dd4ddd812641226e8d1a518f135c668b81331a7d30de39f910f17e91b9e79185008c77083489c91b08a8f2bfc5118571158618ec49c8aed1ae21b9c55890bb0a8e23048198b048dcf35c457f8a230ae22b0c31d86e71ba230da373caff0ae2254c3738c37960a2bfc49c8aed217623044f5900d253e2a1a373c3a9035248a416e87430fc641643738783186d37463f18ddc97270d147a5463b95862bfc5c9863b12722bb45818b01217623044f58e510ed22c1452a87770e6a3bfc7bd900d1f1a3e04558837b150e2bdc3568de103523742728d1bb1ae1389e16d908e97272b0c5118b9315fe18ec0f58a5512722bb43c387e70762469c5554de192722bb491c927315ee2a1c1cb8fd29bbf038c5ca4c37835230dc19a4bc3874e48a249cc4710117022c57f4769960a3e9c580411f8342160c79c874316661f94895876910ba35a2045caed158624e4045811f15a607e44ed81f114aa4aa47b5411f92722f0c045811f156224e45198a551bbe2c042b781ef13b6254c2dc8a9d1bc2341c2ec8ae109c216040498fdb15ee3f040be904d1ca1)) (q (ReplayFast.packedGroup 6 0x205c0f580f081bb208c0b940c38186048409c40c38186037c8918df701ba080469b812121fa3812100c27702960382090c0df047e030a06fc0df1bfe04840944139825237fa090cd9101be37fc061906f040241bc06f81391bfd037e6c880c301ba41bc06f8d370062048422691031c09048683780c301ba037c94190cb1bed030e0618dff024204a63718e048243030c6ff80dd04a233e409081291a6e030c6ff8271026e00a406e862104d60cac86d8dc1101637dc04f8e9707d63ef411b8e0d0c6e445c6bc8e4684e33a846fb847508562b72061ccf9025234dc09b802902420374138842508e638148798dc1013e030c801880e88e7109426a8d3701ba1a24837864b088643cc6fb8dc1013e030c407880b110e3a5c74682370bba0fdc5f88431918e2384372427199f204a469b81370052037409086211d4209c47028c2d2006203c1958faf221d0cae13580c3013e3702138cd3701ba43cc27f8dc1013e030c4058e97046e3834260823b0c69094619582078db63832094c12118da370406e82770086234c6b1828d208618847d790d71c1a1b64702823b1c9232fc1608a7e824333e40948121084a36440158207024e20e440490a500ed04860908dff20de04e609c84ef20dd04e62758adc8243037409481211a6e33e46c8802b040e049c41c88131012030c00386708243049c67c8fa9028e358c09086a71c0904860288fa91bee364409084ff04e212b40fe8dc1106202941468bb4825333e46c8906f025234dc09b89d7086210941288df7027213ac6ff4139884a110c09c4431a0de275c4ea84e70a0a37fa094ccf901ba41bc0948425086237fc51f84eb13ad10c66c889fb02733814895902a825333e42828dff147e10c44ea40dd9c16445409c80dd1a6e382c0948cf908e6448c6fb847b01220f9c6134473827204a467c81491ac6037469b8e0b1b220a140188a6b05f211ec4078df71d1243d48138e048253135409c812701ba34dc705812908ee109461a847288ef037469b8e0b12da42a2094cd370052049c7058d91050a48bc41c88130252030c6b1809f1b822fb436a8e0c8273037469b8e0b027237fc51f847713ad04e609c8cf901ba34dc70586a9050a448c6fb90010a091aa609c8cf901ba34dc7058a6b2162141209cc0dd1a6e382c09b813913ae27246ff847b216a11ce6fb84432249037688e8e0b20de33e42398c6d0086370406e9115024e19b40a38d6300a22684052828d109e207407781f12269037683780dd013602b46b1812f00a2268414689d7109e207407984ad09b214046ff447399f2382c6c8802b17fa20e440484732232049c0a38d6300a219c6852807088e733e47058d9117fa20e440487fb0056038413e80b101ba01146fb84731bfe1b54706906b0a0a358c21280748403109487a8df709d6269206fcd9100721a2406084d5029619c482780df1b82026c05691271ac638341468faf0a0a1aa48738425040119c60a584d50d1203041388dc1224e383483585051ac61094222828d014a08066fb820116f2269441885b517e23a5c4618255112e19c42415127a5362c8636c8e048d4f364467c80511bee30b459041219b22185468186a71f5e37dc33d8e0d0c2637040909126a25700ac41c880900ea1b646b1906b1c1927ee6c88d031bee184c282842509aa00ac34480c1224e2de44d28831107216d45f88ecb1d2e20244618075112e358c241906b08be383411b81351b8236c415689faa23b382c88a8e0b223a1134892c6df1c0944760a58504940713d450151199c1644563708dfea20b00a4094916f00e943f688290fca21f1b647065105806643be17c880f1d9207fc11c8db0a0031094858860b186a400487c812d1bfe027c6b190ef1b81440e813883910260be487ec6d91ac638340a4906aa00300cc09e84752002032a87cc033247a0fd2877c44d065238143688e0ca007201c36c807300ea38340298d63200636c286dc42519f204dc61a8e0b00660fc46ff845308ea032c407880b110e3a5c1fa85dd1d1a43cc6e04e8da24208ec6d84c35806611ec61a8e8d0195094669b8137006636440fe8b211072001c1284bc5813a07fc02a8bc4a1ab370404f8236a19f07f46c850cb9a6e00cc6c881fd1072204c17c8d63219644546ff50cb827a432c065496d9bfe00a409b906f08f6032c407880b100e205c36a8e0d09fe12b42608d6300a2027407881eb12d9280e27584ef14053ea630f8fa8886310c42158e05250e37da865c47708ea382c9418df6a18b27541f989daa16b0304705828508f642a2858c47708f637fc2228df6827311dc09c50ab9c1a0ca46b14129813a04a209cc13913ad42a67508df68c6b358c3968db080b318d402c82249fbf13047ef50a5836e376a65accb515b5322e8528c8b15960e2455350a595762b6c1c98aa8870b42941c28a7d06fa29ea852cabb14fe0e3c5545087a10e42941bf838b1595429653e8383151d426e6168e04870b0dfc1c28aa6a117422c53f82cb1395422e16482c713a52c6684586b10d662a12341c6831631424e2748a08947f04f40998141147d422e54786b515f923b633d80bd11da09921e0d1490781421e53f8abb072e2b6a837c3e720dd41ce4948b06a0df32fc56a505595ae1bfc569504d8b7e47b251fcd63147e34da7f3c9e30d66272a7dfca130d66) (q (ReplayFast.packedGroup 6 0x94a131ca1b04c62b5a25ac5bd09691aa63df87c10ee61ddc39c8bae8d4f1ddc1ad4695957222245584263957615dc56d877320aa2b4c81b85bd04c611ec554864b120227ac7bb90871ec11a4e0408e5885db1d0c17646718ae63ac2337c1c916d10bb641e81a105d919ae2e78b6e8caf3874252463f946e28e22cbc64b0b2d18f63bb8db48c6b04fc098813b19b90bde2f6909884df220c8f6425384a609bc5d9425385ee094a319c399073a2a9a306c573255d17362e6918a80cf18f40334605a0ee354a129c253164917861dc81070a36034c84a45dda03a293a2edc7371e490cc65788c79158d0bb617683308b2f1be447b4115835204540ee45698d2241322a1c91111a2413228dc107029913b6511891f143112d62df8aec895f16f428d4133826604f466e447b8b7a458a23bca8b161e1adc57d44758b7a1bfc2b48902844b3c1411244738cea2472070ce4701c1098636180db04c110b61de909487eb28f41fa8a1a884f3c2c37b8e4687f30fb41f78fa487eb07d45c040e18d2a03821efc61d24210c3632182af061906d60da8dd8879b0fec73841b5836a35d21d1c77b20e10d2e212850480bb017446d432b8b424aaa18cc57b0afe3a6a18ac59f1f3d0c4e0dd8894862318dc72f42e58b423f5a054c5fd07de2d0c05442d789e613b2147d0e505c90a262a5925884e3142c60d42618566304a128cad903ee28a2110c1f715c5081e38483a2840718dc31f876c8403175c93841ab84d240620b9cf6303c9050e1218643174501d6217807481971bb43c240c783560cca001c0c70006032a09cc3b51bcd04a650d89d303ea2b52078c1371a6503266aa828f051a3582062c1431bf5030e14a913c81530fb473540a7884a102a051c0c91bfe04a40628d91014638140648dff014e030c23880a88147364406180a3014e03c411e8db1019237fc23881391b8205cc69b8031027a032c407880b1d123a5c72085dd224105ce11e8db1051218dc6ff8471195e32cc24e80391bee07f44d2883110661094396885522ce358c0a280651f3205cc15e83df079a3afc16641738b0621a45b6873f180504e607880c91bfe029c05180c308e20d4469b8031027a032c4078e891d9225cc6b1823d12ee36c2078c0c9040e37fa054c0a91a6e12744be8df68193029c07880a30186126469b84911bee00cc23881391c1a08fc702860502e6370404f80c921f2203c2128ec9047236c40ff8d630292407a0b9c0a301e204e4706823f1c0a029c06184991a6e12446fb8033065243bc6b1413981e2028c11f8b208243027c10140f1814e030c24c8d37092237dc0198471219e195c41c40a79c16449405380c5847e028a054c13d006223f481340a79c1644547058d91014e34dc0548db1018a4492054c031014626b441888391d2e204c4bd80a8818b08f405140a985f21b548558dc0814f382c05180c308e2124c6fb91251b2200dc7058cad1962192c11e8db1135a269444588310ace3b2c74b86d51c1a02a46e08289018a016400380a71bb502a626a806d195a32c405883291ac60a4c02a91fb00b208843198437111a22bc18c8b611be5028e05480a319f203c46ff81290186028c0548cf901e2048469b802908e237fc0a080cb101e3b244058e970272370474685e1047636c40298289044904e605480c3014633e407881211a6e00a42388dff0282032c4078ec910163a5c09c881704d62fb46b181510476014404e8db1052627c488284dd01e504e669b8cf91c1a04d46d890d51c1a33e46ff814104d609846b1815123ae12bc4f7412199f203c46ff8141018611c424e82771bee10ac090845314d10486016823b1b62014c0398803100a3b2c442813507ea38342ed8f21044a0a246e040f1818611c424884991bee34dc01681370196203c40588131d92221c4038e9710b244b4702823b1b62014c09a8e0d01e2370474682890bc20892054c0a319f2030c2388e0b015234dc01481370196203c4058813100e3a5c42c81391b82048488a41398cda3a3489241218daa383489280f1902e04dc01486371fbe358c028809d047636c41498071059a07a407740a99c16445470580a319f2030c05491251c161b5470684931bee00b411d8ddb1b62014c7908dc10cda0a2409f80f10242358c4d091350e5a212c4018ec9062104860a382bd13c903c61e683df14cd02a606180d70152028c055c20d139902a609f8cf8814f19b43058831107220ec7658e970ff6236411080c505ae0fe43498315062602a405585bd0eea165a051ccf9018611c46c8802b0146029c69b81370196037e46b880e814f36442388499093a37fc6fb842b1349028e67c8d910056030c2388e0b135a20e440980a30cde34da051ce0b222a030c2388e0b1b22183467c802b135a1b54706883310aa20e43fd8831102e3a5c7658cad196213542498df707ea10b421380a301be358c0978051134237041a590191b620a1c15991fb04420b346f9863306320e1c2a180ef01ee228c05384b481bf0d2412040a3818611c47058d910c1a00ac4d686d51c1a20e43fd84931bee44b4702863707ea10944d5880904fa035c3408fdf1ac604bc028807113ba246406184711076236436a8e0d0c6e144c26a8cad196216d45f88503118212b406f80a7014622d43b8866b20e21a4c3c489cd1c1e2d047bf40df9062) (ReplayFast.packedGroup 6 0x1be25d822f034e02fc03783c7144a0ddc52b895906a708342c1835b06a512ee0d784bb045f08bc0d380bf00de28944ac925f08730b2c4ee432f8e36404a117c0bf00de0f1c1bb81af147a256411791c2834f02fc0d38b06817f01bc1e3837700de138c21c832f115e160c1e381f119a22dcc6f0835f1496331452a85651556294406b8775249216e42c1873f0ff613842ec88c311a242343c986f90d121dac05f919f0965138e21c84bb962e01ba21cc32f00de10e40ce8b71078e2cf40be925f1d8e422a21cc06f078e10e41bb44b79866287a21cc06f147a01bc21c84b6888307dc50c4439865e1cfc4b180db045d0cbe03781a7065e0cc60fc89de865f01bc0d38b0d14e610e4220888b0b720d7c4958f1d15ca341c46188d10662035c1068091065d11060d3806f08724aa4445443980de069c154c1f7144d01be154836914e201bc1548369107610e45ce8822887301bc154883b18620bec7e640bf81ae44440438e912122119c12b80bf09510d6e0489249233e49fc72189ba85530d6c03782a90b0649248cf837716e6083404889bb200e252c8d1435b86b601bc1548b7124be422a1adc2a90e7e01bc2c1819d0baa0ee459e8f3b03c60bec2d485af0ed615843ee844100c90cbe072814c863b0da489442eb8b421534477420b93a613846828ad080df01bc10583ab0e5e0c72105c895065e01bc105874b076e3e84175899b1c4e2e02197c32f11290d5638e857b11ed0cbe105806f14361d2c7d082eb076e07d44e9894b1c4d0c1637b87c101b5082e44a806f076e06a47d0872911020b74105929d053e12ec3c182a90cc21e54520810912350aa60d38ad6841701bc7d082dd181e0edc0d488810e9617543f786650cc21d8c4fc8ce50f2a3e6c35c91f90b52082a126ca0f03ea271a037c06f049a0da4538424d80de2b52117c1871e5901be037822f2251092e5ea8a28845f08bc154831c845f0ddc037c1a706be0da4037828715b22aec4a3894915ae286c55485b90eea1cfc2b881eb032a29344b18ad11556138456785d91182230c46288d1112242343c986f90c121a2c4208acd082608bc56985070dfa3a0439d85e910a6311c094422f8af6396c639418781121782037c369034e0d7c56c8abb15ae286c1c285b90ae207d44e9806f0df2423448588c915562b3c7c48d07159901be50d81f513a61cfc0378ad303d629342b887750b7208344208acd1a0e2aac46088c3159e21c472988d101ae1e4c344827f04960d6c1aa81c7059e0c140b590df0a321a6c1f88089094a061c0a4815f03b901be0f58a4d0ae216e438e857b10821dac566864b1a0e2aac27788c5159e224463983f1087210cc03784110826274c5988ad0834f08bc0d3884b238508be3a8883b15aa069e42581a714ea08bc0f881f703f2296c51489e11256404455b8b030e6e0ce42da820d01220924072864b1b9a0552117c751034e20ec56c41a78ea220ec1af81a7045e2dcc44a892914961dd41268a491e1e0cbc52a424d94960d7c469422f834e212c0fb81f9049a1dd427884e30b1a273c48c822e8b1b0d7c4959011065e2ac2271c3390e6e138c8088f6a89e3212c0d384b783ee0d3e1638a12849b28644e8901112562b0c55387370672093439241a78ea220ec3b3875110762aec1a781a6845f0edc6079041045e3a621a7c77506be0d3c4e9901115a611ec454890b02d623240dd8bf1012e13c4566434f8eea0d7c8088ad3065f22a4126c16b1f99069e3a8883b1096069c55487ef2431069e1af873714ce2aec50d833b065e2b4c0ca8a7f071e0c2c0fa89d30eea252c2dc856f041a09340b5818302f63c541a781a703b61a6c667815300da13540dc8ced0bb10d3e4a58b1310c63cf2126c7750e6e0d7c50d833b11961be41978ad30ade09342a68bdf116d093650d81f513a6299c3ba873706be0cec46586f9065e2b4c1c7894b0ade218c1a78acd049a2b4408481dd039a22ca126c33b071e1cdc3ba85b90b96443426e841311822c7c3dd886110e2227432785910b1a176c1ad824d096d0d3e1af834f116f2aac6134863867616e42b7821d0bb6218c433886111a2232447887930bb21b7428448b39626077484785a12382411c035484b8ea222cc425883b1252296a459c8b707721d4441d90771e5222cc06d8113020e3a6451e48b78ea220ec1dc88b7033a258406d88b31e7616bc5cd915e916f1d4441d88b3020e04a2459c3b903c2078c2d7855f22bd212e45b884b107622cc1af8a4b16e6325c52488d386721cdc197807914a922de45981f1172122ce41d8766915f07c452d488b83e22962442c5070b7a22ca441cb9115a9212e44a883b86be0da418e8a7514e229cc2ca8a6490474a4c52145958eea16542b785b9155629ac1fe908d121606ec4648d070bb229a427a809313910ff637c86ff07f91f4652587d1158916560b581811152151a299c16b030216542a343fd9d72151a18ec36914ea29cc508836914e216e42b88a65127a0d7c5558a6b063a290c41189c9217a14cc846890b120e232445c8d07171e29a453183fd041514ce37c86ff0a66151a411c36903ea29c218ec369063917762ee8a508ff729448f48a528f831b0c09c4789834205f44c047718ee61ddc564470983922aea37bc3b518250cbe37f85bd1d460cbc846413d825a04f46b646b7916e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x286217dd29914210bc652e82ef83de278a117c4d521220552095ca4503de272a05fc39714f501be05f8b0900de02fc0958b0a82bb0b440ae412b817e04ac1178a5720e602fc4ac822f06ee2b5409582ef06a6295a177c12b045e2252128c9eb1f4e43b2095c0bf158a0944117812b017e06741af8ad507062c1c444898915fd0946095858304a2067405f9249167a3edc0be8959021a1a4c0ee42ed8b423aaa128c12b017e09445628a89201a244446890110ee60d7c57f847b160d094605f8ac502560674037822f0fd6094405f8a890d660e5c1de8e1b033a09440f18cff0222369a128cc8f1dfa1d0c17d82ef1ad2239a095c0bf158a08bc05f806f0fd60ddc56a8383144a0d7c5c091c3020e49cc5598c71066e0654488891310e62344432820d0ad247dc6c38d5d15de212406b86a71a56162c09591ec845f0da453880bf84a208bc05f8a5b03e22b62128c06f017e2c4405f8ac9045e02fc12882ed15b22c3463089171192215c8088f1d16064b3457342ed8b062b644ae8cc110ad094605f8251045f02fc1b48a74841713540c741a7962625c474840bf817e082c11781a706b6110455d41a7817e082c0d3822f8b0601bc59982ed05f6323c1ed87ea834f02fc1058743034e1dcc037835f045e0f1c1c187eb03f207dc1d289c1144615945558a1f05e240344ca87bf1426476c51042f18b72244448b88d11192123c68386f905e22872117c22f063a2252131ca1f142628746788a20845f02fc1058743034e0d7c0d4826306d20ea459b8b3503c60e8419a80e700c608bc2a385651556284449e8a6b03ea22fc4e480d5079f4ae453642d985b2272a131c0bf04161d0c0d385b900de0d7c3f58a1b03ea274c9398a7f201a244448b88d11192123c68386f905e22b32129d14b1a0d08be5ae8fda8417069c05f806f06be1f9c105822f0342094c0f881f91e1e2b1c131838b079e11d452a89db24e62a1a129c0bf00de069c3f3820b045e3c3c55d854709e22b1a117c44109762aea105c1a7017e16e41af822f03e20e0c0fc820b03423c3c131825314b1098e2dc81f90ee61cd444490fb13b63a74570425384a6277c68392731182434c545420b86be1dcc1c181f70b72289c39a856f21f62aac105422f80de1f9c0d380bf04c608bc1b48f0f0a8e29cc278c6ff187a2dfa271c3a91ca23542117c263034e02fc037822f1e1e16e456b894b20aa48ac5bf8acd210e16043c4887e84c701bc3f380bf04c612ee1b4929722510d963f3929685b304644ec426394360ddc03781a70ee602fc2dc835f0ae22aac131889503ea2b5c56789d30e6a40749398acd210e43ea0d3c0bf00de069c1e387eb15960b640fb8a2b191e0bec59942d98b720d7c587856f15562bd40fb8a2b03420b6459f81f91216278c4648d071d3a2ba216cc6f90dfe3ae458241a780de138c56d40bf817e069c25d82d9154e07dc1c481f9168a0d9216cc3c709e20b641b28ab5125229221b2c7730b720d7c39c89e921f62444468856903e20d945288a431f12293a278c441154e1dcc2dc835f0e7227a41c490fb122207e4468825323da15bc3708c6289db07dc50b44bb80de2b2c0d3c0bf00de069c1e387eb03ee01bc25d81f903e20f1c1bb84ed1492250c4e7925f142d13b61af8775070616e40f8873912d613b487d86f91f1e293a276c3830b7207e43ba81f70e723bfc87d891111a23134276819d256e395c4ea44ed878e27046138f89143912ee25d83830b7207c43ba835f1492296439c856f111243ec55585dd1d4d12ee1c1835f09762ad434a81f72022285a25dc38306be16e40fc877503ee1ce477f90fb1222234462691ed0416094c2b786e1031d094e5728f1d13bd082e1e3835f144e2874613901d09d9069e0d381f114b9069e4af81f903ee0b1c4f18a2b0a1a2a3a05fc0bf06b62aec05fc0bf0416094c0d3836906be44a4662854714c6159455587750b721ce477f839321f6063c48b84d509c21ffc5218a6b14d229b48ff84191f9d0ff63958a16834f0da40d38cc50a8e298c2b287750b721ce41c9818f09ea272449e925e834f0da40d387750b721ce477f839321f6245c4648a69142215c40fa85d9139213847b68a6c84a70da40378a76841702fc03787eb0416094c56d889515521dd42dc835f0e723bfc87d891111a2123c37c8ecd159a3a745b9420b80de0d7c56d87750b72322c5548fc30e72244448b90fb11a223245668c79159e40745698bf109ea082a05fc0bf06b612ea05fc0bf00de12ec1b484e314e60da4531856f0e6a1dd42dc839316fe063c37f8547225201e40c083fd1fba280a271c36914ed12ee05f822f8ece2b5a05fc0bf045e0d6e1b48a64845f2aec05fc22f017e01bc1ad83690eea16e41af8a7707261ce477f90fb122223442478c79097629cc2b7818f09ea270c1fe89ec89770da41af84bb22c6151c8088a2f203a28b225dcb471e3a28c21adc0bf0eea01bc2dc835f15b63bfc488891711a223243c986e10b7217645f8856f177e404451d40bf817e08be55481a786d2298a05fc0bf00de1f9c1178a670b720f940718a73034e29da117c3690b722b6c56b8a7f034f24bc3718be6817f01bc3f380bf034e1eb453341a786d207d44e940bf80de1f9c3d6837715520da405f80951f12412456d8acf01d62b4205fc7750b72322c56d898b1599) (ReplayFast.packedGroup 6 0x2ac55146cf9dea09922c5c20d06120f8c8708b832372162c7338b528d2708345c1858b00763dc21cbcba30cce459c45f4253810247d2074c39713a102ae05580e9075a12ec12980ab01d20eb476d89511321094e07480ab0e5202ac51d825287c70c240b1830084a702ac074834513220eb482b819d12c241dc08980db24fa0da4046820f0a96090408887dc81d302ac12980e904520e9c3a183350342079a074c25301d202ac904820d03ce482466589030a8e0f8c5598a5713ba2c2c56289e708b3245c3ff813123fd0f8e1f181ef097628e452443e3939e28e425d425381d21f9c620920881d302ac1d784bb241102ae1f188d507c602ac074825306ca3b74164897e87c702ac0748253091e2732129c3e311aa079c12981ef1489094e2dc902d03de29745258253149d0f8e4e389dd13c628fc4e585b911fe270448b902d1192341c4ea40e981d2235405583ab07c611643498983059203a2349c3ab035222047d0874b1d661b3c24783dd20ee40b41d085af133a0b9c2f782e10cce02344d3445981d2116446a468b841a416a22cc0e907370b2409540e981560eac1f1806f139902ae1cd88d5073602ac07482c9146a25fa074c39b01d202ac3f388bd07c90e6e07480ab13ba278c4e789cb0b721dcc39c890f073643ec48b89d511921a2c33292a5138227342b8820d031e42ec121814309aa09344eb84591ead1a2e3f38ab081d303a446a80e901560e741648982873b0ec40ce84bb16a2078a074c0ab076212ec4e640ab8d261a2c4f2839d150e02ac0f78ab315123f0c07489170ffe47fc56240ab93ca0e743b989dd139e28fc2dc8739138243ec4ea80ab19952a1e34587e7150e2ac662089cc8d171a2c349c9c705922912345c1e70d161f8c39f8c05186230ec5ba865b0d262a1e0f788d585922a22349c919139e272c4e889d51d9e066429a89d911aa2732345c1e70d26292452c87370d16291a349ca33150e07bc5598a9f0e6e1a2e1b5820d0d2616f62a385bd0d152a1e4ee89cf0b72273439b836b041a1a2c349c57d03021a4a345c20d0a8e22cc37f8ba30c962a1c34544e38afe138a543c16b136929061cc8cc8947f271c0f589dc94770ebc9104a398aca16e41bd90d10eea0bc439c8fc3031e245c46484f5146f0dec87d90bb049a27548d489d6946b24fc6ef4a3393be07bc5834a318a9242ca517c5b720750bae5638aa7157e2514565856f21760bac4608a7d13d6243a131cc3309c2098a516c9df206e273a2bbc5710aee2c1a05fc9f9017d0e5e4e5839713c5288e4fc8a7b072e2ae24fdc1f5145127e64fc838f07362b2a4fcca7d07262a3a13bc5ad0b42128c13b84a093e307ac4f7c4eb14a127b683e8a1493d31acc54449e585e22c2a4e1cd5b037926fe2488de893272bd43488b10873f264c514439d873e0e7453d49ad83de296a126c4e109ea27620f3c24d17b2079c5124395872a2aca126c24d14ad26ae2df878c93372db40a583f9199d02a606d810b0151265e7e6809101ce3dbc0bc91c0930342743c1487f875621fa0d2c57b034925f60d08bc292f70ebc43f49778df21e2c8e5876a92db171478940a98be202a249bc19f164e330a499c0e72571241e08b8906923f00f401d8308923b13ac84247fb82fa1fea454c8a908423bea48dc7ed1c61241e2108b7a9207060438e8b5b254e3a8418448fd86d639fa477c10102a9239e1ba87ef0145236e0ce8c550b060edc1b448d79de20a12469c1e3257a386a466c109256517860ce8b130bae178460a8c4891972fc472a8bc88def06740f1810901b602444658fcc8023004400d86f69197078c78a804701c922fe2f68c10916f0de41f348b38bea32043c148af817a16c2271c7411e6503e60ce83a903c62cdc27180f9218d1e8e0ce83a903c641dc1968063166a2cdc7548b2b22160f741f592850f460f920d3c3a920ee3b740ce89271e3a138c0d3858d252a070c0dd804721b2092474582e69153142c60e487f8fc631da431ca330491217e1d4885786f20f72425c36b226521262d08cee907b34ac3a98d46907748cc6ed47fb84260c22175c3ad20ba0bac83147c1845a0abc7f847bb89b64aea3d6c12d1789159e2b38ee28f130dac4cb478386d643923b3c36b19291cee1fc909e82bb072c0ae472f83523e2a2edc33b0bb518fe51a863e85af049c16b43f5824e0fd2395c36b22811c961b5885e840f1cf4103471186d639da183c36b060d0c261b5830886030dac18042ff86d60bfa1bcc36b06f10dc61b5837086eb0dac1ba46fd8efa308a37bc93703091aa61b587108d2b17b467d4693907a31fa345c36b1265193e1b589be80df01bc897460986d63b822f0c1a1119917762888f228b23062c4cb42e18bfa0b822c6c3a91aa1043608c80db0219162e1b582170612010413d450d81ae1704476827a89e31acc35444bb86d60f72247d21b06d701bc1b58fac88f7118c27c907f1d5e073c78643a58aca15c4511436f833a3a3c0bb817d021a3172105c77704150dae037836f06d607c4521836b074a07e4037836f139201bc23d89b71c8a0dbc78e892b14e6298c5378a690b6a195427783391b5511ee037836f139201bc1b78787220111d639a90fa874b01bc1b7901706d701bc1b5836f14cd0dde0ce92491e950da60ce8b9e86b707c4521435383e2292a18eca4b03d6)) (q (ReplayFast.packedGroup 6 0x13ac85d87751186225c468848109061e341f8845d0df22bf408481dd0b1616845a54325953e2a8c2dc8aa50ee6019c18eca9105bb15c439c818f09d62a6212dc4eb157d019e0b788cd01d5015e055800507ce0f741d887e707520eb412580671546083406b850d24ca015a033c00501560f9c1ee83b10fce092c1d68067153e0c74055800507ba0ec41d483e70fce035c1258067153e0eb412d424ba56e02aa033c0ab000a0f9c1ee83b10fce0eb44b8806704960b7418ed265041a143216ec0ab000a0f741d885b906f6038c1d48f89154a2a5c6dc84f0849721f40bc925a80cf02ac00283dd0762035c1f387e7075a0dec1d4854700ce092c12dc20d00ad092e2dc8aa50ee63e2412541e793162a42033c0ab000a0f741d883ad12e20dec1f383a924be3c7418e405788be007c8708766800b019c05583e707ba015c1fe84b503ce2c8c106913904b6035c0668663000a05ec38e87830bfa333a002c20d000a171c34991b90ebe1c6c28882431d7a116212dc20d0e4a095c15582b10566090c7e3875f1d6e1a4a0f3c4b5000a0ff402b806701560f9c3f183dd078a1d0c10684850a1a079c285857b02f61c741aa90330602196c16e8323064a09041f6899b1d6e17fc12d827a8a1b035c82d845f02a643844df871d18e512d61fe876e896300540118163018d117e614828487fb015c03383fd030205e40bf84b10156160c7b7846908be250466744b180ce160c05583e70fc60f7464c83c487fb0ff403385830156378405583fd1ca2019c92480050b063dbc02b83e70fc602ac234845f01ae033466785c70cc626ba234c10b1f2d117e93680aa87fb151c05583dd06f6019c1f38ee507fa2a7c18ec7e3154a1dc418e43fd8126207c423431d8b6a092e548898b152d015e03380570b461c7439540eb945628a450f80eb144105be50b898b1439015e05583dd06f6019c1f387e30a8e168c28684b103ce2c8c12582870a0e049c585895512ae28945848a5715662bbc56285cf0ee241842b5866b03923f0c3378911122e2be47298cab0ffe042c22d845f03ae324402b8ae301e6179c0b788188497151c1d285b5049635643b983fd08d21ce450789f1031d079e03383e70fc6079c5858b091aee2b145448771096a403448888d10f1a1be42c541e7874a356418e85bd03d629440f38a448b7b287c0f38a12896314342a380ab07ba0dec03383e70fc6035c39487cb1646141c5858a251612295c5598ac50b9e1dc4830856b0cd607247e18911122e22143ff81d701ce12c42de47cb8156035c5858a2514ae2b1454481930392403448b87ff03ae039c07685bd8b7a054a394c0ab01ae14342d1854707ba019c1f387e3074a16d46ac87710e520f142c5820d0ebe3f1417f472981560f741bd8b2307fa1ce40c784d509c2054c0858a2103d6294a2dec4f915f1168e3b7850d9f9a02aa234c1eb0e7212dc0c7439f8ee63f0c3df86b316bd019e0338b28872f13ec622406f81561ca42348c9080cf0f9c1cf90ed0b4601bc28685a3073e295c5628ab30e6e28940c98b0901560f7479b87cd0f962a2410685bd00ce0e5c57185eb0be614d46dd8af90d46107c2318b4e8a1b0e7c12585a300de1432394c0ab012a1ca2286c39f07ba3cdc3e387cb07fa168c00280ab0e6e08342de850b00ce0e5c2f585f31b76143435140678a1608340558579012a09040338c06873f168c05581911e6e01bc1068079073d168e1f387e720f213da2ccc4ef23b913de4a08a9f01562a8c5508a4715222a4c2dc819903921cdc1c881eb142a064454b8d070c8e230437f88290a8e075c2be899685af0b5c501909314091166155827c8737170c8ab431b8b4e168c31c8f0a85e3403456341f59e16429a095ca79201a2a4a074c20d1dfe244c4328777072640bc78186f90c960c6a055c0ab06da490c09580ab06da1164074412b83ea04ac52b41f581d204ac055836d07363ad41ee83ad07ba0dec1788a590e6a15bc27a8a4b210a16d42a381f5141e3914523439b81d20e6c055836d08b322f41ee439b873603a607489dc872b176c325904485df1be43c140e9825602ac1b680e907ba0eb44e340e9825602ac1b680e92436271a074c2ef116604ac4e389df01d2273c82f89d10ade3dec48989171172232485d89d7072a151c22c89c1145a40f437c8b5913a9116680889cc872b02ac2b789d11ef6245c46490bb13ae1a843bb891906da16d45f890fb139a09344ea820d16a623f427b827d01a23d8c67f42ef9166278a0f3c1ad201904ae05588a11466079c09580ab06da0e5459188d483cf2774095c1ef072a02ac459836d16460bbc39a81d303ce04ac5209025122e232481689d509de2fc42a38e4524110e562cc88b303a60e540f787d11616116477f4599916602ac1b6859907ba074c0558a33072a27f40f389e313a2277477f87770ade245c90488c91c8a151c2da8a3717e1166605588b303a60db42cc48b3815622063f08c18835b06b448b45398ad214e4555416f82de05b400748478cca4a8c66580971f7a4202394d009180d0e7e4598396873b1a4442390ba81570e7405589e116120e7c4fd888116110e7e0558b09073a27843948ab713f60834665890315ce151c2da8c4115921f8c588877113190e76055839f0e52310405589e116121f9c0f7839d14b5220676e89ac8e53) (ReplayFast.packedGroup 6 0x2a3c68388c11186231444e8e5311223a544dc8afd1fd22bd207cc00506da02ac1ee837b017e2c8c3a88191243639e4552816f0b6e16d454c80f90a8d03ae1b687fc817f092c055800506da02fc0b4818b030e0f741bd80e3243e417c2b78751204a245c46490bb04b613845f8854701d647240ed82ea81d74724075425b8ade096c8e48abf03b7076c556425b81d63fa4510424b815600141b680bf02d2062c1ee837b0ade28ac55c833b04962bd485d84eb1182231443088b90bb616dc6d5903d043a192c8a28ae8849702ac8e48004830f417c2b78d59049618cc0f5818714320a1c8e485bc849735642b78a491496283c0edc33b01d1061e2b781eb030e16dc0c7d1c9143d061e50c8777210a43ec1314169817e15bc3a8800506da02ac60c81911c8a0f743f0854706f6417c2da816901c6061c8e4914d031d061e2da8ae91a0e230c4628e53112226e48e48af482d3001405f8e450a8e16d40558c190fc2417c1b683dd06f639443a881910ade0f140c38169035a292c48e8a5082d3035c2e286a123de05a20d6c5b50ade063c46088c3118a27ac72988911f4e2af44dc8abe831f341c85d8adc82d3391406b85c50d420a141408e9b04ae3df42548fef05e60bf42d68168830f001405f8e450a8e16d40558c190fc2417c3a8819112be2ba432386f917fd02fe0c58187017e0014055856f154a2a4c5488941142a1ddc77f839306764abc48b8a97191a232485d8a98831722040024187800a02fc3a8836d015630640c8857d07ba1f841bd8a93154a2a5c3bb84ef03ce163c2db8a9b1fd22a6205fc751030e00141b680bf243e1dba05fc751030e062c0558a930a8e2a445528a150eee02fc2da82dd1f1205ba0c5c005237627b20c3c00506da02ac60c819107ba1f845498547154a2a5c1bd87770b6a079a0b7c56f0e6a29e454b86b309de4082092c4ef210903e60558c190fc20db41ee857d0b86035c350840523de3f340488c9902f212cc1e240eb8ade1cd43dc8a1f096e3efc2db9020815339e490d8d5880cf43ec2da8546802327cc1784005815200141b58aa3000a0044075806706d60d7c05585b920fa2a4c5528a47142a1dd40e48399236e2a5c68390fb11821cd443889eb15420d6409582cf12f903ae0338011000a0dac05585d7075216340d48b37247241dc1d0832d07ca005c1b292290b52267484787431082083c4314067815200141b58aa3000a0044055806706d60d7c2dc8aa515262a443b983931dfe079c4888917152e23444648f1d0f262854370805680cf02a4002836b15460014008836b06be02ac2dc89ed15262a445528a47163a1dd44f381e712222a5c4688e6918f22a62008c00506d602ac03383ab00223e8483b9273247249da008c011015300141b58a9e802300141b5801113d9019e008800506d60d1403387e30e7e41643b74067815603ac0338f2d0152061a075c00506d602ac0338b950156250485e4067800a0dac27b4011800a0dac1a280ab00221f8c4bd8fc90b0630c461d8b9d012206ec0e1819b049e160c0e1819b03763dbc1b58665137609d4139820f22aa055c0a6818d09fe1f0c0924011800a0dac1a285d5015600441d58b9318122ddc8f9818b0c86326407c857d00ce034c06b80cd0b8e39d43c480eb04663b0c0b3802481d7190c05586c91f9a058c8ac4067800a0dac0558011181232642be8345075647cc5bb864301f21d2c64b80ab06d63f340488eb324da327449c401181560644002836b068a03ac00883af01223eec3ee86c30d7e13fc736811102a90046055800506d63f34048806704e6033434d801d002103ae0558191000a0dac1a280d701d60ebc048926d1f761f7435f82bb1cd903ae05580d7000a019e055819106d60d14048926d1f76019c1ed87d5022239b443c824680cf1f745b58c531cd9015e2b890ac800b00141f383dd06f60ea41d887e700ae092c12d800507ba0dec1d483ad01d60ec402b806716160e7c48888d10ee62a7c5778d77041a2d4c2df878d213a0bba075c067000a02ac1f383dd07621f9c02b83ad04960dec07183a90b720ff43b981db01d615c40d685710ee616e439c818f09aa1a2c0a940eb81d605bc63541db87fa1dcc2dc80ab000a0f741d8806707ce1f9c02b824b06f60ea419281db02a60c740b7c16f09f603aa1fec5b9000a0f741d8806707ce1f9c02b824b075228ac4c98af515962a942b890bb0eea230c468878d0df208344c08b5280cf00141f383dd07621f9c02b824b06f60ea4033825b96122adc5148ac916222bcc39c92c680cf02ac00283e707ba0dec1d483ad00ce096c1cf891511c22444468877307621f9c02b824b12e2034c0668f63064a03045598aef1aee27a410687390b7e15a444d878d15f21be4466858b0f062b8c2bd873d09d225da12dc067000a0f741d88b0a80cf02ac00283dd07620ea41bd83e70fce015c1d6824b12e2034c0668f63064a038c2dc83fd0ee6019c2b8825b035b2ab40d684f084b715c43b985b901560f741d8824b075a25c41bd8fc30e7224440c78e5309aa096c10684590e3a0c241f18eb7211e23ba22cc20d01560f9c1ee83ad076225c41d485470a0e19ac208858b0c121d6c3b091d504010ff62dc80ab000a0f741d883a906f60f9c3f38057075a092c4b880d3019a3d8c19280c11456264c57a8acb0ae2))) (q (q (ReplayFast.packedGroup 6 0x1b745f7418f829e1f847248a60831705bc508814f01c6019c5318fcd02d6299439b85b90eea298403c85950a6629bc3c589b4830f29cc0b78a11029e019c53187370ade038c493816907621bda0b7c14f00ce298c39b856f03d6290c0b483b1024505a60b480e314ee0494880414f94e2053c533835b02d3038c27084eb09de29b45358d0514d1053e53381f714ce053c53b8a1101c607c452192a92585053e53380e3127a1ee45308c83148607dc508910124be30bc53941258b723d4a071ca71188629c453389c903de290c16480e3024712ec530411b8e6e31d2054c0a901d102e607585c30a1615f44d4874b0342046c8188125076e02e4091866302de14b2091c125076e39e45b9850b0afa26a408d85c30d4a03ac09180b9017604943e680b519ae063c942843b0e9606848188c59029d02e609181250f9a0ed43a581a1023640c42be86a501d61dec03485c30a1626a42ea8747017a05a43168cd70172063c9428c591fc5060e0c18aef09b62be20c1c4e109d62baa0b4c0eb0b8606842be81790a5a31640e041258ef647cc3a585d502360b540d090310a5615f435280eb1cf201a42e1850b13520494742890d16863f049428b5905c2316421d8cd702d2131c0c1416980d21d2c2ea811b05aa1dec35280eb034240c4092890d0a5647cc5a182e119ae142c2be89a90b864a1421d8c591d0a3f0473c910b030504963bd91f301d639142e185d50d921644322411b82461f7c2be86a501d61dec73c80691c8a170c28589a90baa068445281690842062c08d87cd097a130c2d88645024a059c0c341258baa142c3bd85c30b621f7c72281790cc6335c743913b250a17bc67a8e450b86129c20187a7024a299c0c8819314e213bc53441939bf229a432a8a7283232a845388a9709de19541e58e108237048c0b481a10d4a142c2be89a900d239e407587df0842062c08d877b0b8617547548179004a132c66b846b0b6202ec0c792851ff2170c35280eb024605a40d0850b0afa26a40348e790fbe10840c5811b1d5205e40128cd70baa1dec23585b10176063c94284cb032217bc67a84f916e5064673c80690a1615f44d4816908421a94075812303421f7c0c5811b1d5205e40128cd70baa1dec2e1846b0b6202ec0c787b506e21a5494285ff0c4e09fa0c7c71f0e1a1e7c23685fe823701a4285857d135210843bd80eb0b861a9426484bf098a2e1c88580b522da046c2978c3923221c343cf8fe90bfe0974343418b911e0edc03288ba830f3a1c2974183829e2dca0b4c50b0afa26a407584230baa1d2c4718fe282471a94075877b1cf2170c285857d13521d2c2ea8123053e3be418281690cfa1ae481685dd03a105be62c81ba82d31b2420c857d024617fc6bc870d06e237444d8412b8b86456a092c5c30f3e1a842059284823f033c2338c1e81f32d5471b86e31c6103ae11881a10e9a17d4722833322763aa2074cc250db61b8471940a98db21b8c71640698b860684595406780d202a473c800501d2297c3638a7714ca290c3bb912903de047c81689c914e629a48c2873500cd03a60348005074e08a425580e9193244a2074c005104601a60548069000a03a417d8e79000a4402074d02d015239e40d380e909ea13bc4ea40e9815203a42a38bf1118227ac07c80eb091e04aa07cc0a91cf2001453b40eb800a415c07480e702320f3c2a340e9835226243d140a980d2001453a4069800a298403483ab097501a6002806901d2151c53b80a92472441c4998a6c81d31e1c002885f000a208a034c0690f0e00141bc912e817f186c73940ab8ae215b450e406981560ea40d4922900d23d7c1d48edd166a0692055c06910fe02a60028a43015602a42dc800514be29dc47f81ef122e272446491b7257d02ae0028a43000a2f92054c787000a0de459140698af61d0c285871d06aa02a42eb83a903522ce491483350ac20b6c034823b0f6e0c240c19014815343dc002912880df0e542844011944627e45534005800a02a4922800500222c1c562895901520db405580e9156639e490d8f871616295c3bb81c907323e9c488891710e61ffc05f8a250aee064c0eb8b2301ce47245448aef10562be40378ae30caa46bc14686f91ff60d72074c00500222c1c56280a9017e28942bb833b031603a458540bf800a00445838ac501520db40558c191c8a06441ee87e10a8e2b8c1bd8b0b1ef624444898e53112226e48e48aee81532a7c008c00506da03e490d80a9017e004452c40bf81d649140024011802202a48664011817e03ac07c80a9000a0db405591b71c8a2c8c5728547151613bc0088bf081f303ac0029245017e03ac07c80a9000a02ac5638a27156a15c477f8917119242ec8e48af081f302a4002836d015639141ee92450a8e0dec5638191156a16d43bb898b15c903ae054800518321f9455040bf817e02a40028c19248a1f8458740bf800a30643f08aa4815303ac0548125015600141b680bf243615bc07c8a4b1ef6245c46490bb2392294207cc0a9024a03e4055800506da02fc90d856f0ea207ac50c8251118242ec0c740a981f202fc002836d015103ae0758004824b03e4002836d017e486c4f640f9815600141b680bf243639e43a8819107ba2c8c1bd80f91c8a151c0b487350b6a15bc0b78a4b024a293a0b7d1c9035905a62da8a5d15d2) (ReplayFast.packedGroup 6 0x1c545c683190a16189c2eb8025039a058c37e82db07c102a605486df01d10b6e2f9846505b513263248230898f284c0fb8a8886ab294457781f1159d0bce39e87410506092c3da412b8e321c742bd850b03520d5400b863905e500460958010898b2f8c00844c3972a00421cdc39b0021117e22f801084ef09dc00844bfa0b600421e7c3cf002112ee46b8010896b26fc00844b3909600421d5c3ab00210e8e1d18010895740d400844a78e5600421cbc3970021123e392801086f30de4008437186e20042242cdd100211206838801088f738ac008446d9fd20042235cc6f00211166779801088773f44008431d863a0042216d1c90021109e6ea801085d70bac008424b84960042202c6990021100e34b8010841f083c0084217842e0042134c2690021036606c801084d709ac008426784ce004212cc2590021095e12b801081a30344008420d841a004213fc27f00210ff634f801087f31a7400842118422004210cc219002109ee13d8010819b033400840d381a600421f7c6a1002107d60fa801081af035c00841b5807201040da8cf687db0e2483a43eb9f360edc0ce927320ee078c0848ddd05ce19121f3c19d1e7e06fc1298177021a0f9691a802487c30b841b2876a86371a041184017802e0c6a1cdc017073507d600b81f487bb005c45443db802e20d21e7c017241d0f2e00b896c878b005c85c436f802e0dba1bbc01706ed0ec600b847a875f005c3e043ad802e181208ac01702290eae00b842681c3005c07043a9802e10b21d3c0172185031e00b80c68403005c1004173802e05ca1d0c0171d9d0e7e00b8e26873b005c81f4399802e40121cbc01723810e5600b8f728727005c7f0438f802e49f21bcc0171e810dc600b863a86db005c3854369802e36ba1b2c01719d10d7e00b8c1286bb005c33f435b802e423a1acc01723190d3600b8720866b005c7ec4333802e3d8a196c017248d0c9600b8558863b005c90a4305802e479217dc01722c10bce00b864e85e3005c64642eb802e333a170c0170f290b7600b8c5685b7005c7ca42d5802e3c5215dc01721290a1600b8fb08507005c7854281802e2d0213ec0171d2109d600b882c84e7005c75b4263802e1aa212ec0171cf9096e00b8ce484a3005c45d424b802e391a118c0170bfd009600b8024845f06dc6ec421b8c320642105c0170cad07b63e68bc0830b06140c480491389079e1428010825328f40944005800a0dd20edc9ff1d7e28020e8c5830ed5070650581c109c2139450441c19416281c27a8bc6835b31f400841a784fa0042002c00506f106966cd8d9f0f3e36820c9c5eb215d06462cf9082830f005c81140db8a92370a011ca9115262a5c3bb839303cd008600b8368803b2ad45638eff161d005e0b78021003a036c1f6894b127625141a68b31002e253c4ac894d19b223044f58c610326257a010c01d016624640f6894a802f005c1cb80da802f05bc4a5818702de06943f785f1004217ec35181a7058e24fc2fe872701b60fbc00b8e3d05961b7c3488e39124a324c8a8402182de252c0b780db07da06441a6401d830e256a00bc1a5030e005c0118021003a2574496895a834f25740d2c1a51276256410d81ef1232061c059895a834b05bc4ac81a5030e036c00b8023004200744af895b1946252c39a856f0b6a07e448c810912e249cc1fc8c8b041625120d2c935129606940c9c0db1e52064a0d2c9351261062e1eb83d91bb1061e0b7894b030e036c0c583ed03232cc4668418b81b625640c8894b129e062c9568193858e24fa0c5c4eb0f0e2d9c5f888c113d6061c4af818b01b6005c1f7802307da11a426986ad207225120c8c94b03221fac2f885fb0d4625643cb818701b60fac00b8023004200744a7895f12ba13ac3488e2f0ee6389427d894d0ada341c1f98c631186328c4a188d111ea216a0c8c5f716e224c20c7c7cd09a5062e4b88cd0830f0d340b7c005002105a61408010829f075414e412385060042071c77b0fbe494203cc56f1841019e2b285b5073900460088a1100ce299c5d6806714ce01e40718a6306fa2992071c06714ce01e407192731629019e03c837b0245004603c80e3029e05a4533801100ce1842008c37b235a069c0084169829e29dc03c838314c9053e0b48a43029e2f44533406780ce29c20a7c14f00f20dec42b4169829e01e407192a914ca0de452f838f06fe298c90d8a66829f01e41bd80e32192299c0a78a4325522c520a7ca7100f20dec8648c8280f324f40a7807914e2019c53181690fc629940b78ee9173a30c45ba818714be290c53481990a6a29b47fe87e3116d05be03c814f02d229c4508816f06f207ac1f08a4282df053c6d48169829e29c40338a6314ee1ce40b78a110ae207ac0b48a4282df05bc5378079198a29820b7c07902de29a42bf814f14e2019c5318a770e72038c2da856502d2290c0f58a1101263a740dd855d02d6061c3f28a7513ce049448884d51f65061e03c80e301263eec7ff416f829e29c40338a6314ee1ce403c80e30ada13bc0b48125148629d40f58a111e02298203cca7114e6061c0c5814f00ce298c0b78a110e6e15bc53080e30122053c7e68a771486019c49e84bb1ca201e40bb8a6f0b6a29945d8822f0789062e0b78a11029e038c5328fcd02d6063c53a87750316298403c853314de)) (q (ReplayFast.packedGroup 6 0x2aa06ac8dd11ca227446489530b0e341a026c7df1f963bac10186b904e9008e2628a911526138c5528eff122e23240118a9b09b606744668a9f01aa2a5a011c4c509c62a9426589cd153e1ac45498a911dfe245c464877709c212e45f88a99153a01340118a970b0e047a271d2a909b5131626284db939a132e0fc8a9e898b49cc05540d59fee07e466c89cd1532042427c846303ba068c83f80d5004912c604482d485b717b416d43eb8ef60faa243c01f096112160b792a084bf097c0d3446b8cb63d0a233c4df0e6110f614987ac884705bc05941978dea1e12071c5c301c505760cb815c87c31bbc118437186d60dc21d5c3f907550f6e0b785de874b33e4686878b1a150e5e02d818686eb083c0f34133990a04cc0064365815a018c0124133990a04ca18dc63706350d6612d87dc867f05bc5b9433589d22ee2191c5d323010c6676b82cc85e312542434267857a336a11bc16f1129079659784e1165906460bc802482b70a1477540dd86d62a7c06e836b024305bc54a411f932a1ac448a88a318b5037606e836b03ee07e450a89cd033a0b1c0488a79020e068c0aa814d072e035c483822b197613fa06ec1f106d6291a067c5431dfd02fe3e388ae81570b1c53c402f95a20b1c542401b961245f456a4017817e05bc00b86ad18ce2c6465a80e90b72006c27e83db1a0e23044f580ab0d6200ba055c10715fa31c46438aae8037005c3568c671632035c00d401782de005c0558ad5019e13bc2708acd19e22b42067c0bf02de02ac56a85b915b6033c55487391f22245c4648d0700ae2fc45668a1b009a2b4a067c16f002e02ac56a8adb017e248494f8ad68157005c0838287017e074c017877301ae02ac06780dd02a613e427e8af915c6047c51285751d06322208fc3350a35037608380d71041033e1c18ac48157005c06b8107104205bc05f8017005e033c2dc8773020e035c0a9851b066a02ac93985d919162fa2067c10709fa035c04a8150805f0834552401b820e054a00bc16f002e2a3c1638ada802f02fc00d816f0242005c56a802f0d962b4427080cf1c6215b427e8acc805f13e408491d701ae00ba067c5b90ee613840ad85d8802f02fc3b9801b02de005c06e80cf0aba06740d48b31238616e41638a13150a29ec2b884e118c50376090837501ba2b141b080d7005e383206ec773210e1efc48b88c906ea16b42dc8d0703ee037411b83591439037605183611e3a2af2067c2670b7207944608d0701ba3dd40ee8b1301ce042436580cf023e06445708e3102920e7208fc4fd009a047c71840dd83ca23040fb85b91a0e287427e88cd0d96037451041e58ee627ac3df896506f6079407381091cca2a12090c12104cf470c56a41218b8216cc2ce8773024208dc50d815b0b6616746838057159a13845f08ad0846f0e9411b81f71a0e42b450e84e117c2288211bc77302b723044f590870f7d04862e085b30b421dcc0ce8f3b03ba0dec07381090f7e1b2c48b88c91a0e033c5708af709fa03762708e30819f4ae478e8ade817f005c0b783750036005c0b7820d15b2210c051404b82de2b641638a8c805f1b2c63d8b31232e107c1bc40178036005c017846d01ae0fbc02585c50f0e11c410780cf017e049c16381211a86000c04f880b1d2e095411b86691c761b1406e86ca8243049c36a866d0dbe04846a28003013e4902090c1270d96041c0908d411ade000c75289a082431b2c11f851a817f372437086df0daa37146e38dcb09fa482c05f92b70aad033e06b85d708e212a42d285ad0242033c6e486df0daa371c7698dca819f049c001880b1d2e027c067833f1c4904862d685a51a861b7c36a8d411da63512067c5ad0b4a049c2eb80030066202c40a88d9019e048471d86cb1cba037632181071b6e1cb46b940cf8c161c12025c16f15aa05bc56d80dd003605bc00b815b090a11b406b83ef0b8a083c0258ad70e2a033c1918e9b1699056e23680d707de1df43bf83150c4e012c0b48ad70f3a0b8418c83650ec900be1b583ef01ae120401787ae81bb1ddc55d404b8ade2b6c65a8ad11f02138448a8917114623245f885d915a6161c1788c5b159900be2d585c50f361c8c254928d1d35005e01781070b8a05bc00d83ef01ae099c12b87af09021eac31285ab062a2144426928d00960d5c74d833302e633cc391851d002e0acc31f8de2805f171400d812708e20fbc06b846d04ce1ebc3658481017a1df418a877f251a0d5c1328e9b003e144c39182e7163235146e98d7b0006056c01780dc803705bc00d43db95d21ac456f401b841e006a1d4c19115f2137c571419189de138456f411f89c22bda074cb0b0d622be200dc7eb00361fb4067c4fd0b8a175c1f7846b08da131408f86270b4a1194199836509c610f436280a88037006c2e280e90fda0fbc06b846d019e12a425285a50b5a119c19987ed0bae06443b1875d0c721584731842286472b4c55d8ad515b62b442da8c4e83230ccc95b818903ba04040838149004a0b547a883bd0646091a067c5c506d61c5c3da8f0903220c540a380cf066f0ccc0ee418595660cdc512412b8a8a143c1f040e9a2261fb200dc5d71d361fac3f6871506322e3400d801f019e03ec0e791e107b6095c0c2812b0751006e74d87ed0fd603a438a83190b82006c10692b7214503a674d87eb0fda) (q (ReplayFast.packedGroup 6 0x37402180dd1abe014c67b812f1b1a00ac02885f100ee06bc0388805106601d203bc0dd1abe014c67b812f001208bc4e0407581ba40ac0fe8e011a0637d2029c0dd008603742f881a70162357c6c6800900a636b402a80c3107e20cc0fe83031be9014e06e86ad00e900a62128356801301dc014824101ba014c0048e070296010e36d8dfa805303740148d5f0012381c03b8dad054e20fc7568043054a36f2029c0dd00ee014c6d6407781ba00a46af807719ee01440048e07024e1b6c1cf8dfb047636340f38dd90056340c6fa81b70c262f3203bc0dd001201d611e839e80a7079c0b4804381ba00a46af80091c0e0a6c1538ecb10a609a4699818b1db1002606e80091b5a014c11d80dd1c02037402980091b5a01dc0b481b101ba014c0048dad00ee00a46af8dbd014a0a340938cf700a2010c15c8def07a20754077881b105e37640db81fa8087037402980091b5a01dc6de8cf70052055403a81690086357c3658e0b02de1f346f782bb095d01d606e80291abe0144052828d024e12b427d84f901e63a8440c8df5100e00b403a4077855e111c0d5823922a9014e06e80091b5a069c0f380b1078e0abc132400981ba00a46af805300ee36340d381e701ae02cc004802b006e33dc87a8df4816703741e88e0b1bde0acc1ee407781ba00a46af8293024e01dc0a682691b7a1cb4429818b059901de11f805280cb185c1f0405381ba00a46af829300aa38040ff8845103a049c0298dbd014a03cc256862f053a05a40d380431d96214c404883f1d5a053c6f78065029633dc70587cd01ae0b3412a81e90cd201dc36285eb0815019606e80b280a70374700805319ee01940d8c14b01671b8c6fd406581ba00a46af81ff108a20741498055024e34cc04e843d01de12b40ea8def05661b2c3e68e0a80a7037403680291abe07fc41f8833029a014c1e88def056606ac8158d8c80a703740148d5f03fe3b2c4298293188d00a606e812700ca05240a38cf702d215440148fdf133e1304223862b1bde36b41e8805305220892014c0dd00ca052467b81471a6600a40f381271c0e0e7c11d8dad045e014c14a827880cb03740328dfb0dc6380405983a901fe041408482371f9a06442fb40b381ba01946fd86e31c02112c0ab80d701ba01946fd855102de1b8c700844b02ae1b6c70386650fda1f143f780dd0dc6380430c804521d61ed406e814519ee01143d0821f1fe635d42bc81b1073a08dc19281be80cb03740328dfb0dc6380436d8e070aa205bc65286650fda1fbc74f87c51bde0f4456b80b303ca0dd416a41e583ca162c19592b480cb03746fd86e31c021b6c7038df50aa205bc6528ca700ca0ea40828109046e084c3b1875d0ac2062c0cd82e704162edc5dd421384260374215842919ee38040a2823f03cd0e7608080fb06660e7425b440b81ba1094217840b1be917fe06e818a8bfb068c11b455181ba382a1b5c55106d517ee06e8cbe8bef012490545f181ba079a2efc0dd02d10c962be90970649177677390288a1b029428645d982de2b5a276cfb919b109362ec8ac4807300e4056824c899341dc89b44c392e6078c1598cfe89632eac71b86d51c6912be14b81d507a22c6a14cc031053112ae67581371a3903de330862881eb03d400380f687bb1a04783439f9c021b64703437180c644fa00fc01f0dbe1b5470b401f803e38521b5c54f0a1e13221adc7c922f10cd60d48f9b24e633fa188c44115890c162768ab285cf13ac19a421395ca038e0598a4e803f1b6470c4005800a084c106836b256e1cfc257801f05ce038c38b8b63098612aa173c36b078e445c92790e307be07b41cf8ba2803f08341b58213078e4adc06b827b08be0064009801f0222303c121831d0ece0c443c090e107ba2cc2109c20d077241dc1b88257055e0d6c12041119e9e0edc0d48250800b00144b98111041a0dac120814504f500165b183b71f424a7c0d482d5000a41dc25881e3021231941738213078e0c122ecc1f91575145e32a85730a2d16f61638a7c8b670b1c54545a3858e29ea2cfc1f7158916563848a4c832305fc0c84591812241a22c7c1070345163612e87dc8b1727bc52b42a985522c1a2bac16f0fd90c4e0b783128ad70b1c522456982de1fba1bac0d306e909fe05b80ad04fd156619681a28aaf12041f783148a8f09ec47681e68a8b3e1c12545438ebe0f32010c1f9004114d617f81208a6709743ea402193c200844f1452b86020482013ce01004e37d2257c25f078f1a0433a81a6878b27441b0838982de274a126c05b004900860f883c70252271c2578023004240444ed4021939e31c448b88c9071216e401089df06723caa010cbf109aa06741e387b90b062cf4924802102fa09340ee8377077a16b4041811713aa44344ec424d878a0932257c787078e1ee44e883610706008c78789db0aca22244ef8b3302d612bc37c87eb191d144e0b78aba8a1b0a344d0812f00a23c5c42744ff841a048227bc16f025110e621c8ad489e313ac27a89d689cb0f8c0904307860e0482271c18116ad136e184812089b3058c01244cba0ee0f1415d424d8996093416bc4e515f1070626a81c11c9e0b5a08bc421022e1332265c24d13b9131641e8d408973008c54a412180460482101c4d91e5d047e2f388991a1102ae3ef83a280472a7c5c5896f0046) (ReplayFast.packedGroup 6 0x3daa134c0170caa15cc7ae85a28443035c467421f87a208841eb82690522076c3ef877b043e0bdc008825d1e8e199a148c3b903ee008c1638e45142509a60b78439058e2a241dc810716760e52110c14f0caa005a0edc16f0ef6076c38884b883b705bc3c3829104422b5c1d781db01560e6a0edc16f03b6005c23882690a0a101c71042918ef60a7c00b83030caa1d441f580170ae60a441348e2323663d7447d88c908522bbc5d38d0688530fcc66c8afe86071d441f5877b002e1954181801704d20e6c711840787e62b4a1f5c77b047245d21d7c16f0ef61e1c1108ad71f92001425c405382de014c28983af255216f21d7c3110a250d3e0b78ad085bb05bc50d4217842e17c20a7c3eb029e0d3c08382dd253e0ee439f82c51e4e38a41d783450f02084438d878287d70d3c0a792b7058e131a1e5c5df00c60f1631086a2849b05bc3c384ef0035053e1a7814f11b628f20a7c16f0442053c1e283610499053e1e589cf13a205bc1a789dd002e13bc1be814f21150f2e0b781f90871053e39f83b912c6140c0a7434f84420d3c0b7878711cd0d3e1b08ac6844308845838b09069e27740f98a25136e008a1a7cfcb05bb0014011422183ee07e411082dd14524adc4f042dd82de07dc7b4908b1ed24adc1a74221944e277c95485b281c724ac1f540278d22002200bc01713aa10a41e540178796005c5728ae3004e293c0fb92b71439009e68083ca802f05bc0718ae3002e088450e4017802e0f2c57492a9058e2a0200bcae3079607dc0138a1d149e0f2c00b8ae50f72101c2c185e105ba0734242422183ee0f2a013c1f10795005e57181f913aa05bc57181f104421d443dc8a4f033a2c4c3f68abd002e2b9c1b0840a802f175c2b787b918c2245c46490bb15ba171400b8027060606b42d388510d9d10ae1068248885307e4571422184422872205c16f11cd101e0fc89d486b716a41ad43d9960e07dc0f88a271e3a29621a4c73f0f9a1ae435e834881df0f6407743e78592274a1eec16f14fd0f6e0b78ad8879705bc566426f84de31c2140c2810bc90f1e0b783f4874b05bc6d943a384ae018a1cfc2af01490e7612182af00c50e6e0b78ace86eb07c4583437182de12e40b7837115aa0ee409483e70bf6160c3f6437182de097c56a436982de24a21abc28304450d2614091fc868717943b687410501037606e8974865703742a3432981ba155a192c0dd078d02ae06e80aa861f03741d241ad81ba06b2181c0dd09010bd606e909a85e7037417942e781ba10ea008c0dd00210ae606e839a83eb03740fa42a781ba117a152c0dd097d0a8606e83ca853b037425d429b81ba12d214ac0dd10910a4e06e883a81470374051428f81ba0a3a064c0dd01910a4606e83a2851b0374784428b81ba0f6a13fc0dd08f509ee06e836884f303745c1426d81ba1162134c0dd080d097e06e8cbc84ab0374380423b81ba097a11cc0dd10ed08be06e8d1e844f03745fd422581ba362a111c0dd0f61087e06e8dec84270374696420b81ba34ba0fdc0dd1935079e06e87b483cb03743d741d981ba1eca0eac0dd195106de06e8dfc836b037470141b181ba34d20d5c0dd1c19069e06e8d60831703746f8418781ba30fa0b8c0dd1b2105a606e8d8e82b3037464f414f81ba37aa0a0c0dd195d04d606e8df88247037469840f381ba3622078c0dd1a9d03be06e8dd6818b037468740c381ba34da05bc0dd1bfd02ce06e8e0480ef03746b140519686014203ac0dd04f612640d3406381ba09ea029c24d13a1014612e87da8087232c569403981ae0cfa013c3ef014900260b780dd0316009c00489d28057027402a8293251607fa013c0dd00a203740158e0700a60024260906b0a0611c421280271b1a079c2498042804f0374029802b1c0e009c1948cf704d203c2013c0dd00a600240158e071c1641ac0b48493069236b4056899f1bde36f414584c108e2018c0138cf7099200e2031c0dd047e04fc67b405381ba0312028c1311abd010e4d28df4806b1094281402b805605bc06e8cf7027e00240c589d28057037401586ad047e0e7a015c0dd03ce069c01a802b00123294653805300a236b40318371008600e41e7836519ee011402081b5027e37d44e0819d037a275c4c2857d2189010e1b89077081e010c7a884971c7d014606e805303ce00ac03a8cf700a22db203ac0dd03ce00d46c681350fee01d2028c0dd00a600ac0f380511bde09fc0d38035001232946538043092e41a2028c0dd06f60f440288cf7007241dc5b6405381ba079c0d380350056363435682ad056236b46f78053107e20cc0fe8df51a060e7a029c0dd0c6209b46ec4051827e089a021c0b703b21b3a01ac0dd0056010c67b8dd900b6363400480511aea00d4052805300ee48147208e090c2637d42259111007e3e7428e8187033606fa03bc0dd008633dc0158d8d1aea00d441b8825217e01dc01c81e680ef03746ba815902e1014e06e86d280a303746ec80771c02014441881a701ba010c67b803b0056016c11e81871b5a05640b18dcf061e088c41f80531d260a82028c0dd00ee38040218cf71d9608f46d6812101ba00ec6ec802b00a20bd41a18dce814b03740d3405181ba016c1f1805080ef037436b8dfa80a703741048d8c80a3061c01c8122808703740b78dfb028200242ff89d28057))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec37c889714360cec0ca873707ea15bc2e584e1043e2b4c28386fb1162105c0168a950a2a01cc2168c2680e7138423f8203018203aa016c16f084a209c7298897032a251c4a481b90a3226f401684fd00e60e6c4018805157611742f4868d02ba1de435786730906027c3fa421f8b8615e45ac81e7138a0e6c34491c4843305bc52641df82de2b6a0edceff157507560498016838f3c74002418f88a6005a0c5c275044503ae34484b280ef025c00b401d80ee2bec00e85d915162c1c0fc81f103ee277c52c8a270212067491f88cd158e16842d485af002e00141d88b0f15e2452c66c40b982de02e407587ed057101de2ec837500ed038e26e911a80ef007403b8a59095a11dc58380e30009053e0b786cb123501de52c8077160e038e0a785d880ef2c1c00e85d91516005c00284dd0ada2c3c1c5807718b6164c2c38bea80ef227445188c1122a44342c4911e803b05bc5638b0701c62c342dc818f0bb20d840ea8a5903162ad41be81db161e1fa400e826f12d6244434486f910e6077c4288107038e07340e780770d4e09f4286830e83bf008458341db8242075452c818f000a0ee41b7418b8bb22c1c0ea818b14b107561ba85d8831f05bc1548ad6831749cc19840e382de038c56b8b07029f0f6419840e382de2c1c07187ed161e053c2da85b716022bc41f781e50e462a820a7c16f158e005c2778ad703e229641c187770ada318c8428ab50e661cba071c16f15ae038c44540db88c603267f2801680a705bc1828aa8809f05bc8df81da800b05bc0278053002e00140a787510fde03241b0801b01b6486455b40db8caa13bc19c81f91b5627842da81f716060e4c51440c9809e00140a78751081501c62aa89f4800b05bc0298017009e0f6c00283dd1e520ea4064807101b62b540b78f29069e104c3ba856d0b722aac856839b11862314468889123be1e4434486f909721b7c21b806d041a401c2f883e3079d036e0b7873f1e520d3c1dc83db0eea006c6d9856d0b7242b446088c3113a394c46880db0316192c1068243049208ac0c7891f07c61dac2a6838e831f1be41b6878d01ce1b447aa418b8ada42b446288911e520d3c20983b9086e01b410682490ebe104c2b690ad118a224421983f1118e2384460889d0e7e1e0c184878102d61f7435686e51faa1e2c1cd8c730085036e23c87d706be2b4c3c0871b04320a3c30440c982de01c4554800507ba0ee402783db002e1fbc56b87370816006c6d985b90c8e0d7c37c85ef042901c60d48005231e0f72002c16f097205bc1f38071009e0f6c002818f001100160b7828701b6013c038840b000a14c41c285d503be087c63383a9069e1ad40c581d5036e1f1c24a88ed0191087e871909d041a1e0c3af8ba283bf001439f832f03562fd435a8c67069d076e554833b143501c60b78287009e0f6c00b801b1b6615b427790ad118e2384845818f00e205bc35680050b322b5a038c16f002e014c027801b09de0f6c2b690ad118623442dc87751b66036c143908b031e1e3437c820d118e238429887830bea17e45d1823b0c96493c6338070831f1a2434884b301ae0e6a06dc16f01b604241f340e582de2b5206dc16f01ce013c1ed801707520d3c233889d1182442456a404f802e038c10f83dd009e223444e80e501ce036c2338109069d03960b780e303b61f7c56b80170caa077c554804f112623e42848a1b247e05bc0ed87df01c62b5c0ef8aa90e6e005c2b98655009e224c47c87550df2142450d84b90ff6067444888df043e0f742d681cd039e0a3401286890102078c518818f00e30ea41a786b50dc9013e0b780e3043e013c03840db82de01c61f383dc809f05bc071821f07ba076c3ef8ad703be005c2b9865500a6036c1d4834f08263bbc219806d005a0fa41f8804f01ca083425c404f82de005c56b8aa90d6a1da450d84130caa48fc2d0804f11e223e444e88e11faa08841cd404f82de005c56b8aa90d6a1da450d81a3247e06745898413024e1cdc2b986550eaa1be47e684b90ff60a340b580250d12013c8ee8f6500e2237c06a8461100605744cc87f081b705bc0ed87df01c62b5c0ef8aa9002e195408482910a12036c50d429182de038c236839b002e23ec4648cd915a9036e0ce923f03c616b43e680db09a5087e0b784b902de038c00b8f29069e076c3ef8ad703be2aa410f86ad0ed2286c0ce87c907721dec17d87fb04d20b7c1c7810d126d09a65a18215842a1e0a10fc16f01c60ee40ed87df15ae077c5548737002e15cc32a877b0fba1d1410f889311f21d5437c84b9041a1e0a10fc16f1e52087c07189d3002e0d3c20983a903b61f7c56b813f0ce1087e0b7801701c63ca41a7841307520ee40ed87df15ae077c55487370ef64aa450d9077067640f40ca87690a2e23e42e686ad07e2224c56987dd12d219c42e1854b0abe1d24115806d0a5a22941c780470491077e0d4918f02de038c3bd83dd0592274c1db833505aa034c107806281c705bc00b814f043e09a457f829f1566077c51280e30871077e0b781db0fbe09a400b814f043e2bfc148829f1566223c0d481af0b0a17540f1835b03bd0a7e39b8339053e28940f9819513ba173457c846d114e2bba14fc2c715124aa41b8429184d20ee48e14269843e053c12f83b70772005c14888c5117209a2148c4ef17e2) (ReplayFast.packedGroup 6 0x34c002407b80f60012043c087000903fe07f800481fb03f4002410f86b6043a05fc3b9017d04b61f7838a805704b401542038b6e080a1f8c0150ab10fae1f78c1e87d3109420643e7884a102200bc457002d0f96227801687b7114400b43d98886005a1e8c445002d0f061fd8016877f13f400b43bd89f6005a1d9c43f002d025604a80168763197400b43a787fe005a1c2c659002d0de632f8016867f112c00b432f889a005a192c449002d01fe03f8016811f023c00b4303883a005a175c41b002d0a762bf8016817f175405f4293883e1b02144c54f22a50a0e2b4921884fb1b2c0dc81aa82eb199400b40918122001209bc5c507de0e12026c583009904be0ba812f026e34420baccdf025a338a0a8c2830496079a0a2c1510009025e2ea87490ac1024e0a28093012e3a82049c145007e0484722840902ea024c14e414584fa00fc1498289019a05141758f5900fe0eca175c03f07610a26144827d0be10a4e13e8289007e0a7213ec27d25050a26750827d812a13da12cc5531f09075e1818574838f074c11b417b905227ac3df87bd0d5a150429d81d71f2622d2025cb0902f62a340258af309d616dc1ed81f9000a07c452d81f714522b241bf81c7033a2c440dc86b3125e234c00e85e102b905ee0258af309d616dc1ed81f9000a07c452d81f7145249cc9548b1115920c2403c92b70039012e1ed81f114b607e400281f714520674589804b020e068c13e80d70a35058610683a480830964020415f83a6047e093833e81c3160400b404180c60c940708041023e057c793816102960c4a0b0c11f064a057c79380e10be617e40528063019a0de40b08591046d0586070815502bf17cc08f8063014a0efc2fc824b0cee0c940af82b70481057e3ec8e290ad1047e08f8041078217e41748534828f333411b411f814a018c2f985f9049603841e0832502be127c2c7809f065e0b0c0a3810b023d057e28883c1014a19dc33c815f013e175c836415f814a018c2f985f9049603841e083250586051c0858107065e0e9c08fc1b90306384a020c0a50bf217cc175851102c2010408f8ebb04960a7c1de8392823f17e405285f300c60bac24f824b00820e4c2e3817b077901061758063014a19dc0b0851102d6038433c83250bf217cc2f680c10d1217542d887f304960f6402082c31dda38a41df8147020e0a2400e83d1002e108c528811f14a901062f985f9014a018c17581610a2219dc2ea87f3049619e42d883b900820efc0af40418772029403182eb02c219dc28886790baa16c407085f30bf21fcc1258041064a0b04149814b02bf057c2e383d182f60ef4205415f82be393411b429382c219dc28886790baa16c40af8325099e0f4414943d98a4a2f6a1e8c5d50e7e171c2bd908923f10a4e0b086770a2219e42ea85b1233617e42f6801d02aa08f41e8817b0a4e0ef42b4829287a31c9c13c43a781ae018a175c063008203841928469058208ac17540e1814a101407041c1877238a2070c0a500c617e42f980e10cee0c940e081b90ad238a41dc833e838302940028679064a0e9c37381c107850e9e03183c107a2029419285ed077e0adc1d38005061204fc67e43d182420294031832505820efc21343c3826235b21e0c0a522d60c9403183bf04520b021dfc405216d0ef62fc85f304960e921ddc25901490ece2fe82ea87630a3419b8236875f0ccc26143a98caa00721cac36900390dde1bb8008872706e4051438f88aa005a1c5c2830b8a079a1c4c7c503710e163bd81e686ef1b5436f81b486eb17c430e808486e717c48a1806286df38a40dc414d829a0dba1b8cc17055a0dbe31a800486db18bc83d435f8dc21b540db4347833a0a8216cca89148a07c41ee42a986660a860d183e4846b0d3c27080e482b3184c14c4001800232e41a38158821f160c1548560810b17c487880628107021400b40238832005a010ce57002d0016002838913ba00841c48023000a0e244f189d10eee0e0c4ee835f13b616d4041810f002e08d423a801c846b043c00b8005071227741af89db0aca16d419f89e30eee0e0c38b84ef1a0e43ec63188c10a7a273c44e89eb18be06a47c387bf201a3f9c16c83b31e6a08d42d782a0821f0cfc91b84f6810700141c489dd13a20d7c4ed85b5067e278c1c184f706da020c00e84f100f1020e00289e313ba1c5c92487fb01060ddc01280e7021e4ae44ec436d800a0e244eb89dd0aca16d44f187770706005c5018f6700f2318c0b5801d1666273a1afc3891c8a28f2002c33f06be48dc002435f947a0e2215ac2b500c505be0b7838486b705bc66a405182de01421aac16f0b290cee0b78354805f05bc017401b82de006a19ac16f11050cc60b78cb4865f05bc35b430f82de4152184c16f19150c160b783c0860705bc3ed42fb82de223a17bc16f1d3d0b7e0b78c2685ab05bc4d142b982de261a154c16f24750a7e0b78bd2852305bc1b9428f82de2f3a137c16f172d08ee0b78bbc844705bc554422182de252210fc16f128d076e0b78b98837305bc3f5415d82de0ef2094c16f078503ae0b783ba813f05bc1df40739b7e447a016c16f118227ac016800500e500b60b788c113d600b4039c1db03bd00b60b78a1b06761cdc2b788c511721d643258b8f0c06230c094864d012a00b41a788cd0a9a3cc2016c16f0252)) (q (ReplayFast.packedGroup 6 0x11603182c1008a02b46008103046e333401240a786a20ac4097405d802a0c1c01f805d014e026603b823680bb13fc04c806304ae17c400a83070082090c1f7848b0b8200fc28581330196198c02e809f06ba031c2438197004a16c4040829f17ed017628585d504ba017477382730689032e09985c1007e142c5ee80cb013e175412e805d004a14d40b2c1650c720f82065c3ef076a0d7406380cb19a60f84773846b053e3fb204cc015060e13fc020807f083a127424682b10152133c04c81338a3a147c26d40998782034401f850b0132027c1ae80c719a604cc1e7808104aa0172099c4871eb6048204cc0d70baa097402e83cf0132066c31c829080ff00fc00a8307014e42dc04a84350581006600a830709fe08a409982b70556018c20e80a700fe025400c8c0080ff13fc00a8229026601fc15b801509fe08a4155801509fe018c115811f019908ae20e8b6500c508a6022803f028f018c156812e826701fc00a830709fe0104116822b04620d641148233028e095c09980391dbe09cc0904147814a0b0c0a383648467005411e80a9093a0d4485b82c2845313fc020822d0462143c11585f100c6095c09986630c02048414f82630bb904ce26d83e10a6904be0998144815f02540a2407f8452005418384ff008208b4118812f0556018c20e807f019a02bc3768370815f0adc1558063008a0c1c20e80a707f6029411682310a1e175c11980ae86e308b411886f50a5501fe02280a7002a300403f412f802a13fc1d68045007e018c156812f02890d6627f86f50dda14aa114c015060e13fc020837b045208b4184834b84ba0d62183c61f0c3202a2013c361004d0ba61ee86b5069d02be0228c01015e100214dc675179508ce291852509b502960528bdb00c501261b88062802b00541ec83d109fe092200ac4ff002a012421380a48093005427f804500c500561bb84ff0092005411983f1002a109c27f829b0be211441f3814b028d08ce13285ed0536029a024c049007e01141bb84ff053617c40a6834b0546042c733404986ee012427f8427004a0a6c05885f1014e3d240a585ed0bde188c122826504660ba418340198026006422983c686ef004c1bb4453868e047a1bbc42709fe0ddc06685f086ef109c22840498092109c1bb845189fe0a6c058437789fe1144681837688a30124213844f89fe17c2213c61f084d11361828218835b06b43918120816317c4052804501610a0686e828107510dde0a58248836b17c405283770296172209ac1350dc61b6c0da41b78ac216c43e781b688970e9405144498bca21ec0dc407f886e041c06681a302aa01fc01241bd803206f216bc4f505ad11160dd83c6888700cc17c444186d208620dbc6f10f0904d609a86d9036d0dbe1b78568887f08442f841c381c2070a164c2cb05920f7221ec077078d0a464b38560826f04dc2ba81e484ab0954148443b812208da21cc07708550d7e1af8008842f034c10b4437820e054a21ac25718010e8e1e783a28867067c03d8e4c82fb4924012817d010e06ea217c0d702a505762ce85ab03cd03f6666815d029a03f4012442d84ae123a214c64112cd109e24880a6884b075479c442382c20dca20ec0a5093a018a058c0b11801106e1b080968833118c093440d8e5e0efc08c855b20150fae0838c8687b708340204353820e10341dc88aa812f2b1404b81f90a250c46011838b09a10b96069814c812f025c53e82c70a25093e06b8004812f093c52581070a26321c04b8aa685170674206424f958a07c4289424d81ae0faa0dec0fb054106b631183e882bb040c0a640ab882210d40114097958a07e42cf8a190156012c562809715860c440ae801d03e20ce439b86ff1496414c8c1819d02d609340bc415d8b3e2864562841906a502ae56284410156025c5618ac503e2292c0ce815d157e05e408e86f9094e2a4a0bcc0e103aa06f20aecac503e2292c0ce80ab061610740ce815d035a2cf42ba40ab958a025c5618565061605ac0fb8a1902f20fbc06b81f11496093c37c8bc91ca623cc461916917e2007426a80ab05ca0572127c3ef026e0a340ae4179958a0d4c04b8ac3157e05ac5628f6702a307540708fb6812f0c441858ac50836170c0fb81f107aa2864525857d1c8a06745958419003a15bc39b80970df245a447d88c9037e05e41278151157e28bc8288cd909aa2b040ea802307b505461f780d71fd612a401285ad020248fa04bc5c3033a2cac722857d0a1614bc9428b4905161dec09b8ce10022029c04b815085170a2c0ae441b958a0c441d281f703e228648088a4a86232e14188819d158a07e420d80a30aea107620685bc88370c445c28ac503f210660ce8413812239320aec19d1e760774083815c881b0ee408381e2881302440dd43e580460f92203c0911fc50ffe14e817511ed0fee01184d087eb0ccc012830317ad0efe08c8f34812f0bac04b41278046133204cc12701310d2e093834a806b049c01a4157824e1402002c1570009054e0a9800482ab055400243bd877e00121c5c3bd0009025604a800480ff01fc00241d583aa001206bc0d700090d6e27c800482930524002414b82960012044c0890009042e0858004820f041c002407d80fa0012080c1010009040e0818004820b041400241098212001207dc0fb00090336066800481a7) (q (ReplayFast.packedGroup 6 0xd601c80710096125c00a84d5000a00d40b58075078e0484271840b012e0d8400d830f008501d601a803901b2034400283c70b06094c0128177024100d6002811f007203640688005066601d41e38077010200d41508119059101d6222800480e301d4090820d0072126400282c9006a0eec03883b100fd01d6090820d00721264244800505920eec03a807080ff10e41e3407580ea0a4a038c121041a00e424c8015069a04dc07b812c80b71754628403980720ff421f403980720146164800480730054002803907de0484173832905da3e3414f87170e1e0b6c2ba80510772047a024c11f000900e600a80050092016c0a68071065e00e403f405b800a016c03ac119023d016e03a8049002a0014238811f010601fc01a805b065e2694255407584fe001408f83c701060ee479d82b50b5e1632024c005023e0014041804900ea028c01a808f1e5a0cb404c40a39e52046404cc1b900e1023e04783c681070014106820f1e5a06e41d2813b018501fe0dc857502421c5c1734073a492123c12b802480e304ec0988d1680b704ec69e4047821a0fd201cc0351e52047a002c0a7000900a61a780e500e24422002c03901ae00a4023800500b61afc35d807f00e615a40a6826707fa017202dc04700720d4c11b80d7012200a401c805b02c20122014c0470072016c06b808306a6028c03982370ad200a4024c0490489020e06b80470072028c2b4807f80e6053408382b5005208da039c09101123cb411b4047872600e402580050372035c143835b077a135404c804704fe1b142fa822d00ba1a241d2831d0752020a02ec1610be1011e02d800508e212c424c8d4507ae0c640014039809600141ad83bd00722c6413e802f007a0f5c2dc81df07ba038c3b9829700e500e6002805b09fe0d6c03a8047036a124424c8249011202440a484950baa11c4733809b00ba23b403f803901861f1c065407f844a05c436c838902d101760c381fb02b2089a023c04b083613fc00283bd06b6012c03a805b09aa0d3c07283dd05d216e406a80e301ce03b410c83a501ae17c40a682a70d1212542028089039e263c0de91dd0a9a154c00e80bf068500a639f85d500b600141de80911c9a0744102858304a606ec0cd8029008e0bf41e7818d004a0d140a687c3016a0bc202dc0a700b6035c13f800506b60ef4025807f0c6e3b4427f85f100ea185412b8261055e43a43af824109b6022402e40a781ae02ba03fc05b01ae09fc002801506b601fc18a85f10bbe186c053825d0fba0ac411f814c815b10cc0be40a78f0e06e40b080a680ff1e1c325800506b60ef426a868900fe06e404180a7835602662fd83308107025c3c3801b06c24424198843080ff185402d80d704fe00141de85d500fe020c3af865b05c204ac1a5825b19c20bc41dc83b502ce334c21682e28107185432d83a080ff1854344878709aa00742b490e90a660e6409c85f5068a083419a80970eea44242dc88c311a20bbc3c6405b8c9600141ad83bd09aa020c34483ef009600f488488c711c21b94174805b0836102a02dc00506b6020c344864b09aa0ef41f7804b007a442446388e10dca2c642ea84050c2a125432d82e10a1e096c47684ff00e900f68e180e4800b001406b80ad0132031c02d803d23ae03fc27f82a680b7001406b8099089e13fc2398869048500f658c807f1c61001606b80a7007a054c002803f00b613fc1b9403d81ae00f404c82a502a500f606b84a504d600f421780d7015e001406d87cd084608fc09a403d81ae09dc252826b014e093c01e805b23c205ca02dc05b01f641dc01240a7846e035c05340db81ae02bc031820d089502be1f7844e815b037c27f841d01ae02640568683015d02b606b844f07de0ff420280ad01b614cc2b484ff012a05d412440db89fe02b406d80d7013211c458c80c71a8a00e46d240df815a036c06b844f07fa10141f780991e22037c0ba85690a662c640a7802f046a13848e140df812a063a056c0d7013202b420c84ff054902b606b8099015a02540c784ff0b921072065c2bb046d031e0dc8575049a04841f7871702b902c631b81b2815b064c6ee8637063606cc2ef40998132035c05684ff016102ce05986e3016d02c60588134815b031c06580d700323c4404183ef013203e4056836e8197035c04c839d018f020c1f7816081630ad40a940ad86e6054a053c0910009026606b8099014e02440a38240814f10dc11b40a58b361694251409981ae08fc002408584f2136a041c0d7089d01fe26f84ef04760b1c5be405d9da209843af807d09b23f4a022c421020a133201cc0df0005006600a830709fe010400c8039057e0b140228241007e43d419f9111072e04cc272850b0a5206b402e865b1fda0a7c0b282fe80bb08c41e68543040d011600c805c807300e400c84ff0482005418384ff008a020c049807f0109020e285803f0bae005418384ff0082107478f825706660174099863918b208c410086eb0de614aa02ec4ff0485011601f85d7002a0c1c27f8041014a44441f48edf04ae02a41b583250766020c24d848b07de0ccc01281cd036d00e600c8015060e011401c803f07d2026201cc4ff048a017401c832680bb005427f85f1014e018a022c019002a13fc02e8045083a0ac401c812e808b13fc02e8015008a0ac405380b102a9) (ReplayFast.packedGroup 6 0x24c04c900d122e232401a923f0b5a16bc04d801100d202e4150807b1e71026e024808b01522fc468384d501b500d6009819d01ce04040848061006a4ae40c8808a81270edc12f408f83ee012203ec07d035e0292039c0ad233e0334039407d80a201f41658065024202b405f8013802606740de407d8f0e15a42fd805080df0a6c1ef807480bf02542154037806e017c07240559bca0f540044037803a0da404b806f0b7e13ac00e8ce7118a22e446188d1118227ac02a87870ad21a443ba8c4d0f1a1be41ee8121061e01f416e83c707d6088c0278eff0a1237940ef8037010609a203ec18100e313fc26d406f8432017e3c385690bf5015600e80970f0e13ac2df8ce7118a22e446188d111822184143800b125e313437c830f03be048410c820d09b6060416e8283044605bc03740378c9616fc2758ce71186234434887750f1a1d4c6f1403187ae0bd2005d08d0eea0d8402886911355001e16580508007025c02f86070006283436c83510dc6002c00381b10246030c00a820b03fa20c44198ecb102e21540ff822f00e2111c10984ad052e03d41c082cc8017017c3038003141a1b641a8826b0dc603443cd87a901da34fc6a28c0b181a00541958d3d050e0abc01b80551a49001e02f8607000628341a8826b0c96002c1e983670412001c3c38837098a1794041886f0682076c18587828017017c3038003141a0d44695800784d60d44001805f0c0e1b8c3258a0d041220c441b88331d9621bc42a81ff000e002c01880711a42111c32182af0716195406f8ba106160f5c1a08d2680e30d4415987cd0d9a312c05e8473037202ec5f987990f4a16c2018cd231a721f34186400b87920a5c16640078c0e28340738607041220cc42a883710de1b64325814d012a0f5c694865506ce0b341a08787050e0c2c0478ba28007017c30386d906a219ec001801501f205240038d671a2a069c1eb81fd053220cc04d8855059a0a1c132400781f2000c02f81490c0e0d44003800b1a2e409c14c83d71066026c42a8070800f000c07c814900be181c1a880c500620a6404d80070d9a0a1c157836d01e1002e0448091001501c65fc82cc8017082441988550cf60f5c1668367050e1e1c03a819303da132c11b400381f2017c1a8826b0cf61b8c049807d012a02240018071024634ec00581fc80e3017c3259027001625cc09a400b906621541eb86ab0599000e32a86070d12344c6b68d65204e0a6407688371072026c00580a11ad623ac40980250c1e000c6a4847d02c61c0c3748d5680bf03e404a867b01f2024c36c835104d61b8c32a80711b42367468c8d9700be35f407980f71a9503ce371826b00e21b644b98d9c80bf19ec049826b1b2e0d4468c803301e6017c18682af1e9e1f341858d931b060f241a0886b101a0be41528d4a80e31954329867b01f2024c36c835104d6052407d8d9902d236946a68d1b07ae03b42218da3101e20444098ec910da23a443a885903fe3b646bf82971b2a361420783011b020d041b1807105a60fcc38140fb81f609ac325824281f703e4044807d0122052418682af022208da07cc64b01bd03de01985e305f103b63cf80d081bf09ac12440db824e02da06cc4ef09d2012202ac05506d9024e049861f00e9011606c804506f20e141ab40d981b20e3a064c61f0d0a01fc06440d997120bac389870703e9000600082a281af00040ab40938002024a06ac0011559034600083748197000454140c780020f2a05fc001067502de0008182816b00041e240af80021642054c001174d029e0008c36814b000416f40a380023bda04cc00115e9023e00090e2811b0004776408380024272040c00121ad01fe000911680eb00043514071800209ba032c001143d01860008aea80a300041cd404980022bba022c2390e0e0e140fa40438eee025a00cc019044500fe2d68044807307547db4035966605e47bc801c805315b40a980c119b2231444888c3112e230444e84e70b6e11740068fd50906039c356868902aa148405440199dfe025a006c4ed09ad0016220801c800301240008051000a006427f82b5006a10740978257007e0eba002c051005200e401a800103723c441dc836f0d7e3ca42b4873f014a175c00283c705aa06742b0800d12ce044c030812e801b00d400283c7001a01dc0c7402989fe003401a80f900a2000415a8001006a00140218d708003000402480d9000a0eb41644001800200e401a8005003600a416b82c9057a0f0a014c0010092034406c8035000a118c16482bd022e0aa200dc7cd0371000600282c9006a00140008f1f023d00060068035015200e407c828f080a0d441fe800503720b5c04b811f078e06741dc82d50b1a096c15f8001062d003601a8005003600a407284f500a204fc00640298596001200dc005078e08fc00282c9008200e4090801b051e0b540468081005214440cd83e302ee18e403282fe80530e8c012401b80da025c325800505960b2421e8039006a001427980b700961dd4024801b005210342dc8f2904460c244c581de808700d409e800480730fbc090803500a200e4054820d073e090a01cc051024200e431b804307b60d32021c3ef0b8a00d40f3821b025900e601a812107de17140288019094211940ae834d041a1be41af8787000a0ec42798e1f05960d9c6ce86d50349)))) (q (q (ReplayFast.packedGroup 6 0x3d9c010402d800e088c0728017001e00ac00e84eb0b6e00b4673402b8022077c3ef80dd0241003e0038065069e039400b801103be0fe4201825d001e00747b48fcb0fbe0ba40588923053a1db2007c0070d1201941a7845d0046039427585b7002e074c111801103be339c46088c3118e218444e889711c2120c007837b07720f74174878f12a61b94015864b0bb6010c16e400f800e088c07284eb0b6e339c3448065069e117446188970906080c01988c711c2230444e801103be100c1fc825d0ef6008c110821f0fba1ab4760906512461b9429f8417088602743258651101e010c04b8887001e0b741fb816d03960b443fc4065800e039427585b7002e00440ef8f2900ca01b4356806f003a339c46388e100ce01c43448599059202541c5873b01a60512038c0070022077c03686b90d7a01bc01b804b00e2019c0328017051a0782038c34d0241019e00380e509d616dc037801d19ce2304430801103be00dc02582230e6e01b435e86b900ca0dec3e987cd02420d3414a81e500ce0eac16e804f1cc101be00881df00da1af435c80650046005c39f806f033a160c4fb805b0b3609643e683490282062c1d2406f800e00440ef806d0d721ab403280171e52008c07284eb05ba15c486088c711c201bc762804b0d2231a43258143016a08341d2800880171be4005809680df001c27582dd0ae2430446388e10022077c39f86bd0d721ab404b87cd00de0a74038804b1e3231a2038c27504f61d9434491ca80df001c27582dd0ae243044618e530022077c03782751f462b4c2f3816b00e101be00384eb2182231c47088c311a216dc0258c691556002c037864b074a1be4140406d800e019400b801103be3ca401180e509d616dc5e584d3051202f422d85ab0b5a403c036873f1f96043c02582dd0d22015c461889709060304063406d800e008c03284d3002e16b407284eb0b6e088c00e803719ce012c0168067a47e005a026c04d0039019600b801103be014679480508047005c00881df00ce3ca4011805185920422011c00701ca16dc00b80670046341c46388e1118a224445c88c31ca615b400881df0baa10842a785490aba3ca485083dd083e13ac11181e303ba0a842d085af00da0b741e3903d003a019425e86b90f9a062c028406d800e008c2ae8b2b15a602ac2f3806d1da9019e003809700d2104407284eb069e019c22e8f4c80d3001c07284eb0b6e00440ef889f113a23444608bf119ce42ec569801d0ae23e8c16e804b198a0e9463c4067800e0d3c208855d01ca13ac00881df03c607741dc85a105d23b04491889d060623041508bf121762b4c2b88b2b05b9014600386ad0aba1524025805118d21f3432582510112091a032c0071186234404b8fcb00961a440058c790df20e944bc820d01061e0a00bc11f002e01862ae8219046e0da40344017802e025a028c007014e38ba021c0e100ee011200bc219072a0864072811f03d60b7400b8091043203940f582dd0b0600440ef873f00a226dc3ef8fcb1d8a010c5d280eb03ca1afc1d54051800e03942b6804b15560c4c1d2816b198a3d9c5694017800e08640728223072207ac16e8583023e0d540cc85d10022077c0ea804506f2005c1a7845d10560f74030804b0eea0c4c7268051033e2b4c0c8817f019a03f2030c583136e3f2c1428ba51fa5005e08f838b043203940f582dd0b06047c0ea8175002d004600385cf0f72004404b877705ba03942db84eb00920d3c030802300ca0864226835503de01e41c581d5003a3ce4111809f0e723bfc0cc8cb7122245cc0e24065800e025c0728049069e018401185d309d616dc032801105ba1ee40ce806704460c2439c8079210a00742b28ad30b861c548898271074e0bca033c01105ba067404b80e500920d3c030802301c2174c032917700ce0f741df85a10b5216bc7fa856104960ae40ec4067800e025c0728049069e018401185d309d616dc806892f122e0074464874304e22fc45694061800e025c0728049069e16dc68388c113d6403477f83dd0446019c003809701ca16dc68388c113d63bfc11188c51122230c729856d00920d3c275806500220b743bb87b90b9e0c140e48bb102f63e9c29e8015003a444c2c1806115a5019e7d5821880cb1ee40dc8007009600dc003804b0d22004416e80970f720394275806504460c2439c80cf024a0e942b28cc515a50196003804b00220b7404b87771666323c42e86f91f06019c1bd8ad30a723c3c1d24061800e16ec2cb856680a3001c2758bf11956230a024c0070b6e11746274045802e00541c74043800e1be438a811d15a5004600881af046d004600380e509d615c486088c113d600641ee804300221eec1a74019a01a025a008cfab0031001e0288007017e023c032819d0026011408080110afa06440df4011817e011408380cb0212018435a80b7011e019400880e701aa0674024808b01522fc407188c503aa22e4049806988260072022c0bf002203540478065033a012403e804b247e025c2d085a90b5a16bc034809b118223144f588b91dfe02640508347010e034c0498145003a00542c1873f0fbe3f2402d832308520112050c07b012600742c189b71385024e19c811b038501a6047806500fa012c01ace450241004605f808f00ca0674024807d00960fac04b80cb06fe) (ReplayFast.packedGroup 6 0x5403888f110c2406a00ac003000a003c559801300462be4003801d0e6e065401e80950c961ab401f86f9002a219c18f8321059e08747e9821104890056000800d1002015411b80e705ca0eb2009c03b012d003e0008237000a0fac01e400d89aa006c05b400b800208da003c0090fbe018a002c0330007000400380090002005c00280231442010c512804100fa003c5078097020e01245158f69077200747258ce71186225c005804f142e04846d5846f00ea025412b8003042e011a005c001001e283c00b83ea800b0004512800f141e005c04288c1113a27ac0028a2b00ae2884084800b1426025c014926b1dfe1ab47a28a168017000451280851182001451589eb003100160048005003a00040078a0f1ed2001e0168a12800b00045128085118a22e42b6800f141e1d4432a8081142e001451582fb0d5a01dc0168a211e52284a002c001144a021446089eb00b6025a000c00f012e005c002800b033a00040068af9000e0074034802d16160a2c544400d802e004c0ce8109247e068c0f185ad0012006c00a8017000e02440a680d3004a1084013806b05ee190c006823921d1001e00b84128003067400b800102123fdc91f81a303c616842d685af0826002404288c711c2231445c856d01b2005c00e80910caa02040a680d3000e1ab417b91dd0d120762003c017004e134c65085491fc5000600b80010042039c0838007005d008600b923f034605540e7807b010e0092005c009000a295c005803514a9002e028816b002e1022002c009002e008c05b81210062295c01589b7003a00247228a5517e2231445c8041002e07540708fe3149200140108dab0aba002a018c01702a100ae52e804914a5008e1c5801a801f00240e98031005a071c0158a8915f20e542c180391566056c58580e90046005c007809700da39ec9354039872a160c57c80170072012c585807f0e720754037841102ea0112025c009136e0482018c1c70062012c1438369003a160c00b81d3080e04a402e404b86d200740e982d90012005c085801b002a444c048890708260c4c0a680731e3500c60048369009900160498004801b00c40024007801a001a004c0090095022e0c2800481130fb4002408599b2001a041c63d000d02067ae800480ff43fc003407d9866001a03cc74f000d01de491800680eb09b400340718eae0012037cba9000d01b67ea800680d326cc00340679d82001a032c68d000d018e2fd800480c339bc002405d84be001202dcc610009015e482800680ab419400340519ece001a021c45d000d01062db8006807f0cf4002403b86fa001201cc387000900de0f98004806707dc002402d858e0012015c1f1000900a61c1800480470e3400240218672001200dc0050596006c0aa843b003600840a9401b80360424085856b0009008606980cd0346009401f8336803700140af8021019a074c11b80af00360552010c00502be054c00dc10b03e200f2008c1e900090026002800900421e1c0088005000e0024010803701de001c2748174802304d4059801b04bd002600282cb001200ac01e4009800e0044348802100121e1c01180750cf600dc020802901020534085800102e900ae0038011004200dc04b8aab0ada05d2014c14b047e018a008c007006e0044014829d046e075451880448053001c3c386910042002401180750cf201fc01b80110002009c11b84490df21a3c48588c9115a33642dd8aff01220c4c518819101fe2f2a013c1052095008e00386910042002401b80110f0e187430a8449046d008620d8004802f0b2c0024011800e1e1c01b8021004606e400d8011002d008e00380050d221e1c02a83df00fd0086002878700460014165802106a6470a00bc007000a1a442ff4011800e1e1c01b873f0022028c00b861508921dac26d857b0312021401d842a804300143c38021004706e42fd4021800a001c0108787012e0d840138c4d1556240448481f70ac614dc2b6889d11c200e40118fb518d22884325838b01920f92011c6ad06a630ac0848310804307e400240178c420232008c73f1d8a0232005c64b00890016008800b000a005c0d08236800b004400240178022005c1648413046d004600380e5001600440ef8097076e49d40d481e300d21ab4073906700a20d3a00bc00701ca002c00881df076a005c10c809724ea06a479481e300d21ab48f1834e802f002c00881df076a005c0258ec50729005e003803703a603940058017069e07bc00881df001645fc2d586c3021601842694017800e12b408f800f001a00040738028801f109411b400b800e005c00881df0baa0394275802300ca003c02580370e7e00840058bf100ae2b4c16e819d04e10086003800f002e008c0328021010600440ef804b006e1cfc1a780e50ada248c174809707722aac1d280a3042a0232010c0070022077c02580370d220d3c22e80e509d616dc004802105ba015c46188970906030402e400b800e039446188c711c2234400881df006e1cfc2db829d0056002c3b5402b800e00440ef864b070a0de4634825b0d5a07041744021833a160c02d8cc70002035c01c400f800e008c07284eb0b6e088c007802b003a15bc39b8ce7118a22e401680210df21d54323864b008500860038017005a0674072800f0022077c3bd81e70b862b4c09084a702d6)) (q (ReplayFast.packedGroup 3 0x85c08a8af8800b000c01b8001000e001401e83b9046d001e00180330012000c0318007001a075c3a287490e66003c00e803f156600f412581950026007c325806111e22184190821d058a00440838a56801b00b4007800d000e007435680150caa006c01e86c30031006e00186550d5a00fc0208dab00ee29ec3618aae802b000c356800f001a001c00e803f0046005400c80411b562c7c03c8aae8033000c016800f001a001c00e803f0aee25544ab8ab315f2065439b8013010223c447c8861113a238418f832100ce1b9420a8059012e20fc1698064802b000c04a800f000e007401f864b000a2acc0ca87370026) (q (ReplayFast.packedGroup 2 0x40018005000e025c0058053032a3bfc090891310ca022416780090e2e13fc1804005800600cc0028b0a801700142ba8062800f000c01980970242000c0028b0b0eee00a400b80070aee007401f860d1e06192c02f40078012083400b80051616002c0e9830b0ea21c5c2358c8907fe0f8c2a28083051a) (ReplayFast.packedGroup 0 0x6000400380330116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33438 : (runProg 6 (evenMask 217) (s33438,get4 s33438 0) p33438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h26 h56 h64 h78 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s33438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4863 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,Z6076,Z1772,Z1772⟩,⟨Z2522,Z7787,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z175 84),Z3613,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1145 u88 88),(R (R Z5106 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1966,Z6438,Z1966,Z1966⟩,(R u113 Z2720 113)⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨(R Z1355 u92 92),(R (R Z5180 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2099 u112 112) u120 120),Z6869,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R Z2968 u26 26)⟩,⟨⟨Z501,Z4392,Z501,Z501⟩,⟨Z1575,Z5575,Z1575,Z1575⟩,⟨(R u107 Z2277 107),Z7441,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3405,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z957 u20 20),(R (R Z4914 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u107 Z1828 107),Z6152,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z7822 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3683,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1162,(R (R (R Z5124 u14 14) u26 26) u78 78),Z1162,Z1162⟩,⟨Z1990,Z6580,Z1990,Z1990⟩,Z2780⟩,⟨⟨Z350,Z4012,Z350,Z350⟩,⟨Z1385,(R Z5240 u26 26),Z1385,Z1385⟩,⟨Z2197,Z6951,Z2197,Z2197⟩,Z2990⟩,⟨⟨(R u107 Z548 107),Z4600,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1593,(R Z5624 u26 26),Z1593,Z1593⟩,⟨(R u109 Z2317 109),(R Z7478 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R Z5048 u112 112),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1873,Z6316,Z1873,Z1873⟩,(R u113 Z2613 113)⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R Z1197 u88 88),(R (R (R Z5141 u14 14) u78 78) u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,(R Z6628 u64 64),Z2032,Z2032⟩,Z2832⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4140 u14 14) u26 26) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R (R Z5432 u22 22) u26 26) u93 93),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2224 43),(R Z7030 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z615 u92 92),(R (R Z4733 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1622 u93 93),(R Z5791 u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 Z2360 109),(R Z7604 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1091 u81 81),(R (R (R (R Z5089 u14 14) u22 22) u26 26) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u45 Z1905 45),Z6384,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u84 Z2669 84)⟩,⟨⟨(R Z297 u78 78),Z3829,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1296,(R (R Z5159 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u56 Z2057 56),Z6725,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R u65 Z437 65),Z4208,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1523,Z5529,Z1523,Z1523⟩,⟨(R u107 Z2241 107),Z7142,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3090⟩,⟨⟨(R Z774 u80 80),(R (R Z4766 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1674 u80 80) u92 92),Z6007,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2495 49),(R (R Z7747 u64 64) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4878 u112 112),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1779,Z6096,Z1779,Z1779⟩,⟨(R u49 Z2527 49),Z7792,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3639,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u24 Z1149 24),(R (R (R Z5110 u14 14) u78 78) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1973,(R Z6446 u64 64),Z1973,Z1973⟩,Z2734⟩,⟨⟨Z335,Z3877,Z335,Z335⟩,⟨(R Z1359 u92 92),(R (R (R Z5185 u14 14) u78 78) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6873 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2975⟩,⟨⟨(R Z508 u78 78),Z4420,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1579,Z5586,Z1579,Z1579⟩,⟨(R u45 Z2300 45),Z7455,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3163⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z967 84),(R (R Z4919 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1849,Z6176,Z1849,Z1849⟩,⟨Z2574,Z7834,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z211 1),Z3710,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1174,(R (R Z5128 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1994,Z6590,Z1994,Z1994⟩,(R Z2784 u120 120)⟩,⟨⟨Z354,Z4056,Z354,Z354⟩,⟨Z1400,(R Z5258 u93 93),Z1400,Z1400⟩,⟨Z2201,(R Z6998 u92 92),Z2201,Z2201⟩,Z2994⟩,⟨⟨(R u107 Z557 107),Z4624,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1604,(R Z5632 u26 26),Z1604,Z1604⟩,⟨(R u109 Z2324 109),(R Z7500 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R Z5061 u14 14) u78 78),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z1878,Z6332,Z1878,Z1878⟩,Z2626⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3762,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2041,Z6660,Z2041,Z2041⟩,(R Z2836 u120 120)⟩,⟨⟨Z386,(R (R Z4151 u14 14) u78 78),Z386,Z386⟩,⟨Z1471,(R Z5509 u26 26),Z1471,Z1471⟩,⟨(R u107 Z2228 107),Z7047,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u24 Z1627 24),(R Z5854 u112 112),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨Z2382,(R Z7629 u64 64),Z2382,Z2382⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3581,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1127,Z1127⟩,⟨(R u109 Z1930 109),(R Z6410 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2681⟩,⟨⟨Z308,Z3845,Z308,Z308⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5164 u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u56 Z2061 56),Z6787,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u49 Z2902 49)⟩,⟨⟨Z455,(R Z4316 u22 22),Z455,Z455⟩,⟨Z1556,(R Z5534 u93 93),Z1556,Z1556⟩,⟨(R u43 Z2245 43),Z7160,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u16 Z783 16),(R Z4801 u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6020,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z7768 u64 64) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z922 84),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1784,Z6116,Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z7803,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3654,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u24 Z1153 24),(R (R (R Z5115 u14 14) u26 26) u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1981,(R Z6536 u92 92),Z1981,Z1981⟩,(R u56 Z2748 56)⟩,⟨⟨Z342,Z3882,Z342,Z342⟩,⟨Z1365,(R (R Z5192 u14 14) u78 78),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6893,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2982⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨Z1584,(R (R Z5599 u26 26) u93 93),Z1584,Z1584⟩,⟨(R u45 Z2308 45),(R Z7460 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z971 84),(R Z4963 u22 22),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1856,Z6216,Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z7841 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,(R (R Z5132 u14 14) u78 78),Z1188,Z1188⟩,⟨Z2009,(R Z6599 u64 64),Z2009,Z2009⟩,(R u56 Z2795 56)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4088,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R Z1409 u92 92),Z5276,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2205,Z7003,Z2205,Z2205⟩,Z2998⟩,⟨⟨(R u16 Z576 16),Z4648,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1608,(R Z5662 u93 93),Z1608,Z1608⟩,⟨(R u109 Z2328 109),(R Z7538 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1063 u22 22),(R (R Z5065 u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1885,(R Z6348 u64 64),Z1885,Z1885⟩,(R u56 Z2639 56)⟩,⟨⟨Z283,Z3793,Z283,Z283⟩,⟨Z1266,(R (R Z5150 u14 14) u78 78),Z1266,Z1266⟩,⟨Z2047,Z6684,Z2047,Z2047⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z402 u88 88),(R (R Z4164 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1480,(R Z5513 u26 26),Z1480,Z1480⟩,⟨(R u107 Z2233 107),Z7091,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3052⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z4757 u14 14) u78 78) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u24 (R u16 Z1633 16) 24),Z5972,(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7711 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3252⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3589,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1131,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z1131,Z1131⟩,⟨Z1943,Z6420,Z1943,Z1943⟩,(R u49 Z2700 49)⟩,⟨⟨Z322,Z3858,Z322,Z322⟩,⟨Z1341,(R (R Z5169 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2067,Z6833,Z2067,Z2067⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4352 u22 22) u112 112),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5540 u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u43 Z2249 43),Z7167,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3105⟩,⟨⟨(R u16 Z787 16),(R (R Z4808 u22 22) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1731,Z6044,Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z7773,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,(R (R (R Z4910 u14 14) u78 78) u93 93),Z927,Z927⟩,⟨(R u107 Z1815 107),Z6136,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z7812,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3675,Z189,Z189⟩,⟨(R u24 Z1157 24),(R (R (R Z5119 u14 14) u26 26) u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1985,Z6572,Z1985,Z1985⟩,Z2770⟩,⟨⟨Z346,(R (R Z3980 u14 14) u78 78),Z346,Z346⟩,⟨Z1377,(R Z5222 u26 26),Z1377,Z1377⟩,⟨Z2177,Z6940,Z2177,Z2177⟩,Z2986⟩,⟨⟨(R u43 Z531 43),(R Z4569 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1588,(R Z5614 u26 26),Z1588,Z1588⟩,⟨(R u109 Z2313 109),Z7471,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3186⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),(R Z4988 u26 26),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1863,Z6300,Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z7848 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,(R (R Z5137 u14 14) u78 78),Z1192,Z1192⟩,⟨Z2020,Z6606,Z2020,Z2020⟩,Z2827⟩,⟨⟨Z366,Z4120,Z366,Z366⟩,⟨Z1420,(R (R Z5426 u22 22) u112 112),Z1420,Z1420⟩,⟨(R u43 Z2213 43),Z7010,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z589,(R Z4700 u112 112),Z589,Z589⟩,⟨Z1618,(R Z5756 u112 112),Z1618,Z1618⟩,⟨(R u45 Z2332 45),Z7585,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3550,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1072,(R (R Z5070 u14 14) u78 78),Z1072,Z1072⟩,⟨Z1889,Z6368,Z1889,Z1889⟩,Z2662⟩,⟨⟨Z292,Z3817,Z292,Z292⟩,⟨(R Z1279 u26 26),(R (R Z5155 u14 14) u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2051,Z6704,Z2051,Z2051⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z406,(R (R (R Z4172 u14 14) u78 78) u112 112),Z406,Z406⟩,⟨Z1489,(R Z5519 u26 26),Z1489,Z1489⟩,⟨(R u107 Z2237 107),Z7125,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z764,(R (R Z4761 u14 14) u78 78),Z764,Z764⟩,⟨(R u24 (R u16 Z1642 16) 24),Z5996,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R Z2456 u64 64),(R Z7737 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3261⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3602,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1141,(R (R (R Z5102 u14 14) u26 26) u78 78),Z1141,Z1141⟩,⟨Z1960,Z6428,Z1960,Z1960⟩,(R u113 Z2713 113)⟩,⟨⟨Z326,Z3862,Z326,Z326⟩,⟨Z1351,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1351,Z1351⟩,⟨Z2079,(R Z6855 u64 64),Z2079,Z2079⟩,Z2946⟩,⟨⟨Z489,Z4376,Z489,Z489⟩,⟨(R (R Z1570 u78 78) u93 93),Z5558,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u107 Z2270 107),(R Z7271 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u16 Z797 16),Z4824,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1756,(R Z6064 u92 92),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z7782,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4868,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,Z6080,Z1774,Z1774⟩,⟨(R u49 Z2524 49),Z7788,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3632,Z176,Z176⟩,⟨Z1146,(R (R Z5107 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1967,Z6440,Z1967,Z1967⟩,(R u113 Z2725 113)⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,⟨(R Z1356 u92 92),(R (R Z5181 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6870,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R Z2970 u26 26)⟩,⟨⟨Z505,Z4396,Z505,Z505⟩,⟨Z1576,(R Z5578 u112 112),Z1576,Z1576⟩,⟨(R u107 Z2278 107),(R Z7447 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z958 u20 20),(R (R Z4915 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1833,Z6156,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z7826 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3684,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1163,(R (R (R Z5125 u14 14) u26 26) u78 78),Z1163,Z1163⟩,⟨Z1991,Z6584,Z1991,Z1991⟩,(R Z2781 u120 120)⟩,⟨⟨Z351,Z4016,Z351,Z351⟩,⟨Z1397,(R Z5247 u93 93),Z1397,Z1397⟩,⟨Z2198,Z6953,Z2198,Z2198⟩,Z2991⟩,⟨⟨(R u107 Z551 107),(R Z4604 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1594,(R Z5625 u26 26),Z1594,Z1594⟩,⟨(R u109 Z2320 109),Z7486,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R Z5058 u14 14) u22 22) u78 78),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z1875,Z6320,Z1875,Z1875⟩,(R u113 Z2614 113)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3759,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1198 u88 88),(R (R (R Z5142 u14 14) u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2034,Z6640,Z2034,Z2034⟩,Z2833⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (R Z4144 u14 14) u78 78),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R Z5433 u22 22) u26 26),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u43 Z2225 43),(R Z7033 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4736 u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1623,Z5796,Z1623,Z1623⟩,⟨(R u109 Z2361 109),(R Z7611 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R (R Z5090 u14 14) u22 22) u78 78),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u109 Z1918 109),Z6388,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u84 Z2670 84)⟩,⟨⟨(R Z298 u78 78),Z3830,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (R Z5160 u14 14) u78 78) u112 112),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2058,Z6740,Z2058,Z2058⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨(R u65 Z440 65),Z4216,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5531,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨Z2242,(R Z7144 u64 64),Z2242,Z2242⟩,Z3095⟩,⟨⟨(R Z775 u80 80),(R (R Z4767 u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1675 u80 80) u88 88),Z6008,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),(R (R Z7762 u64 64) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4884 u112 112),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1780,(R Z6098 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z7793 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z180,Z3641,Z180,Z180⟩,⟨(R u24 Z1150 24),(R (R Z5112 u14 14) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1975,(R Z6448 u64 64),Z1975,Z1975⟩,(R u56 Z2736 56)⟩,⟨⟨Z336,Z3878,Z336,Z336⟩,⟨Z1360,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6880 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2976⟩,⟨⟨Z509,Z4476,Z509,Z509⟩,⟨Z1581,(R (R Z5587 u26 26) u93 93),Z1581,Z1581⟩,⟨(R u45 Z2301 45),Z7456,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z968 84),(R (R Z4920 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1850,Z6182,Z1850,Z1850⟩,⟨Z2575,(R Z7836 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z213 1),Z3712,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1185,(R (R Z5129 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1995,Z6592,Z1995,Z1995⟩,(R Z2786 u120 120)⟩,⟨⟨(R u16 Z355 16),(R Z4064 u22 22),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1401,(R Z5267 u93 93),Z1401,Z1401⟩,⟨Z2202,(R (R Z7000 u64 64) u92 92),Z2202,Z2202⟩,Z2995⟩,⟨⟨(R u107 Z558 107),Z4628,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1605,(R Z5642 u26 26),Z1605,Z1605⟩,⟨(R u109 Z2325 109),Z7519,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1042,Z1042⟩,⟨Z1879,Z6336,Z1879,Z1879⟩,Z2628⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3763,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R (R Z5147 u14 14) u78 78) u93 93),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2043,Z6664,Z2043,Z2043⟩,(R Z2837 u120 120)⟩,⟨⟨Z392,(R (R Z4152 u14 14) u78 78),Z392,Z392⟩,⟨Z1474,(R (R Z5510 u26 26) u93 93),Z1474,Z1474⟩,⟨(R u107 Z2229 107),Z7076,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u45 Z637 45),(R (R Z4754 u14 14) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u16 Z1628 16),Z5956,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7631 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3244⟩⟩,⟨⟨⟨Z139,Z3582,Z139,Z139⟩,⟨Z1128,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1128,Z1128⟩,⟨(R u109 Z1931 109),Z6414,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2686 49)⟩,⟨⟨Z310,Z3847,Z310,Z310⟩,⟨Z1338,(R (R Z5165 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u56 Z2063 56),(R Z6792 u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,(R (R Z4319 u22 22) u26 26),Z459,Z459⟩,⟨Z1558,(R Z5535 u93 93),Z1558,Z1558⟩,⟨(R u43 Z2246 43),Z7161,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u16 Z784 16),(R Z4803 u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6024,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z7770,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z923 84),(R (R Z4907 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u43 Z1789 43),Z6118,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z7807 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z185,Z3656,Z185,Z185⟩,⟨(R u24 Z1154 24),(R (R (R (R Z5116 u14 14) u26 26) u78 78) u93 93),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1982,(R Z6540 u92 92),Z1982,Z1982⟩,(R Z2759 u22 22)⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨Z1368,(R Z5208 u22 22),Z1368,Z1368⟩,⟨Z2155,Z6895,Z2155,Z2155⟩,Z2983⟩,⟨⟨(R u43 Z519 43),(R Z4496 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1585,(R (R Z5600 u26 26) u93 93),Z1585,Z1585⟩,⟨(R u45 Z2309 45),Z7462,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z4974 u112 112),Z979,Z979⟩,⟨Z1858,Z6220,Z1858,Z1858⟩,⟨(R u49 Z2590 49),Z7843,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1189,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1189,Z1189⟩,⟨Z2015,(R Z6600 u64 64),Z2015,Z2015⟩,(R u56 Z2796 56)⟩,⟨⟨(R u24 Z363 24),Z4100,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1410 u92 92),(R (R Z5418 u22 22) u26 26),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2206,Z7005,Z2206,Z2206⟩,Z2999⟩,⟨⟨(R u16 Z577 16),(R Z4656 u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1615,Z5671,Z1615,Z1615⟩,⟨Z2329,(R Z7545 u64 64),Z2329,Z2329⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u22 22),(R (R Z5066 u14 14) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1886,Z6350,Z1886,Z1886⟩,(R u56 Z2640 56)⟩,⟨⟨Z285,Z3800,Z285,Z285⟩,⟨Z1267,(R (R Z5151 u14 14) u78 78),Z1267,Z1267⟩,⟨Z2048,Z6692,Z2048,Z2048⟩,(R u56 Z2843 56)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4168 u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1481,(R Z5514 u26 26),Z1481,Z1481⟩,⟨(R u107 Z2234 107),Z7092,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3067⟩,⟨⟨Z724,(R (R Z4758 u14 14) u78 78),Z724,Z724⟩,⟨(R u24 Z1636 24),Z5976,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7731 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3255⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3591,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1138,(R (R (R Z5099 u14 14) u22 22) u78 78),Z1138,Z1138⟩,⟨Z1955,Z6422,Z1955,Z1955⟩,Z2705⟩,⟨⟨Z323,Z3859,Z323,Z323⟩,⟨Z1342,(R (R Z5170 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u56 Z2068 56),(R Z6842 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4360 u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1567 u93 93),Z5550,(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨(R u43 Z2250 43),(R Z7169 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 Z794 16),(R Z4813 u26 26),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1742,Z6046,Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z7775 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u81 81),(R (R Z4911 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u107 Z1818 107),Z6140,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R Z7816 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3677,Z194,Z194⟩,⟨(R u24 Z1158 24),(R (R (R Z5120 u14 14) u26 26) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1986,Z6574,Z1986,Z1986⟩,Z2777⟩,⟨⟨Z347,Z3996,Z347,Z347⟩,⟨Z1381,Z5225,Z1381,Z1381⟩,⟨Z2178,Z6943,Z2178,Z2178⟩,Z2987⟩,⟨⟨(R u107 Z542 107),(R Z4572 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1590,(R Z5617 u26 26),Z1590,Z1590⟩,⟨(R u109 Z2314 109),Z7475,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),Z5018,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1864,Z6308,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z7850 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1193,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1193,Z1193⟩,⟨Z2021,Z6608,Z2021,Z2021⟩,Z2828⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R Z4124 u14 14) u78 78),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1423,(R Z5428 u22 22),Z1423,Z1423⟩,⟨(R u43 Z2217 43),Z7016,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4704 u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1619 u93 93),(R Z5763 u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 Z2334 45),(R Z7594 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1078,(R (R Z5071 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1890,Z6372,Z1890,Z1890⟩,(R u84 Z2663 84)⟩,⟨⟨(R Z294 u78 78),Z3823,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1283,(R (R Z5156 u14 14) u78 78),Z1283,Z1283⟩,⟨(R u56 Z2052 56),(R Z6708 u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨(R u1 Z414 1),(R (R Z4180 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R Z5521 u93 93),Z1490,Z1490⟩,⟨(R u107 Z2238 107),(R Z7134 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3079⟩,⟨⟨Z767,(R (R Z4762 u14 14) u78 78),Z767,Z767⟩,⟨Z1655,Z6000,Z1655,Z1655⟩,⟨(R u49 Z2490 49),(R (R Z7740 u64 64) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3262⟩⟩,⟨⟨⟨Z172,Z3604,Z172,Z172⟩,⟨(R Z1142 u88 88),(R (R Z5103 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1962,Z6430,Z1962,Z1962⟩,(R u113 Z2714 113)⟩,⟨⟨Z328,Z3863,Z328,Z328⟩,⟨Z1352,(R (R Z5175 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2082,Z6857,Z2082,Z2082⟩,Z2949⟩,⟨⟨Z495,(R Z4380 u93 93),Z495,Z495⟩,⟨Z1572,Z5565,Z1572,Z1572⟩,⟨(R u107 Z2271 107),(R Z7291 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z4828 u26 26),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1768,Z6066,Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z7783,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,(R Z4871 u112 112),Z883,Z883⟩,⟨Z1775,Z6084,Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R Z7790 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3633,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1147 u88 88),(R (R Z5108 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z6442,Z1969,Z1969⟩,(R u113 Z2726 113)⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,⟨(R Z1357 u92 92),(R (R Z5182 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6871,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R Z2971 u26 26)⟩,⟨⟨(R Z506 u78 78),Z4400,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1577,(R Z5579 u112 112),Z1577,Z1577⟩,⟨(R Z2294 u112 112),(R Z7450 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3417,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z959 u20 20),(R (R (R Z4916 u14 14) u78 78) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,Z6160,Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R Z7829 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1164,(R (R (R Z5126 u14 14) u26 26) u78 78),Z1164,Z1164⟩,⟨Z1992,Z6586,Z1992,Z1992⟩,(R Z2782 u120 120)⟩,⟨⟨Z352,Z4020,Z352,Z352⟩,⟨Z1398,Z5248,Z1398,Z1398⟩,⟨Z2199,(R Z6958 u64 64),Z2199,Z2199⟩,Z2992⟩,⟨⟨(R u107 Z554 107),Z4612,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1597,(R Z5626 u26 26),Z1597,Z1597⟩,⟨(R u109 Z2322 109),(R Z7487 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5059 u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1876,Z6324,Z1876,Z1876⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z270 u22 22),Z3760,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1199 u88 88),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,Z6648,Z2035,Z2035⟩,(R Z2834 u120 120)⟩,⟨⟨Z380,(R (R (R Z4148 u14 14) u78 78) u93 93),Z380,Z380⟩,⟨Z1467,(R (R Z5463 u22 22) u93 93),Z1467,Z1467⟩,⟨(R u107 Z2226 107),(R Z7035 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4737,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1624 u93 93),(R Z5802 u112 112),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 Z2363 109),(R Z7622 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u109 Z1924 109),Z6392,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u84 Z2674 84)⟩,⟨⟨(R Z299 u78 78),Z3831,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5162 u14 14) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u56 Z2059 56),Z6742,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4224,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5532 u93 93),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u43 Z2243 43),Z7152,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3099⟩,⟨⟨Z776,(R Z4799 u22 22),Z776,Z776⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z6012,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2497 49),(R (R Z7765 u64 64) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z920 84),Z4888,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1781,(R Z6100 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R Z7795 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3652,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u24 Z1151 24),(R (R Z5113 u14 14) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1976,Z6508,Z1976,Z1976⟩,(R u56 Z2737 56)⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,⟨Z1361,(R (R Z5190 u14 14) u78 78),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6883 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2978⟩,⟨⟨(R Z510 u78 78),Z4480,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1582,(R Z5588 u26 26),Z1582,Z1582⟩,⟨(R u45 Z2306 45),Z7457,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z969 84),(R Z4957 u22 22),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1852,Z6184,Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z7837,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3713,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,(R (R Z5130 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1996,(R Z6597 u64 64),Z1996,Z1996⟩,Z2787⟩,⟨⟨(R u24 Z356 24),(R Z4072 u26 26),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1407 u92 92),Z5270,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2203,Z7001,Z2203,Z2203⟩,Z2996⟩,⟨⟨Z559,(R Z4632 u112 112),Z559,Z559⟩,⟨Z1606,(R Z5653 u93 93),Z1606,Z1606⟩,⟨(R u109 Z2326 109),Z7535,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3205⟩⟩,⟨⟨⟨Z87,Z3522,Z87,Z87⟩,⟨Z1057,(R (R Z5063 u14 14) u78 78),Z1057,Z1057⟩,⟨Z1882,Z6340,Z1882,Z1882⟩,(R u56 Z2633 56)⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨(R u24 (R (R Z1222 u20 20) u22 22) 24),(R (R Z5148 u14 14) u78 78),(R u24 (R (R Z1222 u20 20) u22 22) 24),(R u24 (R (R Z1222 u20 20) u22 22) 24)⟩,⟨Z2044,Z6676,Z2044,Z2044⟩,(R Z2838 u120 120)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4156 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1475,(R Z5511 u26 26),Z1475,Z1475⟩,⟨(R u107 Z2230 107),Z7079,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4755 u14 14) u26 26) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u24 Z1630 24),Z5960,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7695 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3246⟩⟩,⟨⟨⟨Z141,Z3583,Z141,Z141⟩,⟨Z1129,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1129,Z1129⟩,⟨(R u109 Z1936 109),Z6416,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u49 Z2688 49)⟩,⟨⟨Z320,Z3849,Z320,Z320⟩,⟨Z1339,(R (R Z5166 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u56 Z2065 56),Z6800,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u113 Z2924 113)⟩,⟨⟨Z463,(R Z4332 u22 22),Z463,Z463⟩,⟨Z1560,(R Z5536 u93 93),Z1560,Z1560⟩,⟨(R u43 Z2247 43),(R Z7162 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u16 Z785 16),(R Z4805 u22 22),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z7771,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3315 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z924 84),(R (R (R Z4908 u14 14) u26 26) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u43 Z1801 43),Z6120,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),Z7808,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3671,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 Z1155 24),(R (R (R Z5117 u14 14) u26 26) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1983,(R Z6560 u92 92),Z1983,Z1983⟩,Z2768⟩,⟨⟨Z344,Z3884,Z344,Z344⟩,⟨Z1369,(R (R Z5211 u22 22) u93 93),Z1369,Z1369⟩,⟨Z2175,Z6898,Z2175,Z2175⟩,Z2984⟩,⟨⟨(R u43 Z522 43),Z4508,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1586,(R (R Z5602 u26 26) u93 93),Z1586,Z1586⟩,⟨(R u45 Z2311 45),Z7465,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R Z4979 u26 26),Z980,Z980⟩,⟨Z1859,Z6296,Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R Z7845 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3721,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1190,(R (R Z5135 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2017,Z6604,Z2017,Z2017⟩,(R u56 Z2797 56)⟩,⟨⟨(R u16 Z364 16),(R Z4104 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1411 u92 92),(R Z5419 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2210 43),Z7006,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z579,(R Z4676 u112 112),Z579,Z579⟩,⟨Z1616,(R Z5716 u93 93),Z1616,Z1616⟩,⟨(R u45 Z2330 45),Z7561,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1065 u22 22),(R (R Z5067 u14 14) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1887,Z6352,Z1887,Z1887⟩,(R u56 Z2645 56)⟩,⟨⟨Z286,Z3803,Z286,Z286⟩,⟨(R Z1276 u26 26),(R (R (R Z5152 u14 14) u78 78) u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2049,Z6696,Z2049,Z2049⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4169 u14 14) u78 78) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1487,(R Z5515 u26 26),Z1487,Z1487⟩,⟨(R u107 Z2235 107),Z7098,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u16 Z732 16),(R (R Z4759 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1637 16),Z5978,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7733 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3258⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3598,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1139,(R (R (R Z5100 u14 14) u22 22) u78 78),Z1139,Z1139⟩,⟨Z1956,Z6424,Z1956,Z1956⟩,(R u113 Z2708 113)⟩,⟨⟨Z324,Z3860,Z324,Z324⟩,⟨Z1343,(R (R Z5171 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u56 Z2069 56),Z6850,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4364 u22 22),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5552,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u43 Z2251 43),Z7261,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u16 Z795 16),Z4817,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1754,Z6048,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z7778,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R (R Z4912 u14 14) u78 78),Z936,Z936⟩,⟨(R u107 Z1819 107),Z6144,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z7818,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,(R (R (R Z5121 u14 14) u26 26) u78 78),Z1160,Z1160⟩,⟨Z1988,Z6576,Z1988,Z1988⟩,Z2778⟩,⟨⟨Z348,(R Z3997 u26 26),Z348,Z348⟩,⟨Z1382,(R (R Z5236 u26 26) u93 93),Z1382,Z1382⟩,⟨Z2195,(R Z6945 u64 64),Z2195,Z2195⟩,Z2988⟩,⟨⟨(R u107 Z545 107),Z4592,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1591,(R Z5618 u26 26),Z1591,Z1591⟩,⟨(R u109 Z2315 109),Z7476,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3191⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1025 84),(R Z5042 u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1866,(R Z6312 u92 92),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z7851 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1194,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1194,Z1194⟩,⟨Z2028,Z6616,Z2028,Z2028⟩,Z2830⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1432,(R Z5430 u22 22),Z1432,Z1432⟩,⟨(R u43 Z2222 43),(R Z7021 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z613 u80 80),Z4724,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1620 u93 93),(R Z5769 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 Z2335 45),Z7601,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R Z5072 u14 14) u78 78),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u45 Z1892 45),Z6376,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z295 u78 78),Z3826,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1284,(R (R Z5157 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2054,Z6713,Z2054,Z2054⟩,(R u56 Z2852 56)⟩,⟨⟨Z429,(R (R Z4184 u14 14) u78 78),Z429,Z429⟩,⟨Z1492,Z5525,Z1492,Z1492⟩,⟨(R u107 Z2239 107),(R (R Z7136 u64 64) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3083⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4763 u14 14) u78 78) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z6005,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2491 49),(R Z7745 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3606,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1143 u88 88),(R (R (R Z5104 u14 14) u78 78) u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1964,Z6432,Z1964,Z1964⟩,(R u113 Z2718 113)⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,⟨Z1353,(R (R Z5177 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2088,(R Z6862 u64 64),Z2088,Z2088⟩,Z2952⟩,⟨⟨Z499,Z4384,Z499,Z499⟩,⟨Z1573,(R Z5567 u112 112),Z1573,Z1573⟩,⟨(R u107 Z2272 107),Z7405,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4848,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z6068,Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z7784,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4876,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1778,Z6092,Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z7791,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3635,Z178,Z178⟩,⟨Z1148,(R (R Z5109 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1972,Z6444,Z1972,Z1972⟩,Z2731⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1358,(R (R (R Z5184 u14 14) u78 78) u112 112),Z1358,Z1358⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6872,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2973⟩,⟨⟨(R Z507 u78 78),(R Z4404 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1578,Z5585,Z1578,Z1578⟩,⟨(R u45 Z2299 45),(R (R Z7452 u64 64) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3158⟩⟩,⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨(R Z960 u20 20),(R (R Z4918 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1841,(R Z6168 u64 64),Z1841,Z1841⟩,⟨(R u113 Z2558 113),Z7833,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3708,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1167,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1167,Z1167⟩,⟨Z1993,Z6588,Z1993,Z1993⟩,(R Z2783 u120 120)⟩,⟨⟨Z353,(R (R Z4052 u14 14) u78 78),Z353,Z353⟩,⟨Z1399,Z5257,Z1399,Z1399⟩,⟨Z2200,(R Z6993 u92 92),Z2200,Z2200⟩,Z2993⟩,⟨⟨(R u107 Z556 107),Z4620,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1603,(R Z5631 u26 26),Z1603,Z1603⟩,⟨(R u109 Z2323 109),Z7498,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R Z5060 u14 14) u26 26) u78 78),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨Z1877,Z6328,Z1877,Z1877⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3761,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R (R Z5145 u14 14) u78 78) u93 93),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2038,Z6658,Z2038,Z2038⟩,(R Z2835 u120 120)⟩,⟨⟨Z383,(R (R Z4149 u14 14) u78 78),Z383,Z383⟩,⟨Z1468,(R Z5478 u22 22),Z1468,Z1468⟩,⟨(R u107 Z2227 107),(R Z7036 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z618,(R (R Z4751 u14 14) u78 78),Z618,Z618⟩,⟨Z1625,(R Z5818 u112 112),Z1625,Z1625⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7626 u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1126,(R (R (R Z5092 u14 14) u22 22) u78 78),Z1126,Z1126⟩,⟨(R u109 Z1925 109),Z6406,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2675 u120 120)⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5163 u14 14) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2060,Z6758,Z2060,Z2060⟩,Z2893⟩,⟨⟨(R u65 Z449 65),(R Z4236 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5533 u93 93),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2244 43),Z7155,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u16 Z782 16),(R (R Z4800 u22 22) u26 26),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z6016,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2499 49),(R (R Z7767 u64 64) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z921 84),(R (R Z4904 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1782,Z6112,Z1782,Z1782⟩,⟨(R u49 Z2530 49),(R Z7796 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z3653,Z182,Z182⟩,⟨(R u24 Z1152 24),(R (R Z5114 u14 14) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1979,Z6524,Z1979,Z1979⟩,(R u56 Z2746 56)⟩,⟨⟨Z341,Z3881,Z341,Z341⟩,⟨Z1362,(R (R Z5191 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6892,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2979⟩,⟨⟨(R Z511 u78 78),Z4484,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1583,(R Z5595 u26 26),Z1583,Z1583⟩,⟨(R u45 Z2307 45),Z7458,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3472,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z970 84),(R Z4958 u22 22),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1853,Z6208,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z7839 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3716,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1187,(R (R Z5131 u14 14) u78 78),Z1187,Z1187⟩,⟨Z2006,(R Z6598 u64 64),Z2006,Z2006⟩,(R u56 Z2790 56)⟩,⟨⟨(R u24 Z359 24),Z4076,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1408 u92 92),(R Z5272 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2204,Z7002,Z2204,Z2204⟩,Z2997⟩,⟨⟨Z565,Z4640,Z565,Z565⟩,⟨Z1607,(R Z5661 u93 93),Z1607,Z1607⟩,⟨(R u109 Z2327 109),Z7536,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3206⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨Z1062,(R (R Z5064 u14 14) u78 78),Z1062,Z1062⟩,⟨Z1884,Z6344,Z1884,Z1884⟩,Z2636⟩,⟨⟨Z277,Z3767,Z277,Z277⟩,⟨Z1254,(R (R Z5149 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2046,Z6680,Z2046,Z2046⟩,Z2839⟩,⟨⟨(R Z401 u80 80),(R (R Z4160 u14 14) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1477,(R Z5512 u26 26),Z1477,Z1477⟩,⟨(R u107 Z2232 107),Z7086,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3047⟩,⟨⟨(R u109 Z659 109),(R (R Z4756 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u16 Z1631 16),Z5964,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7701,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3250⟩⟩,⟨⟨⟨Z159,Z3585,Z159,Z159⟩,⟨Z1130,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1130,Z1130⟩,⟨Z1939,Z6418,Z1939,Z1939⟩,(R u49 Z2694 49)⟩,⟨⟨Z321,Z3854,Z321,Z321⟩,⟨Z1340,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1340,Z1340⟩,⟨(R u56 Z2066 56),Z6812,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u113 Z2928 113)⟩,⟨⟨Z474,(R Z4340 u22 22),Z474,Z474⟩,⟨Z1563,(R (R Z5537 u93 93) u112 112),Z1563,Z1563⟩,⟨(R u43 Z2248 43),(R Z7166 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u16 Z786 16),(R Z4806 u22 22),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6032,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z7772,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R Z4909 u14 14) u78 78),Z926,Z926⟩,⟨(R u43 Z1802 43),(R Z6132 u92 92),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),Z7809,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3672,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u24 Z1156 24),(R (R (R Z5118 u14 14) u26 26) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1984,(R (R Z6568 u64 64) u92 92),Z1984,Z1984⟩,Z2769⟩,⟨⟨Z345,Z3885,Z345,Z345⟩,⟨Z1371,(R Z5221 u22 22),Z1371,Z1371⟩,⟨Z2176,(R Z6900 u64 64),Z2176,Z2176⟩,Z2985⟩,⟨⟨(R u43 Z528 43),Z4512,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1587,(R Z5609 u26 26),Z1587,Z1587⟩,⟨(R u45 Z2312 45),Z7468,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3185⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u81 81),(R Z4981 u26 26),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1862,Z6298,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z7847 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,(R (R Z5136 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2018,Z6605,Z2018,Z2018⟩,Z2807⟩,⟨⟨(R u24 Z365 24),Z4116,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1419,(R Z5421 u22 22),Z1419,Z1419⟩,⟨(R u43 Z2212 43),(R Z7008 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u16 Z582 16),Z4692,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1617,Z5753,Z1617,Z1617⟩,⟨(R u45 Z2331 45),(R Z7563 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1071,(R (R (R Z5068 u14 14) u78 78) u112 112),Z1071,Z1071⟩,⟨Z1888,(R Z6364 u92 92),Z1888,Z1888⟩,(R Z2652 u20 20)⟩,⟨⟨Z289,Z3810,Z289,Z289⟩,⟨(R Z1278 u26 26),(R (R Z5154 u14 14) u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2050,(R Z6700 u64 64),Z2050,Z2050⟩,(R u56 Z2846 56)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z4171 u14 14) u78 78) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1488,(R (R Z5516 u26 26) u112 112),Z1488,Z1488⟩,⟨(R u107 Z2236 107),Z7122,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z750,(R (R Z4760 u14 14) u78 78),Z750,Z750⟩,⟨(R u24 (R u16 Z1639 16) 24),Z5980,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7735 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3260⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3601,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1140,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1140,Z1140⟩,⟨Z1959,Z6426,Z1959,Z1959⟩,(R u113 Z2712 113)⟩,⟨⟨Z325,Z3861,Z325,Z325⟩,⟨Z1350,(R (R Z5172 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2076,Z6852,Z2076,Z2076⟩,Z2942⟩,⟨⟨Z488,(R Z4368 u22 22),Z488,Z488⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5554 u112 112),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u43 Z2252 43),Z7269,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z796 16),(R Z4821 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1755,Z6050,Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R Z7781 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3401,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R Z4913 u14 14) u78 78),Z956,Z956⟩,⟨(R u107 Z1827 107),Z6148,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z7819,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1161,(R (R (R (R Z5122 u14 14) u26 26) u78 78) u112 112),Z1161,Z1161⟩,⟨Z1989,Z6578,Z1989,Z1989⟩,Z2779⟩,⟨⟨Z349,Z4004,Z349,Z349⟩,⟨Z1383,(R Z5239 u26 26),Z1383,Z1383⟩,⟨Z2196,Z6950,Z2196,Z2196⟩,Z2989⟩,⟨⟨(R u107 Z547 107),Z4596,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1592,(R Z5619 u26 26),Z1592,Z1592⟩,⟨(R u109 Z2316 109),Z7477,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1031 84),Z5044,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1867,Z6314,Z1867,Z1867⟩,(R u113 Z2612 113)⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨(R Z1196 u88 88),(R (R (R Z5140 u14 14) u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2029,Z6620,Z2029,Z2029⟩,Z2831⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R Z4136 u14 14) u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z5431 u22 22) u26 26),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2223 43),(R Z7026 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4732,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1621 u93 93),Z5776,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2337 45),Z7602,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R (R Z5088 u14 14) u22 22) u78 78),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨(R u45 Z1899 45),Z6380,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2668⟩,⟨⟨Z296,Z3828,Z296,Z296⟩,⟨Z1290,(R (R Z5158 u14 14) u78 78),Z1290,Z1290⟩,⟨(R u56 Z2055 56),Z6723,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R u65 Z434 65),(R (R Z4188 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1519,(R Z5527 u112 112),Z1519,Z1519⟩,⟨(R u107 Z2240 107),Z7141,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3089⟩,⟨⟨(R Z773 u80 80),(R (R Z4765 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1673 u88 88) u92 92),Z6006,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u49 Z2492 49),(R Z7746 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3291⟩⟩,⟨⟨⟨Z174,Z3608,Z174,Z174⟩,⟨(R Z1144 u88 88),(R (R Z5105 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1965,Z6434,Z1965,Z1965⟩,(R u113 Z2719 113)⟩,⟨⟨Z330,Z3868,Z330,Z330⟩,⟨(R Z1354 u92 92),(R (R (R Z5178 u14 14) u78 78) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6863,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z2958⟩,⟨⟨Z500,Z4388,Z500,Z500⟩,⟨Z1574,(R Z5572 u112 112),Z1574,Z1574⟩,⟨(R u107 Z2276 107),Z7408,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,Z6072,Z1771,Z1771⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7786 u64 64),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33438 ok33438)
