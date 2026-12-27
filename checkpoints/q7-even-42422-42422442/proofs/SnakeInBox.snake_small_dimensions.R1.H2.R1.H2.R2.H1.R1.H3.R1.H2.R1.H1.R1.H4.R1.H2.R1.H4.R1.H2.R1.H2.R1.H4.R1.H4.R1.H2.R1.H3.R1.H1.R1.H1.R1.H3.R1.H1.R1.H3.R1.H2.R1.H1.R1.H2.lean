import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s28616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 90117) (lf 90117)) (node (lf 99517145063557) (lf 8264898028930557345808) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 9371900852629469298742) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 846773498109362214) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111943) (lf 3342661) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964965) (lf 1116991671687872540) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 1540191) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 15972810832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927820697673220230) (lf 3375481) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 9150359766565317345310) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023623) (lf 97865930522636) (lf 2023623) (lf 2023623)) (lf 1085498367919587504)) (node (node (lf 188423) (lf 918841537910636588) (lf 188423) (lf 188423)) (node (lf 16711590057) (lf 9371900844932887904296) (lf 16711590057) (lf 16711590057)) (node (lf 778271) (lf 127553281785876) (lf 778271) (lf 778271)) (lf 2039929))) (node (node (node (lf 1597587) (lf 3375385) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 131951059927056) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119310502109321) (lf 139651667968076) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 1062952877561839658) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3539279) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 16643981340) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 846766899026231304) (lf 53331750395977) (lf 53331750395977)) (lf 8855504637150434525356)) (node (node (lf 10035389090457605750796) (lf 3383707) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1089971177462849698) (lf 9297978755151535980574) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 14564368585) (lf 846767998940528654) (lf 14564368585) (lf 14564368585)) (lf 68727329415221)) (node (node (lf 2080612379) (lf 14228414548) (lf 2080612379) (lf 2080612379)) (node (lf 8523341855) (lf 7527172396562072010796) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 1044928582776586282) (lf 876645) (lf 876645)) (lf 16980599027))) (node (node (node (lf 13221568645) (lf 3490079) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 774706000279355420) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893197963) (lf 136355548954736) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 12617908272) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259883) (lf 954876376337989660) (lf 4228259883) (lf 4228259883)) (node (lf 1990867) (lf 882780299124572168) (lf 1990867) (lf 1990867)) (lf 140203907735783)) (node (node (lf 792721505079378056) (lf 94568939094044) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 134702322573477) (lf 8855392005370522796062) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 130851414065166) (lf 1810643) (lf 1810643)) (lf 134706483601589)) (node (node (lf 105014166282395) (lf 17047249022) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 131953475846196) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 130852622024784) (lf 7315726437) (lf 7315726437)) (lf 139104127525053))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 1116985074618007580) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793800333) (lf 9150666041026793046100) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 12752224318) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 3178861) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449403407) (lf 1135043453861691420) (lf 7449403407) (lf 7449403407)) (node (lf 974937) (lf 1062937482385784844) (lf 974937) (lf 974937)) (lf 62129856913457)) (node (node (lf 3557007381) (lf 819741997224189982) (lf 3557007381) (lf 3557007381)) (node (lf 12819292339) (lf 8264961092519480180776) (lf 12819292339) (lf 12819292339)) (node (lf 6241820749) (lf 846773496901402644) (lf 6241820749) (lf 6241820749)) (lf 9298276040562678857908)) (node (node (lf 303139) (lf 774698303697944592) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 9372080995515052818484) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 8707655926492527198244) (lf 15906676901) (lf 15906676901)) (lf 1148555360443547838)))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 98965710602256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 1071960076548161574) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900799099506311300) (lf 3424585) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416781) (lf 927841584031383580) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978770998050958) (lf 720654014831771656) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 130307900154029) (lf 134155988795496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 7379508364282998194206) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 12617613324) (lf 1777753) (lf 1777753)) (lf 132506990739632)) (node (node (lf 10671546515) (lf 954862087988478004) (lf 10671546515) (lf 10671546515)) (node (lf 16644489384) (lf 100067101294636) (lf 16644489384) (lf 16644489384)) (node (lf 1826975) (lf 765702107344224292) (lf 1826975) (lf 1826975)) (lf 1693419988264583256))) (node (node (node (lf 1409359877) (lf 3490073) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 7527172381168909221904) (lf 26940786663461) (lf 26940786663461)) (node (lf 972888033719779464) (lf 136353267253326) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 128108608430249) (lf 107763548586026) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 3424597) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577741) (lf 927851479636181020) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 6567788562548890320904) (lf 53331750395921) (lf 53331750395921)) (lf 1957999)) (node (node (lf 88520417992845) (lf 3506559) (lf 88520417992845) (lf 88520417992845)) (node (lf 29140480991253) (lf 123155906297886) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885001) (lf 7010528438015769264142) (lf 16711885001) (lf 16711885001)) (lf 66528306045013)) (node (node (lf 10671579275) (lf 15033720928) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833759) (lf 8855364991469339918380) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925349) (lf 103365905481776) (lf 1925349) (lf 1925349)) (lf 1144052860663513322))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289447) (lf 927828389891653660) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710789) (lf 139654620758136) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052578913616040) (lf 107763951239216) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288653839) (lf 1135020364117164060) (lf 3288653839) (lf 3288653839)) (node (lf 102762974726248130400632900) (lf 846754804666581004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140203773452495)) (node (node (lf 82814444134824463330082835) (lf 1597468) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148056213) (lf 9298167906335885885470) (lf 12148056213) (lf 12148056213)) (node (lf 2056415) (lf 792721505279934484) (lf 2056415) (lf 2056415)) (lf 136905641205973)) (node (node (lf 105014032031887) (lf 1008922875703066708) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 7527172400960118521908) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 15973220462) (lf 7852630117) (lf 7852630117)) (lf 1139548160517701820))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7181000715) (lf 11543085084) (lf 7181000715) (lf 7181000715)) (node (lf 990904631520952460) (lf 9372081019704308629600) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722712141) (lf 1540176) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 43432789811215) (lf 3342701) (lf 43432789811215) (lf 43432789811215)) (node (lf 401449) (lf 6715371534432717832222) (lf 401449) (lf 401449)) (node (lf 581655) (lf 6493992581253686394892) (lf 581655) (lf 581655)) (lf 62129722499121)) (node (node (lf 83418980840616371454885892) (lf 13087522846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819292327) (lf 116559507521576) (lf 12819292327) (lf 12819292327)) (node (lf 6241755165) (lf 8707655917696434176020) (lf 6241755165) (lf 6241755165)) (lf 8121147447)) (node (node (lf 1351843) (lf 918813493921284112) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 116560447045686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 855787294299766820) (lf 1892455) (lf 1892455)) (lf 3162371)))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 1138823) (lf 1138823)) (node (lf 3691323431) (lf 100065222246416) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877828) (lf 138551887888456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 11140726822) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 900812294115631236) (lf 3391821) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304007577771) (lf 1135007169977434140) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434573) (lf 738678308946083848) (lf 62127843434573) (lf 62127843434573)) (lf 139104396091597)) (node (node (lf 26939175854089) (lf 3219847) (lf 26939175854089) (lf 26939175854089)) (node (lf 30240126951443) (lf 8855247890182446678046) (lf 30240126951443) (lf 30240126951443)) (node (lf 729173) (lf 129751768203276) (lf 729173) (lf 729173)) (lf 16443662515)) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 16912982196) (lf 112161729380396) (lf 16912982196) (lf 16912982196)) (node (lf 1585320401457348696) (lf 11007164452) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16712114409))) (node (node (node (lf 2483134469) (lf 3440925) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 9298077826646756917264) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874296242312) (lf 131955623329876) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835899593) (lf 130853293113386) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 24740957888523) (lf 3359063) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884109) (lf 1135017065582231580) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843385361) (lf 846773496096096264) (lf 62127843385361) (lf 62127843385361)) (lf 8523751535)) (node (node (lf 97317584773263) (lf 107212047613968) (lf 97317584773263) (lf 97317584773263)) (node (lf 1387172460461703188) (lf 139648580960286) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 778267) (lf 103363623125006) (lf 778267) (lf 778267)) (lf 68727329169461)) (node (node (lf 1279072873654468628) (lf 16107044931) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17047216286) (lf 100067638165556) (lf 17047216286) (lf 17047216286)) (node (lf 1990887) (lf 11812470832) (lf 1990887) (lf 1990887)) (lf 1711436586065690716))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 11879653541) (lf 1116979577059786780) (lf 11879653541) (lf 11879653541)) (node (lf 59928551661581) (lf 9150539933640156676168) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 129754184122416) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 3260771) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485327) (lf 1117009263874179100) (lf 7449485327) (lf 7449485327)) (node (lf 134704470204565) (lf 738678309214519308) (lf 134704470204565) (lf 134704470204565)) (lf 1144046262788374734)) (node (node (lf 12013723795) (lf 112163272884252) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 9372080983420424912926) (lf 134702859460773) (lf 134702859460773)) (node (lf 1663131) (lf 846766899831537684) (lf 1663131) (lf 1663131)) (lf 139104664461493)) (node (node (lf 8191210140627843104910) (lf 1080987063388209187) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734143692805) (lf 8855392017465150701620) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564517) (lf 91270471270436) (lf 7852564517) (lf 7852564517)) (lf 14093884496544902529118))) (node (node (node (lf 4899020807) (lf 3506497) (lf 4899020807) (lf 4899020807)) (node (lf 1053936882281627786) (lf 1080958476085461020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062970472097415308) (lf 122607493185586) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930605) (lf 16376103028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113809185431691) (lf 3457393) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288703017) (lf 8855193846986918133790) (lf 3288703017) (lf 3288703017)) (node (lf 1827033) (lf 91268860657676) (lf 1827033) (lf 1827033)) (lf 13577312605488510795824)) (node (node (lf 116558232961156) (lf 1008895937332641822) (lf 116558232961156) (lf 116558232961156)) (node (lf 16577388711) (lf 138549740404776) (lf 16577388711) (lf 16577388711)) (node (lf 16980386013) (lf 855787293226024980) (lf 16980386013) (lf 16980386013)) (lf 17114800375)) (node (node (lf 29140078370853) (lf 1134986279256293392) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302198343) (lf 138550679928886) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 104464611000356) (lf 6912794663) (lf 6912794663)) (lf 3293443)))) (node (node (node (node (lf 1204363) (lf 3490065) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 9371765723749927010320) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 123158993305676) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 846773498377797674) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80396297311661228071944203) (lf 3408207) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103915460059277) (lf 13825064988) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523123217) (lf 87970057682952) (lf 44535523123217) (lf 44535523123217)) (lf 130307497500845)) (node (node (lf 44531361882121) (lf 3473789) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920812058490978322) (lf 7379517371482252951582) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8120901705) (lf 765699907113009166) (lf 8120901705) (lf 8120901705)) (lf 2007157)) (node (node (lf 153937533648916) (lf 13423370312) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228309023) (lf 131952938975276) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764448) (lf 792727003643379754) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 8523849851))) (node (node (node (lf 4630814725) (lf 3359007) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 9298239956233342550032) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 131956428636256) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803241) (lf 855787295105073200) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42333143965709) (lf 3539287) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 1080976068271767580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 942163) (lf 882808890184990728) (lf 942163) (lf 942163)) (lf 8523735143)) (node (node (lf 97317584773257) (lf 918841536031588368) (lf 97317584773257) (lf 97317584773257)) (node (lf 12148170901) (lf 8265060166213724373022) (lf 12148170901) (lf 12148170901)) (node (lf 614427) (lf 107761669537806) (lf 614427) (lf 614427)) (lf 136905641320661)) (node (node (lf 10551960982613777399830) (lf 16913031292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2621502) (lf 112162266251316) (lf 2621502) (lf 2621502)) (node (lf 1925283) (lf 1540256) (lf 1925283) (lf 1925283)) (lf 139105067245757))) (node (node (node (lf 4765048839) (lf 3326259) (lf 4765048839) (lf 4765048839)) (node (lf 15637749925) (lf 918826688060915740) (lf 15637749925) (lf 15637749925)) (node (lf 130305886871749) (lf 8265096221399022469198) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 12617924658) (lf 16846282987) (lf 16846282987))) (node (node (lf 774698310208405636) (lf 3211625) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228210703) (lf 1144037459110920220) (lf 4228210703) (lf 4228210703)) (node (lf 9002984002601856041108) (lf 103364831576076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 62129856946281)) (node (node (lf 1946329107) (lf 131954482479132) (lf 1946329107) (lf 1946329107)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 91269397528596) (lf 6510321749) (lf 6510321749)) (lf 9298276040563618513076)) (node (node (lf 10805821584) (lf 1135030264486920288) (lf 10805821584) (lf 10805821584)) (node (lf 97926681115943859833552900) (lf 9298167918430513791028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 93469494558756) (lf 15638241477) (lf 15638241477)) (lf 115457101795695841518534718))) (node (node (node (lf 4899282953) (lf 3195205) (lf 4899282953) (lf 4899282953)) (node (lf 26941055131685) (lf 900818886352863260) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 14161313828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 129755526299716) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955787) (lf 3277173) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703081) (lf 94568603549726) (lf 7583703081) (lf 7583703081)) (node (lf 1728711) (lf 93467883945996) (lf 1728711) (lf 1728711)) (lf 132507192107185)) (node (node (lf 116560313360516) (lf 1135014319756378152) (lf 116560313360516) (lf 116560313360516)) (node (lf 9076653868811560468630) (lf 9298077839840896450600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232471756) (lf 12617678868) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 16577880247)) (node (node (lf 88255274414894044026257412) (lf 8264852992934283558928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 8265060179407863906358) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 130852890460196) (lf 15638257831) (lf 15638257831)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 94567664025616) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 9298167919530025418806) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 8560081975002093977638) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 3293511) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964941) (lf 1144013269854748700) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 1827004) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 16375513168) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927828394321764490) (lf 3408249) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132503030800529) (lf 9371720695450234617886) (lf 132503030800529) (lf 132503030800529)) (node (lf 1630359) (lf 855787292689154060) (lf 1630359) (lf 1630359)) (lf 1085498367919587504)) (node (node (lf 450583) (lf 1008900885470511148) (lf 450583) (lf 450583)) (node (lf 12215287976) (lf 8855446054063609479208) (lf 12215287976) (lf 12215287976)) (node (lf 1843423) (lf 130851816718356) (lf 1843423) (lf 1843423)) (lf 66528440393833))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 136349106503696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 116562057658446) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 1071960076816597034) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 16912449564) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 8560027915313891016712) (lf 62127843418185) (lf 62127843418185)) (lf 9298240007368015970476)) (node (node (lf 10035389090457605750792) (lf 3408255) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 109961766567966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711885013) (lf 7010510423617259749390) (lf 16711885013) (lf 16711885013)) (lf 68727597867109)) (node (node (lf 1946378259) (lf 14227767363) (lf 1946378259) (lf 1946378259)) (node (lf 4228309023) (lf 7822320301741961707564) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 1062942981286101034) (lf 876647) (lf 876647)) (lf 16980599019))) (node (node (node (lf 10000375941) (lf 3522847) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 10603446300) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 138554572243056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 9002866888664269963312) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288686607) (lf 1008919572671741980) (lf 3288686607) (lf 3288686607)) (node (lf 1728659) (lf 9127460872) (lf 1728659) (lf 1728659)) (lf 132507192058063)) (node (node (lf 792721505079361672) (lf 100066497314844) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12685058213) (lf 9298113863140357341214) (lf 12685058213) (lf 12685058213)) (node (lf 1810635) (lf 738678309751390228) (lf 1810635) (lf 1810635)) (lf 139104933028069)) (node (node (lf 88521357582479) (lf 1135017070347386952) (lf 88521357582479) (lf 88521357582479)) (node (lf 565315) (lf 136351522422836) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1310800) (lf 7852597349) (lf 7852597349)) (lf 1139548161054703836))) (node (node (node (lf 13355835527) (lf 3424567) (lf 13355835527) (lf 13355835527)) (node (lf 15637749897) (lf 1134999473395925020) (lf 15637749897) (lf 15637749897)) (node (lf 130305886822541) (lf 9298239993616737894484) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 107764756643908) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891648401540) (lf 3195245) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600015) (lf 1144050653250650140) (lf 7449600015) (lf 7449600015)) (node (lf 729111) (lf 1071944681640542220) (lf 729111) (lf 729111)) (lf 62129856716849)) (node (node (lf 5704491029) (lf 819741998096760862) (lf 5704491029) (lf 5704491029)) (node (lf 12282388647) (lf 109962437656616) (lf 12282388647) (lf 12282388647)) (node (lf 8389369941) (lf 7010555462912068419604) (lf 8389369941) (lf 8389369941)) (lf 2023543)) (node (node (lf 319523) (lf 819734300642738192) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 109963377180726) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 96768029491236) (lf 16443547845) (lf 16443547845)) (lf 1148555359906676926)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 8264952072126085890064) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 12617826342) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 954863182198259740) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998018190) (lf 846754804398145544) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091621) (lf 130857722298476) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9346855575561) (lf 3506553) (lf 9346855575561) (lf 9346855575561)) (node (lf 131953275011216) (lf 7527082316872943042590) (lf 131953275011216) (lf 131953275011216)) (node (lf 6510288981) (lf 104463000387596) (lf 6510288981) (lf 6510288981)) (lf 7852679219)) (node (node (lf 12282159251) (lf 1080971125033140276) (lf 12282159251) (lf 12282159251)) (node (lf 16644473000) (lf 7822239236948668891180) (lf 16644473000) (lf 16644473000)) (node (lf 1843297) (lf 792723705108496420) (lf 1843297) (lf 1843297)) (lf 1693419988264484952))) (node (node (node (lf 2483101701) (lf 3522841) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8855337954478412857360) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 138552290541646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803301) (lf 11409162282) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3473749) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 954873077803057180) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418129) (lf 8560036922513145774088) (lf 62127843418129) (lf 62127843418129)) (lf 62129856929871)) (node (node (lf 97316511015053) (lf 3539327) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987412517) (lf 131951999451166) (lf 64324987412517) (lf 64324987412517)) (node (lf 1117015867454554312) (lf 93468018163726) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 66528305913909)) (node (node (lf 86871821664394) (lf 15033172035) (lf 86871821664394) (lf 86871821664394)) (node (lf 12819284126) (lf 9150539918246993887276) (lf 12819284126) (lf 12819284126)) (node (lf 1990885) (lf 882802294725836848) (lf 1990885) (lf 1990885)) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3326245) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 954849988058529820) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162629) (lf 139654889193596) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 11811815472) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098436) (lf 3539297) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449485351) (lf 1144027563506122780) (lf 7449485351) (lf 7449485351)) (node (lf 102762089264516544363790356) (lf 78074720927756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9372026984762366017742)) (node (node (lf 10134659219) (lf 109962102112284) (lf 10134659219) (lf 10134659219)) (node (lf 16443154597) (lf 9371954882630858309662) (lf 16443154597) (lf 16443154597)) (node (lf 1728715) (lf 1062937482922655764) (lf 1728715) (lf 1728715)) (lf 136905641205941)) (node (node (lf 105014031999119) (lf 1008922877850550356) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 7822320306140008218676) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 16375873652) (lf 7315693637) (lf 7315693637)) (lf 9335178535360133824700))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 10994736873683535806474) (lf 900814488306286620) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062962225558880396) (lf 9298276037806919712880) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792478797) (lf 15570796648) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 7583703081) (lf 92369580261406) (lf 7583703081) (lf 7583703081)) (node (lf 974871) (lf 846766899294666764) (lf 974871) (lf 974871)) (lf 62129454063665)) (node (node (lf 117110136283283) (lf 954852741804097566) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292311) (lf 123156577386536) (lf 12819292311) (lf 12819292311)) (node (lf 8389369885) (lf 96766955749396) (lf 8389369885) (lf 8389369885)) (lf 7986896951)) (node (node (lf 1368227) (lf 927820693310242832) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 123157516910646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1062952877159186468) (lf 7449944167) (lf 7449944167)) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 1204359) (lf 1204359)) (node (lf 3691307015) (lf 7379517363785671557136) (lf 3691307015) (lf 3691307015)) (node (lf 99135164195684672269221896) (lf 139651399532616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 127554489745446) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3457357) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 1144014369366392860) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523155985) (lf 747685508200841224) (lf 44535523155985) (lf 44535523155985)) (lf 139104396091565)) (node (node (lf 44531361898505) (lf 3391869) (lf 44531361898505) (lf 44531361898505)) (node (lf 63225610002451) (lf 9297969747952281223198) (lf 63225610002451) (lf 63225610002451)) (node (lf 6510288969) (lf 134149814779916) (lf 6510288969) (lf 6510288969)) (lf 16846348531)) (node (node (lf 819742003734659206) (lf 13087719478) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16912982188) (lf 113261241024556) (lf 16912982188) (lf 16912982188)) (node (lf 1585320401457315920) (lf 765703206855852070) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 16712114393))) (node (node (node (lf 4630618117) (lf 3473693) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 9150539902853831098384) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 136353669906516) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 134151828045866) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42333143932939) (lf 3424599) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 1144024264971190300) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192721) (lf 8560081958509419560968) (lf 62128917192721) (lf 62128917192721)) (lf 7584211023)) (node (node (lf 88520417976457) (lf 878301992559493136) (lf 88520417976457) (lf 88520417976457)) (node (lf 1387172460461588500) (lf 7822320294045380313118) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 680011) (lf 1071960074937548814) (lf 680011) (lf 680011)) (lf 112434676543674628493180980)) (node (node (lf 1279072873654468620) (lf 16107724912) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 139650796011678) (lf 8264961099116549947444) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892547) (lf 11946688562) (lf 1892547) (lf 1892547)) (lf 14020088513050675347548))) (node (node (node (lf 2617319431) (lf 3162419) (lf 2617319431) (lf 2617319431)) (node (lf 97318121808009) (lf 1134993975837704220) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 9298167929425630068808) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 130853695766576) (lf 16846266603) (lf 16846266603))) (node (node (lf 112709673787525) (lf 3309923) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228210727) (lf 1135023662652096540) (lf 4228210727) (lf 4228210727)) (node (lf 9003002018649834406084) (lf 747685508469276684) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144046262788341966)) (node (node (lf 12013756563) (lf 113260637044764) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 94569274638376) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056347) (lf 90169885884436) (lf 2056347) (lf 2056347)) (lf 139104664330421)) (node (node (lf 8191210140627843072142) (lf 1080987063388209219) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412128261) (lf 9298113875234985246772) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 6494019616045590200356) (lf 6778560549) (lf 6778560549)) (lf 14093884496544902398014))) (node (node (node (lf 4899020805) (lf 3522881) (lf 4899020805) (lf 4899020805)) (node (lf 1053936882281627786) (lf 1116987273641295900) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028331806735) (lf 134155385176180) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 134153170223166) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 3482023) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288702993) (lf 9297915704756752678942) (lf 3288702993) (lf 3288702993)) (node (lf 1777863) (lf 6494019602851450667020) (lf 1777863) (lf 1777863)) (lf 13577312605488242360368)) (node (node (lf 116560313360530) (lf 1008893184392585246) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015642841255) (lf 139649252048936) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804045) (lf 103364025778196) (lf 14832804045) (lf 14832804045)) (lf 16712130791)) (node (node (lf 88253503491431971867082756) (lf 1143993478645252112) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 139650191573046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 11006509092) (lf 16040927463) (lf 16040927463)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3522833) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 112159850332176) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 131955086458956) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 8707655929791062081578) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 3440975) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 14227767324) (lf 130304812884139) (lf 130304812884139)) (node (lf 62128917192783) (lf 10738532360) (lf 62128917192783) (lf 62128917192783)) (lf 139104127393965)) (node (node (lf 44533509398541) (lf 3506557) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617462112403) (lf 7527091324072197799966) (lf 100617462112403) (lf 100617462112403)) (node (lf 729161) (lf 792721504877281294) (lf 729161) (lf 729161)) (lf 68727597867123)) (node (node (lf 153937533648904) (lf 13691805772) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523341879) (lf 136350985551916) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095008) (lf 801734202898137130) (lf 123709958095008) (lf 123709958095008)) (lf 8523833459))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 9372026932528314974224) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 136354475212896) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 103365904826416) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42334217707533) (lf 3539291) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 1117004865827602460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 679955) (lf 103363220471816) (lf 679955) (lf 679955)) (lf 8523735119)) (node (node (lf 6493974569610265067656) (lf 1080971122617221136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16443154611) (lf 9298077834343338311710) (lf 16443154611) (lf 16443154611)) (node (lf 1007643) (lf 1071934784022380558) (lf 1007643) (lf 1007643)) (lf 136905641320629)) (node (node (lf 10551960982613777399822) (lf 17046683683) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 21475344432) (lf 113261777895476) (lf 21475344432) (lf 21475344432)) (node (lf 1990851) (lf 12751994942) (lf 1990851) (lf 1990851)) (lf 139105067180221))) (node (node (node (lf 9597689991) (lf 3506485) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 954855485616750620) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 8855446078252865290324) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 104465550524466) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 3228009) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449600043) (lf 1117024657037197340) (lf 7449600043) (lf 7449600043)) (node (lf 9003002017000365523092) (lf 855771899526365196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 62129856946257)) (node (node (lf 5704425491) (lf 138549404860444) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578646) (lf 7379517376979811090472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 6494019607249497178132) (lf 6510321741) (lf 6510321741)) (lf 9298276040563618382004)) (node (node (lf 15033704606) (lf 1144037461594194016) (lf 15033704606) (lf 15033704606)) (node (lf 117111747322053) (lf 9371954894725486215220) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 846773497975144484) (lf 15638241445) (lf 15638241445)) (lf 140204578824383))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 918833285130780700) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929432590) (lf 14161428530) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630434348) (lf 130855037943876) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 113810124955783) (lf 3309941) (lf 113810124955783) (lf 113810124955783)) (node (lf 7583703057) (lf 7379472335485979164702) (lf 7583703057) (lf 7583703057)) (node (lf 2023635) (lf 846773496364531724) (lf 2023635) (lf 2023635)) (lf 132507192074417)) (node (node (lf 1237015) (lf 819749701120606252) (lf 1237015) (lf 1237015)) (node (lf 12282405033) (lf 9371873823335123632168) (lf 12282405033) (lf 12282405033)) (node (lf 794719) (lf 104463537258516) (lf 794719) (lf 794719)) (lf 17114783975)) (node (node (lf 99517413531813) (lf 8855148803294062952464) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 9371864823832450269238) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 134151425392676) (lf 16577847527) (lf 16577847527)) (lf 3547567))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 7600833256674315042832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 9371954895824997842998) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 96768163708966) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261177481) (lf 3342663) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 12214255644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998051014) (lf 720652915320127496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057873069) (lf 129757942218856) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927828394321764486) (lf 3424633) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318323159184) (lf 6715425577628246376478) (lf 97318323159184) (lf 97318323159184)) (node (lf 2023575) (lf 103363488907276) (lf 2023575) (lf 2023575)) (lf 132507124990128)) (node (node (lf 3691241495) (lf 12080021539) (lf 3691241495) (lf 3691241495)) (node (lf 136351657132200) (lf 9371954888128416448552) (lf 136351657132200) (lf 136351657132200)) (node (lf 1827023) (lf 134150351650836) (lf 1827023) (lf 1827023)) (lf 13872496543863466164312))) (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 138548129792016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906121) (lf 123159127523406) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 12617859114) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 3293521) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 17046683676) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388905489) (lf 90169080578056) (lf 44535388905489) (lf 44535388905489)) (lf 9298226494919463764140)) (node (node (lf 10035389090457605734408) (lf 3441023) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1089970077883973778) (lf 112160789856286) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15101272265) (lf 91268994875406) (lf 15101272265) (lf 15101272265)) (lf 68727597867093)) (node (node (lf 1946378251) (lf 14228676692) (lf 1946378251) (lf 1946378251)) (node (lf 8523341879) (lf 9150485875051465343020) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1098971778305130538) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17114816755))) (node (node (node (lf 11074117765) (lf 3178789) (lf 11074117765) (lf 11074117765)) (node (lf 11879653543) (lf 900806791724777500) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 139654083887216) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 104465416306736) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485355) (lf 1080977167783411740) (lf 7449485355) (lf 7449485355)) (node (lf 1744981) (lf 5460875833932270125068) (lf 1744981) (lf 1744981)) (lf 140203907735759)) (node (node (lf 1204243) (lf 107214597963804) (lf 1204243) (lf 1204243)) (node (lf 12685058197) (lf 9371900839435329765406) (lf 12685058197) (lf 12685058197)) (node (lf 2056413) (lf 747685509006147604) (lf 2056413) (lf 2056413)) (lf 139104933028053)) (node (node (lf 105014166282391) (lf 1144024267454660680) (lf 105014166282391) (lf 105014166282391)) (node (lf 581699) (lf 138550545711156) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 15570567272) (lf 7047258181) (lf 7047258181)) (lf 1139548161054703804))) (node (node (node (lf 11208417415) (lf 3506487) (lf 11208417415) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 1144006672784883740) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629901) (lf 9372081013107238862932) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 1044942878306795588) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1144052852273938460) (lf 1450033) (lf 1450033)) (node (lf 778263) (lf 10738565132) (lf 778263) (lf 778263)) (lf 62129722695761)) (node (node (lf 5704687637) (lf 10603487262) (lf 5704687637) (lf 5704687637)) (node (lf 12282388631) (lf 112161460944936) (lf 12282388631) (lf 12282388631)) (node (lf 6241820701) (lf 7231916391796985692180) (lf 6241820701) (lf 6241820701)) (lf 8121147507)) (node (node (lf 352291) (lf 9663905808) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 112162400469046) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 846774597486788644) (lf 16443547813) (lf 16443547813)) (lf 1148553160883421374)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9150395787665754980368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 131954818023496) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 104464745218086) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900812293645844612) (lf 3539273) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318390292645) (lf 1008906378532012060) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 720657313366704136) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 134156391448686) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854093) (lf 3539321) (lf 26939175854093) (lf 26939175854093)) (node (lf 131953274978448) (lf 7822230222052832739358) (lf 131953274978448) (lf 131953274978448)) (node (lf 5973385289) (lf 107761535320076) (lf 5973385289) (lf 5973385289)) (lf 16577896691)) (node (node (lf 10671546503) (lf 12214255651) (lf 10671546503) (lf 10671546503)) (node (lf 139100905971885) (lf 9150404810258172526636) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738600517712) (lf 103365100175396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1693419988130267224))) (node (node (node (lf 4630585349) (lf 3375389) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 9371846788543219826704) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 139651802185806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 127554758180906) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 1080973869248479260) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 846770197561163784) (lf 62128917192777) (lf 62128917192777)) (lf 62129856897103)) (node (node (lf 88520417992841) (lf 1597475) (lf 88520417992841) (lf 88520417992841)) (node (lf 64324987412501) (lf 136350046027806) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007709) (lf 846773496498749454) (lf 1007709) (lf 1007709)) (lf 68727329300565)) (node (node (lf 1279038238836817932) (lf 15033983072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17047216310) (lf 9371900847131911159852) (lf 17047216310) (lf 17047216310)) (node (lf 1876163) (lf 1044931881311469616) (lf 1876163) (lf 1876163)) (lf 1711436586065756268))) (node (node (node (lf 13221798021) (lf 3162407) (lf 13221798021) (lf 13221798021)) (node (lf 15637749927) (lf 1008893184392282140) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 8855355999663247949896) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 127555160834096) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228259855) (lf 1008922871206674460) (lf 4228259855) (lf 4228259855)) (node (lf 102762974726248130400632852) (lf 6493920523659648335884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144046262788374758)) (node (node (lf 10403094675) (lf 109964249595932) (lf 10403094675) (lf 10403094675)) (node (lf 16443154581) (lf 9298239963929923944478) (lf 16443154581) (lf 16443154581)) (node (lf 2056403) (lf 10738630676) (lf 2056403) (lf 2056403)) (lf 136905641074869)) (node (node (lf 8191075032088930599054) (lf 1080980471888609364) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 7822347327737772490804) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 6494001601647080685604) (lf 7315693605) (lf 7315693605)) (lf 1139544861982818492))) (node (node (node (lf 1140924423) (lf 3440961) (lf 1140924423) (lf 1140924423)) (node (lf 94569476931722) (lf 918828887084204060) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062970472097464460) (lf 14161182740) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722662989) (lf 15839232108) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5301854223) (lf 3375473) (lf 5301854223) (lf 5301854223)) (node (lf 401425) (lf 7822176178857304195102) (lf 401425) (lf 401425)) (node (lf 103367511432038938879508502) (lf 8707601870102859120652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13577312605488510992464)) (node (node (lf 117110136283269) (lf 954870333990141982) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577454263) (lf 131952670539816) (lf 16577454263) (lf 16577454263)) (node (lf 15101305045) (lf 846774596413046804) (lf 15101305045) (lf 15101305045)) (lf 8523800631)) (node (node (lf 1400995) (lf 1080943082922541072) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 131953610063926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1098981674178215972) (lf 7047274535) (lf 7047274535)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3440913) (lf 1335431) (lf 1335431)) (node (lf 6912663591) (lf 7527091316375616405520) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527523827993837576) (lf 113263388508236) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642281) (lf 129753513033766) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739467) (lf 3490125) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 13422362652) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 765699906710355976) (lf 53331750412361) (lf 53331750412361)) (lf 132507057627309)) (node (node (lf 44533509398543) (lf 3416479) (lf 44533509398543) (lf 44533509398543)) (node (lf 11289650596080848748562) (lf 9371756724247253647390) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 8120967257) (lf 81373390077966) (lf 8120967257) (lf 8120967257)) (lf 16846315699)) (node (node (lf 153933104447496) (lf 900819991971561526) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 792724804620124198) (lf 123709958095064) (lf 123709958095064)) (lf 1121531563521933528))) (node (node (node (lf 2483200005) (lf 3490077) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 8855446040869469945872) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231115) (lf 138552693194836) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 7010564485504485965872) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 15944059559941) (lf 3473751) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709976289488486564) (lf 927853678659469340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901283135817486237712) (lf 96766150443016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 69826438324303)) (node (node (lf 97316510998665) (lf 13087408144) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058227) (lf 8265042151815214858270) (lf 12685058227) (lf 12685058227)) (node (lf 1007699) (lf 12617629710) (lf 1007699) (lf 1007699)) (lf 112434676557187076642734132)) (node (node (lf 1279072873654419468) (lf 16644595832) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 21475344432) (lf 9371765743541136310324) (lf 21475344432) (lf 21475344432)) (node (lf 1990891) (lf 107764757299268) (lf 1990891) (lf 1990891)) (lf 1711436585663037532))) (node (node (node (lf 4764803079) (lf 3277107) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289445) (lf 11274616860) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344237589254090412032012) (lf 9371954905720602493000) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 134152230699056) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (node (lf 2886000655) (lf 1144030862041055260) (lf 2886000655) (lf 2886000655)) (node (lf 8117540287063797563540) (lf 765699906978791436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144045712696983758)) (node (node (lf 7748434236364146507923) (lf 116559171977244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 7527082322370501181480) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956932425629850) (lf 846767999343181844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 134705544077493)) (node (node (lf 8191210140077751713934) (lf 1135030259721961507) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 9371900851529957670964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 846770199440212004) (lf 15906709733) (lf 15906709733)) (lf 14093884496544365527102))) (node (node (node (lf 2751602697) (lf 3547567) (lf 2751602697) (lf 2751602697)) (node (lf 128654337392778) (lf 1144008871808172060) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929465414) (lf 1728672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 13153992772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113809185431687) (lf 3506545) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583703085) (lf 6641602572536254922782) (lf 7583703085) (lf 7583703085)) (node (lf 2023641) (lf 846770197829599244) (lf 2023641) (lf 2023641)) (lf 13577312604388730732592)) (node (node (lf 954862087049461892) (lf 1008913529518686238) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 7527172394363048755240) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353237) (lf 1044938477575929876) (lf 16980353237) (lf 16980353237)) (lf 16712130743)) (node (node (lf 88255274378863047984037892) (lf 6641539514444890226704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 7527172402059630149686) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 127554355527716) (lf 16577798375) (lf 16577798375)) (lf 3326211)))) (node (node (node (node (lf 1597579) (lf 3358995) (lf 1597579) (lf 1597579)) (node (lf 819747502366670982) (lf 116557896908816) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147913) (lf 136353133035596) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 96768432144426) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 15033171996) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412305) (lf 6125057697579801018376) (lf 53331750412305) (lf 53331750412305)) (lf 9298240007368016167116)) (node (node (lf 44533509398537) (lf 3539325) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945179827) (lf 7822239229252087496734) (lf 133602945179827) (lf 133602945179827)) (node (lf 991321) (lf 10738581518) (lf 991321) (lf 991321)) (lf 66528306159701)) (node (node (lf 153937533632520) (lf 13826023502) (lf 153937533632520) (lf 153937533632520)) (node (lf 516127) (lf 138550008840236) (lf 516127) (lf 516127)) (node (lf 123709958062240) (lf 103365502828586) (lf 123709958062240) (lf 123709958062240)) (lf 8523833451))) (node (node (node (lf 10000343173) (lf 3440927) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 9298275985030361579536) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980235) (lf 138553498501216) (lf 13758980235) (lf 13758980235)) (node (lf 136904835670185) (lf 1062952877964492848) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 42333143932933) (lf 3318163) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709976289488437388) (lf 1135019264605519900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 1044938476770623496) (lf 1745107) (lf 1745107)) (lf 140203907735787)) (node (node (lf 720655664502898824) (lf 1135014318145765392) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702859460787) (lf 7822347315643144585246) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608356753915930) (lf 127552879132686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664576213)) (node (node (lf 10551960982613777367054) (lf 17046986878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 21475344432) (lf 116560312827956) (lf 21475344432) (lf 21475344432)) (node (lf 8929278100447367282850) (lf 13154648132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 139104664527037))) (node (node (node (lf 10134560903) (lf 3522869) (lf 10134560903) (lf 10134560903)) (node (lf 11879653513) (lf 1008898681950502940) (lf 11879653513) (lf 11879653513)) (node (lf 130305886871693) (lf 9150593983432754987092) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 134152364916786) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449436175) (lf 1135039055815114780) (lf 7449436175) (lf 7449436175)) (node (lf 729171) (lf 882793497290637324) (lf 729171) (lf 729171)) (lf 62129856946225)) (node (node (lf 46732801122323) (lf 138551552344092) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 7527091329569755938856) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8389402717) (lf 846770198366470164) (lf 8389402717) (lf 8389402717)) (lf 9150688575524852891828)) (node (node (lf 123156108132496) (lf 1135039060579942512) (lf 123156108132496) (lf 123156108132496)) (node (lf 112713432342661) (lf 9150666023434607001652) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 7010555471708161441828) (lf 16443613413) (lf 16443613413)) (lf 140204310388927))) (node (node (node (lf 92918464454791) (lf 3260741) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416811) (lf 927840484519739420) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644899552838074382) (lf 1540179) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824868412175078228012) (lf 15570108496) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 711647915559436422) (lf 3342709) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318390276241) (lf 7822194193255813709854) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728663) (lf 8707655913298387664908) (lf 1728663) (lf 1728663)) (lf 132507057856689)) (node (node (lf 188435) (lf 11544059948) (lf 188435) (lf 188435)) (node (lf 16711606453) (lf 8265096200508301541416) (lf 16711606453) (lf 16711606453)) (node (lf 778319) (lf 107762072190996) (lf 778319) (lf 778319)) (lf 17114783927)) (node (node (lf 95119098552453) (lf 6715371526736136437776) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 8265096208204882935862) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 846770199574429734) (lf 16040911047) (lf 16040911047)) (lf 3178761))))) (node (node (node (node (node (lf 1106053) (lf 3391755) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 9371720687753653223440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 9372080996614564446262) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8560090982201348735014) (lf 1908841) (lf 1908841))) (node (node (lf 756683911430455428) (lf 3408201) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926672416805) (lf 900819985864507420) (lf 59926672416805) (lf 59926672416805)) (node (lf 999912930287337614) (lf 846753704886501384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127639725) (lf 130857453863016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394254614662) (lf 3449251) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131953275011240) (lf 98966650126366) (lf 131953275011240) (lf 131953275011240)) (node (lf 9076798002143725928598) (lf 1062952875548573708) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 132507124957360)) (node (node (lf 3691175943) (lf 13087703092) (lf 3691175943) (lf 3691175943)) (node (lf 16644489396) (lf 9150666016837537234984) (lf 16644489396) (lf 16644489396)) (node (lf 2089183) (lf 747687708834709540) (lf 2089183) (lf 2089183)) (lf 1693419988264583272))) (node (node (node (lf 872488965) (lf 3473689) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 139647641436176) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258756) (lf 131955220676686) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915945) (lf 104465013653546) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3391829) (lf 11476885643) (lf 11476885643)) (node (lf 130304812916909) (lf 918844280247222300) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192781) (lf 6494001586253917896712) (lf 62128917192781) (lf 62128917192781)) (lf 9298240007367613317292)) (node (node (lf 79724190736521) (lf 3473791) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 116558836432926) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 846770197963816974) (lf 16711950553) (lf 16711950553)) (lf 68727597867061)) (node (node (lf 10671579283) (lf 15033172003) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 8855355984270085161004) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 11409817642) (lf 1892581) (lf 1892581)) (lf 17114816747))) (node (node (node (lf 13221601413) (lf 3227941) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 918821190502694940) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 138555109113976) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579047833768) (lf 8707746005082144538672) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81000834017453136398098442) (lf 3490145) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259879) (lf 1117005965339246620) (lf 4228259879) (lf 4228259879)) (node (lf 64327135043605) (lf 720654015100207116) (lf 64327135043605) (lf 64327135043605)) (lf 140203773485263)) (node (node (lf 3422724115) (lf 1335324) (lf 3422724115) (lf 3422724115)) (node (lf 16443220149) (lf 8855446048566051340318) (lf 16443220149) (lf 16443220149)) (node (lf 1810587) (lf 765699907515662356) (lf 1810587) (lf 1810587)) (lf 139104933028021)) (node (node (lf 105014166282383) (lf 1135019269370642508) (lf 105014166282383) (lf 105014166282383)) (node (lf 1614019) (lf 139650057355316) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 15839002732) (lf 7047258149) (lf 7047258149)) (lf 1139548161054572732))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 3020251147) (lf 819749693805658140) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097464516) (lf 9298240000213807661152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930667) (lf 13154877508) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080514063) (lf 3309933) (lf 2080514063) (lf 2080514063)) (node (lf 401453) (lf 6641584558137745408030) (lf 401453) (lf 401453)) (node (lf 974919) (lf 6272631652368769122316) (lf 974919) (lf 974919)) (lf 62129722695729)) (node (node (lf 46732801187861) (lf 10603749406) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577388723) (lf 113260972589096) (lf 16577388723) (lf 16577388723)) (node (lf 8389369933) (lf 8560081965106489327636) (lf 8389369933) (lf 8389369933)) (lf 8523817079)) (node (node (lf 417827) (lf 900799095143366672) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 113261912113206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 97867541135396) (lf 15369543845) (lf 15369543845)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 9297969740255699828752) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 136352864600136) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 107763280150566) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 900812294115631238) (lf 3375437) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318390292621) (lf 1116992771199516700) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 6124985639985762959368) (lf 53331750412365) (lf 53331750412365)) (lf 132507057823917)) (node (node (lf 44531361898509) (lf 3187075) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 9395896332) (lf 8120901717) (lf 8120901717)) (lf 16846332147)) (node (node (lf 12282224791) (lf 12215148598) (lf 12282224791) (lf 12282224791)) (node (lf 12685050028) (lf 109962706092076) (lf 12685050028) (lf 12685050028)) (node (lf 12986944728738600517712) (lf 882795697656070180) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16712130793))) (node (node (node (lf 1409392645) (lf 3391773) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 8855355968876922372112) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296258696) (lf 123159530176596) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388457) (lf 129753781469226) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944059559947) (lf 3539285) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739076749) (lf 1117002666804314140) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 93467615510536) (lf 53331750363153) (lf 53331750363153)) (lf 69826572574799)) (node (node (lf 97316511015049) (lf 89619861569552) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 761883) (lf 97866064740366) (lf 761883) (lf 761883)) (lf 68727329300533)) (node (node (lf 10478164980977407000588) (lf 16107044899) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139650796011678) (lf 8855446056262632734764) (lf 139650796011678) (lf 139650796011678)) (node (lf 1925351) (lf 1062946279820984368) (lf 1925351) (lf 1925351)) (lf 1711436586065756252))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 1080950779503951900) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 8265096218100487585864) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 9003074054247129382960) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 3195235) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449600049) (lf 1080980466318344220) (lf 7449600049) (lf 7449600049)) (node (lf 134704738771093) (lf 81373255860236) (lf 134704738771093) (lf 134704738771093)) (lf 1080995317913796814)) (node (node (lf 12013707411) (lf 112161125400604) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 9372026940224896368670) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056395) (lf 6493992585651732906004) (lf 2056395) (lf 2056395)) (lf 139104664461525)) (node (node (lf 8191210140627843104918) (lf 1135023667417153620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 8265096207105371308084) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 8560036937906308562980) (lf 7852564549) (lf 7852564549)) (lf 2089087))) (node (node (node (lf 2751537159) (lf 3473729) (lf 2751537159) (lf 2751537159)) (node (lf 128654404575394) (lf 927836086473162780) (lf 128654404575394) (lf 128654404575394)) (node (lf 8707854107422429315212) (lf 122606553661476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 15973449838) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87420906365067) (lf 3441009) (lf 87420906365067) (lf 87420906365067)) (node (lf 925745) (lf 8264898036627138740254) (lf 925745) (lf 925745)) (node (lf 1777875) (lf 90169349013516) (lf 1777875) (lf 1777875)) (lf 13577312605488510992432)) (node (node (lf 98966046916740) (lf 1008893184392323102) (lf 98966046916740) (lf 98966046916740)) (node (lf 12282290327) (lf 136350717116456) (lf 12282290327) (lf 12282290327)) (node (lf 15101305037) (lf 97866467393556) (lf 15101305037) (lf 15101305037)) (lf 16712130803)) (node (node (lf 1466531) (lf 1116971880478375952) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 12617809956) (lf 7449927719) (lf 7449927719)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 9297978747454954586128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 116561923440716) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 134151559610406) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 13690830876) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 792721504474628104) (lf 62127843434569) (lf 62127843434569)) (lf 139104127590573)) (node (node (lf 26939175837705) (lf 3441021) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 100066161770526) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794713) (lf 738678309348737038) (lf 794713) (lf 794713)) (lf 9224480056519836713138)) (node (node (lf 1261056275651919880) (lf 954870335600754742) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 516151) (lf 123156845821996) (lf 516151) (lf 516151)) (node (lf 1013431976714764448) (lf 11141382182) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 2056315))) (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 9150666003643397701648) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214667) (lf 139652204838996) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803273) (lf 97868346441776) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 24740957921293) (lf 3490135) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 954875276826345500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 696403) (lf 8560090965708674318344) (lf 696403) (lf 696403)) (lf 8523735147)) (node (node (lf 97317584773261) (lf 900827137522073616) (lf 97317584773261) (lf 97317584773261)) (node (lf 12148170917) (lf 9298059819944828796958) (lf 12148170917) (lf 12148170917)) (node (lf 1007691) (lf 8781505941087655018510) (lf 1007691) (lf 1007691)) (lf 139104933028083)) (node (node (lf 1302559) (lf 16912449571) (lf 1302559) (lf 1302559)) (node (lf 21475344432) (lf 109963242962996) (lf 21475344432) (lf 21475344432)) (node (lf 1925315) (lf 129754989854828) (lf 1925315) (lf 1925315)) (lf 139105067245805))) (node (node (node (lf 2617368583) (lf 3309875) (lf 2617368583) (lf 2617368583)) (node (lf 11342749833) (lf 900812289282998300) (lf 11342749833) (lf 11342749833)) (node (lf 100344827939109294114947084) (lf 9298167931624653324364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 1098981675117740082) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 3178857) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449436199) (lf 1135030259721961500) (lf 7449436199) (lf 7449436199)) (node (lf 9003002018649834406036) (lf 792721504743063564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1974385)) (node (node (lf 1220629) (lf 116561319460892) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 7822230227550390878248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 8560036929110215540756) (lf 1810525) (lf 1810525)) (lf 9298276040563618513108)) (node (node (lf 123705863954577) (lf 1135030259721961539) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115941660810297348) (lf 8855446060660679245876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 8707628904894762926116) (lf 16443580645) (lf 16443580645)) (lf 14093884494345342271550))) (node (node (node (lf 4899086345) (lf 3178821) (lf 4899086345) (lf 4899086345)) (node (lf 1417261) (lf 12080021532) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 1826976) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 127556503011396) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 113810124972175) (lf 3178869) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288670225) (lf 6715389548831227346974) (lf 3288670225) (lf 3288670225)) (node (lf 1777815) (lf 8707628891700623392780) (lf 1777815) (lf 1777815)) (lf 132507192107241)) (node (node (lf 954862087049461892) (lf 13087604776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 8265060171711282511912) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353229) (lf 1098981673104474132) (lf 16980353229) (lf 16980353229)) (lf 17114783987)) (node (node (lf 88255274414891845003001860) (lf 86871082516496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 9371846809433940754486) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 129753378816036) (lf 15638257863) (lf 15638257863)) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3293461) (lf 1335443) (lf 1335443)) (node (lf 1035927981128999074) (lf 123154966773776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107668906181) (lf 138552156323916) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 855787294702420010) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3490127) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 16107044892) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434513) (lf 6493992579054663139336) (lf 62127843434513) (lf 62127843434513)) (lf 9298240007368016167084)) (node (node (lf 10035244958226898321416) (lf 3359103) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 819754100241744018) (lf 8264961087021922041886) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101272277) (lf 90169483231246) (lf 15101272277) (lf 15101272277)) (lf 68727329415253)) (node (node (lf 1269787) (lf 14227767331) (lf 1269787) (lf 1269787)) (node (lf 1040447) (lf 139649520484396) (lf 1040447) (lf 1040447)) (node (lf 843877) (lf 882798996190953514) (lf 843877) (lf 843877)) (lf 17114833147))) (node (node (node (lf 11074084997) (lf 3473695) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 756691601501437980) (lf 11342766245) (lf 11342766245)) (node (lf 15772278987) (lf 139653010145376) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 1071960077219250224) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42334217805837) (lf 3375457) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288686631) (lf 1144026463994478620) (lf 3288686631) (lf 3288686631)) (node (lf 1728707) (lf 12617580552) (lf 1728707) (lf 1728707)) (lf 132507192090831)) (node (node (lf 792713258540826760) (lf 92369915805724) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 99517816152213) (lf 8265096195010743402526) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 129751902421006) (lf 1827037) (lf 1827037)) (lf 139104664576181)) (node (node (lf 88521357615247) (lf 17046683715) (lf 88521357615247) (lf 88521357615247)) (node (lf 2621488) (lf 123157382692916) (lf 2621488) (lf 2621488)) (node (lf 1876069) (lf 127554087092304) (lf 1876069) (lf 1876069)) (lf 139104664395965))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 15637815465) (lf 1080956277062172700) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629957) (lf 9371954912317672259668) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 1062953978281427006) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828891648401546) (lf 3342697) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600039) (lf 1144046255204073500) (lf 7449600039) (lf 7449600039)) (node (lf 729159) (lf 1044923083876270092) (lf 729159) (lf 729159)) (lf 62129856913489)) (node (node (lf 1946329093) (lf 774708756708950046) (lf 1946329093) (lf 1946329093)) (node (lf 11437512784544503480342) (lf 7600878305864728363048) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321693) (lf 93468420816916) (lf 6510321693) (lf 6510321693)) (lf 9298262528114529304756)) (node (node (lf 15033704592) (lf 756683904920027152) (lf 15033704592) (lf 15033704592)) (node (lf 125908377215173) (lf 9298239976024551850036) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 8560081973902582349860) (lf 15906676933) (lf 15906676933)) (lf 1148555360443678942))) (node (node (node (lf 110510650499207) (lf 3293509) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 954862082686615580) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 1728700) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623227781164) (lf 15838576720) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833321) (lf 8264916051025648255006) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827015) (lf 96766418878476) (lf 1827015) (lf 1827015)) (lf 132507124990184)) (node (node (lf 253975) (lf 13087637548) (lf 253975) (lf 253975)) (node (lf 16711606441) (lf 9298113868637915480104) (lf 16711606441) (lf 16711606441)) (node (lf 1040479) (lf 9932767252) (lf 1040479) (lf 1040479)) (lf 16577781943)) (node (node (lf 125905692598437) (lf 92368640737296) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 9298113876334496874550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 93469628776486) (lf 16040911015) (lf 16040911015)) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p28616 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144c257858e89af15d426b4fe99242247c7cd4fe78abe3e5a7d8c86910e224844648839118e3ec40dc4f35897a3cd27f2cf9702fe232c0dc884390ea210a7f1c56f0b2d3f8648388629fbf157c28b8f9703323f764618fdb920e20927ecc7311efd1dbe3b9876f0b793d967b281b89faf245448987b09fab1e647c94fb9873e3ee27e9c86910e224844648839118e06e429785909fa324847e74f9387363e4c7cd4f619ec2247a7e7c869076d3ee62bf855f1f713f363d387a50b793e9626087a50e2d21064208fa5077538fe16e8e3e9f9703dc2434fc9897a15cc26b4fc7897a135a7e2c3db09a53f0e17783be9f8312f42694fbf9192231a7dec6510dee3d0a7ddc14f063d3ee628b8fa90b213d660d8882f10453ab60d0817f1eb206e2048cead0331023e047800701213ede2b887c69ee318ac7b84f198be6175478c4fb585da0ed27d8c4e30b211d2e1be83aa8e771cec3a585bc8e871dc42c387370e861e7c7d84fb382c63dde25b8f769f631f7c7d7c6bd0d8216f27bdc57f1ef53eb60c781ce9ef7164445f89211072247c7bd4f7f8a2212dc7bf4fab9d3a3ea61dc8fa7918e3e9646488709f4712dc288817f02ca066441088231242245441c88a7037214bc2664f998ab23e627d0c8bf1f3f248448f4f9d8aee1a443e44f9b8afe1db41cd87d29f3305947c04f978a2e16427cac7d31f27247c4908f9190d20ee27c7c6b10fa93de62c18f789f1b0bbc1dd4f8b87ea10ba7c4c91512253e1e48b88a909993e1645688c912361eba7c1c8a7110f245444348a9920e22a27c0c4b70a1613347638e9c924715fc3cc8f5d0fa6244c48a89229eff13340cc8f7d914e24544114f7b837213ac3e94f798a4e16627bbc4cd1152241c41881b09eeb17cc3ef4f738f5e164475fcebf12253dc63b885870c3e16f43d386bd0fbd3dbe25e87491d9216f27b6c7370e8616f27b5c8c9108120be48a882e8b3315c42cc4f69918e23244854f6787323a8c7b2c3b91ec720e47b0c92110d13d7e2c387710fc13d763cc87ae9eb70bbc6d84f5983623d5e41c892110591a9e2c186a683eb00e40fa4f558ae60f6c26a4f538a3a066a75ac4411d69180e04e8eea8c03180c30085069ea319743664f338efa1f8278bc1eb0c063c5a765c1eb1d960dc428386031e653b2e0f5821f070a1dcc76545b98b7216bc02f82209e9f010c0704f4d92163d2e46488289e93027406c484590a621127a3c5e309a21d827a2c5d50c813d0e2ea86a084e704ac06c40e38cae027414e827281bf037c00480e29e8314a42834f3f8cae09ba79ec5e30eb13cee32882ba9e7317e41248f049dbf13cc27a8ede9e6f17cc3664f358ada135a799c06704413cc605182709e5f0f0c22883d890ff22f443f4f2d829e3cae021816e9e53193c33e4f278bea16f2792c28f04e51f3636c87cc9e470fe40114f21812e032278fc3c3098e0f5a78ec095021a030278dc5210a0d3c6637b86429e2f019c1114ecb8c06141a47ec04b1d951fde3fb88fc91b723fc46d4f158ca21a7a405c91110153c4e2da86cc8fd31fa40024f118cbe15521f6c3c708c60fb2787c3c30b9e131c1ec4f0d83d201241a7820c88b3117c22c855490a7243c42947fb8ff620aa47dc54f08d9238639981690fe623ea3e6c64d0bd619dc2d288e1121e23323e2c7c50a8a1f32785c3c707d93c26033850691f317cc32148eb8be6190243ec87d11d623e2783c1e9008a0aac1024f0580c20882474c7f711d12136487884c9e0707a402685e704153c062e483c3006611441ec87310cf9213e47086788fdb1fb442748d58b4a1fdc46a4eff8792018c24185fd07fd11c611e81e91dfe08242d385a908e13bfe0038009044216bc13848558cae09c218ac14706291fbe3f788549dfb0f1c02685e707d1207e1e3804d0bce0faa3f9c7f3103d2146487885088e30884008827088d711c42a1846a9df719f477cc0c91def239c407c8bd101d3bd6406887b91fe21ea779c1e9009a179c1044ef191ca211e47f88469ddf198405482729ddb1c441924eeb8cba09c2353c56d0a3e165a351c6a30b521a9a51ec921107128ce2ec863e820b177c3e14103820600440824a0d941a28cc3988a3c9dd3028c32b82749dcf17fc32886d49dcb1d9c3c58ee3877a3b86482890710d93b7e2c187df0a9e121276ec8f311153b6e2c185250b2d192600b80070bc60faa323c6490b4e191a76cc583097a147c2834ca3846208a46514ed78b06149c2cc4eb98b063ae275bc5851d6d3b5604e828f01b13b4e20f84190a0d3b4632e86ce9d9f3a9c0ea8ecd8352008a218c43109e610aa765c3c709a2178c1f64ec98cb619642aa4ec791823b1648a88a69d87157c0d7858f1d8320bc75fc915118136ae21a84549b1f363c1288daa913f33441288cd68ff31fe444f4ebd8a4a160c75a85430b29139627584e50fa53aee2c283f51d7310e42434eb787ea122a75ac3f50b06121a759c5830ade1652758c43908cd3abe38a83248da7197413a46d18da616bc3684ead907224844104eab8efa0ec2754c7d3108223244944ea78312069c0ea4ea58bae18fa751c58103423a62750c6870d2e16f274fc51d0f113a661cc8e989d3b15ec28585590b213a6e0e781a702dd3a660c281b89d2f156c25484549d2b156c2bd84a91d27145c2c64e9183c207d2747c04301b5) (q (ReplayFast.packedGroup 6 0x414244ac731201d222e48d88c9112920a625b856b1051221e1f88dab0826221c44848378bb6190a414c7af02ce3e1a412c57b1f2e231c46188c9120e242c412904c89a715ec7f34415897a01e428e883709d6139c0cd8827105223cc464888b121610543c683cd0e32134a83ac0ef01e6008a826c51d00f2186485a500f8ad641fa2c8c57b0b2122b63b48788906f12f428e8619106e1e2c2748909121623cc464888b105210540ca83cd02ae135241bc51d00f218640cd8f4d0f1516562b78466885722b421585950a4e2e5a2cac8370b0e22b485b442b915a20dc215859516a53ffe2c0817f037116562c38b9b17322e5c30a82f90a3a15c41df886d120e241441285950f16147c2758fff172922b641b879f08562d4c4568f5f072a15ec5cc82f9201d3fb625686f292fb07a47f648ad8af62e6c5cc8ffb05f2418a41bc42b16a622b44be883716a5412e0ab8194906f20dc8604fd19f5a3e6a5d2c1571f8d22b65cd8b99173e0be430a88ac972718643c5497f8f461e842de44d78a8e154c3e5442b96a6135c215897d8a4614a4293897d172d2226483888892fb15ec5c78b9500f2058c7f388a79fba065226bc4d708561e7c3b885870fbe1b0435e8f5f12fa25fc7b690750f2a0d8437b8383066a1f1226bcb5309ae42c45cb88378af6412c5cf482b8d163f42278c825120e21b41dc44d788562d4c860857b171e01e47f388c3120e20940ca815702c6135c5ca442b96a62e9421584f10a4a41e45cb44f196a62e94215879f09ea13c43ef8509106e147c362897d171e25fc5ca8b9300f2229c0b183f11722065424683cf1056104c43a888c914f1e7c2bb90ac906f2e3c8538b9688571424279904d0a4a148421544cb90ea20da215cb9b173e2e5c5ca87670abe12dc0b18e9d1182231c46189151192241c453890b104a132c3c58195079a181c035842aa09b42942848b9b173e2e3c5cb876700f2186428f878b172a242c0b188c9105206525d2cb53174a42c45cb904d20f32e6c3cf90791e6642ca5d2cb53217242f45d290c1a17e2e5a5d2c79f20f2429c5d250bf8ae2424285ecb9b173e409457c50b9a1721e7c7998388a17715c42cd50b996a642942c490b7972e15c42ca50b5a112066a7e8c6810b7920e641c82e91fa141e62bd879f1ff622fc49088390b0e2be47518b890efa41e43f050b38af63fec46388c910e241745c4504da09a42c62b8900ca09b2e6c5cb857b1ff6231c4648871209a2e7a857c345071d42b63488f9d0f860e3c855c73f0ea23eba854c78b1202247e490857f123e1f4a2ccc5830b31429e28985870af62e6c7fd8619117e231c49088c91072242c3c5909f0ec613ac5c487e11e660e5457c81a1037142965c785130af62e6c5cf8ffb0c321d9c851cf690f153e3e2bf8f8e9ef73dec27184e11d51166e2c181d70b3542862c386c50fbe1f8c3be83aa9f9716241fa8fcaa13f1da43c54f338b120ea4799509d8b121b1407b87df0a02122a84dc0d30045426625b84caa12f02e40d9509582c2424e83683bea123160c2ca508f8aca42360b18f7ea037160480d508b8b020ef4434886d1242241c41c890503724226275878aa08320bc4354863907a241c4319040a10f0fc420b508590aa204a815c5692055420e29184d69eef15947bb508185f20ef283fc1671eed410e2a387caa04b0e843b3858102fe147482190248fe3001445e87f0a0fb157c0d08fe58b023f92775c1ed1dd541661ce9058a0f701d40cd5079872a416283bc15703613a662c08e98915b14741cf8ee4912f2324456481b90ea206a42ac921112d06760f68854832b06742718194a0eb1dc43a190738f2a3e947b8507190be21a2837c53b0a5a06c2836c19920d73f6c43644d7897a135a834c4e309c20d7a833c4b70a1e059c395856509993f1625e8fc4a0cb02e424981209eab12f47aa50639196418643983bea0bf0e6c1dc505d85d2416e1cb83b4a0b30ba481f48f191e623c282bc5770d221f0a82ac7730c3e1e52829c5070f2a18dc1ff505183063f7a827c5770f8540fe2bd903ea09b0ba41cf83bc89af1d1426b504b85d20e7c80750498a223ffa807d00f1fcd411e17483bea08b01ac2175043924221a44808821077a1e2c11d819aa08308441af503fa01e3fea81ec2e9077940ee0b181b0a07305fc1ce8f658b023d92810c7670f320e7c7ca49138f12408448950379f1221aa754c57f1d5140d680b87889f2b15fc7ca503382da05ac01150318e4e3dca817c613082d40b62ba87caa05702e40d7502988721552813c73d0b793e862bd855d0f323e82812c839123e06e429d87d2a047059c2b2872b1eed408648a8902906b20d4464891aa03f15940b1817f1efd3aa675481b8a03b1df4803c587200d406e42081b89f5b3d841dd453f8a8e14fc7d650198b06166a80bcec5120540563b389229ee715ec28a855d1ee5217e490885ea027240c3c448b1924222c427650118eee1dec2de500f9f4e0ef2806c5830a4a1652439c87510e5402e493889d91e62272804c69108d9401e3cf87e0a00b01dc0cd50038ea615d43e35001872e0ee27ffc16303313ff639387889ff714542af85909f431f4c7d085909ff31464309878a8b1b144c256858c9fef03dc75d4ff58bf2190a7f9c62b1fde16f27f8c16103613fbe34087a30f853fb62ed82069fd7) (ReplayFast.packedGroup 6 0x458e1f585df08d945860308224909f22d4427515f8f3e45763b887dea2b3162428084f922b1456e0cf81d4a2b31f9c0e08554a2af18cc2de476187e21d828aac5e71e15454e44e88c4a2a3123c7e9514f872a1f828a6c39522971aa43f351498ca21a828a3c5250b393f767ee8fb2a28b060c82451438752073a8a0d035099944fe02383e8a27b222420b513b8ac6059439884cca273146c38c84db079a43f687e8412a26f153c237513584361dfc302513380820222898c77d07521f9a897c457112620ca882d105209144b631e863307d144ae02d8088a2530224893c01302dd44963f087df072a1aa40de84792247227441f512182ca3dfa88fc97f0aa944760cc911b89d61e2288cc041007611aa88bc54f08da4456233804707d5444e02180d8a2233df40ca510fa0ce1cac81a431d8ef20c7438b510d8a6e1f4245cc64d0b82186c33c88b911b1442e3cc91098ece1f427a6d0f51e9a427a883c01902dd44163fd892aa20700ec2344f838bae3a942d8875686373e0c264418b83160c6a880c0a31dd543fe87a8f4d217943f6274819aa1f7199437847d38ece1f4a5d2c719174912067648481088543e61fa84869a771acc0758d3aa1ef41544bf87c6a1eb060c0cd4fa18ece3e82879c3f108ed43c621d8554a1df0c0c042863b0286050421880471d9f026c070419183223b3a7b5cf6b037943b629390908f771eec2aa50eb9d8a23042c850e9a1323b14460858e91eb11d437687f98ff223d2817c3f1205d439e0c48022a1cb1d9c871c7990fa5438683787aea1bf245c3d7431b8636055280bd0170991437635490db8872121286cc57120311d86359847a8eb71d842d5875aa02714443928563099a3dfc76284eb2025435e293859c88071da428884b70e4a158c85e8901120622c476284030991435621a84769d8f163c76384cca1a706240aa50d18bfe0892867cec90d9d3e062b4816320920f3c7c050cd8fe222ca844cfdb112214748449048a19704b40418906a18b02740704785a18a1e12864c56d2143147c8484ffb91223fec85083cd0e32136a863c04d0bce0832862c4e708214286309878c9ff7222444886130822139c3c54ff38d8a3fae3cf87de9fbf403c3ef4fd3886a11d27d9c55f218105b67e08fc702da0fa27d8c04b07d13d767ae80c49f4710e424343a58d620e943eb4f819efa42627b7c5d907cd3d763f5880c9e7f212440780ca9e5f0f8c7e04f2582ae1362767c18b0045223e248866f08a611d442a888e9d87187c7f94ead8e723dba74dd09d2141328e2bd8fde924315ec7e949158b023ab2488c5651f65243e2bd8fb0920f162476749058af63b0a47fc5891d3523ce2ac8f8091c716047d148df8ad63fc2469c57b1fd507d62e981f491a315ac7ae48cf8af63fea466c1eb1e7d23260f68f3e917b07b479248bb8b963cba43ac22f19450c560f38314837716040dd45938af6164a18bc1e7062d0c660f3831884d7079413543d587860f521ebc3c307ad0f661e183d883f307840fc44778afa11da266c4b70999132625b84c88fa715fc3e941bd8b0206f23eac57f0fa91f462bf87d08fb315fc3ec447d8afa11f223dc57d08f511d62be847488f315f423c41f783c207da0f9c1e103e5217643a885c900f23244034819919220623f5c8ff0fd5200647f8800910b24444424879922221e245cc91111c5224e4798892902f23cc40b481d920e2072448c9071209026648a809890cf24544484149924205223fac8670fe922de43388de9103219c44043f3917a0fca452c8bd1149200e45e8802916b243c45a47e9921e1fa22d2c8d10b4922d646685a49167234c2d24885919e169229ec8bb0a7913b645a84ec910722e4276481d916613b2403c8b709d90fce44183f28feb22141f94149903a052204cc807013100163fa80048fd71fac002421783c6085a2c6c57b0b19430e0c281b98b0206e2860c5170b1f15ec2c7436586761c440a8836506453f1629085731f891f5e2bf87d6a17b1da474f4f758b0e3dd27ddc1ef1f753c3e01b8f0e9e6307b47984f0583d63c12301c1ed0c053ba60f68ee89ddb07bc77650b98bfe3b42757c1ef1d5d1b4e0f686d2841b07a4106420b83d2082a1f3c3c707cd0fae1e383ea8e2f130438b415589860552103c1e9040d08260f48208840b07a4102422383d6088a112c1eb044909b60f6826c8b2f160c2cb422183d6088210fc1eb043d08760f5821c89b712f426d44d5897a135226cc4bd09b1110e1e5844287d30f1c1f444878b0a121a2cec5830b390ffe1e483fe84eb07b413a426f83da09ba138c1ed04e112262c28488890b1614242448b8b0a122a3f3c5870fcd1f7e2c387de8fc7161c3f1432583de0c92191c1ef06450c7e0f7831e864307bc19041d38b12074a0e6c5890399073e2c481ce83a316240e847e18b0e1f823f2c5870fc942de2928f86a16b1e7c7af4fa58eee3e92071c1ed01c53ce60f58f389ddf07b47774471851a11c2859c5251d653a9e2c48ea683ab16240ea50ad87ee141a853c01302e93a4e28b857b03363f7474950a5887211b283fc52920f318dc3ca453f875214fa828c18306bd3dd63bd8f74a01f1d3c39e8fae9fcf1e7c79944158c321052340c68120213f8e2c283f50a0d3e5e21980ad08d920a639888289f0f160c7f14dab8b0614a42ce48c78af6))) (q (q (ReplayFast.packedGroup 6 0x85a958c40f0c354abe2f5861aa55b1a242de52ab8b0a161c32e92aaa347142c8d152ab8bfe1b52954c5ff1e094a9e01881f2a54b14a404652a380660f5477a80c2a54300ac748529f80ce0184243529d8cae0a4479852218bd6171c910929b80623a422d1c5ff078e07b4775897f0012029c0548dcd0aa9167e2cf85a30cf14a6635d87d4a52f0fc424a8476a52b1acc24d8478a52714143ef87e10bfe0dd411252458076049c92252918ca21a72939c05d24e54a3e29185750e8a3f02361c6c307f6121288fc577223d4a3621185d900820faa945c5d50bba1e52944c5130b251f362e087cca50f01849195285924e24a444e8fbf08ea137c2c752839f521642940ccfb1bb60a2c71e5207a40e09ba93fc0410bb2108c1f4527d8cae178414b86a0a4f70a5402280e0a4f304cc2345277852e494293ac2750565381e28a8e070b2548e647888c49c0f48e44624dcd8aea15dc7854ca78bbe178c3e24c9f955a185452b4c9d94be184c52b4231993e08dc118823b1939327e64f8239045a329a65bccb71c81327e6e68c9e996f37bc1428d08995332dc11c822d195132de703822b196d49ce01e808ca4e349c492f8cf5050233aa92fc28324bd49c66838deb04fe3882937c007002605c2936c98f13264042935c6f71e8902860df80a101f92e465018a6901722e42934c1ab0aa9493e2f0924f0411499e2f08208a40b19749024ec78a163b1a932c81b1195498e05c8124a4c317941034a1ba4c202fc05b8a1aa4b71cac92d526193ca02ec54b525f851637523a7c045040904162ba874f020a3f0292ec82f0359496e833816724b322bc42e8332a4af0cac6c252558cba09ba6e6c2331b99428e28a861521461642929c2530409408e2879022a4a31784103524f801a003c80851618bfe4582926d1ed1d2106d65cb80b7143d06b60d6852f0369492e2ba868b0e9e1f0a924c55b0b1d491e2ad84a70b1d491604d80daa487237430d52418092136a91fc049009a135291ec5b30b6e1b3a91dc5a90d9d48ce112877b0bfe1f9a7efc7c91fbe1f1a1aec8911fb648ca0f3c1e303ce0d7291cc8f10de114ce2998476a46f14740cc4f4d8a3a3d32919c51d246642f291ac53708e948ce5d28198a46317743ac522d9f8248b47e3522f9f8e3f040a7922d809605ba1fecea7245a0754483855107fa121a916c503031a121c2208022a457122c24485030aa207527aac5211ea948a6290842ea0eb16bc31f40438086011c26a4ecda4363b327efc79f0d023f7a788c2711dde3c42766d0752436074c0e8818d1d99489e80887e4a44b020c03e8022a3af01148eb5223813604027eecfdd20913a4e2ae87f38a2e1642059c4a10aba145c2bd8e93033200a42038071081a22c429984bb08aa114c33588b30fe602ca910c61b242f22dc42550efa42e43ba90fc54f08cd487605186d281eb0ff407a8486a3d702148f5521b834e06240e748f38e6223ca875c55921d548668c883d4a1a7069c86952178d261c2290ac17f236d46d62bb869b0f9102d605a91b4a427186c03d921190062372907c1a70aa94836247920b886a11e2904c2b5240f0af4902c09d04e9480e28e911ca21f143c88752018d261f228ffc6af0fad439e0c690e6a3fb01dc0ca409182c614440d08090a3f71d6c6c25183a3061e2a8fcc1611a9947de33291c4a3eb13d43f050358e4a40d28f9c56f203147c60b18d4ca11b15940c1908ca3df06847ff50c38a3a01dc87a5035a06a132242dc16510b53e1622185548123061404890c286633e142664169899a05a419851ed908e203233ac6750f6147ae31d8430a3d31a4c15e51e3a3c647ac8f48e18a3d709e41428cf4a3d309fc67d51e39bb6478c6ea51e784f20a1c71051e5850238f28f1c27b19d5429e00390a6a3c3179410651df82fe02447ff51dd8a5a16428edc561099917de2fb85f50a0d3176288851d0a2e31728ecce711cb20cac6f751d78bc20abc10643b38b12161c1d951d5830606628e9c3cf2131283e3958a0ea3a31d9c3b48c04a39f14744488fdb0f1613ac0cc4fd9801209c242dc5631fb105a644b885a816705a405987f0a39b12cc86051cb8732061449083b8a39305840cc5117a16215c434891171f39471e3488eb0a38b1aa438051c3907a47067ed9048a24b10d40769124a37f01d40ca41798aee1a44233417382f2002c0b94905895202e448251bd8e4a1e228ddc5290c6e109a7ecc1831fb12e6e5cd91b98ae243b28dbc161194546d605c80af07aa220400251b3808a0362040c081004546c60bf8ca2a027058c80951af8f3220a28d6c8b510ed46ae0b188c6a35305fc8d3c163194546961e585549ed33da474e51a38ab2163a8d0c6c5090943fe39290fe9cc70f3c731519f8be63f327a6c0770c263d328cecfcd0fbd466e022820ca3331d9c3c446358c5218d42de51978bba19442de5195916621fc1ea51939dea0f528c8c8811095463e72484c71ad5463636486c70b79462e2ef83e8a31306840dc518787fe141a8c2c8910f15460e403890aa303178c1f3517f8c7610ba8becec10b2145ee48591799f7e16428bbc6910d160fa28bac09b01b145ce1fa8484a2e32304870c82f1f1243828b7c53708ad45b60d081b0a2d73efc86046818d161a028b4c6910e11459e1f88fd2a2cb156428584a1079e43a2875d0eb0999) (ReplayFast.packedGroup 6 0x4e5637987f908f54e4e1ce82ef20354c3e1ce930ea0c34184486530f8e4e0ee4436889122364c3c2978f64a237138c88d4f3d872236e226ac4d51e7a3f1a9c8c0ed23414e3e1ce81baa71b159c3d8853708a54e2e6d88c9b046a36421f0c3e100454e2682083bea70f1244564538583424e0e1ce81b8a7030be41df478589461e127bbc50f0e563dda81cc1a1207144be05c912f212d3dde0d081671eed4df617b83bca1ab123c86a5353a6a64df29bfc3cf26f9206e40d88ae8f0b15841e786130f094df6287856109911dfe3bf90ac8f0b14643c252438e4a490a9bdc2f1076d4de63cf937787561f8272dce5b1af60ca46f853758ea21cfc2de53738fda20329b8c2e7076d1e1626488ab1d8a3b7448187849dc73b8c3c4536f8cc2110a9b6c2fb077d4dae7b181bca693184c87a4403880643fa79ac5a70d9d2f7e28f8f3497a34d245e88bdea6d305fc9004f2387923c8a40ec407103941161f7860720894cee0c8933b1fc5202e40587fea6cf36fc1bd8646a6cb21b41de53638cd6433276fc6c51dbe42429b0cfaf0fbd4d7e3be87dea6bb0f3438c8cb2a6b718ec381433182ca0cc29acc2791bdd18fe2ea863ea6af06147b2535587420e646024baf85de0b9c5d74b8385d20bbc5c1530583f647a27ebc3b91eca21ac29d8fd6a4030bb498250bd90aa11f20ccc7690a3a21a4436885f11223f6c1ad90bd065a06628c2c61309461bca47ac79f240123be24880ed24151bb637688f511de139c8c25353913a22aa9a8c3a1187d4d3e1cc8beaa69b16a43478275056d04ee083813aa69701142d247598b5a16ec3ac534997a21cac63151418a1e450207ec09b01f94d1e12992de81fb016c07e53459f3e1f5a8aac04d22a94d0e65383e6a6830d24024820aa67f16a42d587a8a67b053c192533b8efe1de4750421f843a087c0328600a67306442835337815209d21fcc3f91e354cd60f481ed05654cce2f0820aa663128c605523180f232fa34ec69d24614cbe02d8086a5bf179415092de8d470a8c35140dd851e0372996c79918894cae3be87e4a6331c4498c45dd8bba177c26d469d8b5616d434e53298e4e4472924c48f24914c9e2f0820c81bb027406e53258cca0ae22d2c5e504150c661ad835f063217c42d253238f3e1f22990c58507ea3c6a921c6190ac20f3c80b43f387e6490a98fcbe300ee284298ec6850b79447628a8591118622447ed911ca6370fd407853198bca1d625e8c7250e4e2f4298bc4a114551fce2ad87f2a62b17943e5531391e221ba988c39917e54afe95f8b30a61f0ee47b2886b0a763e24986c7270f5d4c2e359920b0ff21bc2984c2ef0ece1ac41cf92e8a4171acc9055037a06e0eea983c5251f154c16073839d108206f2838c3bd20e20d6a981d037077d3e461d08f9122df28f47cf9302923f1ec4296916e8c6b1d9c1d083bd203621a429d891e810318d429283f5084e10bc02080808f5b19bc3d6530387421f4c29d8ffe910b19b43348884a60314743c552ff8c4618bc7e652fd879212fc2834c9f9586123c5544c9d993e186464e52cf819a03440114ac3891a128456150178a1e405a7a2cf450baa4b3a92ccd13065634028edd25923b5452e2d485af0c89255e92882070bca1f0a4a1c42f0852176478547ef80b600ec045478d92aa255c0114411928a250c011431b863610422d2c7ef0b491e1e3c384e10f19405e80b878c92471d9c1d089228b2f1e5c8a541d183a6074427b85470b2d49b62cb84f309ee121c2a881cca3a715848e94b918efa49b250dca1b1721425e2b49096a393060c8e452f18a3a41ea8f2c65725e10e963b683a49d8f1564763516d84f2479287ac51d213d1fd628e90f48977157c8b64149897605221e2c3c50fe90fce1e283f2a2af178c8ab526b8be649aa949c065252549ee04e927aa4a700fc92952fb814609b28a1c18f228544ee288913a83eb07840fa48cd8522233297cc291119122ee01988baa1d3142c2ac90e8a5df147c97752f78d5e48d43ea4f7b8f320e847bd52978b1a12b446288f10de91dde3bd87771f9a3ebc3f14f1b897a3c6a44ac49508eb0fc423a44818aaa0294240488f886a159c4474829912a14ec41451a1886a4a5a6e7c7470f890cc639883309967147c2b68fc08b2b0f1c1e585949957094c10448758aa61f22118c231196621d46e78235195505e61e383cb02f1398e2468e629c070f2c1e491a09bbf1a4c1c687c4996708c46598ddf0456380a8ddc3c7079246ea97ac25525c14bce29184d4a5e30a4435048bd813a22f2078c0f10882121a329d2910d3a194c3ef47b3905e3e2483787b2a5df15b426a515789a20faa488c62722ad1ed628889108f5b1eb429687b4a5db14b429d8fe487db011c2ef83eca5d7001c0048106a5d30ef47b087d6a5cf24841de52e5801a0382933c04524cd4b8e04e826ca5c3176c96fc04504114b768318e9c827b017c09e52db8bf2087a96cc70b06314b5e2ed825b25ab00fc10452cd849e4b32969c07b25a3200c42452cf8b5e1a8218bc70b028e0c5a966c5f900be088a422c84503f14b2e2ff821ea593018410e52c78c9a19e2962c05f04414b0e02f821ca583017c2fc8220a57f0e841cd8b16a57b160c63b858903b54aee8f680c090a3203c060426b90a2193c04b826aa573091c95bc05f256b17fc11052b380a6)) (q (ReplayFast.packedGroup 6 0x3dea2d1d2ab0b4543fe28790fe9f0314447c04887891a221a331c43b0cc5501e3a28fc4a80b0d04388875ea8071cc461950fb824202b487d540187320e84600536b8c4a0fdc213529781da4dac1dc4ceb8c2e4a5a396c2b926660aca356c28919d50f8e8f083e304191aae3cc87b087a30f0c1e888950fe21ab4355872ca7ff1f5c27392f6a7fb0c0c09f53fb8ee21e5431c8382a7df03b49f752999f7e4e5a7b5cf6b2531472e28b91ca9ed724a40768f6aa7f33b2436653f78a463f22459d16b12511cb638f872d11654fd62f18466a7e705fc0de52e7873a4b9a9f8cfa70b254fb631693eca7df0e740de53ed8c4216f29c9c17f27254fae21e80aaa7d31a54236846b08764cdc15d82b905fe3c0a8d2c4bf23494f9e1798120a7cb0fec4bf5345a68a22fa9f1c5fd0d9d4f86283801507fd4f7e6ec8df7050633ba9e8c69b0f953afe75f87b0a79718ec21353c988721222814c58520514f1e43c88d8a1f710e49e2846d0d5243ea9e2c43922e54ee631d8ef2a75304dc38450098aee40229cac613252d4e0e1c792ec91df23bc45f534f9f4a3eba976c79f1f3942ae3cf93bf21561f7a266c163099945ee05681aca2f31a6c06a838d277145be006801f02dd455e04282fd274145367e384db0a423bf23bbc7770fc144762ac81650e5644728a5c763229942a62ef8f0aa0b33e54812d3d507713a967ba863f1d4a1f0a175c40321b24f2490082ea8fe7012c8ab4519a39e21b2175c2eb0fe6146420148e38e56238a28cc519204a436454e502582fe4f1a7fdc4ad0b253a6e53482f5153d10562f383ea85d70bac0db93d085d7100c3cf87811ff60e1c175830321b21fcc0db8e9b26f241643038415269e36ec3ee8706882b409420a8fa8a11721cc1dc5059836e4de43b185190f16242c7df93a9204b1e7c9e285190802164c64f849515693fee201879f21b21fcc28c877d0fc20e5454e8921877205fc4904fed8c263fb2754c3f1251222fc42a915098eb452c1384b85a2f221c2561c76715861e2c296917a95871d9c854482587422a9240ec57701aa1a6c852461987e2125c9ca441587322a12175c40321b21fcc20a81a10b020bac9008619170916060bf85190b021d9c8b783a11d5224044108fff0a6a1e2c7a9881d107918663f9841502fe068428c80790336208451e9382882b0bac20a8a5d25da299220ad02515490bae20190d905d61fcc20184150c3205fc5c1839d2795186628c88cf118641645b6861302fe42246518b6902ae15d47fd441583421e7c3c083890efa1f843ef839506d21b046cb907d16d6146420087810c32371484586450452176c6c842eb8fe631d45618403153a4f7c2bb8a55082a20942ac82ea98eb2b0c20187f308021e043cf8e9b18ea1e7c2c383890efa1f843ef836b06d21b042838d971dfe0ffc68e80110da636fe16a8da695871e041c584030f021fcc200852b0ea615d427a8ac30c8e327454e8dbf095a2a7a9efca55104a156c54b4ac38f3e3a6c3e187df20ae1bdc6e28dc30c322b0c52c53dd9ece30129edcc9b1b2208ac6cb51dd8a2a477283bd0771f8d477643488711f3e3efc8ee53d983de07ac1bc53d78d260e3a9eac86b105e41ba9e9ce9d15354c467518be88a5f0e8498842eb8a2a2da461882eb0c2a4f0c1ce908b10e214bc8bc53d187620e746dd5239a4721bca3f9c40321b21fca9e7c1a102c2477a3f9c7f327930e749e453cd86f60ba45b553c982fe4f247b253cba0364f260d08a9ca7830b246cb50ef8c2a0be43794a839506059456a47f3a7821fcc0bf851508061e0487793c7873a24849e450ef87160c0c31d916921dd1fce9e384030fe6232c43993c9873a4f0c83e8a9e8fe71fcc4678e9d152e2a6c3a98fc4a05b1d4c81653c7a78e4bb49008aa4a78f100c3cf8e9b1b864f149008a99091e2a5a9e2d057068e3e729e1c39d1f194f066058403152a233c45f8a3d1d462f8c976907d18260e5480e53bf8f3e415a9c2c17f27094ef62a287e09d331a5418082bc88270fc4246841290c703b423e4185830a0e8c4318e9891df215447753bb85ca050a9dcc1fb05fa0af28c1c51d0ed2460a9dbc54526ed20d641a87b0a76b1c6426c43318ac60cc29d9c3db08d146f628791bc8f0b1c943c25041877641040d951dda3ba1f4a8b1d16308d128e617682ef14714ec60c2901a8fef21643fb8732a75f15a405f81b288074ebc0d093b1080614741ce91df02c61a9c61a53b1880630f490093af88062a8a9d6cef70cf14eae1768122a4030e7483e4403a072100c28e817f272e230c7ed819b00d6232c43988bf147a0e7490081bd077a279407282e50281100e2018a9c87c70f8c26d53a9a69e0eac6dd4ffb895a3fea9d3c5c703f14e960ab91cea6270dec52a524385f60eea37ad3130de9100e8f984028207040c68e4403880640e454b4403a0723cf42c0817f0a3a451c3539243152a2a6c2018a84a4870dec54a8a9b248629529ccc08502854d4e1e7935322cd247e76f86c50a86151424285010fbd20ce337856b017212ac0d988330996224c48e891ea2cf12348b352ed8a2a0e843b3817f22de4bb445f93991d513c8e28a939680ff0f6c2908f2300fe10a29d1c3db08614e8606a8142921f243c7c6539f85de2f029cec72517794b9e17792e6a737095c78353998a5e16429cbc55d0b21) (ReplayFast.packedGroup 6 0x21fc46e94caa9ab176c8cd54cb844e08fc12c8d931b4217b420686e70c3500a60148277299236243328da319c201146ce83511b4a172478f840d04b2368268cd4c91b12199413b803f2996368c6cc8ce11b3a53541208d9305923464a6bc12722e9535613b803f29a70d0c10254cba992362413b803f0cca494c12994cb29a30d0c66c54cb826a532aa67c25d0609533602e80868113022400880d8a997395c06c4ff584923fd296cc25f0f220e2a0a3c14725b109ce04d8272a9930a046d354c384ee49842f2919b298609446d154c384a2338266cd4c319b13d0e37e8f42a98f09741c54cab807e32aaa62c0412315530e6db82831b390d461a891e091c3131c01b81470e160cb44704da39b460a241418d989b47368c13d8dae99c3335c670827d19a953063598dc8a97f4e240d654bd80ee12c430983bd297721b44448fdb07c30f84802419983060662a5cc80f01890d760c1835ca5d3210c495883f113a03a435792e8a96f174c1eb9191a32207d2920c04d248152d68a18553226102461cc8090a967439c283543387e2126423d51a3a866468a839c77120e552c63d0831c8ceb15ac33a510da21a225284cc163213152be1d0907ca95b0b9c1df5345a68a134aa55c85522cd222e44587b0a9530b1c70553298ad6058499454a782ae5272a52c911070513362b284cca1bf22a429d90dea9470584a5181ad106220bc7ed886b032a04741df54a382360464a50c3bf292b41ac0ca490d9206242c486882f1e9621cc0b081ad292a0652a4fc0af0fd221dc1ec549d8e9a4fdaa4dc03b0112526600880daa27315bc23441af8aca058c0d7504ba09644e27bdc1a11ef5418e83188cea92f0b9c7ae5495822e0efa31ac17f0c69524e76489108887196c22153659fb64d9240cc81910e14ece2ec8794829b169c2f9875f0f2901fea4885510a8e3d549d9814d2836033c03f9032a92315442a383dd01a611a2a47c529085d4ef63b893bd1dad50462e2941089ff13fc279850309f217dc130841d0c85523612f8642a9171d9c3eb546da8da1bfaa01ce6f1c4a4f8e16b8e0aa02b158c3929014a223058c03c9110914f229c2c84fa99f52134a6e9c39917dd31aea018c4695e32e1c2018af0814b02940804c61873a0e5c58b4bdd9dea0322507c2831ba528365068a0f14392f465e88c6b17ba1cc463051e78a0e3b249f14a0f8e4a283a8b6c3a103421e647ca84eb1ec93d06a1192550fbd17d62fa85f71da60fac29186469bd7190c32087751e81376e09b812b039937566ea91e722da38626eacddb1bd609f46ea54898a2206840b391dea90f09544be46bf8d7e45caa42c29f24a5520e01e825d290304bc9974ecb9d96087aa3fc5cd05164a6a340c68126c151f601e81769f1f1e647c74dcf8d26373aa3dc8cb10e63f0a7d0c5151f4151e65c283baa8ef0e7ca3ac55d2507145c94148f5871a23d2a39c2b9069e0adaa38c76d07364162a37c067044151b67b887a522b950cea1988bea8d71d9c7ca53f59cda37bc1408e24a7e3145c9f883b8a22f1a442b887c90f8a445c2a793f48d1b1a342de546982ca44428cac3c32329519e3b887e4a8cb17e478246db8b9e1b6a43ec5d907d51cd6225840b07a90cee32385d706ca0cec38886410bee14843ae46db898e3c7c43e8734896b1b6c23984b49e2f09dc136436f89ee0dbc78b4ecb86de3b2aa31c69508d53c5e78b822300ca141aa30c42328b1395e0088009011537b614b92d69bcb35b46a88ded065a37926b6ce571ada0cac6bb4e57865e0ca472b545f8db64b1a0fbc5d1065e00d40fb52d1805a4b4403d545d8aa60752a2dc1d7228d46763629011233951662ec8644a00b146c80254578cde0bbc985545580b6488aa29c1a70399444688891d2a2770594888913aa8a30a04794544f8f3e12043ef544d9a9a0ca46d9544b9bde35e41948e58a89332fc2068e66a88f004c00c810094571bac2078a2a8dc31b843738e8a956f15642ad855f156d4b4696881f498af15a42b58c569db7075c76d52659d2a49940905445a6660ae41025443807e1f062ed820a8f771f043dd54418e220c82a1fc2ed20b5409e2ba924b204e1f0aa1ec051004e042c03d543b8b8217b420786e50c3550e60518274a86f419c0b388af286b132c0d6528180b60224356c0090201105e94086ac87c3138c27484168317062c1f084d8a50f48cc943818d03a950ce42a8f9f25d150c62b19408a85f1b148af542d80220882a15c34b0b4950a611b929aa84f02540625281a84e4a041428d06a84f0a2c1438cfa8d5b37ac3569280a30f18048c34fb78f3e3edaa12c76d06bd508e32f826ea843058448a4dcf871a373a87dcebb01ca0bec87d541f886a124c0758479210a4192a0ec5750f3e1f0aa0dc14d02dd506625e84c10ebd505e1cb8f8ca82b1df43f352e988f611e4273910ca4db03dc93681d70a86151c24385030399402e35d839f05da4ba20dec2cb077906ee0de81bb09d213ac29c853b08fa402c3ec5413804e17042289411881a0f52459c31f0642004c2d88224874b22cc1d2540f85f6473683191cca81b195c798540b8abe1642a04c16312294cde1d590b4a5571d0c9df4f2f8e92148c797520b8922482a297c52f257d49b60eb926ca3a714348e947ef824e1fba330c661266d414e82a90528f6715ac3d94f7b8aba)))) (q (q (q (ReplayFast.packedGroup 6 0x257c85d8350924f249c44e916686a30d445ce8a69140629cc8648b9494e742340b191450e32208c7ed882f10da417c0d6936d173e286c9df8b9894cf21b4a0b4a41830622d21a8c3511711257e5ce8351148215c44af8a67212243242848b8b02c631841f1495f973a0d44520857121224324293895f14e62e8c53a8091175929ce5ce857106a229ca580c2fb0736335c7e74afb861633fa520cb9d0ae229048068afa94832e741a88a4116062be62b88a7387ae4242520c401148215c484885271a322c021d7c3af0a5e36ea4afcb8d14e602445d543d789ea4de21a8cb9d19c22e7c3cf935f17362be436086bd0ae23ccc2c184ed171e257c1a88d1726ea0f5a5c7ca69219232645ca4af997321e7c7998af90f0215c41778b8f0802184c6c48e4d1a7a0bac1854d3d85de15c43cf8f33203a2e3c309878108023624726877d1e8238b40ec81311a7a0b541b48e129b131e7c7524b8fa01a2e3a1a8cb9d19c22e7c864879f1e6640745cd8afd06a22bd26c3c1612941346e0d093929a332be468c8b8e92170fc424b86af246a4422484c0770c2612c47fc890912163b747a583e09a2f1cfca584ce1973a338468b8ba38ae240348648a6915f2068464c8581174534660d085809a2f2e6c5ce4ce386f62d4a670d0d903ae29a450182ed21622e3c03b839f077a21b48648fdb172a337e0b1819499bb15442334cdb80120832644cc891d29336605c8e951d8206b23fcc3f1091a0bbc35991850ff23f4a0dec8bf1196217c43981bd06bd06ee24f81ba99af3e7c42a86af093e4ffa0ddc3a10d5e4ba407481ba99ab3eb43ea4cd3874212e2668c1731a99331e0eb90d6994f0e74a184c99873a12e264bc3a92655325639293529927194479a91488a1b3c248c3431b8a1a0f3c24683f10635206e0b1807723a6206c93141b9834212ec7ab81b89923130c9074c899d82425a642c24f25812f262bb91c696af1c248cb870696ab00f489448d9805a504246bc0170042064c97e48b5a6ca401244fc77128ce467c3f04887874614c243cce011a5a0b5470c484d9d5a1e523f4c3cf110d1dae2c392cb043e15348ae476586d24b2a345c63722d11a0628b91c88ce7060c83d461da51e1d142ba8ca721ed14c62b5942089db007401081ab234912e62b2940888eb01dca3444498f920d1c3e143e38342477a1ebc7c30d161a021a8c39511c62e7c1d48af8869f15d43cf8fde86473b7c36283178a8a4572189c49708e9099e2ea86f70d3d052619a8320827b194437c86a08053176489f4025804a00a4141827d299209dc09e8d8d1b6a36a41288ef2827b364409e8cdd113e3bca09ec34323363c1c2f38d8e804b00a4141827d299209dc6dc80251b220d0c09e8cd729aa36b209ec34304a2521c7838cde804b36e4014828304fa532413b8025081a102409e834302923c1c102803f190905261288257192d04f66c58cd11922533c09a8c98804b36e4014828304fa5324012813d1b16088c66b413d804a36e4014834f04ce0a0c327827d03ca09dc1118313060a04f466985ed05aa0b5c663812f190a00b41198148827b0c4c66d8317198e0b7467185ff027a088218bc36925910c4e16982db05b2334c67192a9198d088e1a18f0682b704d406f402580520a0ca648277044600940168313062e056c6688c91026a45d416a8d1682b70c4c18b828304fa094c16a815a86270a0c13e8d8b192e090418982d51b29088e014827d2992088c2f6832304a2532411185ed048a361a111c02904fa5324111832304a20d3ea648d908647362c11f8d94862f0c5c649823d19210c5e12382531b0d0c4e13b8d8b19ae346c01f94d68447089c01482830c9e09f40f294c904ce0b5416b82d30292056c6d882531b21056e13b8c91192e3214644804504e505262e583c300a6088c46b88d911ba213445a87e910f2200c95984b90e6a50441eb807b03060c4c3b58673089214440ad81211026205c42a814908f214c41f984ec8447014c2e583c30c3a186ca1d86732822465443b88810eca21343f48805256601ec0c1831302420d6c7f0881482ef22dc30d40299b3a0d446cf85cb069e53246c4866504ee0d0ca61822304ae094412c8c951b4636646d0802919c205dca6542239b4a0d0c2e58401040a3c1c10380070016012401f8cd50b4e16ac2ed8d47192a11446d084c707c621dc4268853064636945aa82331b26088c1ac8363062e366a5aacb551f8a2d5a0bbc8d91a8e01140bb43e3806e3c7a1a8d4c91b12013413b85e706a208321a7d4c91b120d3c12883e282ef21e40bb43e3869e53246c4866504ee0f8c6d0948725c253421f1d4c91b1209dc1f1841580920d2410243e39a323254a648d8904ee3bcc6cf840d0cca351c1f18cd919aa1144a098877109a534c005834324c2081c6d285ab098e1054191c32d1b360c8c1ac83631b26085e02985ed0466085a20acbcb179215cc92043e3808a08141a8c3431b390d3ea648d890cca09dc6d18ce1008a3674a698277299236243328da319c201146cc8d9d06a236942e48d19192a0f8c786834f0bb6179c6d08d9f29b205de016840d07ae5044262844502ee00647a743e384ee53246c486651b4633840228d9d1a3232546a380291b3e3bf420a846106860f8a014c277299236243328da319c201146cc8d9d06a236942e4802929b3) (ReplayFast.packedGroup 6 0x12fe0dd89490f02003c2dd80210b5a26e425f89a50eae05c439281631b0912fe0dd896900e226b405989c1129214741e38cb30e321652059c9490f020f1c25f89b92026269428f92ef19660d3405944bf929216241e584bf0ae238043cf8f33134a15544c9856502c6067c7ac91448c1720bc0d844559d1a24ac73d442d9136249448543c18ed2060c45840b3878e003c010816f0eb21362039c16321d501c64b481bb0a2a26741e383c900e201cc03580b30b22230c1e0871908aa2694290842d09b2181c9d24455933a06ec03883c10a2a02cc2c888c31fb622fc7cf872513722524824914509d6264c7f3893313810f060dd85150166164446188910b120f244568e9f2236264c3b1818f1e36269484789488167157c4a44073929214541e3855f119e229c461815702c622447ed89a51ea614849da911a80e326643c38949092a4a244618fdb112241344bb851500e2446c45691b713260dec4c340719292157c24a928911823b1428a8939081a42644d288c31fb622448268977078e003c010871900e2136c0ab816f23aa0dec4c940718f06157c24a928911823b1428a840d2132269403880730c22182c4618fdb11223e2443388bf10aa24b41e085750ae626e44cd8ffd0e364e3421a91a108aa02cc335809502fa43323c3c949092a4a244618891078e42243c391cf134a1c640ab893709b524e624a928911863f6c44888891ea6065488d8163134a412c49bc573133610d448949338d760e7c3eb492b898e360a489c8cb10e622fc42a8fa9077e0b3c16684788b2b1d9c48988d087a30e7c80a41bb87a206ec4b444118b2a368c76f41bb9ae626d420881bb138236540bd87750a4e366c4a489a5238646241ca88d78fc21e362a290908b1f26641e7899a837726d46b98411074206ec46b858f0f1a0df44ac94891315163e8dd837f0b1e46e4864895d138625e488889ce91af35cc4da8411133a1e641d08d9502f63daa0ddc3a11ae626d42088d9502f60f444ce81bb11ae24ac49e87991ed524ae0ec8f7891af26741d08d73136a10446ca817b27de1abc29383c707960f2441f8843113a24ac8ff87d509ce1e6497b8491092e46e44e389c31f0e15bc93c8428882310444c9458f93b2149c85f89c68823005c2d98225003a0f440838399136a35cc2938583133a16dc07683ab04ea348c69482d71a6e1b543b888d687a30f444d6858f136a003c01085271b1a366c0b88945126626cc2938d8d133a003c00e801713b246ec06d8411134a3aa4080816301d63312499cd9b12662874498893b1272060c8dd8f81126d25164da8d9b0a4e36342c7899d0b6e16cc36b8d930d962704357894512662874498839b0eda060c88287d6928b1abc007802102e2360c580894502c6265a6c9cd9b0ee2364c49a8949134a05ec17d8cdf077d3aa64a480b9133535ce1e889ac99bf470443648ef8ade075c76b458f87a226d466389ac87a326d41e888ef1336337c2c74d3b8a2e505c7d392468b1f26744e08517091e156c2c788cb10e634ec4cc8529237636344d99417132534ee28b848f0ab6163c46588731d521aa41dc839528cd337e4ce89b507a223bc4cd86bb091e156c21a928519be1f5c1cd89931b1a14a4754899899bf123c2ad84e109ce163c8a98fd291df0f444cd8cdf13662674247855b12d223bc8604cdf92d226744da83d12376266c4cc8513249222fc42a9390939b144c8b388551399234e176941e87a30f444da40e981d234721e8c3d111a6267449a849d136624d44ce801d002e040491e8d3a91a70f448dd8999129224d42af88d311863f6c03b8d9919be26921e8c99d001e008477889491b3205c44d291a71292058c1e3817f12d236342948999092a0f444d98da902f20e4c6b943d182fe25a46c68529133212547d988c1105e22fc7cf885502c643a4763817d030213ac4968f0713820ea485a89b91d8214e40d283d09e0f1abc8864ef1932625240c18d99234e26926ccc3c7001e008429185731f8236642b992f29dbf0f1c1e591389dbb0e5c7d44ec18abe40ea6d1c0d50d3d367e1e3800f0792005c2928d9f1b453a960fd82649c27060c8c14e01878e003c01092ef19661d4c0b74df79bee344413f8e2e9b6b075c8f94dad9c4a390413e8e6c9b530354a314da590320ef223bc48d086a0fc445f88cb10aa21cc8b3847705a20ed26d1c087085136862c581da9b3f0f1c1e48525279536761e3800f079600742b78eb32166147c8b184670d2a03624eec3a91e66063ca2e49cd917e49224a6c5530f85209e3b893b68f1b0f1c4e6928f13b910460078021003a005c208878d126225444a68413830614448028077079e209c76e8412927324e44ecc5271d65272e1e389d9251e272a6cdc3c7001e00849778cb31b331d340b74d958eea364a198c5110661364e2c1852725f9363e12d94429b1b1dd42c4818f25f915262a685490a0d362e32685cd0cee3bc495048758a8e21d269ec68f263934662eb8dea99c3149c3ca4cd787e20f3c4474ca38abe428c2758ca2975b134c0b0917097571794a024ba3851a32aa5cdc25728552e661a48e8f05652e3ea1587948d5b001c356461d8c3a0f1c9474b8da72e1384871461d8a4618720dec39b0eda4d14269818303792e2e24d86af234529d61778cd494e73da474f4a03860618e4384495f973a)) (q (ReplayFast.packedGroup 6 0x3abc86494470eb6120c73885071cd21c9c39889c70a4a3142635c18f0aa607543d381df026203dc9958e411cd21b3c37585f31cd52e960e18913031e0e542a981d500421e7c1c887a726562e940ef813101ee1b3c10d8d9a974b1e7c1c887a50a8a36745d28bd18a3e13525d2c75b17a239c2506c77d0f3e0de411f90c91419244e0e1802103b60dfc51c879f0722244c28f872d8eb61cb2489c78d03b51cb6738872718d500863cf8391004213140b981651af105462fe83fe8043070c1ca879f07221e943d389131aba07bc757933d0032002c01081511ac23a9c5d281df04ea04c409494450e5a478c5344d618efa0e543d287a703b62a6c5ef92ef1db2178c2de85fd2655357648981c3072a1e7c1c8884d03b6358454d92ef1e06512a426c553031e21340ea491382c2244c6ae8d6183b6151485081729abb1e7c5d6c3911af1244e4898ba58a8a43b41c54913872a154c0e1818f03aa1e7c1c887a50f4e077ca1c8131109a4cf46ae82c11ac121363be8da283870e5c0e14793a2c2382a0e1ca390f3e0e443cb81c30f26148c28f8bef20622faa3c9ca8502c205cc5f48731070e1e4c6bb41c394720e541ce8b170f2e070c1988be883871e7c1c88a39150a15ac489871903862eb45f541c3931e264c3d2854d0a8a161c1c387710e923b5c3c8946703ae46344268a1117ce141c07581c31a69244e4c7899312260e1c3d287a7294a1afa489c54514722a149168ea7243615ac3cb8beb03be134c81880f71182232c5f78be71f122e9443993fb0f6214e41df8bed0dd2244a5d2c56b0f2e15144178f8903622e943d74a399472364c1d583950f3e0e446c14d9394721e7c1c88e61073a2cba6c2c2d505ba38226b8cd9503b528e66c2879f07221e943d385531b1a364c3be818f0752075451c858b2872077c09481311b4235c4a22800b064a368e1bc92a9265535c63cf8da10efa35c411f83789b430acc8f18b9c9ae31e9499e83631ae2366ea548e40947328e46c983a90aa6063c0ea877d1b1a36143cf83910f4a1e9c2a68587287230f40eb8a2502c20bb46cd83791b2a09146b08d9da19205ca6cdd33d1aba0b4c1b18d549473364c1d48d850f3e0e443d28a39267a35c60b08d7094731e7c1c88d8d1b261e9c1d48553031e0754a1c877d0a9a161c1bc8061187a075c6ca8245047e38e451c82e7123e2e7491182b29b2b3b2c293838a9b2736346c2879f1b260e546ca8d9b187a075c512818302c20bb41da886b10da20bc7ed81ad200a02e460890b3183d366e6c28d93072a3ea26cac79f17e1364e3cf839117e20e5c730484d8a461dc42a985450b0e17f44264d8d8f3e3cf26c2c79f1545360e3d38e6106d21f6c7058e6f28060b8413a80a31a6935f621c9115214935ce9d680ca9aa71b7432684510cf134de11f87649a5309dc92a4d238b8219e2688c241258934360e381da99ef00fc12b808699db04b49974ce784b21f02670c041215133162e3822d0bda186a64fc4bd09860d14a3e4c578df219443674c4d80a2044403d4b9b848e4b02451c1130896228a580ce3d19f60a0c70c4ac395860a14144827b1bad2b0e5618ced04f233da561c27d050e339a51ac5a70b521b32515c4af09663132506c75b1bc9273e0e3813103b1271e50684b117a1270e4e18d0d1cea113c73c447f8b0a13e423f85549387270c73f844d1a21270e22584511a1d26e603881dc936b1b347a88f3a93673aac1d5499d8ade15c4948499b804e046403d48a38e6a102c43d88a3096922ce3bc8f2686e70dcc459499985da0bbc51a4997881216da2c9c5930aba3afa4c5c2a706150f9e1f39181276524a694c89288db71c949bf4037806e1b6a1b7c50506dd261e08e8a2a92f31454561497782f242aa3c3c5630f0d16de01c85b680e7142c039495d8a3a47524acc56b0d5523862e788e08637158418d4945807252da49ec511213124ee3be8f40927305e495547358b961cd249bc5cd28a124d6142942887b3174c1ec46bf8ee233820a3c32d028d099e328826682930d840a440fd824e03f2266c511099910fe21f86be925b157c62b44038f56100a495c03f1735249615092f492330abc93340a981524dba485c5731e5d22c6701800e863313a418c489b801e414a05ac3c3016920d6248930a8f0f143c81a47838b16327a3acc0d51d311d5e2898ffa8d9702148bf43d980720f621d9c3b3044a019478446af89524992335c5690cd614e429b8835212d19ae2b480b908ae44bc449853b12321ec2308c03b22e916ee12c942a8b6f174c90c81f48b67011c1f684632452462a2d6c5cd1d21165619e91ed28fd0cf6018844f021e03120a9c33d02a63bb22c7c329065a37ea25fd18f1ca9115692b8d528823173495043a7835209b20e8c39f1f1d06ee17983ba81ff075c0e840e981da4e3a059c799074e3daa048c5b70b5a1042038c57103b2406200bc4f51fd5003e00b89ad001e06ec4a490c9134a404c25c809113720e541d08993203a270200bc00f036e06ec00b8da105d5005e007858b036e077400781b7133a007400b80ff01d224d2007c94900e226b425f8e01134a058c007802102e225a41e38d4d1afa075c0598d9d2162163a059c1bb133a25a403889ad016627043b38949097e38044d281630aca450438c800f004205c41e385b70b6626cc36586af08a9) (ReplayFast.packedGroup 6 0x12127aec81f0eb12e5654d8f79182e3eb461988cf119621cc7ae8bbd1f823da461a83bf1f520e54172818f28ee0bb417482ef05ce30dc50e8b6918622e540fd869501aa0adc330846d0a8a151ca0a921d03a93da66198fc11ed20e7c7f38c369ed3233c4658873207a40fc9b88b6905da3da45ca4fc19f82233a7aecfad1866233c4658873118220bc4d1899f0a2e157c7ae4fad9ef20df47d64fc1917e3ece51e9385164d3eb628b8f791f5a30d49cb88cb10e6230c7ed88c11f1220bc4d1899f0abe2ef40b0906f035a0efc3d8837f051201bc5b44fad9f520e5485a8fa7873e30da7c7c5531e653e16460940a9ef32fa476e8a9a9ed7033c84d4f69a2f228725c2c39b0a2e0ee45c28f929ebb05848db83bf114e06b40d8817d0302009c08b81a5292d3d6658e91c916193d5e05b81ac970b14b45c2460f87020c321bbd36d10de205c4368fdb05f601dc1bb9005032a0494700860f02fa06040af949e88ff0df4757437780ee52ec1df437586ea0ddc28640a58ade40a2031c06309f2155423f80a49ea746441ec47c1808a1f024c1ccbf1bde08e4735414187960c0c912814092f72adc2c8494192f6260c76e89409ea3145c4534585801e16148d24f4f939a308a7a0cdcb065e353279dc7910e113c3699391e10f8916ce2d984309c4f014c2f692129c4734d41618e2305a2349a706ccf51c810f2e1e58f0c99eb33d471242c7858e38341608dfe858f0afc1638e26890b38949ac8e4087930f241e58485001d297612c92e087470e8c52e461f8b62187c3ae4f35a2023bbc2434f2f9fb20822793c73d0b793c7e3c8864494bb2df457784b914b92d9e004942a96cb2324a1187c896c72d9c5b58b65139a2d8a789c7050be61c2239ec5750f421cf43e34f0d8792121c0074cdb941a00640048575245a336c290918a9c43006c9724d07827e48743824cf584f63422580cb0119ea388413d8d069c43388467ac28904fa33d26fec2c91bf92b0e0b9916f15853c262d385a90da92b0e4bf9026891303dc2444a0f9586283a783c0a7039933f60b991f099b715d426d428584de09b42d48cda84f309e41428cf899e73c1c6f14ce98ca21bdc79b4a0f99fa33a41458a0e99d333a41408cf29e0f387413f8cfe9de333bc6f1827b1bb13bb601e816e9dbf17948cd487d808e21f276cca0d28363e122ccc34b24c1005e00b85989c0f1aa47034ebf8b623c4a755c57727a12d863be8eaa87472bbc1d18b609d5f1dc4755c0210fc13aa62b985231f81213e2e4884e88af12ac33784569d33233c46288f10abe0be485190ef229640fa3a1c7431ce9386e7e28f550e32055c7044de18ad63d6491b4cfd9586378470d827f19f901be0d681b1032a009c0d281a300ea01bc7ae4b8d877621a44388f9f1f7e2e32746c2ed072e41c26e9cdd3165928de17c82f7146d1e2e830878a8b2b0a2c2ca4e758a521dc483c4e3d8e220522704c56b21c132ce6598fb117bd380e8ea8fdb14cd380628d88891fb643f26fdc6d9258d375e2e5803307a922e636c88b89b47028c0804107827e050c0e381069b43171c11c8e909b3b014c115807a9b371cdc38b4d958aee11b26c9c12b244536363ca8d83870250626bbc573214935c62ed82550c8519062ed82550c8110a629484289117090c95444578a7214ec44584569ac3491465f4d5da45a05ca635c7a50f4e3ebc9134c519a6a2f461648e0a974b001c8934b578d2a03542364a39858a3722506c009220d271e291821b0e921e52489c2d31b2d1cb62fa8642843717642eb8fc080431e7c010821b1789135681b87b08437008426a821b0e5a29dc7d48bbe89ab086c26a8781070d1cb61cb8bb089ab00845e184838a8a43b210dc483043600845e144838aa6120c8a1818f075207543cf83910f4e1cb40ef943902621354730472d843600843cf83910f4a15146ce8bd10eb64e7473844838906086c0108797178629dc583872d0342244c41d8ffe8907008424149138ad620bc7c481b10f5e055c38c872517be2ef2396cbc3160e076c20145dd83b636e210dc21b0042120c10d839528ce1e7c1c885530a8a450c876818f072a075490e81df0262135671282c11c81120e1ce8b0684371e7c1c88e611b1a15142ee40218f3e0e440108e610e5a1e7c1c88d8d043613543b8854d0b0e1f6c24181d903be071c29383b31cde34d4426c2e11c150ece30083b289071e7c1c88a390042363410d84d50706120c3b887971cb20ee44358f890756075c48987af0e320cb44268d790a4605ca489c55d0ad62a72426c79504b24762396cd8d09aa1cb40e283aa8e5b1e7c1c880211cc11356241879f072200846c6821b09aa0dac73044d586fe1dc42a284d50bbb0ea487681da89ab15342c38379109a35c2241c79f072200843d2832106c2398210dc0210f3e0e446c1838683871c9c986891b122e3d2c4489202804336340e1802106fe0e540e1877d1226063c9ec80210f3e0e443d2848309aa4cf41bc821b049a08fc12289c70d8a003c5ab91d889ab120c1ca81c30efa244c0c793d90aa6075401087a50f3e151439684d509e6147c0ef813111624bfc50691350e0617747e64a0d8f4a15147d785dd0e111cb651c879f07221cb24e3c3952655120e489879f072228e41ca81c3174a31ac0eb877d031e154c0ea80210a9a161c9958d9d141a))) (q (q (ReplayFast.packedGroup 6 0x6b43d880ad0cca19bc2358be492f730e44aec7fd17d520a607b8fa28ffb14440b18e028c1b0ea485a860d12ba1ff461c88cf18851ff64ae83a9216a1ff426988cb10e620a4467c56509a62304762893d079a3e244178163119d25761d48c1b02c6063c2b28c1909a622fc4608855105e06c40cf853903aa039407b9295182923562078e268c1b058c28883a9216a159446a8c3909a623044178ec5127a310c306844d035923560b18511075242d43fe84d3094e230446590e9105e21cc306882986fe4e045b847fd8a220ea485a8c3d10520df45df46ef81ca03dc41a8c248c3318643fe86ef0a4e3acc85a839509722c9240ccd4d06fa05ca3fec61919321ff42938eb316491ff664c87fd10322d1c8d58bec9033058c28885651032134c46088c3105e3b147c48fdb127a47541e68b211636233e83781ad0f6202b4332846a912b1acc44a481982c614447018b1e8ffb3264288837d0fee134c4658873077e0bbc5a6882916211fde5a48829161d1e2e2b8915f0f3e1d1c35f87c307023c62379c2ef094e1bca30cc61923721bbe0b190b5098a076c6a6874b02e51a3e25386f089e313c48ea44d585de19bc26a46738e321eb2335c66f0ddd186664c8b2f16560bbc337938902c6159483793030f61183683781ad08a2164a296c56517c60f3c49e449f893e14b229fc68f0c5e1c22296c52d073a2c9a296c3b91f6621a20ddc1bb10d221ac7cf882f0fa614ec29681b282ef0bb428e839703061da452083bd1d1a3b8c434886d10be22447ed835f2602475433982150b8605dc0a3449f986601b424f853f00da183450e82ed077e21c47df88cf185d18366178b95119e3ea445f88cb072a215443983bf059a0b3c9068c230d8a03dc915453f893e247c29f8a1d05da308c1df80eb10de205c8328c172166302403b84992755048e03b8499024514fe0eb859b0b3a15142a3853f09ea13dc299c7df039a1af48b094391b2e369c1c482bf060636c224fcfa7093e3ea4617449f9f4e127c85d90b1143a0bb460480770a66305c2528da524c514ce8588c0905da3e9c75984f3076a21a44368f9f1fb640142758c372016522c86e8c22893f3e9c61a83b910d23e7c8728c3688f703ac2be851d218612641f8882110aa14cc1e0417782ee216223cc38d2609047e03a83bf1032047a0e1c56b02c2070a216d10b23ee25621bbceb3182d0666079806880db30c40368c328243459c60b406d824201b43d587690a3a060ca0b82ef072e21a443681991dc6217c4488fdb06b64c0491b81470e1618343fb4121986601b40908be91fce0dda090c12100da2fa42168c1726120bbc61b85710f3e4074806935f072a1aa41de886910de28f447891ef230a2cca216c12100da10b485990bf09ea401c1ca82ef077a21a44368a3d11223f6c8f78b330c2641348e78aed02c20dec586442d964e3e4461b4121824230c21bbd309186d048621b8c2e81031e7c1c680f70d921b1c0ea8ea126ea410a036cc33186230d4040806d08590266359849f01d61bc423c81210cca3e5a036c377143a2fa49b6886d1fb61fd4036806b12ba05640af889121ea1824303851d115a1c6c391886910be1da40c181e71e9a21ac74689a31812051c983885710b2308c3f888d501d6069404c42698ed2060c28e826886ef042428e837717d110b62b5842d143a503c617442d810204242168437a8f6134a216c51d17fa0dde0c1876904d3505c177839710d221b4771878b10be3f6c30a861306be0d6c4ae87f50426057c03d87fd015f214c0a34099886e02bc1348098810330d4619808118622e542c58c5d088a25ec4608f89094e19bc4ac85930f2e30dc7998fc0810330cc04083772612318a1bbd0210101074e258842d111240ba07fc4b106ed02060408c31186a30bc61b866f01fe19ac50e40ff8cde414c0c783a903ae49b40e98c2301ca0bbc41a4081982e267c4d18c33186230d46178c370ade1df407f8a1d05f64db4434886d10de21544488fdb102e23c48258b690c32063c04083771812149487d8c230d6603ac23d86f3208a048a040c9a5134212c424f8c09184614949e28ebb1fc61b1c07c84c30982020230cc1d908062c9a07fc56f20a60ea40eb926d1db603fca5a8c231812039435482ef0c261862829d03127262c9a825c61525e213ac980502f8a3a01dc817503b86f60c3281bc4e722793d3e7a78c088c5b1a3c3168708a06b001ca4c4dc189223702329c7712516194a5dec161177940c60d08b268d5f02e4357466b895619aa7d0cfa1059e442a80acb451d46300233acf89105e4ebc29d8674a023150c2a787c69ffb0b3417186f08ea33c4c382887d08721d427fdc4451fe72e546174c6ba5c634223bbc777159921f6384846710fa11b23bbc17323f22f3a324cc6b0eed041e3be85870f3e4efc7f98649020e1f827c7cf8f228519269df92ed068e4e0a083c695060203546d48d950e7e1c242a5843d020e3b4c32449b38e0a3c4c3a8c43b0da91cfe34a8da9251a1c22333c66711a9198e1d48c6b1e650e9e976838d277e1cfc3a8879f0b0e05e4348857712ee1ddc7d784fb202226cc21d8663074e1552683cd07056d3f863a393be9fbf00848ae476181da1d82346c6830d193f66166847c9fa70e7c5c64fada2d621c27bdcc011ef62ffa487c39d121d3de665b8f6981c6) (ReplayFast.packedGroup 6 0x2b4a1a43d386fa0f161e9869107890f4e5f5800518310f165f581a38aee058c8468183228a1c645b1882320ae0f34417854f22f611ba02cc0bf035a20bc4359370800b14440b1857f0aca12dc8468183228a1db41cd8c0f16c6208441187fb11060f0c2e783d310be3e7c417835b284a079c0d8906f0e1601642f881a503461f6400290cd0d6a0f12272c183228a2d8c7ee8823089a49720cbcb33024626c435b819706fa18620cbc0730aca3a744608ec5127a173c417816311863f6c7c488bf1f3e142c3cc89591d8206b422881a500660e7ca3c84e50faa0a240cb8d53022e52e447346b782461adc5a649b18d6e26c25c6c81f08d529d61768b8c86630cc48dc812314ea311466fc39f18550ede1db8f61126530ae0b19059077213ac66f4b4d86fa2faa53ac1231c3236924d8c37d17e526be9c0884f86fe2dca38fc39b14211ade0c18bef234e0e6c61f433194ea310c53a833102464cb46228a21135e26c417681630f6a0e7c66a83bb0e3e1ae435b886b105e3e240d68959016e02e442742f785ee30aa53aca75024638646254a7594ea048c72b8b4d06fe37025a6cb4d17e537065b981631b81395e1988123144d35f62b78d7c9c7f141c300946e8f6b15943da4e0390d214ec7f44dd3a6ca45126e0c075292a4db21a8cf5706a11ed63da90df09992d360b18511169930ae03a94a087c70df479e43318a22058c6e98e030662048c2938c2b165e0e841f14c2b988649b40eb86b118563e1c3688dc1183d0cc63cc83311faa29d45f6837d1781380e0918c451ba6048c64c8b3124da075c36894c11859374e6e98e03188638660b18cfc9c0729d461c8e9d11823e244ac86651d3a2304762882f0aca058c49e81ad079a02b4228846b1835374e0918c450246369617792dd187d35466099165184133f6177839f146e4f541dd4c5d87362fba607c1831f012c167ea8b0494eb1ac41cf879914e92fbe0b1851109e128de358839f14e9288e31d87088d331a6495644b9872e2fba0b8c2d319e1048e25c817102463174467c0211e65048e0b88c5d097228dc467891f02e20ea40c78f8f1e66325c0eb85450aa61aa480681d501ca288c6078c2905da50cc842812298c701dc24c8cc2946f28dc0b88c5d98ba20b451e9385165931760b18565036206845964a37897205c462e837b146d2e1e0c783a90efa0ce41bc4a3782c6288c51b83bf10da3f6c0ca807516dd28de17d8a37170d317625c88cf183b075c7c74761892e1d8225ccc1d02e2374c25c8b2c983b233c0b88bef02c614448ea8fdb10da0e5c1da82ed1446075ca2d91f302c614448ea8823183a303c604cec523a52c6e1cb84f08a7f0bfc29f48d38efa0ea40c787e10aa6450c58d81d4919f30240b884c518ba15940b188d31fce30ec2c888c1105e3b147c4893d188e41bc3d881ad08a2233c60e48d382e2234c5f74c0982e22cb48d48c3a96e3077c7c74b638aca41245afcf7d12792c6e09881de96330cd41bc48d3a35630ea26acd2d1c7e38621d1c03b1cae036a1a6c6d3243a3c1a191c2b526960ae20b8c4d5074605c47578395098a05cc293816309720d3423f837f06d60da41b090910a8215c41c88d5506461c643c884cd1aea22bc42e8b0715d608b419943238646003c29387710b0e226c00a9072869b05c4010915d0d52276419185270ee24fec5b88719198e42345f38a1111a62f9218bcae91632444458d417186fa0e04293876b02c605c438c834706961e441a6908d1aaa35446ba822d16b105c63b8852716e2331c0b18323001e27642628e750d7e05c43c58b5f1af22d8c1a18393003600340f680db056e1bec18b4b71a76e42425b1c323001e149c0b89073066a35e25afc6f7062f0c5c8764171867241cc006801f02e10e8e1d18eaf16be0ea40ed84c519f92d7e1d184d507062ccc0b18639098a05cc6bc838f0d260bfc3844b3382c61314296c17317590e8e1d1837d036e076c59943a38a5a0df42888c61074514b623f84d516e242d4a17915f0e8e3f846e783950d5239d41c0842b0a2230245b18b5f05e20ed44358ec50a5a2f925afcb5f16b627345ae4b6382c647547ed886d26f62d8a60ace0b1c0a0c041c94b71870214445b8851118124e5c8d388cb030621cc1df82e916b130262888c0917d52dc65f8816323aa3f6c436905d16e130260b18c0916d50e8e1c08fab098a0e8c0b18b1f18134754835905c8b6b16c42da4b6d9f9a45724aec86920b923ce1748b6c8c1b2c7c5828b2102ce23ca26ac60d12ba13140b184d503b220641d593bc91af47547ed886d20b5135623f81630a2213545f691d51fb62884436943e88ff0ea423f44d5a372058c288856511ae0e542788c09248621ac436882f1fb641bc5f884d517ca42cc98f8194981314440b184f11421235e293877111ad2d368ea906b26d92576306895d02c6077c262881892bb25740ef8b33875631846dd495d83be3e3c0b185110aca2ccc4ae84d311863f6c8ea940f14212cce5f68183234e30e230ccc3d23562fc2306c6190c1a075c26281631a9a05cc1a28db88b6b16d436749a38d36413a306c60d0c31267e07b93c892f70e5ca0b93d509a91836306851102c625ec26988c311963f6c43991d517da267c5f890b5072a3e324cfc56509a62304762893d079a058c28888c31fb647544178f8920de)) (q (ReplayFast.packedGroup 6 0xd6c83488df035a41bc3978721032a0c440298215034a02f49b187b08b271244a2b451382c225ea219c4a70cde164c1f2d38d20de0f3479243319dba2fb2136c043000a305c496877103e209b41d484d3118223147c488f1186a30c433784a705de1ec42cb86f084db3b745f441f1800a30ba021c8ef008505e6010915d0a464fec39c89a91f5d01fe8b780211e661dc47dd87df0a4612f42c48795245a3e941c181a72925010e2228005008601fc0bc826d03e21d1484194070a46242c82b905502ae153c4bf900913b62714056855f0a2645f40d6426d888a24e418b8b95139101fe222807f03e20cc422281f1187e157c26988c104da17c49fb426d82ae28341c88573121620bc7c48433035a41bc38c80ad18963aa49f487b107ca0834136925f173d0cc6a4e874d02ae3f141be861906611a2661f845988b218664638bf28c1718dc9d14331980a31541cb851b09e101fe7fd890b0a4612f4458847f0ee21624198802127f63cf4757915d213a1ce40e286c11f5e01fc9f043318a4622c43b8949d0e9a1e541a4834506721d64839894103da37bc2428e250dfa0a047364043800a010c7fd908302ae0c5c61f84d30a2e230c4658fdb10e60cc44d78c44862f420c3a285770f3e268c85787c680870014222804303e2142c61f84d311820df418b85f18e321436219845982c22f1a219ce0918950c5e1be85230eea162425e818f0a0e15cc7e2922d0f2a004c0d385f7062e0ffa03fc5731216366429184bd1eaa0f6c9b5916f0b7a01fc8784043888a17c46cc850d0042010c2af84d3118220bc219819f0362058476e8f33176110ce01085730a4612f42c490290aaa10cc79984d311863f6c46088bf10aa145c22c87190c160584306cedd1761182e8ea8e0917e1116628b85731f8e3f140ab91d517c62f9c44a8bec808711142f88d990a1a00842b9852308b206a40d3922d1e660e44291804308b635e2021c551072215cc0ab941b09a22fac0219491247e183423782e5175e1a2493a4459888a17c46cc850d00423ccc22285f11b32143422c8bad08b705845df44598b1211142f88573097a366428680210aaa10ec21e86610722242c291877102ae45bc5f584590e7213442de936b0c1a0b945c18baf01aa0acc0fe90e70a0e17f48ae44598ae612f42aa86611d523f1422c845b0c1a0b9415c8bae8a1b148c25e8771293a1d340ab8fc50a1a067c0d486ab0c32157c269860b11811aae25e8589031e0ea49ec8b872066086471f450d82ae1dc428686190a2e134c46188cb1fb621cc8ea8fc317d918660ab8beb0c1a0e045c1450d8b12063c1d48b8703aa03dc286460d91ae146c60545f1800a3fca285c005088a07c461f851709a6230c7ed833102ae0584a4e8bc6866347545f943178b1203dc41493c90bfa4fe20f8cb9518bd065e6d490b71eb9048e252881a81af33f45f6400599be048c62481230662035c0cb84c502c6334c00291b903b620641d741a3947a25720cbc1972372068c61f41978a162cc2037cea31ec64dea002c51102c60cc406b84c500de2764002837d06fe05cc18b8b1316762bcc8888b371b5618dc0cb81d90e3213348ed88af03e21fec4af8195060208e411a8d66862f276428891af0f6a2c2c57387192222065c5844005866201bc4ec851101ae17c438c8197062e0e043068005164118368d78b048be342343da8b2080df144406b806f06fa3ee43fb406f81ae14b40378c5d07021832296cb491faa2c7a285cca7189501be74e88cb10e6230c7ed88c11f123b14417856518ba52bc590896112c62ba43558163127a0efc0d68451051201ba18bcc5d062d00160028b3a87a70f4c4ff44e5872e2fca265cd3d056d0f4e1748fd2878b0e6c8208e0307750cce1cf8fb485ef0bb41738a0681af035c8dc80d7198e0bdc0b184c506fa14b217bc33102460ccc1e28719032e048c198833302c6276426282f70a590f1684684cd1152245c4688bf0866727641e28719032e058c1998c20878b42345f942f78702058c1e282f707a602e40d688311fb622a48e991bf16b50f4e509911113f90bde5ae82f714290f167ea9145073600147ed8b79146221b49be4333866602e40d688311fb622a48a291d317ed0cce50c8c0f1459065e0b185270aca18dc3ca8501291e109c03583cd16be065206bc3310246065c66f80d70347068c199851102c60f1438c84cd115e3b143fd88c11842354492486370a5230b40ca806b1f150f163ba816320fe3542199c1a302c61594222837d0d22142c1c7827706661c642668ec7115e1fec26589bf137606b40ca806f02322dcc5018a2686671a443ba837f20fe058c2b28b73182601e40ca8823105e3b140d6893d015a0f3423541a38346058c5f984e51841068e34881a317e5035e0b18c3f078a0f4c06b86190e321334457887310ba1fec5df839f066606541da82350be118661e2877520fe0dfc60c8c0b22222daa06bc3d3098a05cc1e281630aca1114285838f04ee035c38c84cd115e1fec26589a7135601bc2f8c37f16d5035e13b850b0d2215dc222818f0eea058c3d586d70aca415c83f854f0aa617c441888a9099a24f41e685cf1b5211bc0ef82ab054a035c6a581cd1a863524895867f191a239411a8847254117c682b854f035a02b4804450b8d22058c7ce87c50a9e1c642669009115e) (ReplayFast.packedGroup 6 0x5849cb88a71182232c035882f10e606b40f883be874b047c1d243b3891a43ca1d2cb0f0a1a2d2a1bbcbdb0a6231a20dcc37d0327018c02181a703263ea408f852e8327010c03181a7023e064c0dc916d27b9064e2968b4a823f047c45887710b0e148c25e874d06fa1e5482a862b04da005400f819311361b141d5946684db3f349bb41a78086069c08f41bd85de4ec20d3c063008606f40d341f1815a4eea0ded20106fa2cbc3a685230be21d342918b17118e055c7e48b24834f069c68d8c3883733d9c60141a780862ca2031c04300c6047e0ed8f3c820312ec0dc882f09c63e1207fd21517a902f659f8f6717f9018e021800506fa2fa46178063172a157c2bd90310ee24ddc3cb8b271d4620ec51e8843105e22fc0d9940b21821374223853c80c7018c7bd8b1c80c7472c0de8b448087018c8dc80632192001461a80050086287403180bd01fe0df408040ff81fe04061c88173177a35e207fc9d9182e02e407f891f184603ac1768381023e2da207fcc371faa2fa205ec00500862874031852706ee15ac22b8c3080c7010c00280bd01fe3ee40f887ab13961f3c2c481df185e12f429185750e8a420c9168a0d22de004c0d3814b243607341d681010eea141c1fd8063138e25fa0f8cb4d143e30bc0c1908302ae0e6c0f882fb116a3f441de8c0b0a7621aca03882f205630620f8d08313520ecc61c40ff817a010c0f883a504da03fc1cf8bc529464fc21d2c26d037a0df407f8bf084db09b41bf83d3144909b65c28a170e3e51d20f8c3a5017905b60b0845881ff0e7c53a40bd8086001405e816d03e209b40ef807f21064a3c02583cd078e1d142ba8523097a16241f18775031e0df4283922d22de506c07f81cd1842018ca23890b27c90f8e03f850b210509b603f8a2683e301fc61f416d986e42d41d48be903e22e540b689a504d907c60ef90b5072a28741768777148236c43a38c4f1cea183a07fc0b91d2a3224460853910ce3a5a05ec04303e202f407f847f144e077c30e83e30d122feca53861888ff010c0f880bd01fe289c30e847e8a17055c30c447f86b2142c61040ff83e230fc05ec043017a077c5b88edd01fe28443b885231e7a1d3473a879505da36c437d86fd0792370ca3684af132903fe5f682ef14222fb42af91cc817b010c05e8b7117d502f623f80ff06b226b40c182ed072e0ed405e886d0e9a3f6c73a9005181503fe23f8043133230f461c80050ad6115c4d589a718320efc07f886b1c36302a23fc043143d07c60028c37000a07c476e847f17d1187605c85690a463a5466c88c102ae20bc4338f89212e14e429d8e97079a136438c874d0f5e05845f0457985da1aba22bc0b908ae20ca021ccc700850f9624d8e4a808700141f2804282f31dd429184bd02f10f967dc83e48a27151c0cf907687cb0f941d2908302ae13821d2c513187a0e7c1d2445ba11624721d2c79908b60e92289c37d187a3f545f5450d82c213861cf8459a04a0e92219cfc906921d621f2cc2f09a6232c43983b90f9e3e9a1d2cf95077213ac270906c8673129c1d240a982c251c2021ccc7000a02a419c804287670d1430e4339987e30dc19c845909a6232c43983bf05d2213a19cd08302ae0df430c417986f20dfc76540438152010c0028179186e148c3448775187e30841bf83b30e3212f40c785891c7e141c1f78fa9072a0de4917854703aa039407b83388767134c28688c082f302a40bc837d09ca3ea219cc4d3117e232c42a887321aa411c5bd4179987e02a6021800502f202a2188d42f22be1aa44c48bcd0e8627345e5426da85e457c35489a10e863d3a0bcd0b5075201fc5f48c1702f222c476e942f22be1aa485a8395139231641dc874310d252ac627407f8f3e15d43a29083251e1f1c1e3834500fd05e685a83a9182e2fa4617816d9a7630c205ec52327f61d240bc40a98ee2010c2c48005017a11fc458816d00420e447578f3d22ba427463f81c5038e07043608d350152148c9fd83b30e721d247058faf03da0b5471240a9872231fc2bc8555088602a40088e25044a0b54705416d916211fc3b8826d097a148c3a683811cea1e543b5862b02da15148ae909d0fc21af437b86fb072a0c441f2802909b20d141a483392412388483943e58f2a18ac2c489c307d249fc0038143038a226a198cc2522ce302a188cfa916ee0cc41748c1484db11fc5f48edd185d02f6021877104da148c1888021017a0ea4a0a86a907ca10cc2c484bd031e141c1f784d3117e21548a884371886134c460882f031e2f0461388df01ee456a219c43718350f9660c818f187230f43378bbf05de0efc377886b03aa20bc0cf88de817b010c13683110a4602f2198cbf904222dda05ec92d07ca02f4269851706622304355882f10ce3e2421940bd817a30f45f58513177d10ce339843287cb30645f284d311863f6c3408bb886230df43a6852306220f942f883310d5734ec5f845f189a623047c48867105e145c219833087cb3b745f24311983230e461e874d0a4624b45f583e501ee25eca0b815710d63f1c41788671f12150c18890f926610f9661e874d0a4624b42f8886b07020f922f8c82f10ce3e241888597892230921f2d38116d50c4633783e50f6102f65f68bd718ce274c4e88183072e05841dc84f110d221ac43684e110be20bc7c48e091fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x14320b4c51b0ae200148648043093e419c45787fb02ce05a48119437033e02b429689f716622cac8069237032a2be4591817b212201ac03c877d020e13bc575836b27f914b6193852d1fce0e1a296d0bb144d146e00290c90086127c0b3872b064e05cc8fd4169800a4324021850d02d200148648043093e143c2b29067204650dc45788a90a7602e43fd891718424c3460f8b2523923f9c5f24169800a432402181690a1b1d9c887849e82d315bc00283272192010c24f850f0aca059c395906724b605a4457830f0ff614341c3851b201a0c5a28dc1090a333f9c038450d864e05cc3ad83911ad90406080883e8a170ee47708e9e89cf010c1c344e38606288a270c5a70c3d137e2e08dfa89bb00b445144bb812a165219ec28b067912e6831800486df13f41b7447f846650ea23bd03f0009115e0158da0888f11446eb4437824e1842215c3412631101e809800487e7159449e43e3805a1cd21e9c5c712690f167bb800480871e0402143c18d821af4362800f0b790ece8af86bd0d8250bc0078f6c8633139c18c43af868a2e621d2c5a70be90dde3d58af086d7161ca27433b8f220cea1aec51d07810cf604a833c86a70e7c61f434f85f652f219cc5eb11710cce7aa83531f8901567cd85350ece0e6c3eb83bd030615fc28e903d12661ae4165942510ca217c7a5880712021fd402a93011d3e101c2e183f2863b0bb45134317a3fa304a188c39f1895040644e810085e33ccc1c3426d86f62baa0e1d385165d06f61ae8a668373185428c93808347001439381c302c214ec7048de11206446a090c0eb0241064e35d8927126502fe1a2834717bd001602180bf000a30ca090c6bb073e0bb419983b719aa21a42738537217902fe86480be820310d41d940ff8586389205fc0ff017e3ee4080411f8efa3fac36086bd0f3e492c1a7900f1f5e409c18e93d681ff047c09080ff017e010c7f383a909a6064c01094150d521b1462384d3119621cc460882f117e21540218bc3185246dc46f84e91f520efc29c8fd88327010c4658873208e0dec5b7418588ee4922090c0bf1f52010c25c411f817e134c45f8a3d270a010c59641018086312207fc0bf008610dc62040e9871a3a8481640bf808630ea05ec771023e1d3439c80e880c74d743d64043800a010c03180bd017d03a63b8802126c102f629390c9237202f408080e901fe0df42868b0c81d3040429390c9017a46e41cf80e9034245b448a8bff02c21db45e9818507022dfa080d0c9020204841bf819317020e7441c93848327149c86490910a8a04843ba81010a8202f44ec8c170b06247c8ae87e10d520df41ca836b0a0e0fbc8f79421107e2f3444e843510c5048608090c92372064c6328c010242221c1c08bd48327149c41390908243405460081a31701040629390910a8a27648648c17237225b44b58b43168a1dc448f915d0fc22cf435486bd0d820e5421a81010e762c340b0805915fa064c4358121076a0dfc1748aec83271c644ec8c17105e1ecc0d68665017228741808f3a82432c744358823113221841da8f5920d2137c164847c82031dc43ca90730c560d8413640ff87420df48b6942117a503a658e8fd51685035e1288e40817f018c864800500862c9c68d8c30817b155c848406f8ee2149c945899c80c7010c03180bd00de148c2ba874521064a3c7f79055078e012c05f877506fa047c83f9177158502fe0ed9337075d01be03180bd0086001459380bf00de03fc5ca855f216a50bc1ca800f28420c4205fc06f179e2cfc0d080bf18be0e840d081612842477c06b85690a360b9460b868b189d02fea1780bf18b2228442180e8817f27243d589cb22be50bc3a189390d5231640908c4e80df0df46e78381085601bc5ca9337017e06849d7882d147a4c4205fcb95017e157c58e8aed05e20f145a2406f967e2ff45be839900dd02f60318043000a064c05e8101037206f20f8ced30e5906e60dc908302ae46c20dcd0830372055c0f884e1169d07c626988cb10e64e041bf8aea837b04040c981bd034206e49a883a48373420c8b781b8837b420c0ab8b4712e206e467e8b4a8373420c947804b078e1d142ba8523097a161c8af879f283a0c5c08291490d0e462c66d933b1db104060c98c2f164e040407fd4af01fd04060d0855f216a0e547f240d790823ffa05ec04300c600140c980bd01ae069c8418157037214bc08041b9834e420c0ab8b3128e22c5a06bc1a72106055c0dc93dd1ece035a0dccb1f28e22d2a0d3d28f078e420c3a285750a461dc48af879f283a271c3ca86511eea3eec6cd916f0b7902f60d381f10179069e85a8395037206f40d081a6837b2e542af8b41094e3eb41dc41b9a16a0e5462d8b3f17fa06840de419386fa06e40c99201162e420c0ab88c6832706e40c981f183e2500483e41f1972a157c58e8b4106722d120c9c79f032642d41ca81b90abe2e541c0907d16822bb42538fad210106e61be81b916524d541c081a102fe2e0c80d41b98f3e30bc0c9d083068a400a031c04300c6064c1be81dd1e79069e2af81a7121e2fb20d3c39920f9047e29187490c561e52031c0430372018c0d3811f03e248041bb83a123de20f47ed916d17b20584a1093cf032a24b428d806b0c16314a1d2c17f1ec90dde1ce837683e3047c0ed83a51f72157c58a8b510a2e) (q (ReplayFast.packedGroup 6 0x8561938e39066a0d0c71a8ddd108a0c520f3d3cd1c85066e38c87550e821ebc3cb8b29226226a41e04177802e2efc00b81a31879020e0fd82ff04c901ce02187190ea601cc24f40558106139c02a80a90f3e0e3413b8005008605dc2af84d306be230446188cb17da3b1443982ef077a0e544c689910336127c8d383c502c61c74394908907e605f40c087191ea2328c30386090c263aac035802d16b22f940de81fb0a364b4417e8d4f04ca49bc919419b97da1e7c1c68753205a3aac33286970d0e2f945c8819a837b129c177800509a6232c43983bd118a23c428e89050af206947fe86692199066e2538e070fc905de04184e700aa005c5f580a9002e0014021839718720bbca0b8dd310da127c4488575269206f42908c0a81531e7c1c680431bbe400c38c83c5093d015604184e7000a01541af8bf30ece0e7c984934512f211dc5f686a90c0e0b94349870280ab020c273801717d60e34002801700860e5c61f930902ee015461c8a1f093e1a4c180902d0f2e1e8c7e8920905d207ec5b5408383ce134c4658873000a0efc1728fa9072a142c10a88c31fb622444608f89105e22fc42a855f0152147417682cf059a0bbc5f684cd03f631845f88993131e12fc041819b0eb22f949068be70d8a03dc699419b8086101c24f81fb000a066c1a283470a3215143cb85530f4e3f1c3d884f70cca0754a1c82b70252073a28cd28723ea144a0cdc265066a0d1c7d28518810701ac041807d03363b340bd90ca8a33181c2bd87632601133626681e68a1708540f3835f872e134c4618fdb000a1fd4035851d1122427c30381830ed222fc42f804308ee0d7c172820f1d4a0e2210ac1e71dba2ec40d18bf083cf005c5f58535002e001428c8c3d03f6060c3b4851d20020e5c434886d0a1613c442f88911fb61c64391871b02ae079c1af835b26021fd41078215061e051c303806b06ae216413282fd05fe0a9c4d58c3903be199c6e3451983061da4800839710d2217c28c835e8a6b005c29a8bb30346300a29ac017000a14745df816116350c663548706815302a47d48319073e2fca272ce6f0f2634d218ccfa9170a1392054c017000a165400b800523a202a41938c3f0afe0e7c7ea905f1f2651c428589d513ae21a443685350f3a1e6c0ac885f06ba224418c85c3260102a60548fa90be217d41cf8c068beb00149949477176917c676e80a9802e00140548595980a408460140a9802e16545ec80a918d1165600b81a31faa2f6a2bdd2ff0c5e0f043f34565873e2cc2298c39705ce2bda287c50f0a62302c60489028a6738dc1948de28a63302c5c98b6a8a5f005c594442d885a00120ddc4d3119621cc7da41b584ee001400b839f143e06d40dd43b785ce0eda28dc397142114661088b6a899b134c46588732002059c5ac44bfa002284223dc2e91b610fb6004853086a3005c5cb42f7802e30fa134cfc91df9084e17682e91401061e34887028247084c091416986024e820b3c2e90971048e0c3835e802f010c86480171932127a036c2e71c81016651a8d7c802f146c0028059002e09a459581690ae240340218d89219201b40b183c50e323edc0918d81068a05ca091c6131645005e09181d702d2016417b879f1e66005c002816702d215c476d926d03ae47cc1a890c9008601b41f683890892324c17e8f5a87db2fb46068c0f18350d465e08bbb17721fe45db42f78246075c93681690ae23b6c864804300b201b425b800505ee31146098c2d0c2615f424b83f11c264d9c5f94317a6ea20ac3e14059a192010c0918169093e42fc27b84f5217615c43d582690f3e1f841ca831711ea257c9bc810702c60164592431782ce2c1a134c12302d242ec598412382460c5c8648043093e05a43cf8167000a27dc50481631e66284484691450e32208c7db882f071a06b450d93bf04d2288218bc31705da4324021849f02d21e7c2b887ab02ce0d441e287191f6e1f0c1c6898b12be02dc67f834507da12fa1a8c98501690c5e0b48519123e05a485885710f56059c002831711ea257c1798351076a0e5480384f5217d0d460b487ab2192010c24f886b105e058c1a8431797622edc23d8bba85ef059c5e341238246289c17b81690f56257c8648043093e02dc2664123944e059c8648043093e2f1c18b852f02d215c42998c2102464034609453382d20e348648043093e1a6c3e28719078913360b194be862f05a48648043093e42c46ef8719144e058c26688af0ff60c5a1e2c565078a0012297c2ef05da28ea02ac055000905a60b4851b873e43240218c2b093d01568a288211fb63e7c436805482d305a464c857b0a6614bc28d8c1d165d14ce297857b0a362cbc28d853317e2146c0b487fd188514ce0eb80430b3a166c27a84f70a8a151c299452f8a3614bc512457b8a36312a2b4c6950e7e0354683453d85de2caa29bc2ef162114c621e91628a5f05a428d82ed136e02d2296c3971ba50f160b183c48a37101c0b4450d9cfa3e0c741440d8d1a119a1b5c76906d50f167bf84eb22810dae8308788816b00140b185650a1e424c1df84eb02fa0604435886d228220bc7628fdb21121ca40d683f3032a103405a4169a19205a20b3d0c902ce0f140b4c043093d059e00290c900860dac0b486d700da059c833910f115e13ac3fd923700090dae00290c90086) (ReplayFast.packedGroup 6 0xe7c0d840a985ce0e7c581408180aa0d42039c17702da139c00b8fe71651015605c84d3117e28f49c280b909a6231447888c11d8a02d40c5800500e6157c1c6808100aa010c072879f0efa02a4755816108ee04ec1ca86650fce259c4b28b2b164a40b43548fed094e19b4379849f1d3218248d38163078a1c741f9888502fa06047a8802d0ffe06f403d416181ca02d40c580a9010214f209dc18b016a0e3405c80730f3e3aac05480550efa134c46288f1010211dc1ca87e716562c94354868e81cb02d4040805501ca0dec1748aea81cb02e4040856508ed02e605c839d0172001400b808103b60bac0bf81a1016a015480d837b042502e6040852e816b02d426988bf147a4e1405c8081160d02e605a84d3119621cc460882f0abe0154072877d03161e7c00b808103b6001402191b7223a48547d48161059a0efc0bd849f072a3d440d6819f05ca4f642ba806b022e02b42c280b902860bbc4fd40b5802e02040ed8005016a2c3c9b481ae816b0154072877d002e02040ed818b000a14740218161016a0bac4ba897101722d1c17781b9077e361c84a8aef10d621b4035817b09d60bf44178891221e3fe46a481ad093e2cd45068ba5015a4c8409d40b9823e334205ac081000a147405a839d279d02d60b080050a3a005c021896f13f2243417683bf1b0e425405a886b00ee446c24f882f166a1c640d68fc501722ce20d7c2eb14150396002816d002e02040ed80e505d603a67dc8b3081cb05b4074816d0102039483e81bb13e903a626988cb10e62304417855f010248540b083bf1ea206b408b89f681cb0e741cf8b14810302041778055035e080c040837b11e5020625c8055040606bc00b808106f62e0a040c04300aa005c0d782f7192e063c1d4877d27b2062c3cf82cf0406345c1c680050a3a03a424f83c50e323aac61c89ad183202046128491086a0c4426b914301ca0752188c6a90cca1bb430a831481cb03940948131243a4c9441a40e980aa005c0d782f7192e1aa40c783a90efa4f640c5879f059e080c68b838d0b121d4c75589ad18320c4404080e911da17f442a8f1b06610c463cf838d205a19943a98eab0d5230e44d68c190de202042cb42f7800a005c0d78c39261230fa167c0550406005c0d781df133240ec6d842cd89a62304417855f1fe106be0c5869300aa063c0028203071a0b3426988c300e6224426b82f70ece4c0430381af06020b3c1ca81cf03aa03bc09487030da60ae2167c00509a6230c44887672602181c16788be835f001416684d31186224417b87672602062c101838d0d2601cc26b88c1105e22fc7cf855f00aa063c00b804303be073c1ca84770fa60b9429d8797205a127c0b181af1ea202b408b823b08f227fa17bc18b04060e3434982cd000a01cc26b84d3119621cc46180551a2e3f9c0c78043138226f417b830106f62dcc81e8395039e075407781290572487413a87030b5e197c30380e92112127a17bc01703be0c740e7839508ed0b360c5805504063f9c00b83530d26001428e82f7059a0c0418a82e9207a3b944348607059f3e7c8e2948a859b005c4d589a7000a1d9c0c5838d0d261eac13b851d0086077c50f82ed20160ef47728ee3184a21a438c8f9f0fa6522c3cb879b0d521f3481687cb1d5636bc24f854318320bfc0b191730a1d080e0c580551fce063c1018fb903630c447d4839509a6232c43983bf118220bc45f88550abe2f1c8db8161059e0b3427481b1033e14e40ea847d01ee30b2188c4d3119621cc18e83be840701540c58fe702db005c1a98c3f002e05b45df418b8622080c0c584d3119621cc7e18c428623010c00b82030316134c4658873000a015499483bf0622076c201853706f60bbc1748376862301540c7800503163ea41ca84d3119621cc1df82e50086101c24f8017040623047c4855f06220d0c3be87e50fc23e3c2a287970a9e154c0ef8f730f62075438c8665243a04a4a398319056d0d0e002818b09a6232c43983bf040622fc7cf8fa105de3112188c00509a6232c43983bf26524e7a101c3110316134c45f8a3d0406070a18cc46d22990c460c580550632080c136c005002e076c201816704d9080e18c831100aa005c101431983163ea41ca805516c20c460c5834309a6230c4488005085a1d9c9808607062211dc9a282e5063110b6625834383160d0c002932900aa2f1c0b3837b16e50d0e00284d3119621cc1df82e5118622444608f89117e3e7c3b3842d0c0e4c020c5c017187a062c02a834306bf005c61c856b002e0bbc68d83bf165221ac1d4818f1e663e3c7c485450f2e153c2a981df0f620754332866f025211b460c43438316001400b834318d24c246334343800a005c0f342038efa325c1d4818f1e66234c7c786c527b2154c0ef800f0c920754094820301de4d3210ac18f07521df458c418b802e062c0028c3d03cf408461f418b8086005c0c5849f080e30f20c5c017187a001400b818b03b6100c594418b83ce0e542b584bd00aa1df4002801702ee4af40db818f135226b49e683bf10d621b44178f8911223f6c0cd837b16d64134605852107f2144c71f914303aa2e1c0ef80ef0315079e2b5801700aa05dc1dc886910d628f47c491ef03362ca4002801700aa05dc1ac82770752234c0f38723279a38e41a28d6302be085218ac37b16d5))) (q (q (ReplayFast.packedGroup 6 0x7ac3b2889f136900be04b864f1af219e40178ef8800732fc01384011bde0a2c2898e41022e08d42088849101e200c060800300f5144e7348def0516173465f802718fe320c08c844f0762032c737880d108e3a4411389830456176437d88eb0be6382c1b7878f1da5143e7208d091cd2046c28782771c1a4b5c93e8e6b0e0e0e5c88080951a69143e26b85c51cd6142e6f684e9897e3892273c5e1054632aa272c09509a5135e019811b089a464c06544d3821e0e5a266c03317ba0f5225cc401197e045c25c8e6d0bc207a401983cd1cd210c422680cb101a21ec1ea85cf1ce212fc712865724fa0a5c35286210c7626049ba9276897f0afc70582c30bf2090c7828d34897300cc1448451088e3bd406544799a12390408b80331bde32dc11a81f525a22124001885088ef0a8c0d28cbf079a1004734843108b21bf412a94870b9e1a8c7a287471ce1116608c844d254510b66f78cbf00661144223828b0b6e22044c1822b1022382c0de8f391a690c2e0198343085a203443d830b1cd61714201c40907a90c2e37b8ded061508a66f785d3006607d41e981f9044e08a47358e0b0baa4b342fc864506c61e448ec40b5812e046c1cb8e6b080602d2216c11b0686032a203c241256d100e2f9825b106d0fce68480271c82045c6f78cb7046a174c92680ca87af000c4cd43c58c9e38921b5c36b094e4c5a1cbc409072d0ec60658ef728bd0e5e22685c525450dde08c844f06ee28a4180830317422dd414582831bde389477e84711cce382c2e5823304224a8c7358bf50126521c1be8c7486ef113c08c86d7004e103c2058e6b1cce1bec77e8e6f1bde193414585cd1ae5069604b8095034a38921b5ca2f095a28a21afc40f081639ac0148e6686b70b0c1a9cd35025236e21a8c1391b710d0e227844d1cda531473343318dfa39aa18ec1331b710c662398ac4862b113c3748ab886230b74737430f956a03b4523430b816a389217bc2f7089a39b46708e6685ef113c73442cf82e6512a166ccbf1bde260c11585d51fea382a112c9df00ee295a0d9c44f0365084e7128253048e0aec705924504070b5469a41bd812a042c06041b3823227a20d2d29d1a69066e4e78db881af035c0d98a9d037a066c7208db9034a071c73081b5035e325c90e82c11c4906960cd8e411a6a080c4f28111021a0692101cd35033639046cf8ebd1cd202e4168892f1cde0b0c16482e905ce389470589df13c2197436985ff0a7e1b5400886630449066e6dc819b038e39840da81af123e3ccc64b85450df640347348e6b250232fc20789e71552124c553419b9a6a084c0cd808f197e080c65f826d822639a2109cd351d7a27940758a9883370bfc0cd420393ce01e44ef41e781b6027407f41c38596382a0d9c0d7153a06cc0dec1d71b7106ee552839b150906ce0d98a9e8373382c1708e6e836b0e7c55241b393ca2a5c2558e688363512473541af872e2a120d6c5712645069665f949b1a11057e358815e8347089c12f825d04a209147358cbf1bde382c2e392a1242e3312091c6bb1cdd035e0918a43153a035c48f8a9902fe0e7494b41a1858a38920cdc0df1436342205cc11b022a047405c418b9cde34d40b6c2dd1c49039e07380ed13d5048e09185dd0ae240340b690c92686399c06b8181948e29141e78a4a82fb290c0bdc82502ef2a945508a9528d614ec2c0416d8ae240348dc85711b1239ac54f8aa10c262a520b3ca4f14a2184c522416385ba34d20b0c3cf1529057e56f86b31595056695c8e0a82770afc16182c509c9035e41280d68247290c54b8a9f02fe2a8c08fc66f0ace0e747eb40e98e4a2a6a072c2491c15035e1d88e60817334d46b08d08816b0b1473740b1804a36da057c2770615022601d8088815309dc6f18cff016a33ca040c2bf1ab101ce2b782a7054a429202ac2c31a69010e3a28172802f382c16482bf059634d4712921d1cdd001681c801700861e7c002877d015e453c7d44043815e134c4658873077e0b9c0578055000a0204039826d1739005e05784d3119621cc04080551f5202a41df4005800a134c4658873010201547d48531077d001605c808100aa001428e801700862bfc4b78973163e0b9c3b48183072e4004278852d06d621a44358157093e1c6442f882f02460d6c0588b490aea0f5c7e340b182be05642b5814710ae1fc405881a5036502e604080af257e3ea2057c52f010301cc04084d3119621cca56805509a6232c43990011712059c671408180e6020405c80af01ae02bc7f380b881af005c00282e7077e21b47ed889110d63e240398043187a15ac203835f0cea127c0cd8c191f8a0dec605904d16d502be00b8beb00aa001404082e7077e21b4448886910be0c9c28e80430ed2060c1cb8bef09e222b484f835b02ae1c642e1830f0e16035c3d58733015e23da06bc39306ae035c1c440b98102001400b8353077221b444888691f3e14740218c3f03ce1d9c1db81b5291630ac22c9199187a3094354849f02ae1c6407b848b0aea13cc7e340b5833a0a2c728407380e602d405c84d3119621cc02a80e5295a2bd2072c073016a02e426988cb10e622fc51e8005008646dc88e8fa903460efc0bd849f072a0e1c3be93d9038625a408f853c8173008402182f0816b01cc07480b91f5218340c780b4817346dc7d4817b016b) (ReplayFast.packedGroup 6 0x14da0f9cd351cd2000c06b86fd1f7a39bc75b8473156a129c56241ef8006014415480df1cd232fc06b835f154e129c55686fd0606260c52b409b80564aec22b4051997e000c06b8e4100a2026c6848e6903ce07bc21883c722aa14847c5842f07ee07cc0d980db0cae33d20f9c0030bc207a406b858b052e38941628e6f0276194436786d51b72198c0ed41ef997e014404d8d09000639040f7813f03e607dca068cf483ef39a4720800303e63ef473786e3197e014404d8d0903ce12e453893b91ccd07ce65f80510136342473481e71c82000c2f081e904ee0a5c25c8e251cce0f1c8aa82c51cde1bdc2f992910e7a3a820f7ce6903ce390408b80030bc207a406b89e91262113424784a71cce27ac4f69155009a107c21f863b0dee4fb4999820922e61d0414b854308820ebc7e341e79dfa399c226840b154d06ce2f081e91e4e1a9206dca6d091e29ba04dce4100a249ec7128003055e0114767805480a3390465f8c7f190637bc11a809b0212036c2008e6900a2342465b847907ae399c42483d325364a9c73585d1064e107c20c8e7111fa512c1b2850706ce5102028ccbf0136036c2008def1c8201447358431008e06cc13b90c5090906ce11a802b0366115a028ce410006035c7b484011bde08d40158c7f190611fc1b780511cce0f1c0d992a103e617441938e7111fa512c0f7871106761e443148ea10d3906ce424880306a50146084805081b7026c0848cbf1c8237bc11a8e6901b6342465b813f036639ac20783d307ae21220d9ccb71a1204247208def046a00ac06b81b3154e295c1eb8a6b094e1e0c4248aad01ee07cc8f48639148a2ac49878aae8367000c2ea8109046a00ac06b84a1092a12b4205894f12a229640658a6d156a2ae4733880d0d0a1a4c07b86230c723ec4423919d157a291c55d8d7903ee2afc2ae892281b739a465f8e411bde08d4001835f14ae036c13280e30a69036e7348cbf06be035c55384a7155a390400186f71cde3da4001829d14d5026e65f8e411bde08d406b809b1a1232dc08b89e913be036c2008e6907ae129c42489ed07a618ec73540db81ae27a44f384a11cd1026e6f78e41197e000c06b80df04ee026c73480b913d2123c25389eb13da0fd423f85b28137390465f8e6901720d7c4f3400381b6000c1a88e6d01363424734844f000606cc4f4810f1a6a016c67b41b38006036c1a8809b1cda3424734844f1bde0a2c53682bb01ae27a4257810f096612745538d3515722ad4051843f04e9000e736809b1a1239a422780db197e06cc0f38003042639ac21886e515720c0c1808ef2842732fc0f38003080239a404d8d09023239b40d98027089e036c12a82131cce3bcc13b828d0196389413588088427172c22c80951a6a04c46dc41e79cda026c6848e69089e036c06b8377154e12b455c400381b6026c6848e6d0802000c2168e6681b7026c6848e6d1c820a24734844f062a29b43828f1305720af406d8d11243a314206ec2c91a69036e04d8d091cda39041448e69089e29b415e83150e12176c38280db021232fc09f80271116032c705880d045e21ec52c83e303fa18ec1f48e6681b7390404d8d091cda39a405c844f13d1027e0308da2813739b406b809b013e04ac09a8e691a6a32fc06d927b054224947128e6b081e0b54705823d1de6399c218844b154d036e65f8def01ba09dc1408e25013a3bac0708e6f008e1374733409f813639b406b80df051e0a847128def03ce491401d821301b60e8c04f8e69043e0c74735822d02b20c4218ece6901ae49fc20e8e67090e112c55a849d13d1087e4ef84a914b1079e06f82a104ee0374734409b81360c7404d92451a6a00ec0f38e408137390410f927b008a38941ad809a8abf222c29e409b8136036a10fccbf1c8239b46f7802b046a0a1c208884910fe200c2af8e41043e10041a9cc4d06a5157e65f8e6d1c8237bc14382350822212443f80df056a027406d80471cce0f8c7344311862234d229ec2bf1c15026e04d805486df1754734847f0d42452432a8e6f22e61b8c1b74051846a4b4402883528a6f05b473745359c4a04ec160853186d2398223fc2350dee18ec7378b53053b0a740d043c5a81a34d21b5c36b095228aa1b8c6e51cd10dbe5d3848f1751087e7208e6d1cd20d7c1f18c4d1cce34d40148db91cd61c24094898683471b6495740dd9bde32fc63f8c830a62399c02380dd044e260c1158029083e106470589430bf20dbc78d8371043d037602385cd197e00ac20888491096200c47488b701ba0f142d385d91cd6103c372847f00f6382c02781a304410f160238cbf227e3c2c200852100f6013c02880531a6a382c79c8f8b1b25037608484a9096603741e286788a6337bc2e68cbf005631fc641840b08960f8c2db887f044e260c11588e71092382ca2f81f90bf239bc1b786fb25b608841b180671a324762297c2c51cde14b616182bf1a6a382c12092a88a37030425480c887af009c407880307ae03020dec027037a202c62645139a1232fc2ef83c70802146428981191cd114666f78cbf04ee09fc09e8e251cde195c94e91e51e8634d436b8e6b1306171c2f5943d2422186a289cd09034a37bc01380c1101a211c40084571cd6144c69a8f391b3a382a289c6fd23ca38946f78d09287a0b74113822b1cde382c47585f3027a)) (q (ReplayFast.packedGroup 6 0x39bc2038e0b059234d44f6812d1b7104f62e084df0762239c000880f018d026e720805f00a204f404d415b886e34d204dce6d1cde04ec3848e411cd61b9c028805f0136049c0e1803f04824cba09ec4071c160afc71282950c0504ee02f80510006176c12d8d8f027604f42f9846b251a51849a0949c827b04ec02f80511b1e096c2ed803f000631fc641870508d64a3421186430c8e0e94939949c8277390402f805125ae0a54712825b258214f202fce6d1c82000c2228def050e39a400b8e6b00be342405cc11b00623cfc1e9405f9c82005c3848e6d1cd21ba4028805f1c160b2469a8127016b0bb44f6405f9bde390400b87091cda39a4374805100064464143805f016a0ad453840b58cba4824301405f80a2017c7208e6b046e39a4374828700061114737809b0672049c200824b0115005e7208055002d026e7378e69000634d49e4831880ab3214028ce410006111465f805100aa026c13b8e69023a02e46848cf50cae02d4735823b081e03747988d3481bb009c04a943d1016030a05accbf000639040288055013609dc73480b919ea02d470582cb1cde440406e40b9823a118c48c8e67044e00b42058a5d1cd61bac2e28e27047e382a05ac5f9048650b40ce409b80aa014465f8e4100061114734811d0136342401380cb101a200405c80b51cd608ec207899b037a014c69a8e0b047e4aa205ac0511c8202d427440e19d761b3a05ac05500060144720809b01721bdc14b9101016902e67208e6f034239bc7208cbf1cd2047414b940d1a6a04fc9e484731409026e65f8e690006118c15789191cce102c04d843114d5026e1218e0b0596026c737405580a232fc7208003088a39b402a8d09004e0a2408b80cb101a204446d88e91cd211ac374804d0b3e038405c8e6b0b8208ec95840b99a120a240138003088a045c065881111d220343f688010172389473486e90b3e01342f38c7d1902181c09d8e0b00a608bc959807b0802101440f8e1304b2339c9a0949d14c104ee32e85f3048650b413a40e19cd239b4737945f09be172473585bb1ce102e6144864f097e39ac3738d22816b34d45e885f30bb642e41218ebb0c85015673680511c82015413b8dad0c0632fc734811d0006111473780b91de6089c05a8e6b0b82103c0d188dd114a12d406dd2fb1a6902e673385cb197e000c22280b91cd608ec06bd44911b24f1c0d140b9a5c202d612181c280ab39b47208e690dd2015453887050e12014405a8e4080ab390465f8e69023a39b437480510006035414a89ed1c4a1c14384805500a2157c72040b5a5c2090c705809b8c060afc7124051997e3904001844518fe320c6f7802b046a014404d8d09196e0fcc08b8e6701960f1c2ef880d108e0f4c95092a71cd6174473880b9016a39bc32882670dee17cc3db80d71c4a0afc705813b03d633a44598f6d25263b4c31f40d798fe44042d18c50816b0b1405a8e2481730c9c1e38e4101364cd4159869b016a39bc2f986990e22512c3c88f46816b0b447748d34813739046f78235005611142318e691cce174c20585b707aa09dc2428881100a31341e24051800611147208e6d1bde17341438cbf005608d42d6884b11d239a437486790c96193c9038e248007000c028809b09ce026c0018051016a34240d28def1cd202e40ad81b31cd6035c13f8e25253a34d408784d31cce177c09e8e6f1d6e11cc1a889ea81af056c73480b9080237bc04d800300a202d468481a501ae036c53680e107ea12a417b8e6713c20f7c097813d091506ce73480b9080237bc04d800300a202d468481a50dfa175493f91e51cce389413f80e082b739a405c84011bde000c028809b016a342401881a501ae31fc64182770522146c712880d108e0384733927f0082108473585c72536089c1168e0b257239bc16e8d35025e3c14a66860081c3174c22684cc8173000c028809b016a342406b94c50686399c55384ad08120cc455c40b58552056a04dc0510006035c72080e10bc200fc05a8e6b1cd202e4375809b036610042878e670836079c104808513c227a44f68cf5091e1c1c79a89ea83cf038402880031c820a5c2978e248367026c6848e69016a39ac07080511dfa0d0c7338409154d03fe1048241038502d60708e4100a2000c6f692d724fe389413b82af1cce3424734850f08020c2c05a40e19c82014400180d718fe320c6f78e690136342465b803101c2399c1e3927f0bbe3384a6280411cd61484200841b0b8e1bac1e98237244221244258e6f101e22dc3288f1d0a36331430d8d350126382c2f481eb22c216f43bc933881c337bc01880b900a2000c2e9844d09ae032c200880d108e08a204dce4100a2491469a800301c603fa028c003197e014404d85e1054604f473780e11a1239a41e481e708ee399c8aa8ef30a42095411e842f1c160fdc16b81b30cae389201bc7ab04aa35c4a43864104123bcc20083270f021d1c0248e671ce200dc6bc40e18bc20a8c09e927b008a24647128273047a361469a409b80a232fc00180d71bde39a40708d09034a026c73581ef0802144c73385d308b1026e65f8e6901c2342408c8051000606946f7840f072e026c73385df0a3107be37e85d51fea47941b58e0b1c4a0b5c7378fbd05fa3c62070c05100060aa406f812b1a6a07bc0f98431008e177c070813d013a) (ReplayFast.packedGroup 6 0xd46f782a1008a11140168e0b00ca389416a82731a6900b603585ff047a4aa41108ef31a6a013c733944911b200b4440880504da01ea01ac0651c4a193c222828100ae32fc95c8e0b045a4ae470580651c4a0a0432785c105aa34d473486e50cf2239442385ad006a520c6bc40578b82111422b884b11d20dc433c40559cda014400b80030df617cc02f8e0b0136342407280551ae2051400b8051044e176c09d8e250be61bec6b884010c82000c2228c7f1906009c096880d0f1e21ec22382d51cce34d41698f031da639841be81cb075501560728227002e014402f8e0b01361bec6f7822b197e015471282bb05aa34d4097830880ab017c70580e51bde08ac65f8003002e014404d8d09006239b414582270be61bec2228ed100aa34d475d8057012a190c06485d9101a037473340e58006005c028805f1c16026c68485f30df639b40728def0bb609546b8813b1c4a03fc0a2ccbf084611aa07fc003088a014c01380ff101a04b209dc28d0cba3cba096c0970506032207fc4011002266c73440e58006005c028805f1c16026c68485f30df639b4222828b006251fc424880f027a032c7128ed11aee39a42358119251a32fa06ec03901c9026e0328e250406019471280679b72273c1698e6080cb197445e405f80a217cc00b86fb000631fc64182492596088403380651bd616a43678439253d014600b8e6f00a2017c70582e11a6a4a74a01405f813639ac00b805100be139c65f82a3047a24647798d091cce51240d285c508b239a202fc0511cde005c0018def00be026c73580dd1c1604b469a929d1c4a09fc684846301fe39a4733887f0dbe102446e8cc4825b03740dc40ff8b8e11142318e691cce00e420140dd9cde026c73585eb1bde171c02f8051002e000c22280dd1c4a09fc68484631cd2399c36f803908120f5443f88dd05ba186c69a812d1305037602888cd002d036e7358003088a32fc4c180b9821603742078e688137014400b809b2806005c028809b1c1639bc94e813a813739bc79c8d35119a05b202fcdef00a2000c222805f1cd6171c05c8e2501b6382c116809b1a1204f48f6929a81371114231809b1cd1036e02880db197e39bc00b824705ba34d416d85312591036e001844508ae2124407887f027a236407f40b99bde017c05c80511cde005c94e8d3501b6213207fce6708c6342206dcdef1cd6171c001844501c606746848011001200640498031019220344238e91274e089c193821d06c605bca25405f81b63894a01801700be39ba06dc01700a239bc94e8d3501b62e6c42640e590f6211c0f083c30ba60f643f581f9098a05140ae832728fa35e206dc0511bde02e400b929d1a6a39bc65f80db0456233470540db96a60b8407240b980a239bc00b8003088a09dc15482910d2a3424712813d101a211c16e94031a6a3ce473585c708ae4a6c65f822700ab04bc18640519cde005c00184451cda1934028827700aa02e471281e505060a046848def124a4d1c1299253195639ac7388ef30b7e17ac73383c301ad02e613b80b9195611c42d48e0b1e6204ea06bc415066e03fc6bc40b99cda37bc14580db1a11015602882771cde39b432680170006111465f80d700aa38940f282831a1201144928e6b0b8217ac0b18e67289202e40169195044e4b7c1028e71066e1c2c72c41639de608f49f14055802e11c402a40d79cda01446f782811c4a0a2c13b8c6a817332fc06b8e6680a339bc7368017000611140288e6b09be239443d80b902c632fc0cd940304a62e8c14685e50bce39c47338f0f082a35e20cdc03f04a611c471282dd290234d20b1c0b91cde000c22284df11ce203c472887b002e236473381631c160b84a018d35051a4bea0b1c0170006111411e84711de638941508d09012e009c06440b99cde000c22284df11ce203c4728847002e37bc22b8cbf0172389416e8d35027a342409693e2827b00c4790412d848e016c6c993c50fdd02e6001844509be23944238def08ae32fc473880f002e02e4705822d28fe0b846848d35051e10da05ccdef08ae32fc00b8003088a091c2dc92c3117a342401893a70192025469a83632906512a028ce6d00a2005c7378003088a02e412a85db0c9a11c41468e0b041225f477981e30bde01247338d790786172c1a583371ce203fe72c8f0f0e1646b2028ce6f002e02e400180171cde39b40288cbf1736382c09d8261025e016c6d193c5011d036e09a803b1da9014673780511a1203fc06d8e0a81ff005c17082df1a6a066c73040db9bde00ac2e680170006111479c8d3502160ec473440519cde005c02880b99c4a500c02fcf3902c5014600b828f00a2015670582e101b5014600b8f39049234d496d836905c6398200bce41002e015402f80510172178401f8297220204b205cc52d1c49005e02f8f791bde390400b8e6b046e39a402f8003088a02e202ac05f00a23904737805504ee3de401f85e101fd01567208e6f034239bc02a813d0e0e017c7348e410dc60a5c538413d80be01442858e4080ab39a402f8e41000611146f780551cd608dc05cc0b91a12118c04dc9971ccd0156720809b1a6a01545e8409b9c8239bc0e1809b00a104ee1708d34825b082469a824117a1026e127946480bf01447208003088a39b402f813b1cd61b9c734870901363424144811b027a)))) (q (q (q (ReplayFast.packedGroup 6 0x1122050d0b30242001405081b50771028603b80050d2221a44368f9f11223f6c802819509d6446c9808719098e181c82b8e010dfe1e5c24c86a90fa22b2a039c0a10ade42cc00281bd123e013c21c8eb30d92406427981d91d7203ec0e38391072601cc1178a33226608ec557815d13de01dc2588cc28477001404d8e451c9a06bc1bd8c9c837b001455081bd000a279428e823b00ee068c258936d1212184c81b886c847700148598a94837b001405090b323e63acc0ec90c90a120e4c34a81bd155e27bc5638077093203ac9d58813102a21544449433210e1aa430386fe837b0e4c1c88237000a2794007800515360014090807721fe251c5428663192e277410a853f255104860028a94814315bc2c18121037a013c759901909de13cc0ec8eb901f6028475f80a51d921ea211ac00515662b8c4f98acb15be40bc446887326d906f68598005024208d40028aa50f3240840de423595ba2b845728ab113e2074c5644121a16647cc75990c903b213bc27981211d7203ec05080a507264cfc34a8d7c824308d400290b304760904002902113de04845634241956627cc6318aca84772ac44f88c63159108d675984f3219215bc859823508723ae402d912b2266440a11ac08f046a0e4a11bc005154508d634a82ff136621f204cc81711e20262117c467056211a2114c005149508860028a44843f00144f342139ed611aa102c5a920e9047e0f78005023e2a5a101d09f151507e63b4905083ef14ec1cc935683e700145504063800a018c9b689e480c70014435886d11222a844f28a85152e1da425591bd00c62a6a0f7c005148503a6002886b1f122a844f28a9709561eb403180e883cf4f0c7b193ee823f05fc08f41e3800a2a92031c66f1f12018c0f141e58d66335a0f1c8671f124e320f0c0ed0b25072e00281b48387001453b41bd946e05720dcc005152d06ce3fc8ac8834b00147c88a428347001454f41a1800a27920bec00502f9066e309807709620f820b7c7991f260014542416d800a2b947c88a5282c727cc4f883d11439043e0878c8682bb001456d4115824e5152087ccad04fe3282086c115021a043a0adc03f0415046e0c49452822b0454664410f9a5a043c71d411599f60454682410d82360434698413d807e04f2016c02d196233ec08c8e3a82b337a470f827f1a0500d601e8034829f1974903414d851634220a3c29525c502e671184d4802f005c05c8cb0828b00144f4413da54a2e3a09dc27704e1000e0028002825b19ec2d0867e80a7104402992d2814f155405386d2817302e471d411d8f3e46d2089c2a12365015e02b8878822309dc06c40ff8a8e3372072c14f1dd903865d2808681bb151447d40db8a8a44da06bc529011d032e2ed88f8818f031c732840f1971031e204840b1979030ea1187e28173044c69640b58cba3b4498d827481370bbc05a409583d21dbc39d83370e2d024e00880090119015617682e913bd00b602a802c80f716c42fd83810299019e13b826e80cb1624a59405fa1ce075202bc0571a4e0afc6904057858637f202ac11d022e3412028c7130a91005e00b8cbb022a322a027d0db007713cc7594001818e000406540398f2a1dd41c1403784fa397a01ad0a7010d00be8649154805b321c08d8cc2803b158403b87e8802f04740888d30800f175c78f4003802e014401786f90ca2007427382a30bc232fc34f80371cd6000c11382330412382c00392b48007005c028802f0df2007415185e10ca21a7c01b8e6b09ce32fc0018445006a34240d28027005a382c0298e690232103c061880b00f500de2f98036806b094448c401d80a2005c01786f90006111463f8c831bde0074113804f197e4ae4705822d1cd6175427f8f1924d6100421284230f1e399c28380350072174c1ea8e251102204401d8d0904fe04f201dc03b026a5332027cdef0ca21be4035822b13060b3470585f31e72038200ecdef005e014400b8003088a007465f80351c4a013c684803104fe04f440688471d2207d42e38e671cd609842118f18809f4ae47058203055210da01ac02f25f2005a00ec01700d600d4705801d1c4a0b540338d34803b00bc0288017000631fc64181ed05224a74071819d1dde34d4684801d014e036c2ea85f3223e099a01ac051005e005c00185ff18ae10e494f8245044100be02880170006111473680551cd6170401a8d09009e015c113805f197e39a423586e50bce3bcc5d1934104ee00bc712405f80ae089c027801700a2015473582331c164aa42388d371a6a389416c8e6080af013c001801700a239b402a8e6b006a17042228057197e4ae4129803f1c1617b4734846b0dca179c7798ba304ee389432782d50cf234d4472812f00b6236c04584010c35015e001801700a239b402a8e6b006a34242e0802700ae382c73486e50232235202bc003002e014473680551cd600d4684804f088a08f495480b91a69013e02a8e6b00a2005c6f7804f130608b40ac404f8006005c0288e6d00aa39ac01a8d0900620a2c222947f1092203c09e80c91c4a024c36940358b8211140328e2503ca193c01a8def008a0a84027822725be08147798e711cce0f0c02b8cbf2572382c2f680d680af089c7798e6711b221dc20a833710a635e40a38e58809f00d46f782a100ca38940278cbf2572382c16a815a809f) (ReplayFast.packedGroup 6 0x3c00e81b701ce040a007c077001e007400d81b715f1006e007838d00b201dc00e81b700c2006c3cf935f203a15c4806878b1b1211248a4801f0bc204cc09b837b06d208c452a401f80c2003c85f84f3003e03c41c687ab12be016403b801d036e006c3cf935f22921784035837b060d01ae17380a8803f003c03b879f26be0e342b88059003a06dc00d8c930891006e2c185710f3e13b448f909100d613bc27a801b003e3fac2219268801f003c031caa3003a06dc02c811f0345005692a80c2801f03ec03b8059123e003c03090c900c60264293877100e604141f38639002a00344a5895512a624fc04683cf091a01e4660409980c600748648077123e03ec1c98aa306022a8404f86a90e0e1c1430386650132159c9af932b0f2e0e5422d87b0813f2a5454d8c951531026628e8567152a026454281f70f61026648d8917112e224436d820280c701dc00e891f036e40341c983010c5a151400780990756018c3f14099a01a151403b891f001e018c9af408385d22952031c347066a251c9a74061803a06dc0ec401d803a4364030801d21ad018600e86a701f601dc0308063228e020c5258a5314a2293c3c28a448107451c3538f8f24da020c04c8ad1155e05740f28ac6813349b4041809915822b3c3fc8aaa8133027c3b48a8481072b8456e81b31561018600e86a701f601dc02c891f228e01845258a5314a2292452281810ac21c9421a848d0db60c6c9a988ab0c0e1aa444984530cca1bfa030c0771f1e0e4c030859b0b3a0c042a2854709ea13dc3ef81cd069a45846d38d97057e36c2030c07707263e3c8a3891f0d4e08dc07d806113de2a3c5688ac708262aba035c79f0ae2424427a8feb26f21b0435e8d17062d00760be807700b201ac2b8879f071a0074039915f0e8e3ef43e1401d80d607641c6805901be068402c807701f61eac1c6895f02423f9c3cf891f216206bc041801d13de28744f189eb043e14743b484b7030615f41f882e7076a21cc44140838a3e1d4c04c401d81420bcc05d801d030622d41da8aa910de03ac40b8106803b2a3c5458a89150e147400e406b80c6290c03b807301f62a8c1be806b03421dc429390ed0a8215143f0915d072a0714354809b150a181c1dd886f11e219ac0418183116a124c5568fe31589020e3038a9f05f619bc37a936c80d701dc039891f001e251c082406395460e4c5218aa100c301dc02c80610a8a15b4799806300ee3ccc28e81a3035e0ee4434886d10be22447ed8a850ed207e484f87f5237a083c303806b0106084452d4061834203a40d180bf00c103a602c80e926d9018607d900d00c22a143b48a9b013f05843c3406180ee247c00782151e66325c4ee81eb0bfe018404f8f050f4a488c0fd82ff099504167b88347066a3e9203bc00500ee46e40f1807707220df4082412181760bcc57d410781764f9a050c4a509262aa203ac075044902463cc8aa280ef001455080a100ee05b45528571201a290c1d0817680ef01dc04886a703ae0682048c1070f5601dc02c809102c62a94936945b0ece0f4455581931581041e03b82370ae2166c0d0410582de2a8a07dc059152d01de0f9805901f601dc0dc90c903860014858812108ea2a6a03bc05903721eac1c6895f01760bcc08480df000a0efc4368347068a0cd46898ccf1a022384858812100ee129470040fb846e0014050d021154902660828cb281232af455d8abf07a2305a02cc059000a3acc2938aa080b3001404c809100b23acc29384f709ea47cc0eb90c9071e1a6c06a846b01ba36544d1843b0bc61d742d880a1034a2a92050c81d1fd602843674099800a01640488eb30a4e13d4277856f216606540bd8feb200e1aa41ca80988143041c9bc40998f3e05fc1dc8f6510d2067c29c8947152a2154814897715320c4c54f409187223acc29381f300b23acc27984ef23e6075c864856f216603ec0488eb30a4e432404c849f1535026604c872500b242cc86480a11d66149c00281a315322a5424b86130a1906568f9817d83ae290a07dc0591d66149c8f981d7216605f204cceb30a4e0264052c00515c1026602c90c91d6613cc27791f303ae15bc859816d01320246027843901e2247c3648eb9012204a4852846922c6177c006800b1f9a06ac052409980b247cc0eb8eb30a4e432404c80d9216611141c980a101aa049407d901f154503ee07d80990e5209dc0848c110c26125c73e8d0f0c8e089c0fd8df3253621244078005000104960028ac881f7001456e40d9800a294a050c393060236a440f85688133127c5694073868e1afa01dc03b1d7101664ec856f2166160c03980a10132013c21c8eb3203243244dc84ef09e613d475c81c7037e401c3dd80588133001404c807100e5026686480a100e606842b790b301322a8406c8fe7035e026c1a783b5158a2b3c5f688690afa0fc425b835c81b3068c06c84b103a608d204ccaad15520bec9b6886910de215404c40d9958a2b2c3b38908814301cc2b790b31d661a448f984f30a3e26e405084391792429475c887d008e03e415280d881430014550800513ca01cc00291f313723acc27a90b301423f9c0928a9900e6126407d838d070d04964a58977070d02860028eb30a3e028454d40fb80ee1a443d5856f071e257c17980fb1b2a119c05683cd024a380440a40fb8a9e)) (q (ReplayFast.packedGroup 6 0x146196854f06060ae40f480ab0dee0bac311848900a209e406780ef027d0cc666582c919e102ae15c85e101550c961bd83ac81570cb42a9854f06060c9406780ef015634a4383432d8a9e15140228327809a11a2192c1e9041a093e145802282ef07a4127817721a50a2e1a4833721a5014614583ff00a10c8e6808ccf065a344a13bc2770b3108de13b8236845709dc11541cd84ee3c520d9c277036505f60be81cc835709dc0d5419b84ee066a0bdc17b03990c765ab81cc81cf039c0e6401584ee0052044c27701110c6e13b92d4823b04740e6431984ee444a0b4c16903990a3e14781cc8187030c0e643179346073218ad1b503990c4e13b8f0c80c7018c0e6431184ee2d92185c2771dbd0c2613b91b2850b09dc1424307903a07320cec27703390c1613b940c860336a40e642ff84ee431a17ec27723350bee3ac81cc85ef455c0e642f384ee4c9a178c277119109be13781cc85d709dc96b42e384ee440216fc2771dd50b6e13b924e85b309dc8ba42d384ee4942168c2771de50b3613b8eee85971a1c0e642ad855a07320fec1fd0399083613b820c854f0a9c0e6429f853e0732158c2b103990aae15581cc85330a640e642a5854a073214dc29b03990a5e14b81cc85270a4c0e641fb83f60732103c277040d082613b8208858b09dc18242bd8602073215dc2ff03990ae634a81cc856f0af40e642b5856e0732159c697039907fe0ff81cc855f0acc0e640fb84ee03ea154c2fd0399033606681cc81a303440e642a38d360732150c18f0efd0a760028ace81ab03540e642379de649443a78236832f001436b8fab0772296c4388fbf0eae295c7aa8a59032e156c86041f18cba09020c9c1f1032502ee0f880ba812b07c404a406583e2019202fc1f100bd0a560f88b6c852307c420640bd83e202f2147c1f10d310a360f88f6a851707c4346428783e21dba141c1f10c910a060f8922484fb07c444f427983e2439a139c1f120e509c60f892fe84df07c4967419183e20642136c1f1122109ae0f88ecc84d307c48c6426783e225fa12ac1f10e75094e0f88ec2849f07c4819424983e23ab2123c1f11f9909160f88906848307c42de402383e2008a050cdf727be0a04050423ba70e2af211bc0db12ad084e0f8821284573bac0f24053800a291a015c02b0456014a0a6cdef029a39b211ac693039908c66d38d9104fe3392117ce1505ae3a2a112cd911b660cac6e54221800a251a10fc58f08a9085615a8dd50399084615f8dd0841f07c432885fb12fe16f438687c68407169c91d41f983e203cc766802306c2434a0fbc545243d07c6002894883d72c040f3c2b90399079615d92710399074ea268d90839b001453441bd82fe079a0dbc0cf087a36520d9c0a31e2106ae863846b0e1218bc8cd419f850638720cdc4171e9237520bbc34102ed065e52c84a714bd041e864810682db14a40b641959b2e36fc68e41938a9a25fc2fe806482fb0c8c13a8b67240d05ee85986950ade1d420bbc33f04d21362071c46701c611a2073c0610eb21a546d480e703f61c2478983db28b105be2c684ad0c2e48e20b6c7732159059e753832482c715dc41484f92051039e291874d01cd05862ec81f0820b1e7c08240df89f6037a0aec3cb07f9030e00780c2824301841c3411f80c240b2083c00f222d04160309002820701841ab40fb80c20e3a078c061072103ae030948481d3003c7db40e780c210ca06fc4ef1b19030e353819680c70c0439f4061801e0184035401592760eac00a4061800a018c4a3838d14d20184061851701be06bc1d382e7152e156ca3c40df800a018c4a3838d14d20184061879f1a2e4d7c1e082e7249603a2061c063000a0e3453482e7000a030c0738aa0818700141be80bf81d62a92030c063000a02fc0d7838d01be0eec4388fbf01e2030c0f9851528f2156c54f8a970eae0182078ce9d000a2a6a061c063071a42bc84140bf817e0df40f98515000a290c54f817f25cd02fe05f80c281d3001496e8a9a8187018c1c680df000a06d41dd80c301ce2a84841815706fa001407480eb970a2a12074c0051526145c46b40e7800a06d41dd91dd1549037e0028e9a818721c47df93d2817f3f9c03140bb8872429407a8f6a815333cc13c8ef0814333e41458dd880e3076c6dd4063800a01c403180051546157428b8591119621cc823809f87022952031c00500c62a8204ccd691c8e131c72740778a461e52039c00500e3003c54e4063801e018c035c0051539018e11b8f23119621cc8008005150a411c989406186662a52012c0251b8d016601082f0801f0014007401d84ee0e4a00dcd151a5e0ca468f400f803a46e403b8061003600740078059070e15c48068d89183a40741ca8a7700c62a84864806a80c7291c527822102ce128c73e4061803600742b8900d001e01dc0108059123e166c84890c9237213d47f590070d520e541c786930f861c640308063154201ae4718a9a80c72a0453d8a7914fa4d4c53f4061948e29441108a4926a608a200fcab50ec22a9a00dc01b003a46e4550401d801e0e4200dc9e500b201dc0078391003615c454f82fb077e21b44448fdb201a066c54a401b952e01c4858891f15323f9c0d780a1086a0bb40758fcf10aa43cc54a400f801e436400790d7003a003c00d82eb1541006e0318077123e) (ReplayFast.packedGroup 6 0x44005807d054600dc3cf857701aa162400480611e0611bc2a58551219e1dec3f04009854600dc3cf857701aa07a40f3804d001100460028aa3000a00440058a55153e02442ae800501e203540f385170cc2487400586a90b120be40b78a95016a11b4235813f0a824e5c21088cb054221cc0d783bc8023001452a866501221aa40058005153e2a8c1748e930aba23140b788f1152a1bc424d8ff7153100262c486d30cc2004400481a90aaa13f412240919b6a01aa026c0ef0da60134094813103d5013607981e904d6486c026821280fb10e407a80370aee1e7c0b181a9064d00de002800b034600dc354899f02bd00de01b800b034636d403e8ad905de157404880f7279210e44148fcb0bfa2acc36684ad02de19447258e7f14ca19c4154409183461b44565849b1d01007600e8e6880fb00dc005807d1b6a2a7203ec1a30a2e24a40e840378016068c6da8037000a2b5c572807d0ae62b4c358839f1d3a22fc7cf80910fa901f601b800b000a2b940d181e90d6201f406a80cf003a034c73786d1146a10e441480f51f963ac405d82fd09e602aa069c5e1039a39ba03ec0370016001457281a30d6207a403e80d3003a39ba069cae50d620bbc729829f1cdd01f63688a351d7e20a485283fb039a0a3a01bcdb500fa00dc02880db053e0c1c002800b03460bbc368815f1ca5027e1778e48812b172c794407d81f615dc03e8237006e0c4c02282511c1901f600581a305ea01ac002803700c201f42f0809f1c1a034c04a83e51531027e01b807d0bc219942bb80610016068c17a806b000a2a9406e87c72022039c54a809f0ab22a6c920820907024c24550409fa72a33ac04f81f281cf3f147e5832d15362a64104849b171608f471582d51c21037600287190e8e1d4c5508a9b0ece29ca03ec0610aee07a43e487c510ea36b403e8ddb019e034c13c405180c2014206dc2a301aa0c540f380db05523c0a028c2a301aa014204ac82909e610e47e580f500c207a40678095051a02ae0bb881e812b15dc0f480f7279210e441480f51d62083c2798193064d01f62a785770f6e11b201bc03705460354149805181ba0c5201bc57706220184142400b801600dc15e82b901aa04fc0288037057a0c04781807d01ce207a03ec03701aa0af4180800b027e0f6c031405184b61c2201bc00b006e1a44028807d027e11ac06e82ff05a2047c091407d806e01440f48691036e002c055807d01fe0bfc03092ed012a154c192805e812b00dc07f82ff00c21a442bb80950f9503fe01b86910016014405585771792119c0fb843b012a1f2c9df8061041a169c2ed86d5030d02561a5830a80fb15dc1688209044607dc98a40518aee1a4418182d108d607dc96f82230f9500de01b830305a2014403e8ddb123203fa03ec03700160c0c168846b0dfa001400e8d351cd239ac73384e51a11014601b830305a207a42818505031a06240c78213043a178434181690dfa1be4169832d0c0a090404a8388806f0014005812b00fa34a40f4801d015601440da8d3702ba387c71c8ee7006d04ae005801d00fa34a402b40b9819e06a49f5407d801602e4067807c8173002c09f82eb0e0d02ae022803f027d01a60b482090bb61c0a028c00b00a2033c034807d9e2e007405c406980a201a406786bd027600746d6406981a6033c00581e90b121784232816908ba01a436083c10506091c26083270aaa004c0e0814080d307a40b48279015601a4138870680d3002c0f48327002601f40349159028102ae121870680a3002c09f805101560bc423582d10247021440f40ab859a15cc178846c80a3002c00e813f007e07ac12b8168801703bc02882b9033a002c2bb80ab003a04c42328e0c815703bc02882b9033a002c23285e101560c0c0a1803f041a018470640ab8016014422f84650d060ae42f0854501ee081c18d806102861bf437c812280a3002c2b980510aee00740558129026211ac0f582d1103e0b8c9ad40ab80a2002c2b980ab08c20b4440f80b186064e62055c00b0aee014400e846b02561c1417180b080a3002c2b98301103e138c07780f303d20c04026802305163c0a005c0510156002c0b4816b057a0c7418080d508763c0c030943903d505ae02880ab001605a4168820908d6176c095870882d3178410482b88157014407b80ef01e607a4011828d0156013401f832d08760c04235819d05a601840b581690dfa048e09182db0fbd048e218800503622aa40918ab282d301440f480f3051a03bc011804d060205a4235416b8df238320b4c2d300c203bc0ce8e0c80a30144181816904b21c0a0b4c0ef01e607a40b48201049d05a602883031e2601440b581ab03fe0c0c07b81e90daa1c241418d8f038e05a20d5c303035505ae07780f30cb619641934051860601441c080ef05720674348816a80a303bc15c819d0d220c0c028816ba3ae0cca028c69101de03cc0f4820100460ce4028833508c604a48f5816b09b647cc295416b82d60cda19ac0ef00c20ae40ce833484f738e4681827b1c3d0ce61aa842b21a50cde2cd852a866b0c0c706405181e6014407782b90d0604ec1818691066a0c9c22e8332866b03bc15c868302760c0c34884650667007470643278b123244055c1e900460a34193405186061a0c2f081e90a9e01447e5863b0d960fdc12386d50e0d))) (q (q (ReplayFast.packedGroup 6 0x481414a40158d7e03a4110800d0a4e003c027802f07020964313863306fe0a5402a826d1f4a0c7c00c86d30029015632e8651042900be027802f0d7e120c006800f22ba23e478c80cb0b520222027c6bf001a097c186402f8d7e003431e830d001a1afc318862504420a5401d852701d242cc329800f005e07aa01dced10da6028c75a402f801a1afc110863d0c620c3431282952192149c07490b30ca6003c9028215005e4d04002805515462a6c54b8a9f0cde026200ac2151d66194a006c00d0342149c01d80b71fbe1af4757891f001e161c66390d7013a42441bf854106ea013c00a80570df61be415e81370d7e09dc0f24015802a09d415e80cd012604fa027c13102524baca1c804e807700ec05b8eaf0a4e088403381c3001e39d431b900d0e32155c0618cc7013a05cc1bf8369000a2a6c06cd12102ca05fc6ba8d5501b228fc119913a818700340d0403b844205ac01d40bd800a0c3c0c080ed005902de006837d034202763b88cc7276e43b2006c09d0076003400287710a4e0f9c48f800f15322a6c54a8e63152d02ce3c6915c814b4d2c3e086be813b40342a281091b5639d4864915d0d821af40ec8f330aae42c4002809d150a251c54d885b04aa070a04ec0050e32256c5488ad304aa060c89081c2807700343b8856d138e32cc11080bc805b0014016803a809f51140274089a40e085203ac18d033101b60f6816e80d3283c15a40678f3e3d7c1d9827322ba1dc43ca86f70f8a01841b080dc809f38341574047800a2af4564806d01da0072016c3cf1581007608093f2802f105c15b400d803a078c4ec81f3002e00340f782e70c690036083800d002e408493681250ece0e7c1db400d800a003400e89d9020e27bc4f8902113e5005e00681a1003a078c4ec81070186075c0f7817f057215bc06a90a5000a005c05280b3158d005e06181d7034900368f98017005a0034084800f013a062a01dc0051551005e00b90b30212003c027402d8ade43240068017007642cc00e8109001e1be40168047009f0aec0478068808f10ec864843d001e019c0238b8d0455011e21e810902264fd2016c6f908da119c0238f0907d5005e027800d2166003c084810d0112005a006c00d005a0aec027ceb3003a147c0bd402d801a0ae4016804e80d301d465f404fa16601d40078cbe805b4464676400d821215bc00790c9001a0b640168ced009e42cc08482d922c60fb421d806900eb0424002807480d304ec087404f85a205a4235402d821201a400682d9037e071c00e856f001e160c016909109de06cc12881cb02b100b6084800d05b2003c016819b060a478a016c10900d2003416c81c7003a003c016825b009e028c17181770e01013e08482d904f606d405b82ed19f5003603481bf001a0424356400da19201a407c84390d8604242b7800f01c6003402783090632011c14884c120521c5438781031bca070a027c4390ade003c8528469033a0f7440f91e30df2013a071c4390ade0b64859916280db00145584069a3e604240ec401d803a15bc806891f001e00147348a9509322a6200ec01d0341018e891847c803b0074181800f0ade4034864806d0602207c17d401d800a276455091f30ade40340078063003a024c0478139026632dc706803f05be01a2031d0c90ade40340718063011d038e00280e314a90076864856f201a0014083800f01c6298c52b8a5b003a1c942b18cbf081e102c80b40e38ade4034002800f24622a5204ec56f059a038c0c3809d008e04420c3c2cd0ade11b40ce8eb30a4a147c1f64177833a0a5a0b7c5f303e105ae05e8e74820b04140d34163801e077a07fc00501fd057e09c8133056901660028059148505766a282bf1a8d04ae028800f000a01645268f990451048e09186e30dd23a2a091ce7f0dba3a0206ec3830c720e1a055c4090b8a135a042c085046a03c2042c08501ba0ab407880510f7a0242042c0dd055a0a9c0288061001e04ac0ef8123072a0d840a48d0d02420e0c38880f1023a420c0428263015605743758c391f560a720aecdf51b020cbc74441238246037414d82ad054e014408e80bb0582050e6ec81431abd04ae09580dd055a01440a080b482870cbc719414186ca1c440a98149039d04ae06e82ad00a2003c0ed8d4d1b220cbc6e581238f7a03c208ecde31ad60cbc72a40dd81ba0a6c15682a700c204744678005023e014407881b50f7a39141b080e6823f0bbc0d1411d801e076c6d38db103b60afc1608d9706d201c207fc059147d039e6f18e55065638da06ec061044205cc1c383830a4603c43de82a305660b2c9478287009644b43ca40db801e076a069c5331ad5033e1b483828123087c6f380911cb902ee7398df1065e35ea05cc051016b3d046c840ab9be63a0c1978d7e81230cbc6b74085854e0ac409f407d83a60142032c7ab01e101661ce80730a2e2482028c0610385013613c819900450026004801181f6000a004c009053e000a004c00901e2000a005c2ef1589002600481fb006e002c85a80588017002c03e85b5006e00240fd802103fa07a43ee83a9062e0c8400880f301de071c01182f70986434c77f8065099e05ca008c037001207ec0108317023a0a4c005807d0b6a0ea419082a301aa07a405c846b027e0a0404287f321a5002601b801100120ea402883828013) (ReplayFast.packedGroup 6 0x232025c0611d5e003200cc05100c20034010915d01e21974082827502e6006418f8090808f01446808cef0652333a01cc061007100d601e8061010e023c01a805d07f21dc400640438dc2394436c86e71ca500ee0288c7b18f20ca4636402d86c20242006c061044201642c4800d0a4603ec078808521061d142ba87c3005a1e8401d877506fe01dc129804a801b003c0028043001a0dfc0238ad5159a2e145454047800a003c288804715b22a341cd84f0808f00140dd8faa801b01840b9804300c20e0c0068d6b000a020a021c05100c201640028173001e010c0ef816515062b345c28a8b008e296c0068051073e0ba49418e45156e0d8401b80d2808f0184002805102ca003c5668a83170a0dfc545404380c20014028800f02ca2a0c5668b8515160dfc006847b14b50046030804301e1003600680fb01e2021414f80470022420c02880b50e3204aa023c0fb053e015c15e80f1001a1dd402880610b12063c467804b000a06d40e983611b75003602b877500a2018400781310272076c2c4818f119e03ec0788085057a0a7c0d181cb00e6013c02380cf0096065c04892d90019012e0308173097a148c94787450f2a012c0b0404780a201840238e5a809f063c030836102ce075439b804e80af03ec04280f102c6015c0c7806306c2050402781ce80c7058c07880fb010a0a7c03e80118eea0184110805102e6283425e8523251e1d142ba804b0f2a48bc00887c3043606442fb826680af03ec14f80f102c60144030805702e6148c3a28575245e089202bc16300a2018402b81d31b2203fc96c83631b8a08b46cb400d80a200346548063065208b46c0406399520ca46ab8239191d017e6e8832f1c2d015e028800f03ba02d202ace790dce39da029c2bf1c29013e2a3894c80230044637404d82520334068805e808f05e40b9403b800a003c05f8a9c805f00bc0964023831e0de4280804d00ea03bc122401198e60cac638400b84ba0b12004c011055603bc0798381044207f401184c303fe0aa490e83a921a207240e387db072a03dc00581090b120024078848100fe37340b990d3064216d436b80b100ce14240428005009e011c01d404f808e0572024c0811abd011e002805102ca2b045668c17030a2aaa01dcd691aca33346ad864f0075011615e87088077172c2288679005f3bdc000402d8312357200fc0330b96114477d401d8092339c03b8174802f005c14480fb1cd9005e07d8d08802b1efc3dc8661014d00366fa8dd104663292005c01f00160054110800d061a005c01d915d0d8e1b2412a802d003a070a016c01504421dc42b689c70e7209a200ec017003e002c006830d002a0dfc12882210076457436386c904aa003ca2082ce802f46e400685270016007c186803b22ba16d41018f5f015e00543b8800f0b0e0114017802d038a00742a0856f0ada005c283807b0ebe054476881fb206a0792017c02f0619011635383810ebd00ee1c08020805b149c00a800d0ee2161c7af915d038a07041018d8323cd007600581d9003e003418680150442161c31e83811d5e008400e81c122ba080c2da80df0ebe05b42b68248803f002c006800f1c82001404d401d9d5e07140ec4017801a1514037915c80174324293800d1d6646e43298017002a003c00581d724da3b5c2a2915d0b6a080c3af834b00aa0222005c527001a3acc8dc8653002e0054110800f003a002c84885430a8a151c07a915d0d921b1c12a8173075602245d5801f03d6011418580cd004606440aa401f8112051c90e8d29027e095c0be400b800a00741ca800a803b149c0068eb32372194c00b8015001e3d7c75787a706960222005c527001a3acc8dc8653002e005438c8771001e435c84885450aae4574354801d003e014c527800b14a5007e10185b50d52194c3b8817f152e007c14e8ac500c614449f783ef10763b1426483cd0852109c099806d03d5007e005812504764492005c66f1ca239fc248800a803b0f9c01d8047003a00b400f809f157100b60058e48803f007c1f8888f00c5007e0f08aac803b02f49f9883f113a007c016801d24162ab200fc01f157100ee5248053148a293c5298cd7045100be1bf83aa802f149c759800d002e46e43294017801e06b400a800d0a4e432486b90910262075c2a185451ebe457400b90f90b6a080c3a5875e802f149c84885451ebe45742ab90d703ae04dc09c90c91d66005438c82210ee2003c1f38791005e005c1a585e504a24d0469b80050076031c02b403b8386330c02b807901b2296a017c7712192149c75983e7212215148ae86a921ae075c00686c9000a015c04c83f101262b1200bc00f21ae04dc0f2865d2192095400b838306c205cca2581c2802f053415440158a4e1674876854522ba1aa401786bf1eea15b42a1800f04420054293800d01d23acc3298017027204c409b81d7009e00ec87c81e522aa10a41f780998126018e0028a4f15722b140bf93ef01da10d40314093800a270c52381bd1569013e7b7804f00af00144e18aa6809f001465f807913862962017c5270166003c11086bf002a149c00680e91d66194c00b802f042a07ac06585db014a516c3a5827c805f1afc2f9800f0442149c00680e91d66194c00b802f0076032a017c00f0a4e00340748eb30ca6053a00bc25904be189c3198017042a)) (q (ReplayFast.packedGroup 6 0x68c0148369043209ac094824480530b941328029040a3cdc09140298c52048c36886cd0cb63f2a013c00f01f60b9400580d5044e021400084e3005e099401486d701f602140078109000200540138e2f195e37647148dff0056102c715402781f6021402e802700a500be042824d0089009e2e5864f01f6009c0328676804f239442381f50421009603080fb0716004c0908085001e07f4673801f808a005a00ec0fb010a003c0848015066203c43d5801d1c5e38a4228802e803b0afc1618d24802f016403088cf001e000407d808505ca0e2c15581fd19ce005a00cc4e3002f068c02186d101ee04fa009c12106b2001407d800f00020184028838b044e0aa46b58cb502e6131400882ab01aa3cb40738de311fa39244a2840b1c950046000800f01f60aa465a80151c3a0214084806919fe08fc12c8097004e381472680c126e6085a007c16301e2003c6728001193603ec0088d1d02160682008c7ab002a369c0078ce500220a7c6d88a390002326c14f8db1022e02146e387ab004e00546d380310c9e025c062881111d20afc33e8d970b82222c6e24011810a371c0008c9b002a369c0078ce5001636440088dc90026111449b88e5108e51fc11392a927b5004e0008c9b001e33946e18119089e0512008c2d71b2e3ce46e282390db2362a007c01500c2003c0ef801100260aac8eb8024802700546d3805100c2003c05a81d30e2205040a48071009600cc1c34011801e077c000805100c228340b98f2d06323a3c26282a5055611149c58d91044a3d4c2688dbc800f01841c1400180a2000400b80070022004c09981d28027004c38881490002005c0998135024e01840258d1d1b620e2c12593c0802f004c00a806102c6005c388814900960e2c12e824b058e36c200bc00102c60044003807c8027004c0b18051000e000400880b4802700040088007026602e2008c06127350006003800100a2018400b8011003224ac2d583230292012c1c540118002001c0238ccf00a233bc1978d13002e1c440a48d0b002a33e4030838306c605c2005c0150015001e03080070022005c1c54011800e01841c3801300223cac0a58173007a046c47f8127022a0db49908b54802704cc0b1401180c2001c1c5824b002a03f406d8194800f004464f803d00c2001c0098f2b174a05cc006814b0a461dc43ca8507083a013a009c00100220144030801707061dd400f925919de363c09e80130039007e03080e4802f005412e8257001702a401d40078b0e0032000c01500c202b400080170016021415a825d000e058ca638c770069001e00f8015015a002c0428001056a0974003801700a2018400781dd1b4e074c3888149009636ec1c2803386c6244a00fc015015a002c0428001056a097400b8061003e00f4070401f800e003c00b81df0282000403e401b80360142003c015015a002c0428001056a001c00b806104ba00e41c5400b8002005405680a9002e002a003c017000202b400a8007015209841624007802e00040568015010a0ad413080070df60c32003c015015a021400082b504c2005c00f805b000e0104211808a800f0054056808500020ad401f86d7003e3ce4130805100c2270c0198e2f1c6238ac71485cb28be239443d84471176520c20084c5028613840034033810a02b44e1808500aa08bc04b864f0065015673d82d71c1d00ce2e580330cf2239c4078005019100fe00a80ad010a000415a8261002e0c3200fc015015a021400082b5003e2e6c02a803f1c620b846ff4055802a34ac6a082d71a4900fe00a80ad010a000415a8261002e0c3436b803f05ba3a0201fc64f089e0b746fc85cd275a0cf200fc085002a38bc74582dd1a7d005e00f8001015a005400b80a904fe04e46c84017803e005c00080ad002a021415a812f1a7e0b7474592b905aa385201dc0850569007e00b8001015a00547178085015204e41184017800202b400a866500d2028409782bd002e007c6ec8d2b1c56173425d844f067a2044474945f1c624ae46ff822d1c5a176421185f32919007e0008015015a1994050815f003e00c62278dc2803f025c0008015015a1994034812f003e2044474803100ca24da018cd1f05ba0b546fc92b91ba1007e0008015015a1994050815f021203140188d90802f000400a80ad0cca01a409780a102be04244e180170066007ca1380c5012e34aa00fc015015a19940508da7102223a40328094802f000400a80ad0cca01a47148d3905ba0b5473d92b91c1d0006056806101d600fc6c78017010a095c10585a51e0616fc0318097000a00ec08480550c9e007c4e1800080ab042404b8e851cf20e5c73f401f80a23954724801f0e62015a01dc06104ae00fc2d28d8f007600e606b80388003193c0428001101a204443d88e90cf20154028864f0dce3c047444063807e018412b8f03015a03ac00b8d8f002a38747168e291c560014055401780c20bcc00b405d857e383a01dc2570715006612b815a802f005400b8e51033e33fa00ac0f100c2016402e879f119e00548ae8386802b03ec078805900c2017446780190b120a4c02886d3141a00ec00a809080bb003c3308005036a01ac07d80f1010a0a64941855b1b2a06e200cc0fb05260184a208019070d00b601680508087010c7438e850dba393202bc03311763bd4060404f84c6) (ReplayFast.packedGroup 4 0x301f6002c14f82ab00b2003c0008061002a00140038387001a1dc401087df001204fa002c01501f6002c14f82ab0026055c02c8085001e0004030822106b2233c1b4800d000a00dc1c5801103fa096400c80171dfa1b5c00e80ef038e07e200ac0fb00160aac042800f00c2012c1c3838b06b20964002801f0021002e009815700b203ec007800100c2088401282bd0016034401390d304de005402583870716086401140158026055c013802500c20884028809101e200541b483ad07660e1a00ac01302ae009c007805901f6009415e800b0442434c13780f300360144069801505860b246ff4027801e03ec01282bd00160344009815700b20054030822100a2009c08e8143005209ac1b982bf00be0142014c00f01f6016401282bd0016009c0098157010a014403093a901ba233c0168005036a02ea013c221028238f40a9804c804b016403080fb004a0034467804b023e004c0ab800f00a2001c15480d31c7a0472012c11f0026055c02c80fb001e01841108051000a0e1c1c5835905520044069811d06c2054c02681408027016407d800f002a0184009800d0ee2008446787df01e201fc0b98d5f000e0aa46b582c31a2a4584024401380260b9402c80610242233c0c780fb010a003c00082210716009400580d1004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28616 : (runProg 6 (evenMask 217) (s28616,get4 s28616 0) p28616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h32 h64 h76 h78 h87 h92 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z923,Z4794,Z923,Z923⟩,⟨Z1837,Z5697,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7503 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z177,Z3641,Z177,Z177⟩,⟨Z1102,(R Z5124 u78 78),Z1102,Z1102⟩,⟨Z2038,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2038,Z2038⟩,⟨Z2762,(R (R (R Z7841 u64 64) u104 104) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z349 u87 87),Z3858,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1243,Z5219,Z1243,Z1243⟩,⟨(R u107 Z2238 107),(R (R Z6991 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4340,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u92 Z1454 92),Z5407,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7286 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z985 u87 87),(R (R Z4855 u29 29) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1878,(R (R Z5731 u29 29) u93 93),Z1878,Z1878⟩,⟨Z2660,(R Z7601 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z231 65),Z3688,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1133,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1133,Z1133⟩,⟨Z2060,(R Z6784 u30 30),Z2060,Z2060⟩,Z2783⟩,⟨⟨(R Z377 u16 16),Z3881,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1302 u93 93),Z5256,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2270 107),(R Z7086 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2953⟩,⟨⟨(R u45 Z622 45),(R (R Z4530 u29 29) u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u32 Z1582 32),Z5473,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 Z2491 49),(R Z7327 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R Z5058 u78 78),Z1018,Z1018⟩,⟨(R u109 Z1931 109),(R (R Z5747 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z268,Z3759,Z268,Z268⟩,⟨(R u23 Z1150 23),(R Z5172 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6863 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2818⟩,⟨⟨(R Z404 u104 104),(R Z4130 u78 78),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1342,Z5299,Z1342,Z1342⟩,⟨(R u109 Z2314 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2982⟩,⟨⟨Z753,(R (R Z4552 u29 29) u93 93),Z753,Z753⟩,⟨Z1678,(R (R Z5604 u29 29) u93 93),Z1678,Z1678⟩,⟨(R u49 Z2523 49),(R (R Z7385 u16 16) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,(R Z5085 u78 78),Z1034,Z1034⟩,⟨Z1987,Z5857,Z1987,Z1987⟩,⟨(R u113 Z2726 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3810,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1167 23),(R Z5190 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2213 43),(R Z6928 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2847⟩,⟨⟨(R u12 Z471 12),Z4205,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u92 Z1387 92),Z5358,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2334 45),(R Z7229 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z2998⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4753 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,Z5652,Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z7430,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R (R Z4827 u29 29) u93 93),Z932,Z932⟩,⟨Z1849,(R (R Z5719 u29 29) u93 93),Z1849,Z1849⟩,⟨Z2633,(R Z7536 u30 30),Z2633,Z2633⟩⟩,⟨⟨(R Z189 u76 76),Z3654,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1111,(R Z5131 u78 78),Z1111,Z1111⟩,⟨(R Z2046 u104 104),(R Z6732 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2770,(R (R Z7848 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z353,Z3862,Z353,Z353⟩,⟨(R Z1250 u87 87),Z5238,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2242,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2242,Z2242⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R u107 Z551 107),Z4446,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R Z5443 u29 29) u93 93),(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R u92 (R Z1464 u76 76) 92) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7294 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,Z4868,Z990,Z990⟩,⟨(R Z1885 u104 104),(R (R Z5735 u29 29) u93 93),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2664,(R (R Z7617 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1137,(R Z5158 u78 78),Z1137,Z1137⟩,⟨Z2064,Z6795,Z2064,Z2064⟩,Z2787⟩,⟨⟨Z381,Z3885,Z381,Z381⟩,⟨Z1315,(R (R Z5263 u29 29) u93 93),Z1315,Z1315⟩,⟨(R u107 Z2276 107),Z7099,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2960⟩,⟨⟨(R u109 Z659 109),(R (R Z4534 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1617,Z5490,Z1617,Z1617⟩,⟨(R u113 Z2507 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1022,(R Z5066 u78 78),Z1022,Z1022⟩,⟨Z1949,(R (R Z5751 u29 29) u93 93),Z1949,Z1949⟩,⟨Z2680,(R (R Z7672 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z272,Z3763,Z272,Z272⟩,⟨(R u23 Z1154 23),(R Z5176 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2176,(R Z6892 u30 30),Z2176,Z2176⟩,Z2830⟩,⟨⟨Z429,(R (R (R Z4148 u29 29) u78 78) u93 93),Z429,Z429⟩,⟨(R u92 Z1347 92),Z5305,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2320 109),(R Z7176 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2986⟩,⟨⟨Z764,Z4674,Z764,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5617,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨(R u23 Z1058 23),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨(R Z1991 u104 104),Z5868,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2737,(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),Z2737,Z2737⟩⟩,⟨⟨Z309,Z3817,Z309,Z309⟩,⟨(R u32 (R u23 Z1206 23) 32),Z5196,(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,⟨(R u43 Z2223 43),Z6934,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2856⟩,⟨⟨Z484,(R (R Z4212 u29 29) u93 93),Z484,Z484⟩,⟨(R u92 Z1391 92),(R (R Z5367 u29 29) u93 93),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2338 45),Z7234,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4760 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,(R (R Z5657 u29 29) u93 93),Z1780,Z1780⟩,⟨Z2575,(R Z7453 u30 30),Z2575,Z2575⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z941 23),(R (R Z4838 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1858,(R (R Z5723 u29 29) u93 93),Z1858,Z1858⟩,⟨Z2642,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2642,Z2642⟩⟩,⟨⟨(R Z193 u76 76),Z3672,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1125,(R Z5136 u78 78),Z1125,Z1125⟩,⟨Z2052,(R Z6764 u16 16),Z2052,Z2052⟩,Z2774⟩,⟨⟨Z359,Z3868,Z359,Z359⟩,⟨Z1257,Z5243,Z1257,Z1257⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7033 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z558 107),(R (R Z4471 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R Z5456 u29 29) u93 93),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u92 Z3093 92)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,Z4881,Z996,Z996⟩,⟨(R Z1889 u104 104),(R (R Z5739 u29 29) u93 93),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2668,(R (R Z7631 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z255,Z3716,Z255,Z255⟩,⟨Z1141,(R Z5163 u78 78),Z1141,Z1141⟩,⟨Z2068,(R Z6820 u30 30),Z2068,Z2068⟩,(R u23 Z2796 23)⟩,⟨⟨Z387,(R Z3980 u78 78),Z387,Z387⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5267 u29 29) u93 93),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u45 Z2305 45),(R (R Z7139 u30 30) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z2965⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4539 u29 29) u93 93),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z5587 u29 29) u93 93),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2512 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1026 92),(R Z5070 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1962,Z5804,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z3771,Z285,Z285⟩,⟨(R u23 Z1158 23),(R Z5180 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2201,(R Z6917 u16 16),Z2201,Z2201⟩,(R Z2837 u87 87)⟩,⟨⟨(R u65 Z446 65),(R Z4160 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,Z5312,Z1351,Z1351⟩,⟨(R u109 Z2326 109),(R Z7193 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z2990⟩,⟨⟨Z774,Z4693,Z774,Z774⟩,⟨Z1746,Z5639,Z1746,Z1746⟩,⟨(R u49 Z2531 49),(R (R Z7410 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3618,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1091 u87 87),(R Z5098 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1995 u104 104),(R Z6252 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2749,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z330,Z3829,Z330,Z330⟩,⟨(R u32 Z1212 32),Z5204,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u107 Z2227 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4234,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u92 Z1395 92),(R (R Z5371 u29 29) u93 93),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2358 109),(R Z7257 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z894,(R Z4766 u78 78),Z894,Z894⟩,⟨(R u43 Z1789 43),(R (R Z5661 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3397,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z4848,Z970,Z970⟩,⟨Z1866,(R (R Z5727 u29 29) u93 93),Z1866,Z1866⟩,⟨Z2648,(R Z7569 u30 30),Z2648,Z2648⟩⟩,⟨⟨Z218,Z3682,Z218,Z218⟩,⟨Z1129,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1129,Z1129⟩,⟨Z2056,(R (R Z6773 u16 16) u104 104),Z2056,Z2056⟩,Z2779⟩,⟨⟨Z366,Z3877,Z366,Z366⟩,⟨(R Z1279 u29 29),Z5249,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2250 43),(R Z7055 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2946⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4520 u29 29) u93 93),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u32 Z1578 32),(R (R Z5460 u29 29) u93 93),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2484 u128 128),(R Z7320 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,Z4899,Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R (R Z5743 u29 29) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2672,(R Z7652 u30 30),Z2672,Z2672⟩⟩,⟨⟨Z262,Z3724,Z262,Z262⟩,⟨Z1145,(R Z5168 u78 78),Z1145,Z1145⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6849 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u23 Z2805 23)⟩,⟨⟨Z396,Z4020,Z396,Z396⟩,⟨(R u92 Z1336 92),Z5287,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2310 45),(R (R Z7157 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2975⟩,⟨⟨(R Z747 u16 16),(R (R Z4548 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z5600 u29 29) u93 93),(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3191⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1030 92),(R Z5080 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1975,Z5838,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3794,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1162 23),(R Z5186 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2205,(R (R Z6923 u16 16) u30 30),Z2205,Z2205⟩,Z2841⟩,⟨⟨(R u12 Z460 12),(R Z4176 u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1360,(R (R Z5352 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u45 Z2330 45),(R (R Z7214 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z2994⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z4704,(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1756,Z5645,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3633,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1096,(R Z5118 u78 78),Z1096,Z1096⟩,⟨Z2020,(R (R Z6346 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2757,(R (R Z7829 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z341,Z3847,Z341,Z341⟩,⟨(R u32 Z1219 32),(R (R Z5211 u29 29) u93 93),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u107 Z2232 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2870⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4308,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1412,Z5395,Z1412,Z1412⟩,⟨(R Z2381 u78 78),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u107 Z3041 107)⟩,⟨⟨Z908,Z4779,Z908,Z908⟩,⟨(R u107 Z1819 107),Z5682,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z927,(R (R Z4802 u29 29) u93 93),Z927,Z927⟩,⟨Z1841,Z5700,Z1841,Z1841⟩,⟨(R u113 Z2617 113),Z7507,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z179,Z3649,Z179,Z179⟩,⟨Z1105,(R Z5126 u78 78),Z1105,Z1105⟩,⟨Z2041,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2041,Z2041⟩,⟨Z2763,(R (R (R Z7842 u64 64) u104 104) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z350 u87 87),Z3859,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1246,Z5221,Z1246,Z1246⟩,⟨(R u107 Z2239 107),(R Z7001 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2889 u104 104)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4350,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R u92 (R Z1460 u76 76) 92) u96 96),Z5408,(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R u92 (R Z1460 u76 76) 92) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7291 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3054⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R Z4856 u29 29) u93 93),Z986,Z986⟩,⟨Z1879,(R (R Z5732 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2661,(R Z7602 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1134,Z1134⟩,⟨Z2061,Z6788,Z2061,Z2061⟩,Z2784⟩,⟨⟨(R Z378 u16 16),Z3882,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1304,(R (R Z5259 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u107 Z2271 107),Z7087,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2957⟩,⟨⟨(R u45 Z625 45),(R (R Z4531 u29 29) u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u23 Z1589 23),Z5475,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2495 49),(R Z7328 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1019,Z1019⟩,⟨Z1939,(R (R Z5748 u29 29) u93 93),Z1939,Z1939⟩,⟨Z2677,Z7665,Z2677,Z2677⟩⟩,⟨⟨Z269,Z3760,Z269,Z269⟩,⟨(R u23 Z1151 23),(R Z5173 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2819⟩,⟨⟨(R Z405 u104 104),(R Z4142 u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u92 Z1344 92),Z5301,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2315 109),(R Z7173 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2983⟩,⟨⟨Z755,Z4616,Z755,Z755⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5605 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1035 92),(R Z5086 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1988,Z5858,Z1988,Z1988⟩,⟨Z2731,(R (R Z7776 u30 30) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z299 u78 78),Z3811,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1168 23),(R Z5191 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2214 43),(R Z6929 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2850⟩,⟨⟨(R u12 Z472 12),Z4207,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u92 Z1388 92),(R (R Z5364 u29 29) u93 93),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2335 45),Z7230,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z2999⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4756 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,(R (R Z5654 u29 29) u93 93),Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4833,Z933,Z933⟩,⟨Z1850,(R (R Z5720 u29 29) u93 93),Z1850,Z1850⟩,⟨Z2636,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2636,Z2636⟩⟩,⟨⟨Z190,Z3656,Z190,Z190⟩,⟨Z1114,(R Z5132 u78 78),Z1114,Z1114⟩,⟨(R Z2047 u104 104),(R Z6739 u30 30),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2771,(R (R Z7850 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z354,Z3863,Z354,Z354⟩,⟨(R (R Z1251 u87 87) u96 96),Z5239,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u43 Z2243 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z554 107),Z4456,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u96 96),Z5448,(R (R u92 (R Z1465 u76 76) 92) u96 96),(R (R u92 (R Z1465 u76 76) 92) u96 96)⟩,⟨Z2435,(R Z7295 u16 16),Z2435,Z2435⟩,(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z4872,Z992,Z992⟩,⟨(R Z1886 u104 104),(R (R Z5736 u29 29) u93 93),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2665,(R (R (R Z7622 u64 64) u104 104) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z244,Z3712,Z244,Z244⟩,⟨Z1138,(R Z5159 u78 78),Z1138,Z1138⟩,⟨Z2065,Z6801,Z2065,Z2065⟩,Z2790⟩,⟨⟨Z382,Z3886,Z382,Z382⟩,⟨Z1316,(R (R Z5264 u29 29) u93 93),Z1316,Z1316⟩,⟨(R Z2294 u76 76),(R (R Z7106 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2962⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4535 u29 29) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z5496,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2508 113),(R Z7336 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1023 92),(R Z5067 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1955,(R (R Z5752 u29 29) u93 93),Z1955,Z1955⟩,⟨Z2681,(R (R (R Z7677 u64 64) u104 104) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z273,Z3764,Z273,Z273⟩,⟨(R u23 Z1155 23),(R Z5177 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2177,(R (R Z6900 u64 64) u128 128),Z2177,Z2177⟩,Z2834⟩,⟨⟨(R u65 Z434 65),(R Z4154 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1348 92),Z5306,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2322 109),(R Z7184 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2987⟩,⟨⟨Z767,Z4676,Z767,Z767⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5619,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3209⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R Z1067 u29 29),(R Z5093 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1992 u104 104),Z5869,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2742,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u23 Z310 23),Z3823,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1208 23),(R (R Z5197 u29 29) u93 93),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2224 43),(R Z6937 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2859⟩,⟨⟨Z495,Z4230,Z495,Z495⟩,⟨(R u92 Z1392 92),(R (R Z5368 u29 29) u93 93),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2339 45),(R (R Z7237 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R (R Z5658 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z7457 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z953 23),Z4840,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1859,(R (R Z5724 u29 29) u93 93),Z1859,Z1859⟩,⟨Z2645,(R (R Z7560 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z194,Z3675,Z194,Z194⟩,⟨Z1126,(R Z5137 u78 78),Z1126,Z1126⟩,⟨Z2053,(R Z6765 u16 16),Z2053,Z2053⟩,Z2775⟩,⟨⟨Z360,Z3874,Z360,Z360⟩,⟨Z1270,Z5245,Z1270,Z1270⟩,⟨(R u43 Z2247 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z559 u76 76),(R (R Z4472 u29 29) u93 93),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R Z5457 u29 29) u93 93),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7307 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u92 Z3094 92)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,Z4891,Z999,Z999⟩,⟨Z1890,(R (R Z5740 u29 29) u93 93),Z1890,Z1890⟩,⟨Z2669,(R (R Z7632 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨Z256,Z3719,Z256,Z256⟩,⟨Z1142,(R Z5164 u78 78),Z1142,Z1142⟩,⟨Z2069,Z6824,Z2069,Z2069⟩,(R u23 Z2797 23)⟩,⟨⟨Z390,Z4004,Z390,Z390⟩,⟨(R (R Z1333 u28 28) u30 30),Z5279,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 Z2306 45),(R Z7142 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2971⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4540 u29 29) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5593,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,(R Z5071 u78 78),Z1027,Z1027⟩,⟨Z1964,Z5809,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z286,Z3773,Z286,Z286⟩,⟨(R u23 Z1159 23),(R Z5181 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2202,(R Z6918 u16 16),Z2202,Z2202⟩,(R Z2838 u87 87)⟩,⟨⟨(R u65 Z449 65),(R Z4162 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1352,(R (R Z5316 u29 29) u93 93),Z1352,Z1352⟩,⟨(R u109 Z2327 109),(R (R Z7201 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z2991⟩,⟨⟨Z775,Z4695,Z775,Z775⟩,⟨Z1749,Z5641,Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z7411,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3619,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1093 u93 93),(R Z5099 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2006,(R Z6288 u16 16),Z2006,Z2006⟩,⟨Z2750,(R (R Z7817 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z331,Z3830,Z331,Z331⟩,⟨(R u32 Z1215 32),Z5206,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u107 Z2228 107),Z6959,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2865 u64 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4235,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1397,(R (R Z5372 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u109 Z2360 109),(R (R Z7259 u30 30) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z904,(R Z4767 u78 78),Z904,Z904⟩,⟨Z1807,(R (R Z5662 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u113 Z2602 113),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3399,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R Z4851 u29 29) u93 93),Z971,Z971⟩,⟨Z1867,(R (R Z5728 u29 29) u93 93),Z1867,Z1867⟩,⟨Z2651,Z7574,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1130,Z1130⟩,⟨Z2057,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2057,Z2057⟩,Z2780⟩,⟨⟨Z369,Z3878,Z369,Z369⟩,⟨Z1283,Z5250,Z1283,Z1283⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7056 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z2947⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4524 u29 29) u93 93),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u32 Z1579 32),(R (R Z5461 u29 29) u93 93),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7321 u16 16),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z4900,Z1008,Z1008⟩,⟨(R u109 Z1924 109),(R (R Z5744 u29 29) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2673,(R (R Z7654 u30 30) u104 104),Z2673,Z2673⟩⟩,⟨⟨Z263,Z3741,Z263,Z263⟩,⟨Z1146,(R Z5169 u78 78),Z1146,Z1146⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6850 u30 30) u104 104),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u23 Z2807 23)⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,⟨(R u92 Z1337 92),Z5290,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2311 45),(R Z7160 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2976⟩,⟨⟨(R Z748 u16 16),(R (R Z4549 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),(R (R Z5601 u29 29) u93 93),(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64)⟩,⟨(R u113 Z2518 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R Z5082 u78 78),Z1031,Z1031⟩,⟨Z1976,Z5853,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3795,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1163 23),(R Z5187 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2206,(R Z6924 u16 16),Z2206,Z2206⟩,Z2843⟩,⟨⟨(R u12 Z463 12),(R Z4182 u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1383 u28 28),Z5354,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2331 45),Z7215,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z2995⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z4706,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1768,Z5646,Z1768,Z1768⟩,⟨(R u113 Z2552 113),(R Z7425 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3252⟩⟩,⟨⟨⟨Z164,Z3635,Z164,Z164⟩,⟨Z1098,(R Z5119 u78 78),Z1098,Z1098⟩,⟨Z2021,(R (R Z6530 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2758,(R (R Z7831 u64 64) u128 128),Z2758,Z2758⟩⟩,⟨⟨Z344,Z3848,Z344,Z344⟩,⟨(R u32 Z1221 32),Z5213,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u107 Z2233 107),(R Z6973 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2873⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨(R u92 Z1441 92),Z5402,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7271 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z920,Z4780,Z920,Z920⟩,⟨(R u107 Z1827 107),Z5686,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,Z4806,Z930,Z930⟩,⟨Z1844,Z5701,Z1844,Z1844⟩,⟨Z2626,(R (R Z7511 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z186,Z3651,Z186,Z186⟩,⟨Z1107,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1107,Z1107⟩,⟨(R Z2043 u104 104),(R Z6715 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2764,(R (R Z7845 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z351 u87 87),Z3860,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1248 u87 87) u96 96),Z5235,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u107 Z2240 107),(R (R Z7003 u30 30) u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z2890 u104 104) u128 128)⟩,⟨⟨(R u43 Z531 43),(R (R Z4425 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u92 Z1461 92) u96 96),Z5411,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7292 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨(R Z988 u87 87),(R (R Z4857 u29 29) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1883,(R (R Z5733 u29 29) u93 93),Z1883,Z1883⟩,⟨Z2662,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z233 65),Z3694,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1135,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1135,Z1135⟩,⟨Z2062,(R (R Z6792 u64 64) u128 128),Z2062,Z2062⟩,Z2785⟩,⟨⟨(R Z379 u16 16),Z3883,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1305 u93 93),(R (R Z5260 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2273 107),(R (R Z7094 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2958⟩,⟨⟨(R u45 Z627 45),(R (R Z4532 u29 29) u93 93),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u23 Z1590 23),Z5478,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2505 49),(R Z7330 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1020 92),(R Z5064 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1943,(R (R Z5749 u29 29) u93 93),Z1943,Z1943⟩,⟨Z2678,(R (R Z7666 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z270,Z3761,Z270,Z270⟩,⟨(R u23 Z1152 23),(R Z5174 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2155,Z6884,Z2155,Z2155⟩,Z2821⟩,⟨⟨Z406,(R Z4144 u78 78),Z406,Z406⟩,⟨(R u92 Z1345 92),Z5302,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2316 109),(R Z7174 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2984⟩,⟨⟨Z756,Z4618,Z756,Z756⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5606 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R Z5087 u78 78),Z1038,Z1038⟩,⟨Z1989,Z5862,Z1989,Z1989⟩,⟨Z2734,(R Z7777 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨Z1201,(R Z5192 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2221 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2852⟩,⟨⟨(R u12 Z475 12),(R (R Z4209 u29 29) u93 93),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u92 Z1389 92),(R (R Z5365 u29 29) u93 93),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2336 45),Z7231,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4757 u29 29) u78 78) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,(R (R Z5655 u29 29) u93 93),Z1775,Z1775⟩,⟨(R u113 Z2557 113),(R Z7435 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z4835,Z934,Z934⟩,⟨Z1853,(R (R Z5721 u29 29) u93 93),Z1853,Z1853⟩,⟨Z2639,(R (R Z7545 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R Z191 u76 76),Z3660,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1122,(R Z5133 u78 78),Z1122,Z1122⟩,⟨Z2050,(R Z6748 u16 16),Z2050,Z2050⟩,⟨Z2772,(R (R Z7852 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z356,Z3864,Z356,Z356⟩,⟨(R (R Z1252 u87 87) u96 96),Z5241,(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R u43 Z2244 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z556 107),(R (R Z4469 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1563,Z5451,Z1563,Z1563⟩,⟨(R Z2456 u64 64),(R (R Z7298 u16 16) u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,Z4875,Z993,Z993⟩,⟨Z1887,(R (R Z5737 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2666,(R (R Z7626 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z247,Z3713,Z247,Z247⟩,⟨Z1139,(R Z5161 u78 78),Z1139,Z1139⟩,⟨Z2066,(R Z6809 u30 30),Z2066,Z2066⟩,Z2793⟩,⟨⟨Z384,(R (R Z3930 u29 29) u93 93),Z384,Z384⟩,⟨Z1317,(R (R Z5265 u29 29) u93 93),Z1317,Z1317⟩,⟨(R u45 Z2300 45),(R Z7109 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2963⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4536 u29 29) u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z5498,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2509 113),(R Z7338 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1024 92),(R Z5068 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1956,Z5792,Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨(R u23 Z1156 23),(R Z5178 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2178,Z6905,Z2178,Z2178⟩,(R Z2835 u87 87)⟩,⟨⟨(R u65 Z437 65),(R Z4156 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1349 92),Z5308,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2323 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z2988⟩,⟨⟨Z772,Z4680,Z772,Z772⟩,⟨Z1731,Z5632,Z1731,Z1731⟩,⟨(R u49 Z2529 49),Z7399,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3616,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5094 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1993 u104 104),(R (R Z6230 u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2746,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R u23 Z320 23),Z3826,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u32 (R u23 Z1209 23) 32),Z5202,(R u32 (R u23 Z1209 23) 32),(R u32 (R u23 Z1209 23) 32)⟩,⟨(R u43 Z2225 43),Z6942,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2861 u64 64)⟩,⟨⟨Z505,Z4232,Z505,Z505⟩,⟨(R u92 Z1393 92),(R (R Z5369 u29 29) u93 93),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2356 109),(R Z7239 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4764 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R (R Z5659 u29 29) u93 93),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z7459 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3394,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z954 23),Z4841,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1861,(R (R Z5725 u29 29) u93 93),Z1861,Z1861⟩,⟨Z2646,(R (R Z7563 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z195 1),Z3677,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1127,Z1127⟩,⟨Z2054,(R Z6766 u16 16),Z2054,Z2054⟩,Z2776⟩,⟨⟨Z363,Z3875,Z363,Z363⟩,⟨(R Z1275 u29 29),Z5246,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2248 43),(R (R Z7052 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4478,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1572,(R (R Z5458 u29 29) u93 93),Z1572,Z1572⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7308 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,Z4894,Z1001,Z1001⟩,⟨(R u45 Z1892 45),(R (R Z5741 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,Z7635,Z2670,Z2670⟩⟩,⟨⟨Z258,Z3721,Z258,Z258⟩,⟨Z1143,(R Z5165 u78 78),Z1143,Z1143⟩,⟨Z2072,(R (R Z6828 u64 64) u128 128),Z2072,Z2072⟩,Z2801⟩,⟨⟨Z391,(R (R Z4008 u29 29) u93 93),Z391,Z391⟩,⟨(R u92 Z1334 92),Z5280,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 Z2307 45),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2972⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4544 u29 29) u93 93),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32),Z5597,(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32),(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32)⟩,⟨(R u113 Z2515 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1028,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1028,Z1028⟩,⟨Z1965,Z5810,Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,⟨(R u23 Z1160 23),(R Z5182 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2203,(R Z6919 u16 16),Z2203,Z2203⟩,(R Z2839 u87 87)⟩,⟨⟨Z455,(R Z4166 u78 78),Z455,Z455⟩,⟨Z1353,Z5344,Z1353,Z1353⟩,⟨(R u109 Z2328 109),(R Z7206 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z2992⟩,⟨⟨Z776,Z4701,Z776,Z776⟩,⟨Z1754,Z5642,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z7414 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3620,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5101 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2017,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2017,Z2017⟩,⟨Z2754,(R (R (R Z7822 u64 64) u104 104) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z333,Z3831,Z333,Z333⟩,⟨(R u32 Z1216 32),Z5209,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u107 Z2229 107),(R Z6962 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z509 u76 76),Z4236,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1403,Z5382,Z1403,Z1403⟩,⟨(R u109 Z2361 109),(R Z7260 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z906,Z4771,Z906,Z906⟩,⟨(R u107 Z1815 107),Z5672,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3401,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z983 u87 87),(R (R Z4853 u29 29) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1873,(R (R Z5729 u29 29) u93 93),Z1873,Z1873⟩,⟨Z2652,(R (R Z7577 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1131,Z1131⟩,⟨Z2058,Z6779,Z2058,Z2058⟩,Z2781⟩,⟨⟨Z372,Z3879,Z372,Z372⟩,⟨Z1284,Z5252,Z1284,Z1284⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z2949⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4528 u29 29) u93 93),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u32 (R u23 Z1580 23) 32),(R (R Z5462 u29 29) u93 93),(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z7323 u16 16) u30 30),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,Z4901,Z1016,Z1016⟩,⟨(R u109 Z1925 109),(R (R Z5745 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2674,(R Z7656 u30 30),Z2674,Z2674⟩⟩,⟨⟨Z265,Z3756,Z265,Z265⟩,⟨Z1147,(R Z5170 u78 78),Z1147,Z1147⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6851 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2815⟩,⟨⟨(R Z401 u104 104),Z4044,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1340,Z5292,Z1340,Z1340⟩,⟨(R u45 Z2312 45),(R (R Z7166 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2978⟩,⟨⟨(R Z749 u16 16),(R (R Z4550 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R Z5602 u29 29) u93 93),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64)⟩,⟨(R u113 Z2521 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1032 92),(R Z5083 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1979,Z5854,Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z296,Z3799,Z296,Z296⟩,⟨(R u23 Z1164 23),(R Z5188 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2210 43),(R Z6925 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2844⟩,⟨⟨Z469,(R Z4184 u78 78),Z469,Z469⟩,⟨(R Z1384 u28 28),Z5355,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2332 45),(R Z7218 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z2996⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4716,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1770,Z5647,Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z7426,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3255⟩⟩,⟨⟨⟨Z173,Z3637,Z173,Z173⟩,⟨Z1099,(R Z5120 u78 78),Z1099,Z1099⟩,⟨Z2022,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2022,Z2022⟩,⟨Z2759,(R (R (R Z7836 u64 64) u104 104) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R Z347 u87 87),Z3849,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1239,Z5216,Z1239,Z1239⟩,⟨(R u107 Z2234 107),Z6978,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2879⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R Z4326 u29 29) u93 93),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u92 Z1443 92),Z5403,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7277 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z921,Z4787,Z921,Z921⟩,⟨(R u107 Z1828 107),Z5693,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R Z7492 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3363,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z4812,Z931,Z931⟩,⟨Z1847,Z5707,Z1847,Z1847⟩,⟨Z2628,Z7517,Z2628,Z2628⟩⟩,⟨⟨(R Z188 u76 76),Z3653,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1108,(R Z5129 u78 78),Z1108,Z1108⟩,⟨(R Z2044 u104 104),(R Z6722 u30 30),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2769,(R (R Z7847 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u87 87),Z3861,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1249 u87 87) u96 96),(R (R Z5236 u29 29) u93 93),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u107 Z2241 107),(R Z7005 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z2891 u104 104) u128 128)⟩,⟨⟨(R u43 Z532 43),(R (R Z4428 u29 29) u93 93),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u96 96),Z5412,(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R u92 (R Z1462 u76 76) 92) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7293 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3436,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R Z4858 u29 29) u93 93),Z989,Z989⟩,⟨(R Z1884 u104 104),(R (R Z5734 u29 29) u93 93),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2663,(R (R Z7611 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z237 65),Z3708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1136,(R Z5157 u78 78),Z1136,Z1136⟩,⟨Z2063,Z6794,Z2063,Z2063⟩,Z2786⟩,⟨⟨Z380,Z3884,Z380,Z380⟩,⟨Z1307,(R (R Z5262 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u107 Z2274 107),(R Z7098 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2959⟩,⟨⟨(R u109 Z657 109),(R (R Z4533 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1592 23),Z5484,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2506 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,(R Z5065 u78 78),Z1021,Z1021⟩,⟨Z1947,(R (R Z5750 u29 29) u93 93),Z1947,Z1947⟩,⟨Z2679,Z7669,Z2679,Z2679⟩⟩,⟨⟨Z271,Z3762,Z271,Z271⟩,⟨(R u23 Z1153 23),(R Z5175 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2175,(R Z6885 u16 16),Z2175,Z2175⟩,Z2827⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1346 92),Z5303,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2317 109),(R Z7175 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2985⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5607 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1045 23),(R Z5090 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R Z1990 u104 104),Z5864,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2736,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u23 Z308 23),Z3816,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u32 (R u23 Z1203 23) 32),Z5195,(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,⟨(R u43 Z2222 43),Z6933,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2853⟩,⟨⟨Z478,(R (R Z4211 u29 29) u93 93),Z478,Z478⟩,⟨(R u92 Z1390 92),(R (R Z5366 u29 29) u93 93),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2337 45),Z7233,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,(R (R Z5656 u29 29) u93 93),Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4836,Z936,Z936⟩,⟨Z1856,(R (R Z5722 u29 29) u93 93),Z1856,Z1856⟩,⟨Z2640,(R (R Z7551 u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨(R Z192 u76 76),Z3671,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1124,(R Z5135 u78 78),Z1124,Z1124⟩,⟨Z2051,Z6750,Z2051,Z2051⟩,Z2773⟩,⟨⟨Z357,Z3866,Z357,Z357⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨(R u43 Z2245 43),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z557 107),(R (R Z4470 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R Z5455 u29 29) u93 93),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R Z2457 u16 16),(R Z7300 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u92 Z3087 92)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,Z4879,Z995,Z995⟩,⟨(R Z1888 u104 104),(R (R Z5738 u29 29) u93 93),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2667,(R (R Z7629 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z249,Z3715,Z249,Z249⟩,⟨Z1140,(R Z5162 u78 78),Z1140,Z1140⟩,⟨Z2067,(R (R Z6817 u64 64) u128 128),Z2067,Z2067⟩,Z2795⟩,⟨⟨Z385,(R Z3978 u78 78),Z385,Z385⟩,⟨Z1327,(R (R Z5266 u29 29) u93 93),Z1327,Z1327⟩,⟨(R u45 Z2301 45),(R (R Z7127 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2964⟩,⟨⟨(R Z693 u16 16),(R (R Z4537 u29 29) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1621 u93 93) u96 96),Z5499,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2511 113),(R Z7339 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨Z1025,(R Z5069 u78 78),Z1025,Z1025⟩,⟨Z1959,Z5802,Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z7683,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,Z3767,Z277,Z277⟩,⟨(R u23 Z1157 23),(R Z5179 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2197,(R (R Z6916 u64 64) u128 128),Z2197,Z2197⟩,(R Z2836 u87 87)⟩,⟨⟨(R u65 Z440 65),(R Z4158 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z5309,Z1350,Z1350⟩,⟨(R u109 Z2325 109),Z7190,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z2989⟩,⟨⟨Z773,Z4688,Z773,Z773⟩,⟨Z1742,Z5638,Z1742,Z1742⟩,⟨(R u49 Z2530 49),Z7406,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3617,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5095 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1994,(R Z6236 u16 16),Z1994,Z1994⟩,⟨Z2748,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z328,Z3828,Z328,Z328⟩,⟨(R u32 (R u23 Z1210 23) 32),Z5203,(R u32 (R u23 Z1210 23) 32),(R u32 (R u23 Z1210 23) 32)⟩,⟨(R u107 Z2226 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2862 u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4233,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u92 Z1394 92),(R (R Z5370 u29 29) u93 93),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2357 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4765 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R (R Z5660 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,Z4847,Z960,Z960⟩,⟨Z1862,(R (R Z5726 u29 29) u93 93),Z1862,Z1862⟩,⟨Z2647,(R (R Z7566 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1128,Z1128⟩,⟨Z2055,(R Z6767 u16 16),Z2055,Z2055⟩,Z2778⟩,⟨⟨Z365,Z3876,Z365,Z365⟩,⟨Z1278,(R (R Z5247 u29 29) u93 93),Z1278,Z1278⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7053 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z2942⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4492,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u32 (R u23 Z1577 23) 32),(R (R Z5459 u29 29) u93 93),(R u32 (R u23 Z1577 23) 32),(R u32 (R u23 Z1577 23) 32)⟩,⟨(R Z2483 u104 104),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,Z4898,Z1002,Z1002⟩,⟨(R u45 Z1905 45),(R (R Z5742 u29 29) u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2671,(R (R Z7642 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z261,Z3722,Z261,Z261⟩,⟨Z1144,(R Z5166 u78 78),Z1144,Z1144⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6834,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u23 Z2802 23)⟩,⟨⟨Z393,Z4016,Z393,Z393⟩,⟨(R u92 Z1335 92),Z5283,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2309 45),Z7149,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2973⟩,⟨⟨Z724,(R (R Z4545 u29 29) u93 93),Z724,Z724⟩,⟨(R (R u32 (R (R Z1647 u28 28) u30 30) 32) u64 64),(R (R Z5599 u29 29) u93 93),(R (R u32 (R (R Z1647 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1647 u28 28) u30 30) 32) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1029 92),(R Z5079 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1967,Z5830,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z7703 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,Z3793,Z292,Z292⟩,⟨(R u23 Z1161 23),(R Z5185 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2204,(R Z6920 u16 16),Z2204,Z2204⟩,Z2840⟩,⟨⟨Z459,(R Z4168 u78 78),Z459,Z459⟩,⟨Z1358,Z5346,Z1358,Z1358⟩,⟨Z2329,Z7210,Z2329,Z2329⟩,Z2993⟩,⟨⟨Z812,Z4703,Z812,Z812⟩,⟨Z1755,Z5643,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z7419,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3632,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1095,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1095,Z1095⟩,⟨Z2018,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2018,Z2018⟩,⟨Z2756,(R (R Z7826 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z335,Z3842,Z335,Z335⟩,⟨(R u32 Z1218 32),Z5210,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u107 Z2230 107),Z6967,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2867⟩,⟨⟨(R Z510 u78 78),(R (R Z4272 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1404,Z5392,Z1404,Z1404⟩,⟨(R u109 Z2363 109),(R Z7263 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z907,(R (R Z4773 u29 29) u93 93),Z907,Z907⟩,⟨(R u107 Z1818 107),Z5679,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3418,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z984 u87 87),(R (R Z4854 u29 29) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1877,(R (R Z5730 u29 29) u93 93),Z1877,Z1877⟩,⟨Z2659,(R Z7597 u30 30),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z227 65),Z3686,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1132,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1132,Z1132⟩,⟨Z2059,Z6781,Z2059,Z2059⟩,Z2782⟩,⟨⟨(R Z374 u16 16),Z3880,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1301 u93 93),Z5253,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2269 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2952⟩,⟨⟨Z618,(R (R Z4529 u29 29) u93 93),Z618,Z618⟩,⟨(R u32 (R u23 Z1581 23) 32),(R (R Z5463 u29 29) u93 93),(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,⟨(R u49 Z2490 49),(R Z7325 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1017 92),(R Z5057 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 Z1930 109),(R (R Z5746 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,(R Z7657 u30 30),Z2675,Z2675⟩⟩,⟨⟨Z267,Z3758,Z267,Z267⟩,⟨(R u23 Z1149 23),(R Z5171 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2816⟩,⟨⟨(R Z402 u104 104),(R Z4126 u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨(R u109 Z2313 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2979⟩,⟨⟨Z752,(R (R Z4551 u29 29) u93 93),Z752,Z752⟩,⟨(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z5603 u29 29) u93 93),(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64)⟩,⟨Z2522,(R (R Z7383 u16 16) u104 104),Z2522,Z2522⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1033 92),(R Z5084 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1986,Z5856,Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R Z7772 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3800,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1166 23),(R Z5189 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2212 43),(R Z6927 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2846⟩,⟨⟨(R u12 Z470 12),Z4194,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1385 u28 28),Z5356,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2333 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z2997⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z4752 u78 78),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z1771,Z5648,Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z7429,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z174,Z3639,Z174,Z174⟩,⟨Z1101,(R Z5121 u78 78),Z1101,Z1101⟩,⟨Z2035,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2035,Z2035⟩,⟨Z2760,(R (R (R Z7839 u64 64) u104 104) u128 128),Z2760,Z2760⟩⟩,⟨⟨Z348,Z3854,Z348,Z348⟩,⟨Z1240,Z5217,Z1240,Z1240⟩,⟨(R u107 Z2235 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z4328 u29 29) u93 93),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u92 Z1448 92),Z5406,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z922,(R (R Z4788 u29 29) u93 93),Z922,Z922⟩,⟨Z1833,Z5696,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28616 ok28616)
