import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 765702100364902436) (lf 57349)) (node (lf 57728186064937) (lf 1144026468625399884) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710733) (lf 7379508371979579588652) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 1144046255204073556) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13490004101) (lf 3440993) (lf 1062942977795948586) (lf 13490004101)) (node (lf 3288703017) (lf 918834384642424860) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556937) (lf 900818887158333492) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 1044909887320424456) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 10939432988) (lf 12617924658) (lf 10134659219)) (node (lf 1107986125593821334) (lf 8855193846986918133790) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007699) (lf 9298276005921082507318) (lf 1007699) (lf 1007699)) (node (lf 1135043461982863588) (lf 765699907113009166) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8191075032088930599054) (lf 12886237248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55531042054213) (lf 9372026940224896368670) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 9150512907644345892928) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 103365100175396) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597579) (lf 3277113) (lf 8707664933691781955620) (lf 1597579)) (node (lf 128654337392778) (lf 1144037463741677664) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886822541) (lf 136350985551916) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 122606552743972) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3244397) (lf 107763548586026) (lf 11476787339)) (node (lf 100617462112403) (lf 16912449564) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632900) (lf 1008905279020630068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 9002677717688710758412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080563219) (lf 1008913529518686238) (lf 16375513144) (lf 2080563219)) (node (lf 139101174472877) (lf 9297969747952281223198) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056347) (lf 136352864600136) (lf 2056347) (lf 2056347)) (node (lf 16712130743) (lf 87970862727188) (lf 16712130743) (lf 16712130743))) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 6912811079) (lf 8264961092519480180776) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 9372081002112122585152) (lf 7315693605) (lf 7315693605)) (node (lf 140204578824383) (lf 882798996190953514) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 107763145932836) (lf 11074084997)) (node (lf 130304812884139) (lf 1008893184392282140) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967755) (lf 9372026947921477763116) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 1826864) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758472325) (lf 3449251) (lf 129749620293680) (lf 13758472325)) (node (lf 31339638464533) (lf 1135017065582231580) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038938879508502) (lf 12214501430) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507124990184) (lf 91268860657676) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14563844233) (lf 11544059948) (lf 16376103028) (lf 14563844233)) (node (lf 69823216672799) (lf 138549069316126) (lf 69823216672799) (lf 69823216672799)) (node (lf 138553499295948) (lf 16107044948) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496542763149099064) (lf 8707628896098669903892) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125906229502117) (lf 900827140743299136) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135164195684672269221896) (lf 7600923341861002149928) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 9371954905720602493000) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 12617777208) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 801731996895559718) (lf 13355835527)) (node (lf 4228259879) (lf 918828887084204060) (lf 4228259879) (lf 4228259879)) (node (lf 62128917192783) (lf 12080283700) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 87970057486344) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14026924173) (lf 3506559) (lf 1044942872669356080) (lf 14026924173)) (node (lf 846776247694688404) (lf 138546787287068) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288981) (lf 8265042165009354391606) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867061) (lf 103363488710668) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1279038238836817932) (lf 1135014320561684532) (lf 9003074085033454960744) (lf 1279038238836817932)) (node (lf 175926223028280) (lf 9371846796239801221150) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764496) (lf 900825484228100160) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 16980599027) (lf 1098959680723943444) (lf 16980599027) (lf 16980599027))) (node (node (lf 1384489) (lf 1144019869408149568) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 9371864816135868874792) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 9372081008709192351820) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391773) (lf 1062977066146562152) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 9002776810074652622884) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 123151745450019) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 9150395803058917769260) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 9298276037806919712880) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1646729) (lf 3539297) (lf 9002812842170206535722) (lf 1646729)) (node (lf 7583703081) (lf 1080963973643681820) (lf 7583703081) (lf 7583703081)) (node (lf 15101206733) (lf 9371846808334429126708) (lf 15101206733) (lf 15101206733)) (node (lf 140203773452495) (lf 936852085713534984) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 136352529055772) (lf 107764756545592) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 774706002963824670) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608356753915930) (lf 113262583201856) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513980596) (lf 846770197963816974) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8191210140077751713934) (lf 13423370312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 9150359772062875484200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1080969471202066496) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 11007164452) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3440961) (lf 936838887815708708) (lf 872488965)) (node (lf 59926672416811) (lf 1135043458626453624) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707800064226900869260) (lf 8855337969871575646252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 1044957720103157796) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932939) (lf 3375473) (lf 9003074050948594499626) (lf 42333143932939)) (node (lf 819754100241744018) (lf 927847081589604380) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 729171) (lf 8855446060660679245876) (lf 729171) (lf 729171)) (node (lf 62129454063665) (lf 87970325856268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302679) (lf 11275624488) (lf 1071961177536184382) (lf 1302679)) (node (lf 138551351550124) (lf 819741999237611550) (lf 138551351550124) (lf 138551351550124)) (node (lf 6510321741) (lf 123158993305676) (lf 6510321741) (lf 6510321741)) (node (lf 17114783927) (lf 10738630676) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 16107724912) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 105564391079976) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 9150503904843137646664) (lf 15906709733) (lf 15906709733)) (node (lf 1148555359906676926) (lf 1098971778305130538) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 129753378816036) (lf 13221601413)) (node (lf 130303739076749) (lf 1144001175226662940) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 7527091336166825705524) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639725) (lf 127558314950712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080497675) (lf 3219847) (lf 107764756545584) (lf 2080497675)) (node (lf 11363716797751741530132) (lf 1080976068271767580) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023641) (lf 138550679928886) (lf 2023641) (lf 2023641)) (node (lf 132506990739664) (lf 846770197829599244) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 118757323341960) (lf 1008913530458210348) (lf 8560226106682844512324) (lf 118757323341960)) (node (lf 140200686117023) (lf 7600923336363444011038) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 131956428636256) (lf 778271) (lf 778271)) (node (lf 136905708437736) (lf 81367618945044) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8412526037914533249156) (lf 927847087293972544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 9150449844055423057960) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 9372062992111659581512) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 134151156957240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1098969576328593446) (lf 1122313)) (node (lf 7449600049) (lf 900818886352863260) (lf 7449600049) (lf 7449600049)) (node (lf 62128917192777) (lf 138550545711156) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 747672308155727880) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805682313) (lf 92369915805724) (lf 13959299120) (lf 10805682313)) (node (lf 1499191) (lf 1144037459110920220) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 9298077847537477845046) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300565) (lf 9395699724) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10478164980977407000588) (lf 13087719478) (lf 130857722298476) (lf 10478164980977407000588)) (node (lf 106115691421857) (lf 9371864810638310735902) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976446263456) (lf 9298059838636526469184) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1144052860663513322) (lf 12617678868) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 31339370061863) (lf 1008916280780783688) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 1080956277062533160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404873) (lf 1144027563506171982) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522845) (lf 1071986464424575084) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 103365099257892) (lf 1335429)) (node (lf 127554691580068) (lf 136352529055828) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114897932) (lf 9371765739143089799212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052578913616040) (lf 950349690724188172) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739467) (lf 3309923) (lf 855787294702420010) (lf 1006739467)) (node (lf 62126769446957) (lf 12885426204) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948553) (lf 9150503893848021368884) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374734) (lf 107761266884616) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46731190509573) (lf 10940039198) (lf 12751192120) (lf 46731190509573)) (node (lf 35737953542185) (lf 98966650126366) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 136352327729216) (lf 2056413) (lf 2056413)) (node (lf 8121147495) (lf 9529851918) (lf 8121147495) (lf 8121147495))) (node (node (lf 12953329823) (lf 13826023502) (lf 12953329823) (lf 12953329823)) (node (lf 125907571875973) (lf 8264952085320225423400) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 8855446067257749012544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9335178535360133824700) (lf 103365234393126) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 11006312484) (lf 1409392645)) (node (lf 26941055082509) (lf 810734797835190300) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9150503889449974857772) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 14966620196) (lf 1941613) (lf 1941613))) (node (node (lf 9887797112474035109892) (lf 3506545) (lf 103366038798384) (lf 9887797112474035109892)) (node (lf 1089971177395601554) (lf 1116998268757737500) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 680007) (lf 9298239976024551850036) (lf 680007) (lf 680007)) (node (lf 13577312605488510795824) (lf 6272631652368769122316) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282159251) (lf 918841537642201128) (lf 13154877508) (lf 12282159251)) (node (lf 4362592311) (lf 105563719991326) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 139651667968076) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393833) (lf 738671706507608084) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88253503491431971867082756) (lf 16644595832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 11274977320) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 8855365006862502707272) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 12617777200) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3408207) (lf 91263223595046) (lf 1105927)) (node (lf 1062944631225090188) (lf 864783491727163420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125265038) (lf 8855256909476329340980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 127557510332520) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480971) (lf 3441021) (lf 130854501072944) (lf 10671480971)) (node (lf 134702859460787) (lf 113255335444508) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728663) (lf 7600923349557583544374) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 801717702841729036) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080612379) (lf 13087703092) (lf 127556503011396) (lf 2080612379)) (node (lf 1144019871287656606) (lf 9150449838557864919070) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826975) (lf 136355548954736) (lf 1826975) (lf 1826975)) (node (lf 136905574121688) (lf 1098959680723877908) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906181) (lf 900812290088566824) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 9298086866831360507980) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 134153036365940) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188989886728839174) (lf 3490135) (lf 114360350015526) (lf 1188989886728839174)) (node (lf 4228210703) (lf 1008905279020367900) (lf 4228210703) (lf 4228210703)) (node (lf 132505178595533) (lf 7600923348458071916596) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523751535) (lf 846770197561163784) (lf 8523751535) (lf 8523751535))) (node (node (lf 87970460827784) (lf 1335324) (lf 1099008059235991600) (lf 87970460827784)) (node (lf 93696104703966975552176150) (lf 1135043453861691420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843417) (lf 1008906378532257846) (lf 1843417) (lf 1843417)) (node (lf 112434676543674628493180980) (lf 1098981672567603212) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10551960982613777399830) (lf 1008906383028650038) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953567392) (lf 1008893184392724510) (lf 12953567392) (lf 12953567392)) (node (lf 942183) (lf 8265060184905422045248) (lf 942183) (lf 942183)) (node (lf 1711436586065756268) (lf 129752305074196) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 9298167911833444024360) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 9150666037728258162766) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473695) (lf 747687701318516772) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1062939679261065252) (lf 1335431)) (node (lf 94569476931722) (lf 1080987068958376032) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724033677) (lf 113261241024556) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 1004392886789505044) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3309929) (lf 1071960076816597034) (lf 10403029131)) (node (lf 11289650596080848748562) (lf 688156) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1728707) (lf 8265069185507607035956) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 666609713886167052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925139) (lf 878307491057238046) (lf 1062963868517138488) (lf 12147925139)) (node (lf 11511056563710617616424) (lf 810734799982854174) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056403) (lf 113263120072776) (lf 2056403) (lf 2056403)) (node (lf 8523800631) (lf 12617629710) (lf 8523800631) (lf 8523800631))) (node (node (lf 1843361) (lf 1597524) (lf 1843361) (lf 1843361)) (node (lf 1026930679425286276) (lf 9371756729744811786280) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 9150666030031676768320) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 93469226172458) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 1098981674178215972) (lf 4630683653)) (node (lf 103915460059301) (lf 900806791724777500) (lf 103915460059301) (lf 103915460059301)) (node (lf 100948774286038799349235726) (lf 1080958476085788716) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 122607492284464) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797121271134789636) (lf 3252619) (lf 11945787440) (lf 9887797121271134789636)) (node (lf 64325255864371) (lf 927851479636181020) (lf 64325255864371) (lf 64325255864371)) (node (lf 778263) (lf 105565330604086) (lf 778263) (lf 778263)) (node (lf 132507192107217) (lf 846766899294666764) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805764245) (lf 1080956280485314600) (lf 13960183888) (lf 10805764245)) (node (lf 8523358271) (lf 10603888670) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 136353267253326) (lf 8389369885) (lf 8389369885)) (node (lf 13872496543863466164280) (lf 90169885884436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95119098552453) (lf 17046986878) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 138549740404776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1144024264971288648) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 1310768) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 1044926379994775590) (lf 9597689991)) (node (lf 3288686631) (lf 1080956277062172700) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412365) (lf 105565196386356) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 14966833214) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892837519) (lf 3383707) (lf 1062953972912341040) (lf 13892837519)) (node (lf 103915996881045) (lf 1135020364117164060) (lf 103915996881045) (lf 103915996881045)) (node (lf 1630359) (lf 9150449851752004452406) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 1098955282677366796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2080595979) (lf 1008905283517022260) (lf 8707908152260916215888) (lf 2080595979)) (node (lf 1581121) (lf 900806792530427934) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 139654620758136) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8389615723) (lf 9002812830075578630164) (lf 8389615723) (lf 8389615723))) (node (node (lf 1035927981128999074) (lf 1080971125838446656) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443769540) (lf 9371846801737359360040) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 9298167931624653324364) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 936856485370658884) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11342520455) (lf 3539291) (lf 93462246850602) (lf 11342520455)) (node (lf 7449600039) (lf 1144013269854748700) (lf 7449600039) (lf 7449600039)) (node (lf 14027448521) (lf 9150449850652492824628) (lf 14027448521) (lf 14027448521)) (node (lf 8523735143) (lf 936823494652854280) (lf 8523735143) (lf 8523735143))) (node (node (lf 114359947870344) (lf 107215269134364) (lf 1062947375842525234) (lf 114359947870344)) (node (lf 135802505322663) (lf 6715371534432717832222) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 9298167919530025418806) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 8707908114877520871436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88521357615247) (lf 1080971125167358006) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630403) (lf 1144001175227105310) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9371864829330008408128) (lf 1990885) (lf 1990885)) (node (lf 1711436585663037532) (lf 765702107344224292) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 57727649128485) (lf 1080976073842098252) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 9298275998224501112872) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 1080987063388209236) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227941) (lf 8560036937906308562980) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 846770199440212004) (lf 90117)) (node (lf 57727649128457) (lf 1008919577168183374) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 1135043453861691476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11342520453) (lf 3473761) (lf 1098971775351783466) (lf 11342520453)) (node (lf 4362477613) (lf 927841584031383580) (lf 4362477613) (lf 4362477613)) (node (lf 132505178579145) (lf 8265042163909842763828) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 9127264264) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 13086916636) (lf 104465550524466) (lf 10403094675)) (node (lf 1107989974220062870) (lf 9297915704756752678942) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007691) (lf 9372080996614564446262) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618513076) (lf 10738581518) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140627843104918) (lf 12885450816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734143692805) (lf 9298275992726942973982) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 9298086860234290741312) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 1044925284241702948) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3350935) (lf 9002812838871671652388) (lf 1335443)) (node (lf 1417261) (lf 1117024659922944112) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 138550008840236) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 950357388916310052) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3309933) (lf 114360618450986) (lf 11476885643)) (node (lf 133602945179827) (lf 17046683676) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762089264516544363790356) (lf 1080962874132299828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 81373255860236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080563207) (lf 1080971123556745246) (lf 882809993186279486) (lf 2080563207)) (node (lf 139100905971885) (lf 100066161770526) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224371956932425629850) (lf 138551887888456) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783987) (lf 87970862792724) (lf 17114783987) (lf 17114783987))) (node (node (lf 417827) (lf 16107044899) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 9150404808059149271080) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 7600977402648716738632) (lf 7852564549) (lf 7852564549)) (node (lf 140204310388927) (lf 936842191719497770) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 114360215797796) (lf 13221568645)) (node (lf 130303739125901) (lf 1080950779503951900) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967751) (lf 100067638165556) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873101) (lf 1062972119552196658) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758734477) (lf 3473785) (lf 134148203675696) (lf 13758734477)) (node (lf 64325255864357) (lf 1144024264971190300) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 123157516910646) (lf 1777875) (lf 1777875)) (node (lf 1085498367919587536) (lf 765688905688498188) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87970997764232) (lf 13087637548) (lf 107764890763326) (lf 87970997764232)) (node (lf 8523341855) (lf 139648580960286) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 16643981396) (lf 794719) (lf 794719)) (node (lf 136905775554793) (lf 9002776801278559600660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6641602578041397330052) (lf 918839888039215168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135754527523827993837576) (lf 864783493069537320) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040927463) (lf 9150666034429723279432) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 104464342564920) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 855775192826708006) (lf 11208417415)) (node (lf 3288653839) (lf 1080958476085461020) (lf 3288653839) (lf 3288653839)) (node (lf 53331750395977) (lf 123157382692916) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 10738532360) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805698697) (lf 3539327) (lf 13153894448) (lf 10805698697)) (node (lf 1098981675319574692) (lf 1080987063388209180) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973385289) (lf 9298059833138968330294) (lf 5973385289) (lf 5973385289)) (node (lf 66528306045013) (lf 882782497342423052) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10478164980977407000588) (lf 1144013272338382900) (lf 129757942218856) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 8855355976573503766558) (lf 175926223028272) (lf 175926223028272)) (node (lf 8302034753247350751392) (lf 8265042170506912530496) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 16980599019) (lf 9932570644) (lf 16980599019) (lf 16980599019))) (node (node (lf 26940786663461) (lf 1144021520621748288) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 927833887852838952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487591464) (lf 1008919572671791182) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440925) (lf 1071984265401319528) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 93469494558756) (lf 1106053)) (node (lf 128104447402121) (lf 123156241842260) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 100067101294636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 9372081028500401651824) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13490266249) (lf 3162467) (lf 97867943788586) (lf 13490266249)) (node (lf 7583834161) (lf 1116992771199516700) (lf 7583834161) (lf 7583834161)) (node (lf 16174948557) (lf 7600977391653600460852) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017742) (lf 1044938476770623496) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1220629) (lf 138551552344092) (lf 129754989428792) (lf 1220629)) (node (lf 35737953558569) (lf 8855211861385427648542) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 12885590080) (lf 1827037) (lf 1827037)) (node (lf 1135043461982748852) (lf 93468018163726) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1319071) (lf 13691543628) (lf 1319071) (lf 1319071)) (node (lf 97926681115943859833552900) (lf 98967321215016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1116998268757901376) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703804) (lf 765703206855852070) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1044925280483213348) (lf 1409359877)) (node (lf 24741897609229) (lf 1144052854756982908) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 9150485875051465343020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250155) (lf 1062965521542905892) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957888517) (lf 3441009) (lf 129753781469226) (lf 24740957888517)) (node (lf 1089971177462849698) (lf 105558753935388) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 729159) (lf 9298167918430513791028) (lf 729159) (lf 729159)) (node (lf 13577312605488510992464) (lf 103364831576076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237127) (lf 13087604776) (lf 12752224318) (lf 1237127)) (node (lf 138551150149804) (lf 9150404802561591132190) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389402717) (lf 131955086458956) (lf 8389402717) (lf 8389402717)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 16643981347) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 109962437656616) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 9298077857433082495048) (lf 16443580645) (lf 16443580645)) (node (lf 1148553160883421374) (lf 11409817642) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 134151425392676) (lf 11074183301)) (node (lf 130304812884109) (lf 810740295393411100) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 7600878312461798129716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307900154029) (lf 129757338239032) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789794827) (lf 3375485) (lf 114361826410544) (lf 43432789794827)) (node (lf 11363716797751741415444) (lf 1117004865827602460) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777815) (lf 139650191573046) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 8707628891700623392780) (lf 7852679219) (lf 7852679219))) (node (node (lf 118757994446984) (lf 12080021539) (lf 8707800059272789360708) (lf 118757994446984)) (node (lf 140200551833759) (lf 864777995511398430) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 136354475212896) (lf 1843423) (lf 1843423)) (node (lf 136905708437720) (lf 103364025516052) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8412526040113556504708) (lf 927847081589628992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 9371810772940340330536) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 8265069198701746569292) (lf 16577847527) (lf 16577847527)) (node (lf 3326217) (lf 1310776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972292462395396) (lf 3408215) (lf 11140530214) (lf 1188972292462395396)) (node (lf 7449485327) (lf 918833285130780700) (lf 7449485327) (lf 7449485327)) (node (lf 12396716465226540220488) (lf 139650057355316) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298240007367613317292) (lf 747672308692598792) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14026907785) (lf 100066497314844) (lf 1062977062656868400) (lf 14026907785)) (node (lf 34638441930803) (lf 1117024657037197340) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901705) (lf 9371864823832450269238) (lf 8120901705) (lf 8120901705)) (node (lf 68727329169461) (lf 882808890453426188) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279072873654419468) (lf 864791194952532022) (lf 134156257230956) (lf 1279072873654419468)) (node (lf 106115624304800) (lf 927828390294700062) (lf 106115624304800) (lf 106115624304800)) (node (lf 843877) (lf 9371846814931498893376) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 104463537258516) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663433) (lf 1117002669690388552) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 1144006672785244200) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404841) (lf 8855446074954330406990) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359007) (lf 15839002732) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 855774093315014692) (lf 1597573)) (node (lf 127554691580040) (lf 138549404860500) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306155323595) (lf 105564659515436) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 1004392886252634124) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3178857) (lf 882808892466692138) (lf 2885787659)) (node (lf 62126769446953) (lf 13422362652) (lf 62126769446953) (lf 62126769446953)) (node (lf 16175079633) (lf 9298077846437966217268) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788341966) (lf 134149546344456) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 46732801187861) (lf 10603749406) (lf 936856480001851448) (lf 46732801187861)) (node (lf 66524816023605) (lf 7084360459103108497438) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810587) (lf 138551351017536) (lf 1810587) (lf 1810587)) (node (lf 8121147447) (lf 7010564466812788293646) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813471) (lf 688163) (lf 15100813471) (lf 15100813471)) (node (lf 1026932878649893058) (lf 8855247895680004816936) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 9150593972437638709312) (lf 1876069) (lf 1876069)) (node (lf 1139544861982818492) (lf 855775199403425830) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 882808892064038948) (lf 2483134469)) (node (lf 59926672416805) (lf 819741997224149020) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028331806735) (lf 8265069181109560524844) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 14161330214) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121270128132100) (lf 3178869) (lf 855781789896425520) (lf 9887797121270128132100)) (node (lf 1482805) (lf 1135012667535654940) (lf 1482805) (lf 1482805)) (node (lf 974931) (lf 9298276004821570879540) (lf 974931) (lf 974931)) (node (lf 13577312605488242360368) (lf 738667307924226060) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671546503) (lf 92369916166184) (lf 1044949475376562256) (lf 10671546503)) (node (lf 35738356211743) (lf 109961766567966) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820701) (lf 13825114190) (lf 6241820701) (lf 6241820701)) (node (lf 66528306077753) (lf 846766899831537684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274378863047984037892) (lf 16912769148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 123156577386536) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1008916274136907848) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 127554087092272) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3440975) (lf 103365233475622) (lf 1006706695)) (node (lf 1062952877763674252) (lf 900812289282998300) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092016033906830) (lf 9150404814656219037748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091597) (lf 1728700) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706443) (lf 3506557) (lf 134153036005424) (lf 13892706443)) (node (lf 99517816152213) (lf 1008919572671741980) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023647) (lf 864791189650931766) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 76969572433932) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946378259) (lf 878307492533633076) (lf 8781713136357328388164) (lf 1946378259)) (node (lf 139650863194270) (lf 9298023791147809767454) (lf 139650863194270) (lf 139650863194270)) (node (lf 1843297) (lf 138554572243056) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 9932505108) (lf 2056315) (lf 2056315))) (node (node (lf 100616656707719) (lf 1008913531800387648) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 8265042157312772997160) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1117004865827668044) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 1540256) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188989886728839172) (lf 3359067) (lf 127554489745446) (lf 1188989886728839172)) (node (lf 7449600043) (lf 1080962874132037660) (lf 7449600043) (lf 7449600043)) (node (lf 14027448525) (lf 864790090139303988) (lf 14027448525) (lf 14027448525)) (node (lf 7584211023) (lf 74770549178376) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836692953890952) (lf 548892) (lf 15838576688) (lf 936836692953890952)) (node (lf 93696104730989123407757334) (lf 1144050653250650140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885001) (lf 1135007169977679926) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028083) (lf 12617613324) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960982613777399822) (lf 1008913531129298998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953551008) (lf 1080950779504394270) (lf 12953551008) (lf 12953551008)) (node (lf 106994141370981130044981282) (lf 8855355995265201438784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1711436586065756252) (lf 130851816718356) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 57727112241161) (lf 1008918473160097827) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 9371954888128416448552) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 9298239990318203011150) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 747687701855387684) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1098968476816900132) (lf 1597575)) (node (lf 128654404575394) (lf 1117015863829921888) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306960662733) (lf 11543412780) (lf 130306960662733) (lf 130306960662733)) (node (lf 8255299691) (lf 14161510560) (lf 8255299691) (lf 8255299691))) (node (node (lf 11476770955) (lf 3342697) (lf 12617859114) (lf 11476770955)) (node (lf 11289920813158069854242) (lf 15033171996) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1990867) (lf 9150512901047276126260) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 6567707499954620760076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12147925125) (lf 900827138461597726) (lf 13959299128) (lf 12147925125)) (node (lf 11511308765289750364200) (lf 8264952079822667284510) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1728667) (lf 13422461000) (lf 1728667) (lf 1728667)) (node (lf 16712130803) (lf 7674701296663068655630) (lf 16712130803) (lf 16712130803))) (node (node (lf 15101075617) (lf 15033172003) (lf 15101075617) (lf 15101075617)) (node (lf 1026932878448541828) (lf 100066832859176) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 9298239982621621616704) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 801734202898137130) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 12617809956) (lf 4630814725)) (node (lf 95119232770189) (lf 918821190502694940) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 8855446056262632734764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 14965735472) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11610988683) (lf 3375481) (lf 104457765847088) (lf 11610988683)) (node (lf 29140480991253) (lf 109956800512028) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 109963377180726) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 8707601870102859120652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659209) (lf 1080971124227833896) (lf 15570796648) (lf 10134659209)) (node (lf 69823350956063) (lf 123155906297886) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 138552290541646) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466033208) (lf 765693303735009300) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125905692598437) (lf 17046683715) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 139649252048936) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 8855446071655795523656) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 97867272749106) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3293521) (lf 1062940778772693030) (lf 10134560903)) (node (lf 4228259883) (lf 1116985074618007580) (lf 4228259883) (lf 4228259883)) (node (lf 62127843434573) (lf 109963242962996) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590573) (lf 14966980688) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394254614662) (lf 3408255) (lf 1098982770468175920) (lf 927828394254614662)) (node (lf 134702859460773) (lf 1144027563506122780) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023575) (lf 9298023804341949300790) (lf 2023575) (lf 2023575)) (node (lf 66528306159669) (lf 9395634188) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10671579283) (lf 1008905279020490804) (lf 129756331606096) (lf 10671579283)) (node (lf 35738356228145) (lf 8265042151815214858270) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 139654889193596) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8523833459) (lf 97866467393556) (lf 8523833459) (lf 8523833459))) (node (node (lf 1035920284480454790) (lf 1116999922857476160) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7969930299079227113608) (lf 8265060171711282511912) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 9150666036628746534988) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 13154648132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490004103) (lf 3318163) (lf 103365501911082) (lf 13490004103)) (node (lf 7449403407) (lf 12214255644) (lf 7449403407) (lf 7449403407)) (node (lf 132506252353743) (lf 9298023803242437673012) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735119) (lf 1044909887320358920) (lf 8523735119) (lf 8523735119))) (node (node (lf 114359947853960) (lf 109964249595932) (lf 1098976173398360114) (lf 114359947853960)) (node (lf 855784546461073558) (lf 92369580261406) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007709) (lf 9371954895824997842998) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 127552744914956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 105014166282395) (lf 1135007172595253302) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663171) (lf 9371954882630858309662) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 927847081992372288) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 90170691289124) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31338833158153) (lf 1117004868713644108) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921869) (lf 9372062974519473537064) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899561) (lf 1144037459110920276) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 7010528450110397169700) (lf 90119)) (node (lf 57728185999369) (lf 1117005968225271886) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 810742496564248620) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 9150666047623862812768) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13490004101) (lf 3490145) (lf 11408900138) (lf 13490004101)) (node (lf 7583703085) (lf 100061195714588) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 9150485879449511854132) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 855787292420718600) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013707411) (lf 123158389325852) (lf 129754318340146) (lf 12013707411)) (node (lf 35737953558581) (lf 9371702681051725103134) (lf 35737953558581) (lf 35737953558581)) (node (lf 614427) (lf 109964048269376) (lf 614427) (lf 614427)) (node (lf 1135043461982863540) (lf 7010510423617259749390) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 8191210140627843104910) (lf 13087801408) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412128261) (lf 9372080983420424912926) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 9371873836529263165504) (lf 1892515) (lf 1892515)) (node (lf 139104664395965) (lf 1062939682751217700) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3375425) (lf 97867541135396) (lf 1597587)) (node (lf 26941055131685) (lf 1117024662070427760) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 139649520484396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 116009483042852) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 3342701) (lf 9003056036550084984874) (lf 13624500363)) (node (lf 133602810945683) (lf 900825483422728220) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762974726248130400632852) (lf 1135006070466052148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 738678309214519308) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691241495) (lf 1144003926154002462) (lf 936853188714823742) (lf 3691241495)) (node (lf 105565801316524) (lf 7084369466302363254814) (lf 105565801316524) (lf 105565801316524)) (node (lf 1810525) (lf 139651399532616) (lf 1810525) (lf 1810525)) (node (lf 16577880247) (lf 103364831641620) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 16107462768) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 9297978760649094119464) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 8265060189303468556360) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443678942) (lf 1044928582776586282) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 127554355527716) (lf 10000375941)) (node (lf 103915460010125) (lf 1116979577059786780) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 7084369478396991160372) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 14966734898) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 3506553) (lf 458800) (lf 918828891447050372)) (node (lf 64325255864341) (lf 927853678659469340) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827033) (lf 131953610063926) (lf 1827033) (lf 1827033)) (node (lf 132507124990160) (lf 6567806579146423091212) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 972865490509791368) (lf 918841537910636588) (lf 114361960628286) (lf 972865490509791368)) (node (lf 106115691372703) (lf 7379562407478526738462) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 16912449620) (lf 778319) (lf 778319)) (node (lf 136905641238745) (lf 93468420816916) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526040113757855906) (lf 918841539252813888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485877768) (lf 8265006128515753967656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 9298239987019668127816) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 127554087092280) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 936839987327336486) (lf 13356032135)) (node (lf 7449485351) (lf 819754091852234780) (lf 7449485351) (lf 7449485351)) (node (lf 62127843418185) (lf 131953475846196) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 846766899026231304) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026924169) (lf 89620801110044) (lf 1044949469739221040) (lf 14026924169)) (node (lf 1098977826827436180) (lf 1117015860944044060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 9371846809433940754486) (lf 8120901717) (lf 8120901717)) (node (lf 66528306044981) (lf 936825693676175372) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1279072873654468628) (lf 1144021519816441908) (lf 130857453863016) (lf 1279072873654468628)) (node (lf 1441187619047669808) (lf 9150503881753393463326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764448) (lf 8855337980866691924032) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114816755) (lf 1062952876085444628) (lf 17114816755) (lf 17114816755))) (node (node (lf 31338833174565) (lf 1008916274136809507) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 8265069178910537269288) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 1080977167783460942) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473693) (lf 1099005863165591656) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 801730896981262372) (lf 1138821)) (node (lf 128104447385737) (lf 123151745450051) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 7600878308063751618604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150634525732254580904) (lf 9372081032898448162936) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13490266249) (lf 3228003) (lf 1062942977796014122) (lf 13490266249)) (node (lf 35737416605737) (lf 1135007169977434140) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 918833285667848244) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 12617580552) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46731190509587) (lf 139651063988252) (lf 134153036005432) (lf 46731190509587)) (node (lf 66524816023607) (lf 9150359766565317345310) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 123158187999296) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 103363622862862) (lf 2023543) (lf 2023543))) (node (node (lf 12953329823) (lf 13691805772) (lf 12953329823) (lf 12953329823)) (node (lf 125907840344261) (lf 7084360464600666636328) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1135012667535818816) (lf 1990851) (lf 1990851)) (node (lf 1139548161054572732) (lf 91270202916902) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 1062939679261130788) (lf 2483101701)) (node (lf 59926403964965) (lf 1144052856904466556) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 7600977387255553949740) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 1062972118612672548) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 3457393) (lf 134151828045866) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 1008911876090232860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974937) (lf 9371954894725486215220) (lf 974937) (lf 974937)) (node (lf 13577312605488510992432) (lf 1062937482385784844) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1499287) (lf 864783498371137576) (lf 936856487249707076) (lf 1499287)) (node (lf 1135012671898681516) (lf 9297978755151535980574) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321693) (lf 136353133035596) (lf 6510321693) (lf 6510321693)) (node (lf 9372063017957968363702) (lf 738671705970737172) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351717) (lf 16644333688) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 112161460944936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 927851480038883400) (lf 15638241477) (lf 15638241477)) (node (lf 9408965512754617893054) (lf 97867272699952) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 93469628776486) (lf 13221666949)) (node (lf 846771849111306380) (lf 819747494782369820) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8191291231262545068174) (lf 819754093865517108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 1826872) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080497671) (lf 3391869) (lf 127555966140464) (lf 2080497671)) (node (lf 103915996995749) (lf 1135019264605519900) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728711) (lf 7379562420672666271798) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 9002776796880513089548) (lf 16577896691) (lf 16577896691))) (node (node (lf 118757994430600) (lf 12080930868) (lf 114362363281476) (lf 118757994430600)) (node (lf 105565935550622) (lf 8265006123018195828766) (lf 105565935550622) (lf 105565935550622)) (node (lf 1827023) (lf 138553498501216) (lf 1827023) (lf 1827023)) (node (lf 1121531563521933528) (lf 855765297221992468) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368103) (lf 105564055699520) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 7527172394363048755240) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 8855365009061525962828) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 104466222415934) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 12617826342) (lf 9740205152082650513412)) (node (lf 2886000655) (lf 927840484519739420) (lf 2886000655) (lf 2886000655)) (node (lf 114912858317001) (lf 7379562419573154644020) (lf 114912858317001) (lf 114912858317001)) (node (lf 1957999) (lf 7010510420318724866056) (lf 1957999) (lf 1957999))) (node (node (lf 14027071629) (lf 107214597963804) (lf 1099005860212703280) (lf 14027071629)) (node (lf 31339772796967) (lf 1135039055815114780) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 8265069186607118663734) (lf 15101272265) (lf 15101272265)) (node (lf 112434676557187077582389300) (lf 1044938477039058956) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1302559) (lf 878307492667850806) (lf 134156391448686) (lf 1302559)) (node (lf 12953567420) (lf 8265069173412979130398) (lf 12953567420) (lf 12953567420)) (node (lf 942181) (lf 7600977398250670227520) (lf 942181) (lf 942181)) (node (lf 68727732084845) (lf 114359142055956) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727649128487) (lf 1135017068199903304) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 8855446054063609479208) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 9150593980134220103758) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408159) (lf 15973220462) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 936838887815643172) (lf 1138823)) (node (lf 127554691563656) (lf 138551552344148) (lf 127554691563656) (lf 127554691563656)) (node (lf 130305886871693) (lf 109962706092076) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 14161117196) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 3211625) (lf 936852087995236394) (lf 5033271307)) (node (lf 11216124835161333661736) (lf 13690830876) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8855446076609906966728) (lf 9371864822732938641460) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144045712696983758) (lf 6051198665889813790732) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182836931262867980292) (lf 13087522846) (lf 1062957271447273528) (lf 10182836931262867980292)) (node (lf 66524279119913) (lf 7379508364282998194206) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827019) (lf 139650862661696) (lf 1827019) (lf 1827019)) (node (lf 8523800691) (lf 855761998687174670) (lf 8523800691) (lf 8523800691))) (node (node (lf 123708011454623) (lf 1335380) (lf 123708011454623) (lf 123708011454623)) (node (lf 918844288368394372) (lf 9150395800859894513704) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 9298167925027583557696) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 1044926383753330726) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 936852087592583204) (lf 4630618117)) (node (lf 59926672416781) (lf 10603446300) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028197556295) (lf 9150512896649229615148) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 14161362986) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887797121271134789642) (lf 3277173) (lf 1062947375842476080) (lf 9887797121271134789642)) (node (lf 31339638579237) (lf 1144019866924613660) (lf 31339638579237) (lf 31339638579237)) (node (lf 679959) (lf 9372062981116543303732) (lf 679959) (lf 679959)) (node (lf 13577312604388730732592) (lf 6567779557548658819084) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282224791) (lf 107213658685480) (lf 1062963873886077008) (lf 12282224791)) (node (lf 69823350956087) (lf 112160789856286) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369933) (lf 123159127523406) (lf 8389369933) (lf 8389369933)) (node (lf 66528305946681) (lf 8707601874500905631764) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88255274414891845003001860) (lf 16913031292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 131952670539816) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1080973869248577608) (lf 15906676901) (lf 15906676901)) (node (lf 3252619) (lf 129753110380592) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 855775192826642470) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 918826688060915740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 9297978767246163886132) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 1827004) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480967) (lf 3539325) (lf 1540144) (lf 10671480967)) (node (lf 134702322573477) (lf 1080977167783411740) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826967) (lf 8265006136212335362102) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 103363488645132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378251) (lf 107214463991860) (lf 129755526299716) (lf 1946378251)) (node (lf 1144019871287656606) (lf 9371810767442782191646) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12986944728738600517712) (lf 139654083887216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523849851) (lf 801722101290909716) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005875314855) (lf 1080969471201902627) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668971721) (lf 8855337967672552390696) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 8855446073854818779212) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 1071961175657136190) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122439) (lf 3391835) (lf 129753513033766) (lf 1122439)) (node (lf 7449436175) (lf 1116991671687872540) (lf 7449436175) (lf 7449436175)) (node (lf 123709085573321) (lf 8265006135112823734324) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438324303) (lf 103363220209672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114358739894408) (lf 1597468) (lf 15972810800) (lf 114358739894408)) (node (lf 105015642841255) (lf 1144052852273938460) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777865) (lf 1144014369366638646) (lf 1777865) (lf 1777865)) (node (lf 136905641320629) (lf 107761535320076) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777367054) (lf 1080963973643681827) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 1116979577060229150) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 9150503900445091135552) (lf 1892581) (lf 1892581)) (node (lf 1711436586065690716) (lf 134150351650836) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 31339370061861) (lf 1008918473160097859) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772246155) (lf 9150666016837537234984) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388489) (lf 9298276019115222040654) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522847) (lf 7010510435711887654948) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 11006246948) (lf 1204363)) (node (lf 1053936882281627786) (lf 1117015865977405536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323533) (lf 123156845821996) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 14966816928) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3178861) (lf 8707718980185845383210) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 16107044892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 9298086853637220974644) (lf 1728659) (lf 1728659)) (node (lf 62129856946225) (lf 666609714423037964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 98966046916740) (lf 89620801552414) (lf 15570108472) (lf 98966046916740)) (node (lf 106115557138605) (lf 8855247890182446678046) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056395) (lf 123158724870216) (lf 2056395) (lf 2056395)) (node (lf 17114800375) (lf 738678309751390228) (lf 17114800375) (lf 17114800375))) (node (node (lf 15101075617) (lf 15033720928) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 7084369471799921393704) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9372026958916594040896) (lf 7852630117) (lf 7852630117)) (node (lf 14093884494345342271550) (lf 93469226237994) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 8707718976887310499876) (lf 9463472261)) (node (lf 130303739125925) (lf 927828389891653660) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 9150593961442522431532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 127558314950704) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758472331) (lf 3408249) (lf 114354578456624) (lf 13758472331)) (node (lf 64324987412517) (lf 1080973869248479260) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 112162400469046) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 9002749775282748817420) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805747849) (lf 1116985077504344104) (lf 15839232108) (lf 10805747849)) (node (lf 4228309023) (lf 131951999451166) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 139651802185806) (lf 16980386013) (lf 16980386013)) (node (lf 113643491687329514818043960) (lf 6567806583544469602324) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99517145063557) (lf 17047249022) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874249) (lf 7379562412976084877352) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 9150593976835685220424) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 103366039699506) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 1071947978161651750) (lf 11208302727)) (node (lf 3288686607) (lf 11543085084) (lf 3288686607) (lf 3288686607)) (node (lf 53331750412361) (lf 112162266251316) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 16376389748) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722761) (lf 3441023) (lf 12751192112) (lf 9597722761)) (node (lf 134702859460757) (lf 131948912214044) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002143725928598) (lf 9371810780636921724982) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329415253) (lf 8707664920497642422284) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671579275) (lf 1008913530995081268) (lf 130855843250256) (lf 10671579275)) (node (lf 1441187619047669808) (lf 8855337962174994251806) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 7527172407557188288576) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8523833451) (lf 103364025581588) (lf 8523833451) (lf 8523833451))) (node (node (lf 8486322021408760414342) (lf 1135012670153392192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560226109437932765320) (lf 8855355982071061905448) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 9298239989218691383372) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 1044949473497514064) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122437) (lf 3375457) (lf 855777391849898026) (lf 1122437)) (node (lf 7449600015) (lf 864791188308672540) (lf 7449600015) (lf 7449600015)) (node (lf 15101206735) (lf 9371810779537410097204) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735787) (lf 9127198728) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1543675923) (lf 112161125400604) (lf 11945836594) (lf 1543675923)) (node (lf 1107989974220161190) (lf 7084306415907579953182) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761883) (lf 9298239977124063477814) (lf 761883) (lf 761883)) (node (lf 136905641205941) (lf 129751768203276) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 105014166282383) (lf 1135014320695902262) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 9150666011339979096094) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8265069192104676802624) (lf 1876131) (lf 1876131)) (node (lf 139105067245757) (lf 801730904363253796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57728185999397) (lf 1135019267223158860) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 9372080988917983051816) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 1117024657037197396) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326245) (lf 765702099828031524) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 8707628904894762926116) (lf 155655)) (node (lf 92919941079177) (lf 1135020366734786638) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 8264952087519248678956) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 9298240000213807661152) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1384585) (lf 3514795) (lf 8707664936990316838954) (lf 1384585)) (node (lf 4362477609) (lf 1008906378532012060) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353741) (lf 9298059832039456702516) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 882808890184990728) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 131954482479132) (lf 134152364916786) (lf 12013756563)) (node (lf 31339772813353) (lf 94568603549726) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007643) (lf 112163071557696) (lf 1007643) (lf 1007643)) (node (lf 1117027414004498612) (lf 91268994875406) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 8191210140627843072142) (lf 13423108168) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 94569274638376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1008911876090396736) (lf 1990891) (lf 1990891)) (node (lf 139104127525053) (lf 1098968479770247204) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 103365099323428) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1144046259834699888) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 8265042159511796252716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 122606552809508) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3285391) (lf 127554758180906) (lf 1155085)) (node (lf 133602945163411) (lf 918839882200645660) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726246480931749908) (lf 1144013269855010868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722499121) (lf 765699906978791436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237139) (lf 1144021518340046878) (lf 1044939579771912254) (lf 1237139)) (node (lf 138551351550132) (lf 7527091324072197799966) (lf 138551351550132) (lf 138551351550132)) (node (lf 6510321749) (lf 13690896460) (lf 6510321749) (lf 6510321749)) (node (lf 17114783975) (lf 1098966279941685268) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 16107044931) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 9371765736944066543656) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 8855355999663247949896) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443547838) (lf 1062942981286101034) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 9003074047650059616292) (lf 11074117765)) (node (lf 130304812884133) (lf 1134993975837704220) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717255) (lf 7379517383576880857140) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127639757) (lf 127557509644344) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 3187075) (lf 104466221613104) (lf 1171471)) (node (lf 64324987297813) (lf 1008918473160097820) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 136351656640566) (lf 1777863) (lf 1777863)) (node (lf 132507124957392) (lf 765688906225369100) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118757994446996) (lf 1008900885470511148) (lf 134153170223166) (lf 118757994446996)) (node (lf 140200686117047) (lf 7527136360068471586846) (lf 140200686117047) (lf 140200686117047)) (node (lf 1040479) (lf 17046683732) (lf 1040479) (lf 1040479)) (node (lf 1121531563521933528) (lf 801722100888240148) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8412490009117514285188) (lf 927847081589604387) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485861384) (lf 8855301938875533361192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 9298276015816687157320) (lf 15638257863) (lf 15638257863)) (node (lf 3227913) (lf 129753110380600) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3539285) (lf 1044926379994841126) (lf 7305658333200028598407)) (node (lf 4228259855) (lf 12080021532) (lf 4228259855) (lf 4228259855)) (node (lf 62128917192781) (lf 136351522422836) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 90169080578056) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14027071631) (lf 107212987154460) (lf 1071971067906097200) (lf 14027071631)) (node (lf 1098981675319459988) (lf 1135030259721961500) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288969) (lf 8855355989767643299894) (lf 6510288969) (lf 6510288969)) (node (lf 66528305913909) (lf 1062926485121597452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1279072873654468620) (lf 12215148598) (lf 134155988795496) (lf 1279072873654468620)) (node (lf 175926222979120) (lf 9298077834343338311710) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976714698912) (lf 9150485886046581620800) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17114816747) (lf 1098981673104474132) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727112241189) (lf 1008916274136809539) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 1008898681950863400) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 1135020364117213262) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 15570567272) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 90163711967268) (lf 1204357)) (node (lf 92919873962120) (lf 123158389325908) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827939109294114947084) (lf 9297978762848117375020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579047833768) (lf 116011094310920) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 3260771) (lf 11408965674) (lf 1138699)) (node (lf 62125695672361) (lf 1144014369366392860) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206729) (lf 8265060178308352278580) (lf 15101206729) (lf 15101206729)) (node (lf 1080995317913796814) (lf 7674728314962298044424) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 29139004465157) (lf 10603487262) (lf 1540152) (lf 29139004465157)) (node (lf 66524279136297) (lf 6715425577628246376478) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810635) (lf 131954281152576) (lf 1810635) (lf 1810635)) (node (lf 8523817079) (lf 936826793187737614) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813471) (lf 13825761358) (lf 15100813471) (lf 15100813471)) (node (lf 112713432342661) (lf 810740297540993064) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1144019866924777536) (lf 1990819) (lf 1990819)) (node (lf 1139548160517701820) (lf 91270202982438) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 1098968476816965668) (lf 4630585349)) (node (lf 59926403964941) (lf 756691601501437980) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 8265060173910305767468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 1098994318561935396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997285959254020) (lf 3482023) (lf 97860293378096) (lf 9887652997285959254020)) (node (lf 1089970077883973778) (lf 1080969471201902620) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729111) (lf 9150666023434607001652) (lf 729111) (lf 729111)) (node (lf 111225344864161882050265136) (lf 10738565132) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10671546515) (lf 878307491728326696) (lf 1044942878306795588) (lf 10671546515)) (node (lf 1564735) (lf 9371765731446508404766) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 138552156323916) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 6567779561946705330196) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 16643981379) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 113260972589096) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8265069196502723313736) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 10737877040) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 801731996492890150) (lf 13221798021)) (node (lf 1062952877763674276) (lf 11274616860) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297806) (lf 8264961099116549947444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 116011631607876) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301854223) (lf 3416479) (lf 129754989428784) (lf 5301854223)) (node (lf 103915996995733) (lf 1144026463994478620) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023635) (lf 7527136373262611120182) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 93467883945996) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 12080144436) (lf 8707908145663846449220) (lf 1269787)) (node (lf 139650863194294) (lf 8855301933377975222302) (lf 139650863194294) (lf 139650863194294)) (node (lf 2089183) (lf 139653010145376) (lf 2089183) (lf 2089183)) (node (lf 136905708339416) (lf 1062930883168043028) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3691323431) (lf 107215269298240) (lf 3691323431) (lf 3691323431)) (node (lf 114912455598217) (lf 7600959370658021179432) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 9150512914241415659596) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 129754989854828) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152082650513412) (lf 3473751) (lf 104464745218086) (lf 9740205152082650513412)) (node (lf 7449436199) (lf 98961684070428) (lf 7449436199) (lf 7449436199)) (node (lf 123709085573325) (lf 7527136372163099492404) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574799) (lf 8560036922513145774088) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027071625) (lf 286748) (lf 15570108464) (lf 14027071625)) (node (lf 93696104730989123407855638) (lf 1144046255204073500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 9298086854736732602422) (lf 16711950553) (lf 16711950553)) (node (lf 112434528969722038816768052) (lf 1062952875548573708) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551960965571011592206) (lf 918841538581725238) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115624304800) (lf 8855364983772758523934) (lf 106115624304800) (lf 106115624304800)) (node (lf 876647) (lf 918839882737614912) (lf 876647) (lf 876647)) (node (lf 14020088513050675347548) (lf 9003074038853966594068) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31338833174537) (lf 1135017070347386952) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 9150593959243499175976) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 9298167932724164952142) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 16375873652) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1044925280483147812) (lf 1204359)) (node (lf 129204227498123) (lf 139651063988308) (lf 129204227498123) (lf 129204227498123)) (node (lf 130306155323589) (lf 112161729380396) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742795) (lf 14966423564) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3228009) (lf 1062952877561839658) (lf 9597722763)) (node (lf 1466419) (lf 13825064988) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 927840484922605620) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 6272559594774731063308) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 864780749256523806) (lf 13153894456) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 7527082316872943042590) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 112163608428616) (lf 1728715) (lf 1728715)) (node (lf 8523800679) (lf 855787292823371790) (lf 8523800679) (lf 8523800679))) (node (node (lf 1581217) (lf 688195) (lf 1581217) (lf 1581217)) (node (lf 8412634141899923931268) (lf 9297969753449839362088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 9371954901322555981888) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 11141382182) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 1062952877159186468) (lf 2483200005)) (node (lf 59926403915789) (lf 864777994168942620) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 1008900880974118956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 14966669354) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017453136196747268) (lf 3309941) (lf 1098976173398310960) (lf 81000834017453136196747268)) (node (lf 31339638579221) (lf 918844280247222300) (lf 31339638579221) (lf 31339638579221)) (node (lf 778311) (lf 9372080995515052818484) (lf 778311) (lf 778311)) (node (lf 132507192107241) (lf 738667308461096972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 1008898686447255592) (lf 1071971073140834384) (lf 12282159239)) (node (lf 4362592287) (lf 113260301500446) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 131955220676686) (lf 6241755165) (lf 6241755165)) (node (lf 13872496543863466164312) (lf 9002749779680795328532) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413531813) (lf 17046683683) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 136350717116456) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1135017065582329928) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 130852622024752) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 936839987327270950) (lf 4764852231)) (node (lf 1062952877763625100) (lf 1008898681950502940) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 9371765743541136310324) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057627309) (lf 14161526846) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892706439) (lf 3359103) (lf 936853181466918960) (lf 13892706439)) (node (lf 134702322573461) (lf 1117005965339246620) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023623) (lf 8855301946572114755638) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 1062926485121531916) (lf 2007157) (lf 2007157))) (node (node (lf 2080595987) (lf 1008905279020367907) (lf 134153572876356) (lf 2080595987)) (node (lf 139650796011678) (lf 7600959365160463040542) (lf 139650796011678) (lf 139650796011678)) (node (lf 12986944728738600517712) (lf 138555109113976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615731) (lf 8707664924895688933396) (lf 8389615731) (lf 8389615731))) (node (node (lf 819747502366670982) (lf 1080969471201927232) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035209) (lf 9298059825442386935848) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 9150593979034708475980) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 12751994942) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11342520455) (lf 3440987) (lf 801734195516145706) (lf 11342520455)) (node (lf 4228177935) (lf 1135006070465789980) (lf 4228177935) (lf 4228177935)) (node (lf 132505178595529) (lf 8855301945472603127860) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438291535) (lf 882780298319101960) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114359947870348) (lf 105564055535644) (lf 16375513136) (lf 114359947870348)) (node (lf 105015642742935) (lf 6641584558137745408030) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040025) (lf 8855446061760190873654) (lf 2040025) (lf 2040025)) (node (lf 139104664576181) (lf 114358605185036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572064459407374) (lf 1080963973643788342) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 1134993975838146590) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 9298077853035035983936) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347548) (lf 747687708834709540) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26940786647049) (lf 1008918479804039244) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 9298239969427482083368) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388457) (lf 9372081009808703979598) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195173) (lf 7674593222366639472676) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3211577) (lf 801730897383931940) (lf 1335435)) (node (lf 1053936882281627786) (lf 1135030264486920288) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629957) (lf 131952938975276) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 116009482977316) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403045515) (lf 3195245) (lf 104465013653546) (lf 10403045515)) (node (lf 11289920812058490978322) (lf 16643981340) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 64327135043605) (lf 9371873829932193398836) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 8707529812508821061644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 107212987596830) (lf 15838576696) (lf 1237015)) (node (lf 139101174472885) (lf 9150395795362336374814) (lf 139101174472885) (lf 139101174472885)) (node (lf 1663131) (lf 131954818023496) (lf 1663131) (lf 1663131)) (node (lf 16712130791) (lf 765699907515662356) (lf 16712130791) (lf 16712130791))) (node (node (lf 303139) (lf 15033172035) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 819747496795750440) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 9298276011418640646208) (lf 7315693637) (lf 7315693637)) (node (lf 115457101795695841518534718) (lf 103365502828586) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 104464611000356) (lf 10000343173)) (node (lf 103915460059277) (lf 86867055984668) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644899552838074382) (lf 9150666019036560490540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824868412175078228012) (lf 1728560) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11610988677) (lf 3424633) (lf 127550328602672) (lf 11610988677)) (node (lf 64324987412501) (lf 1117002666804314140) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 113261912113206) (lf 974871) (lf 974871)) (node (lf 1085498367919587536) (lf 90169349013516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563942549) (lf 810742501865848876) (lf 15973449838) (lf 14563942549)) (node (lf 8523341879) (lf 136350046027806) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 15033172052) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543862660726840) (lf 765693304271880212) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 125906229469349) (lf 900825489529700416) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877828) (lf 7527136365566029725736) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 9298167929425630068808) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 11946688562) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11140464678) (lf 11208351879)) (node (lf 7449485355) (lf 900814488306286620) (lf 7449485355) (lf 7449485355)) (node (lf 62127843434569) (lf 113261777895476) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 765699906710355976) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10805698701) (lf 3473791) (lf 936856480001851440) (lf 10805698701)) (node (lf 134702322458773) (lf 136347495596060) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 900819986669961270) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 97865930522636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86871821664394) (lf 1116999922052169780) (lf 134154378182736) (lf 86871821664394)) (node (lf 1441187619047669808) (lf 9298059819944828796958) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709622460577) (lf 7600959383852160712768) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114833147) (lf 1062930883168108564) (lf 17114833147) (lf 17114833147))) (node (node (lf 1035927981061849222) (lf 1135014321366990912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262138234951729288) (lf 9298077839840896450600) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 9298276018015710412876) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375389) (lf 13959954512) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342520453) (lf 3408225) (lf 936842186350526506) (lf 11342520453)) (node (lf 11142328850567661928462) (lf 900819985864507420) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 16174948559) (lf 7600959377255090946100) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090831) (lf 855758700152291336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422724115) (lf 112163272884252) (lf 1062952878098710578) (lf 3422724115)) (node (lf 1107989974220161174) (lf 756691604454309918) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 680011) (lf 9372026953419035902006) (lf 680011) (lf 680011)) (node (lf 139104664461493) (lf 134149814779916) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 105014031999119) (lf 12885426211) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 9298239963929923944478) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8855365002464456196160) (lf 1925351) (lf 1925351)) (node (lf 139105067180221) (lf 90170691354660) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31339370061833) (lf 1135019269370642508) (lf 31339370061833) (lf 31339370061833)) (node (lf 42336231399437) (lf 98967589650476) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 1135039055815114836) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162407) (lf 6567806592340562624548) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p38017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49d619a927524f9488e91188d6a5971a1422552c98a9e0d240c185210f4d4a7694e87eaa58f111434752c58ece1d942c8528989361d9436a47f38fe64a241b152c384ea4342960c0d908994afe2958543104a21f446583630ab61a9c3ba52bd905a48d40b943e587ca10b295dc0a702cd4ae605380f0a56f221c44252078c3a1adc90352b5820a0aa2959c3251fa54ac61948fd2a47717cc91d51e58b8616a48f252af895e1562956d10120764aae15a910ea5530a2c86a52a78dea1bf42c852a585160d92951c71d0a9e1bcc37c875f2545490e24b9242a5471e94950c67d0d02164294fc4f7028d491e2a39246a53b236443e529b8aa20d1494cc13503054a5e386874ea48f156443e88d90fd6235c923529589ee48e2937c54724dd492629c9248a527221c3f38164a52305740688180a51f45d4946c36125172214944c88710594a1e27985ff0e9d492e925885ea50b1d548ba9279250721f4940c8d911ad49fe29f86530f1d49f62a38719066a1e6293dc87d22e949e62a3871906821e62924c33b249149de3cc927591ae23644128360a4e719c43cd527186761524937c52b2436493c46684ad119e21fc2ac526d8a964912935c28b06c549a61d183e0a4cf46443b95265919e2332931c8d110c21292930c87f22e9497e432888711a61dca92ec3c724b7217c420c8cf108149663b99257a32245d2920c4f7248121864608860a4ab14cc928c49724a1494e19486fb0649494627084a5232a45d2927c5470eaa486c3cc924d919a492e46788daa493151c3aa921b119a233c3f688db248f05c425f8798a48b13bc9185243894a218446087e302c949060c68129028d48fe2e187a4a47b1dcc2ac9191a322233291dc71d0a9e179c2c887670cfa1e9291cc12d028d48de37986f90b2148d644387f2a4671c843a547e1919e1f82918c53d0ac948be26d874aa45b1cec915c885110e2312914c33322fa489e1b092258fd6488e46c8824a44304b439482fea43f0ccc1868fc2a43b153c38e87a6a4371d543b9521985163ee290bc15122fa059490ac7eb11b21f7a909c15d030506ce01d81b28ba7026c33545d18ba6174426e52118c521a32907c7290f4d46760d385d3233948362c3858b020e0aba905c045018948262d48608a40f16a4332421f8352026c11f821ea40b188c04d8243043d475e8eb87f6a3c717248f152038f0616c433452018146148a8ffc4f309b910be2e78629085e077a8fec623043547ee26d8148a3ef06ac8fb455f898e13242af51f98b861a328fbc10505ae46da8fac0a104390e2e1ba8409071520ee43d883aa3e710542118522a3e317142c843a7874e009a1c4c375093e0e228f7c1ab0afe161c0ef8017056147b60d58015003a077c2c082b0a3d7024405751e98b56182a8f3c04d0239479635b860aa33b01940ee4751809a46723a4c74909921d4244bc8b9112d478e02f81de8f9f23243e747af8f5e00223d8c7b100114786315852287370ddc210839a916f0dd42d1849f071522760d2804b05b2072a3ecc7d911721f42405c8c710151ef63de88b68f2715cc44e88c711151e2e3c585110f25477e1bb839aa3bb019426e51db8b86182a45ac5c30c1120e641c88a711691ee607f88390f721f6c08b51d980be076a8ebc8c9100947560eb81d9002a15fc11048a5802e0472446c1a511191efe3df88a48fff231c3ff51d3834a013c2dd81c8a3a316741ba803508120e2c375863ea39f227431e406186f2018422485cd0759188630f86210a45473609b8302a39706942dc86cf0396003c15651c98c46087214cc0ff0531203e3dc880ea38f0ddc02785bb072d47161bb804f0b760e623eec1170f7b1ef43ee40078346001c028829d05d207721f1c1a303e20bb41f18007053910be00a821c885310bc2878428a38718fc05b91c191461f4e43d87d2a37f1f4441bc8b9106d46f60d2804f0b76071a8ddc8a10ff322e43fc51b98c5a029410f51b78d9e0aba446c5b90d9e0abc00781ca8f6b1ed444685728cd718a410e46678cce15dc33551b591b21faa8d6c5ad0c0d45b68d683bb22ad45668b69166985711942eb915897132e242ed8c2aa2db45ac34c916ca367084c10785af0c0d46c60528522a35f1b3c2d58700a35b3a0c3998e92a35702843118220a353173c30e8694a34f0d9445f88c11051157e2a5855f0f4a14742254845915e21128d2c54b09da123c2b146118036002c2db83988c1f18442ba860ea31b152c277856487a315348c643c987a20f2426e51a38c521a3a8d0c62b0439467e0ae8026874b0e941d381de87c717040e843dd87c6131c1ee519d86ee16dc1cd519b8c4e1894291519989ea05228cbc4f50295465643f85e5919e217a2f1c5e50ad6178a8c9c7e12323233c43f485787ce10323e0c7c110ad12e625f84b90f31463e2a683a307d611b4226518d87461142240c54b090214ec2b0518b87d61092369c6d3055d39a67348e7303e239ea349c62904411a46349857f0d2146263948352a30f13dc0a551858f3205363f9888711c1050e0a684cb0285460e051821ea303186431d517f8b56181a323c6470cb216428bec54902a245da8bdc6490cb616428bcc37508d2119c1c35177866602728bac54309c2149c2ac409d824a05c204cc099013a148a8b9c58b0aee012c0e55171820a0ab28b7c19f0365) (ReplayFast.packedGroup 6 0x4b842fc85ed268e4c3c1b1832f06760bfc58382cf27914d1e3b187610b214c3e987866d0cde30642a683a309ba143428b8791089618c422a86b4a61f1acc35684670c624d1c60b52e1983e306c8ba8885110e22c437d87210e9a17545c38293182a11a497052bd88e61092929cc13170e309460d935322e930be28985210f21251e61784f7128d210e4608842985f30bc4a3875f0e3a153c3d286810cfa25044a192370e954916929874a987b19349e64c2f985e251c6098b870bfe4ea41928bff186f0c448874c2f928e304c5c38c2f183a30ce2a58199248930be2968543184a30542738559110a221c416935106160c4460593b117fd251e6098b87261e4d844a384ed26ba30724a3cb8718264c3c9b093b7128d25262a292bc928f1d7c26484c50f4a1a1433684df09e2309c61e8947129230dc61985dd0a8a0e7c9ce8c2f08ae0f9c1bf843727420efa9cec75f0a7e4f029b0c4f526c11fa641887e8a6c313c49da8c1ca6bb30843af935d241e4d82987cc13170e4e749e393cb279e4c3c60e53cfa6ba30829e6c6410b214d762a1875f25fa21f446c87eb062e153c583917d18161ca49ae87a6a7974dbc60e8c13273a4f1c3af920f170e4d8461053c98252062c0448144a6c3150c18b92fd110a221c416936118154f1e5c393c7261f14f498753c79842307418b854325fa2214443882d26a230929e2c19924614af606792bca7870b740a353c18ca649fc3c4832527771bdc37f92a0a73b2e1c60993bb183a152c29e939ca77f1cfc45d88d791b2151c46b8798a77b152c91853bba76a4ede3af93b718294ee61859360a76f139c2a7854318420c5c97e85dd10fa221446c88870fd6231439f93a50e1a12fc60587a7241e0cbc583815102e14ed69da8c14901b22e440653b589ce150c6108c25062e4bf42ee870f276748ac39f53b18e424ebe37d874aa75b13dc3a552438a66138c92152738a8e49ca923d247095e12b48c253ab8e421d3a9d4c6fb0e914be62a5819325f10f9635584370c620f929d3c54f0d0a1e943d4872906994b062a883a308f24b029d2c30f0e261cfa7c6c1cf1f19483e2a8834b241d4e8e2a8868501b21e9426b92f0a743213c41f539f8182009a251c49709454e762498560a65f1524997539b8fc2209a40cc7ef118220649a64c298bb21774614539986fe454295ed2bd06b94e5e1cf83c4a72b1ad4455c8bf118222aa9c9c19923494e462999242a71f0c2c1498364a71b1d3c2e384dca717044c92153898e3a1d2a9c3c37f077d4e1608981648f77002443d87baa7070c441b0466b835219aa9c0c08926ff124407c537d814e03d29aec32f26b902762a4834101394dee24b810b09494de60538162a607152498152cb87464b2a9bbc4f5011203ec07c8097018a0124022937587b64d6e26c814491871cfc337935b118521964438864a6e7183c7f3484f91b2213a9b6c5470e1e4db28e4c1a923914dc619f934ca6df14f4995c54b031e4caa9b6c6710d661e749b5d28111514da628384fb02c94d9e25784ad05e54d9624b84e502261b9c29984a4a6c722244178366a6c30a1c198835ca6bf150c97e928b26714d761439312a6b71acc456c8af115948be265922ea6b314fc3298788a6af1c7c2f38746a6ab14fc3c453138a864c4a9a9c885110e20b49a8c28706720d929a7c10b029e0592734c1290aa2062c0c0814b028e03449a74205a0b20814734534f82324c72401c83110054d2618b9348a69b073c179534b88ee0f42989d31325f94d261438364a68f14fc3c852278a92489a466c73b05fb0bf44665345a4ca209a8c2c54723094d0e98f873aa4ef151c93b53418eaa4cfe370923ca67b0fac291533b87d6194c215522d89d245d4373922ca6730c4c1b052fb8a8614ac3aa92fa90bf14c442f5337822614cc373924285fb233c45e42fb85f6136c17e53358fce221c469485f8eaa1c3c24b84e50dbe217a8c2d18502e14cce39493098a9e4c22998c4970dbe1292997c171244a0d92996c54b265713c42b25329a4460d8a993c0c725714a66289850b25314c9619b8360a64702248cb53218a964be242fc4a510be21944678887117a236c46987370f2e1a643b7531f8bca22f298ec07d00ea009a98dc6e70e754c66387924ea47b150c274852b24794c5e24b837f0941205e46c881690d3236443484c0a62b1c8c3938590a6274a2c1b253118a0e49e2987c54b091a13b42b0482f906220ba986c8df10ab22bc42a530b8ca6122c21553098ebe1e9a983c33106c14c160a8854926094b462a4834125a14c16296855910fa23643f59303867a0272980c6e10e754bfe18f8372a5fb13a42968558a5f71e649418558a5f3124c2b352f789d6175c39f52f58a8e0d0c939455589ce11a42aa52f381b2463a978c47f08a14bbe3aa9278a5db17cc9758590904320842b988a7111d4b6e2a3871925b54bae32087630f114ba62d781c4a5cf15441a292e500b2061a972c551068a4a6c909815b004d4b463aa92d101394b8e46c88d724f94abe412882d11b2221c3f58885255e05c2970c6710d651fd641887f4a5bf3f047e882c31f014b7629d84890ac54b6e19f8798a5b314843c652d79182206296ac63322d54b4e38f871b0b214b460a69278a44f489c0b852cf919e23343ba52cd904a20b446c88870fd622140b884fd0ab1)) (q (ReplayFast.packedGroup 6 0xe52a21c5b10cc5510604b80c4a3ab04dc8ea543f89de1582a1ec5270dbe45d4a1dd195094150e63bf8522a86f14b42ac8151286b21f48da816ea867179443f8558a8634c3421b542f86fe128c205942d909a218aa15c5270dce503aa14c43d261a1e6aa13c4a30bca21fc2ab53c58a5e0dfc9e284a2a84b19cca11c4370d561f063e088b090830efc420840aa84304bc013541f8e1e50763aa879887cb19cc1f2410985420422a0dd31f094150661f5844aa82f0e7c21e470b8ce610f2382c70b0af21c12a0ac4ef0ad1475e8b791d70529504e1f38438a823149c36f940f8aae4654252540d825e0422a05c5cf03bd50263af87a890e71eec43954078ce21e72a02c7290f4d47360e991cca807026c06253fba7f61cdaa00c5d7078d4ffe3d787d6a7fb013c2dd81caa7f712ec1df53f98d0a4e9e3af87a4a7470f9c21b538b85a608241805371909e10da97ec4d70e9d4bd60268396a5e30fac22652ed8ce20cfc3ce44138826148a973c53b0ac14b963378436a59b1d5497a52cb8b5a0e4a957c1bf037a477a92cc7fb0fa602e2928c7210e991ec63d887c4a3fb0e8c1ed51d58262009a46cc45b0c66102c21b884f10910f962a283e4919f179c97646f589ee1bd2464d3a3274d231e299938a918304d497248bf826a4b9a45cc52b24b122be2a192cc914f150c95747b985721ee2003c1a7000d227e38c93709137149c928489188ee4b2a447c54d25e106ce2d381b2911714e490d48878a864bf243dc1a923a920c60d491fc8717167c1c5442f835210ba14cc1a3053105ce2a481728abb150c2ae429d83460a7214dc1a305350a7e0d1829e870f0dd41c344398a8a10e2252c4970949128624b84a0894f125c253455b8a86156a3ccc5470f3105de2a4817682df15240b741758a9205d23cdc5470f351e5e2a387968f3f151c3cf443f8a8a10fa21ec545087910de2a284368877151421d41b5833e06d20d8c19f036120564188814908f221c42347e7910e1f9a3d9c8b90f651f1e45c87c68f6323243d84835919220d23fbc8c90fed21e6464889e909b22bc426486b918221aa43bc8c1117d21b6467886c9097233c425486f91b221ba400c8d91001208e411889a907b208c41e485b90f6216a3e4c87b0f911f6e45387da90eb231c43a47af918e1eba2b9c88f0ae521d6445857290e722442b9450990f21422438c8770a1121be439850890db21d428444c190de1302435c86d0981211e43884c08f6f21ac26043e9908e0fa2004c7b700111ece3d9800883a306840e845558a8615529fbc12502e315240b845578a86155a9fac01d055d4fce09481828f3b151c3ce51778a9245da91fc54f247d4b762a592dca75713dc9d553c989ea4f22909c55124254fc60ce9320a56b06ac95a52318a9e48c245bc039116d478e0d391e2a3eb06a48fa51d9834e47622e9c1a90ba546ae0d491aaa36f06ac8db488d85aa22328e5c2d523950e960d383a4a7df173c8d151a183524682369c1ab0da51a4e0d48692839706940e541c9834a07221c9c37707250e661bb83988dab126c36a51838352460a084c49d021107160d281c4838f06940e341c3834a070a0eec1a703b9077e0d381de843306a410c45678a96159a2b2c54b0ac9158e2a585628ac3152c2b041db834e076a0ecc1a703b1075e0d381d687ef0dec1fb439586ee0e521cbc377072d11362a6844c8ad3152c2b443ad86f20eb2110c1a90441086e0d4821a843b06a410e444f8a9a113a225c54d089511462a6845088a7153422947ad8a9e1eb23d2c54f0f491ea62a787a8855f06ac15742b183560ac2156c1ab05590aa60d582a8855706ac1555171835645c29f6c12d230d061e2a88186830315440c041838aa2060a0c2c55103091e9e2a787a68f57153c3d5521d8ebe4872999c34726654a263919288a40b06a490251b9835246e2240c4ed09014d5e3a5874926ae1c6c97653eb8ece1d94340923b254e1d220c4c55103114fa61d1847907c14f9e3198feaa7cb0fac21553e389e64f862ff8746a7bf4a4401353dd86964a62974c52b0eaa1c3c974523f8e4e48fa9edc75f241d4f663209314a7af15341d184dca7ab0cfc97d5027858a0b1c81352918aa24a429e9c37d0c6210a2931c6eb24c54ed637593b4a7a305449685263892e14e493153cf90ca234a420c84110954f362d7860aa79704b40a452638ee6044c93153c7839e41b237ac71d0e961d3c37a923aa78b496c1df53c1a63e1cf29dbc0d101aa009a3f5c8d90fd64c0a9dac539271515662a18558a73b054498152e989d24ba29c1c30f0e261cea9b0c18f028d4ba64668772928f22f439b4885928e304c44284f709e24d8460e525388d21aca922c1a525d122164a39253273a304c5c3875f0e3a4874197854f0f4a491460d8533110a307429e936f275a1e3c58386d70df61be430e815117fe19949c5848109c63052442d175110a221c4169383275e2ffa9cecc13128e494c9b0854f278a30729b0cb8726c20c5c61053618a86308460f92fd05264d8a929d25326c213c460e5361a4a630742a593c4a6bb042c0a35353a4460d7a970c5dd0e7d494e6098b8724a613dc27a93b4a4a7304c4a38b8724a60c5c185831125c23082987c82506c54b865c38941183e30944a18c0b17fe0a4c390812d0df61d3460d85d522ea2214443882d1162) (q (ReplayFast.packedGroup 6 0x8748dc91e0a33f4edcaf38187030a04cc8cf55fda62a1eaaafdc07f00ee009aac8c0472b2157e62bc82aaabef022c07c55f582a21fac8ba55f381421a4aaf8c4cb09b20f7aaf7c4250a3a4d62a9ed53d27ed57b61d580d7089940161199004abd7161c38355b1811656c2af4c71925f5579e0ad812f03055796375889aa867149ca195527aa4e0e1aaf1c49101f550360ad940c85fb1cec17e8778abc3007410e55df8a7e197c3c755dd82b6148aaedc3e70875576612795d784ae026c11055d5a6ca3302a37c4e528dd574e32a878eaba3044c7b3542182665082972c46507ce0e7c97255bf8a7656fa629cd010dd6314aae7c50702d1521e23e85669bd319cc6f44565a90e1594ae6c4c909964b22a89d5130e7d572e276848f07c1521e28985110692521c1a487a6ab9319b43d255c78dbe4d0a243c53b090d5716276848f0ad14f0627293c10949570e2eb8fe6ab8321dc39f55bf8912159aadec37f1fb54d0e9a184a0ab77161c332547d819e51f40bb44118a5e0dfc208525f8a621b7c409d25f09490b26252881305913b6676c822b210556e687b8231209556de3fc87d0ab6b18e43ba55b3849a46ac12b55b18c0612441ee55af8caa095aad6d5ad2b6256bc83d55b1844a08c476455af84563b52ad6d0112006089c75c4ecd844a08c476655ab8b021c1aad4c04b2b4f16e40e555a58bae4db2ad1c33d067e2d0aad0c655049d567e02691deab3b13ec2ac559b8f3a5666941855687ab14bc25243cb87aa0f2c26e45c78b8e171426e55978a4e1292acac46524b9553e2d5954eab27450488082bd20755586ab08556ab2316d412481caab1f03640c0558d8aa2153c1ab558b8a4e5232ac4c6e70a5e5232ac3c37f094556169e7921aab071cecac0d22b0aad55fe387871319f555f6006821caaf723443bb557988f6159aabbc4fd09f64612abac4e50dbe14c4a46481390ca204a243c4870acd55ce1dd8fdaaae30e8c23b83e0aadf0ccc09288af06c155b62968887232653caab5c08d2ad304b48cb55678dfe1e2a8c5c653231555963f08166aac71c84943556191ae21f2aafc5e70e9146568ca9364a4c31f84930555d8a7e194c212555ba94a10f2aacc6df0e75555e27985ff07b14fae38e87a727d61eaaaaac5c903bd554e24580f4aaa313bc919542f89c650ba1f4c7b507d1553e2d4878aaa9b1d5493147eb8fd621f2a3ed47d0879552e3678706aa93519443e554788e2113aaa2c04323bd550e1bd8522aa83149c2ab553f8d0a112aa9ed29d22e954ee0a6879ca7ab1c649ea46fd8e424e241a3874f0f4e1eac37e95398b864b1296dc75525b554de3d387ab27121d3c3b387652a6b170c2d58590aa674b143d2531190364b5c91a88dd262154c62da85fd808e072a1c6c5fd071a0f62a97d281259954b68df8386aa5718cc530552983ee4312a93c83d0ff91a2634486870b2154962d98396aa47044c9e255158f4a1e9c336832f2a2a10f2a90c5d709d61c3c2a383e7073e19bc21b885310aa53f446f85010f2d02760a8809caa3f05440b8551d875a1372a16c63306fe4552208c4a1285a1042a8dc52f10ae50b425055198942545e98f8736a8d7214c46e946aa9fb210c43583c5023e53f2a8ac8590fea05caa89c8471189544609292ef0e3221ac46e54a1a94205baa87d1b502e554362db8392aa1753cca84d1930ab1541e4629505a56e1562a81c3090e75540643b873aa9ff042c0a454fd80d2052aa7dc12d029553e61d1844aa9ef191c9a38788a9eb140c20754f382a20592a78c079025652b2a77c6850f494f6632693d8a9db0f9c43754eb8992136c0a254e98ca6122c36454e780920e52a72c4f729ae538e26d8146a9c318049d454df89ee4d5aa6ec04929b716dc1cc54d9873e4e8aa6bc4f729ab18043a754d38a4e1384231837f284d534606b8026a86750cc25254cf873216cc21554cd80be077aa65c5dd27495326a418790a31711c48c551cf90ea473aa63c71d0e9d531694e8556a98748fc30554c1810e050aa5fc63108591e4e3c9863ea97b1d7ca5dc71d0f4952e6043814aa96f154426b84cd0f5a05ec29154b5898e13640a454b38e325072a58c5fb0b2152be08f816ea95b13dc0a4470b873e1c2aa55c60309220f7410a804d295316ec8ef51af85c246bc17354a789b6052aa52c8551105528e094814aa94312f421c549f88b24e8aa4ec4090d69526e2ea8736a9330f6c1be84a2a92f1874332448d89da12342b454958a764632a49c34b0305524642a88df0f39523e2e1868ea4bb0dfc297925d094552369a184a4a91701241cb5489886e4c343cb548789b6060aa42c6010e91520e28e842ca9031ca41a587ac8fcb21343f254758eaa1c3ca3a547f8f4e1e94197866d02ea10eca3ec8550fe151ee9a38522a6f71b5c9bd54798eaa1e5aa3bc4bf0e7551d63378796a8e714f42b054718a0a1032a37d3650dce4d0aa36c72505461b52a35c43728d3140c3cb54678a0e1e62a32d1b525024c46988809ca8c70fc433f844aa8c318542ca85e10c7a21e444a545f8eaa5176387879687630ec439b545b892e0f841ee839d06fa1edc2f284a0a8b316ac8bf85810e01515e92d84a0821304c40845455814219aaa29c49f0e6d51463878798a89f19ec3ce544d87461132a25c37f2879512638792faa88f0e7c21c54458086) (ReplayFast.packedGroup 6 0xf9c29a88d8ae930b9c17086cf0e015d1e9da850724c55d160c5812902964a4498e57438a4e1384a85567f87ce59fa770c49906f213dc38e84dc942b442c77084092211258637d878a92ab28544aa86df12c15d062c1857b0c1a5c843044a158dce1b8450a573f810e182a409c6eb1025497e270925eae7b236cb9dd2650edd5ce646d9737a4ca486ab92c37b0b120de42c1847d2e495cd61bb837b0a7612242125733863a0dcab98c32f06e15cbe38e9038ae5b1214b86572ba79e1dc2b94c13b09b95c9e3aa89b4ae4b1a342254f619e5e3d8415a8f36ae471a34229563fac7e2862b90c4912e195c7e1bb837909ea0f7ab8ed5f1232d5846b0894baae371e64b8cc4bf02e15c5e1908372ae2b122caae5713ae2242341199078ae23089411690c0ae1f153c24c83792e031ca4b80555d86ee0decaae570d86ee0de404484f507b55c2623f9708ae173b4c77382291d8d5c261bd83792a7d5c1e32a83230f15555e1bb83792aad5c1627b93b0ae0713dc24c83790e425c0609684dcadff04d418156fd836e0852b7dc1130a66485ab7cc6fb2def13dc9c456f5940227c41bf8a16aa6f034c1f9844c8c3f59cc330861f0f4952c62f794b08ef313bc38e95368ee31dc427d8778ade713c4918541189d25042b78c1512d595bbe2ad929d02e55bb60cb8372a89f1fd4471944e873701242d9839aadd7002c00680daadd3135426294b8adcf0d94911879cadcb0a0c5c356a386b2153c2a883532d455b8e0d4821d0b12009ab70c011018958f6023963cadbf026c10c56dd8b5e011c0e356db9c7608d47254e378b92076270bce411c2e089c71b56d98b5e0834b6bc041038d5b3e10596ceadab1f243fd56d38afe1992b68c5c903b90b9617a82e4ad9f172402e81dcad9b173c0ec56cb82320422b64c05f03ad5b1e1a18d14ad8b185431e56b18b925ac2b61c05d03b55b0602e81d6ad7f0174b5ec5c903b55aee029806cad73014c03556b789ce3582b5ac6d705c55ace19d833516455a8eb518e58ad63076c00d8590ad5f1f4c05756ad8eaa491ab55c34116615aa61a982fead4f0174b52c5cf03b55a8e2a7855106725a8619b8b4283a301540e8569f877a1782b4ec69f2d3716fc2f0464b8c961642b4cc54d0a9e5a5e314969682c705442968162aa831384aa056978b9e1a52b4ac5cf23b1392601981b09c53028402f80da9c4f38a47248e3b03f2389a81cc4f70e9d38f616090389c5338a471e81fd1c4138a60fa82011c515a4e01a8387237e02c2b48c02d22dd5a3e2d0968d237618f2963c61d0b9e1ae4963568d806645bab45d1c7072e010c10a43cf879e471ab44c5cf06ee06a43359347001a028c052964f0a4515be2b5856f0c795a1e41e87caad0b13c4b41c19925b95a0633d879aacff0e7c22e8438acfb13c40cd8146acf7136c3d287a70b9e0bdc0ef56798d9e0ab26d8cdb11b4e11746e6567785820adc80650f9a1f20b0415b9020a1f340b415d90f89b47119c6d1567588b6117c6d24da388c211a46d14db188b2118c6d856738c3a198288dcf291f120b047e54f6d9eda410c160911aace31a0c1d4844aa8f714fca3d566f87a616b402183988823138c208566d8b5216c43a3566b89ce11742ab56698206027c013566789ce1572b32c47f0d85598e25584bd0aae4a740b85661826a0d140c881868e7b1c4c2ee873cacbf237c4708855256e10dc2558556a92319bc97287192921558627384692ac1597676a9011046e433aaebd5d70435596e02185ad07a60e5ab2cc6230b6a08f43324fe98bb2175c5e94fb79fd23edc3528fe2acaf08ec02380c4acab08f4b125653839e0cfc8315651915a220ab27c53f23bd59362d985b70f15592e55e85d914a5592652c85d714a530a686a903b04623bca5c4cb8718522e2461f564785ce04141585003ac8e400c764822d1d71400e1179002ac8f3bbc81b822b212d59164b389692629590e35b9208ac83008400980c4ac7f28742eb89e8ac7b16d40e3540f89c2503ab1dc18d0305407e187901eac73066c9de56378b720712165c6e70595400e11b9002ac6b011c0e156338c52087ab18c19706e142e685c90c505720adc15a90f71ea656a480e562f89ca231a40ac1a50352402a165d3650226219c40a82caa08f40248238229203558b680e8ebf046a4122b15ceaf2c533fac1178faaab0306bc18a9030a7670ad47c45183a306148a87dd5810e7d408e314821aa03f13a42ec93b30ab13d567aa901f216a0894810501f845208b48064f59803a04727aad08720ee08cc7ff4f2f9eaa3d6481182c51e5d3d6616182c11eb13d5687d8f55058e407a99bc4e5266d589e06c868ea7831b9c9e056258b6a0712b11c045023956de29b80ad02d153362e794cc82d756dc8b7416182c213f40b55621809a009ab0fc4e90ab1587621d84f90aad586e3d487ab0e4e4b12b0cc6032ae1585e2948556ac2b0d248cf56138a52119c2ab56118b06162434755778aee1a3aaa4c68508fe1b1a178c1250e2613a41a09577034755242ac41a18342068c178560f8a56155ab06c503086d582e8bd878eaa770d04a9d809cac13124430183e0ac0f17440ef413389b204cc226960587e6009ab01c451089e136428f8188ac03087431486230d8957fe2bf8606a86319ec1cf83e728621e7a8cfd5e7233d4ede42a84c0a3c3)))) (q (q (ReplayFast.packedGroup 6 0x50ac2bc3a308f2240aa80c33b0e1e5e1c1b084af2a0220a2c2ac12d30a702348cc585186a23f5ac27c6ff0dee1642c26c4eb0a5e0dfc2508733077d54662729518b097033ca8a541b8522506ac24c6d70e6d4e1e2329386a7f7128443185e5108a22f49fd58478bb21ce2c22c87728ed610e1cf8840b03b15d43474ca3b03a328c658447589da0e8c23a83da874f0de41d358418c621dc2c08c6e1302160fe3879786af271f3c3e247db86fe35122b0d7931179157e31b840e82b31a1423d95790abe15820abc7290f49045630186c280af089481d400980ae055c0ac80090fb60452c1ec713061a1ceac1dc5a90c0d5fce0db97f2b0730a2c1418c3ab06f0a1c1458becb06b06dcad758338dbe1dca06bc0d7004d60c61a1941eb05f05d4179826306c95e76135979cb05b0a0486243d188f20f42c15c5d708ca1acac14c28b1951574e3af95d28757116c067978c81af47540e9807701ae0eac033582790aa218a455c73911561aaabe0c6852f81609607d844501e1608e2bb865104420942c10c0472f8d607e2ee8fc4b03b328c3738dfeb037173c10958198b0616343969648b02f15ec2c18606b02b083c8f18214b02732dcc08c6df194d5c8e2c183790b120decb91580f8afa1614304580dad86052ac05c30f189d5236272948c881b140c206580986060bec39282aeabc70224af158078bb23f9aa54c04f29514ede972839f276d60161ca8393238e010c2d6821490e30f9c1cf886b10e15936b268392b007012c0e45801818e0f42bffc04b2f955ff60db82e6ac8f591c17157fb820a0aba9cac46527295fe60eb81d900c61742bfbc8bb2feb4a0497640a5814a0882addc5792b755fce03b81d3041d5fc60d281a904995fbe31b8feaafdb0fc429157eb842a083c2e4917eafd317645e857e7836e095abf2c4e526611d0643b8740afc716d40e457e18cce3faa620c63918815ee626584c90602515cbdc57d38eaa5f4abefc34728095f76389870f174d5f6e3aa8bbaafb30bec1818131055d0176108805d042943ae14790eaafa316dc02491deaf7f5f44bdf57d78eaa35527abc2b51ead5f5639487aaafa75cf4a0f47038d9e1c0abe8c5790b0e1982be7c3e708b219ecb2f879caf9b1164b0b54ab811652aabe5c5b503955f2606994d0af8f16e40e457c5818e03c2be1c3431a9d5f0623f844eaf7f16c438057bd8ebe1e3a841c5dd0a5e0dfc84157bb85023ebabdcc1d3004d5ede465928125dd5ed627485290dce50eabd9c6df0dc23132bd8c34706d95ebe3228590af5b15d40ef53d98d0a1d7c3d293d90f1d5eae1979630af5311646bf57a7874654daa81c7132a050ff693285e50a6a139436f84a107fa203aa1dc46306fe50ec2ab47038b721c0a651c6df0dc2328a1fec3fd0edd017602e81deabd715dcaf557a58e260c2491657a38dce1292bd0c5d507c15e7e085975caf3b141c0b9579b915a20aabccc5d729f95e5e1998ccaad675acc5a1579586c2489c41385072f274994bc8c6e10ee54d161af93450ee15e3e33883392dcd5e3633995daaf174d141b155c98e1a57229cad3950e7d5e261498291170d5e1e19d92270a0e49daa7ac4fb29e95e1637097838c661dc2bc0d1b5250205cc2839450a6874d0cbbf83090bae335abbfc4eb0a5e0dfc3739518aefb17ac2fb92c4aef71c4c3878cdcaef35de437086df18e55de663d86e71b195dde0db820eac9708742bb81caac930de424c84dca83718dc35850eda1da116455c52afac961774b245161817602fc01350f1a55e0852876c45708c62b4a841c4e52835411e8239083046608948545083a1e208b484150a5a1da458411490a4aeeb15dc2bf860cae83130c2688146a9c71324a71571f86fe17748a854578356069c1805371899e126c1578300a6b7131c9ad531b81125d04b8f490387c20f6c2d691de9187139498d480f892e14bc43645739202240c013429f8cde0a7c35984ab26e222a214fc70f118501cea2b83be80e31b8c36c829f101e15ca000c071000201ca39cc739095a1d02bb9c4650bae4972bb8c70f0a6a1b84927576f8cde1e7498695daa837506c3a0576d825a52e203dc12b00f605129a1c4eb0a5e0dfc3739342aed71c3c19d924ea89b11e4a2654238c66175c23283e7073e508abb4c6330c722c2abb3c53506fe571aafbc4912bed5d962a3928110d25d8e2809450aec311f42b184c709961134bafc51f03015d762979586ad63069cb58568f846e5a3ab22c7292c891cf6187873caeb714b40d1501f8e26407aacac4e32b29512e273944aa85713a4a15525d89c649729e2c4e3278922e637588b8ad570cd4b554db19b4636c2b3ac4612ce94bb638c92eca81f149ca074e3d858a38f2bacc7952b4550f6270943ca9e714b4a79524982a24922770c54f1dc15d5e18f8960a4fb1d5493e56438b86590ab1dc1292c7559ee031967aacaf026cb2b575581420862a49c4ef2711224609a94928367153c448419f833e06ca1c5c0350715217e2a3885ea84f13842939426ac7313c4b1c4565832a1592ad4c2df2b5150fe29e943eacfb04b4b3e5753861a48a2ba8c4e52e8d5d3e337960d0f355d0e0899742ae9b1d5419d9246ac0b1fcc0b9445188a2113c1d59604ae9715542348883115a1ad23d4c7270e464b1495087a8886f11741cf8436919b1c3c466921a91b3) (q (ReplayFast.packedGroup 6 0x180c87895b0a107234c95b855485df0a14ba540718a5e139424b81250e2615242ee90832996544c45d88bd0742205c94085e505de5144ac3875d00e155662729558b1671b7c9fd539589d64e52c48c49107b5532e27594cab07f122c07d579d89ca1b7c9c154cf86c64e6c0b34be386aa3f0a004cbe300114cbe5708ac106fe2b323edcd230fb634ba989d59d28a133f6a678426981f05945d2d39b06c5043e91082cf1f9900269898009021e3f2c18b830d265e2e942788a8d19fa0cdcbce8c0f305f06dcbf2c08702960854107812b2aa95e760a88363104e1f84b42932519d14ffe041811b028533f6c3d8cfca65f3f2c18b9313001213c4a7d8087177133f61458cfc91670ccc092932e90eb21d445953258a6e02b40b35313801235349ff8009264a0544443887d10fe46d43f0917d066e05c40b9811f018e4c4c18b8ba5019e33bc04394c1264633cc0858ce302c6534c0538ce908e603ca989d325110e21f48da8151066e05cc063917d00124c4c14380cf05162e946778cfd08fe021c07c53ff80124ffc6ad54778706128a9ffd325110e21fc2f2887d236a14b40a8810f025a1ca4a2b84e9001226d46a2833702e63f2c18b8bb92ad6348c0678d3b29825db4085811b0232131cac380d71a5e11cca9b53d3817a03ca992caa100132f8c0044f2380ea458407b47d9822e1f640594be38f2a0cec7eb835902da0d4a542c48b08511f76c1f8360801300243ee8be3150a3106ba98cc297c71f740048be31bf63f2c27286df062e2fcc574815127a64e425f1c10f0fba0024542853917c6042cc4887e310c25f9469f4be397c60c5ca608bb297c714e40a882b31e463f045f1832f244e0d840908123104a209c41491b50fc221dc0b9816728ee024401886df022e283450493fe97c748841688c411a7d2a165f187ddaf3a13a4c478889105e21fc93287e110fa46d42958a8502a255b40b3810b00624c943ee86df287a1dcc3b887590b3e102419b817306c60244141828b0166470431e47dda98261ca14cc29901fe1f72542d82f09d2623c43f85e50a5662cc08597e5150960be274988f111220bc43e8817236a60bac59d8b5062e62cac5ac4e9311e2224417833706ca0a1cc59d4c114995e76c59956d021648e427a852b02a213a4c47887f0fc2059c9329325062e62d436f943d0ee20df420494c109d2623c43f92650ee218c429587730a0605443f08167014e2224417887d109e2eac5d683372f3a10a41b1843708e60a2c2458d36b16b53045d8532589d2623c444882f264962ce274988f10fe17942958fcb062e2a6452797e527a7042ca604fc98af6009a620c6df1f912f8e0048a9a97a3122c07b4741a7a61dc239ac3eb08e610aa243cfef1fce1ccc7e541a18c663102004c10f056606843a08735001229ec2789239023612342438a93072a56f454a47418342043c1598735001229ec27894fb2472042c54e874110235a1454a474180d25dcc0448a928e6b2a640d0c1a106eb13c4c3d41a1ad0a054427881a109ca1b7c9c8810b24725d4ca6083750e6a18cc3b88b9b11a20c5c2ec87408e6b5d4c65e4375aea633120d0c1a12ea633020d0c4f129f648e408598910fc61fa442188d50ad2123c0d0845500d213c4397976d08fa183c6a097e91f663f14149873517a24e5c5f141a18ee235043198d2680131b7c29884e5092e1524389830d06660494c1e95c72aea22ec1ba8039236a205c434917702ea068400447dd8fba2042c44c673311162c631a8770b04f0dfcc1394d88fe71fcc0b8415982b21a1423d850f0a22112c26b87a4a9b3115ca6c58af866e033c1459604b15b13a4c47589182a26242c55c10b315314c4bf258a7a3a610a2c52c5dd0e71496e298839f09d6051c0a5810b00d25f9492d83c4b147117c35958a1899a148ac4fc4eb0bae0e7c24b9512b13b62746d385dd17b962762ec85d71799626e06180faaf3b13a4c478889105e21f48da923d2f3a0d8ac4cc26b02e5625e085956cb12b229c935589384d60d92c48c53902c9623e2958558b11b14acac1c4e92b05543ea878824b1171b9c39c58898d661f0421e5887866e5e56370831306c220a443b94772f2a13f49135477895e51dac1fd83f244d62161ac9884ab8312fcae05885864e3f4ac17c713061a60bac41c827066e0d8ac40c0cf2cfd61fe19b8172b0fb14d43ba85030815611624886c8b07f20a42579844aa030cdc9af46e5905e0cdc1b2410f8dca043c397870506b20c9c63086e11fa11b960878d448db70c9c7e8410f8e5e1c141ac8327021e1b7c7e8410f98d261e455040a98a6e0544189870f06765404c1f933924ee1b6c37281210246209441388290eba4a043f088770f3a05940b3873f0b7e043c054587b892615a29fdc46527f502a60548872b0f313943738151118d60be1998125305d32763738c9ca8271164a09587789d20c34ab75875aa4235eac39c317061a2e7a14fc3e705260a7abf4c5d72fd161a61a08cb8b04f609cc34407181fe01c2c38c37f30d161be66b830f178d61b666b8c771aca1c4c9a1586b873e544a9fdc52f06fe175c9fd586989ca14bc2505867897a05c2206c85d10c64a04426840d0f3158660469618b0cb0c5c1868ba0a2934524c31c5b307254fee27593fab0c3033c64c585f8ebe61761a687a6b0b71c4c17e585980d2) (ReplayFast.packedGroup 6 0x2f3602581c2874f0c5c7e5429fa8da191c3c8429b85fa0a6c27896f30a7a469414f976d02da0d4490f8cba853f0a6c17e853d09e2158c23e8455234a4c84b799685053e05445e683172d0a5bcc990853d234a13c42b1845508fa0a7c0a883a7179b2f645e78bcd17aa1c3c19d866f0f3a237c4708855246a619c9d143a7850e431214fcac314a62af49578ab715720c5c14f409789ea0224afb95e32c12025c1d3556f995a61e46fd550181e203ec23c80daa64f33c4c3c8c4e81a7615c069918ea6270ccc19d8a8e9cc313a47304fbb892256c430180fb07361b22730c825105a0f5694092b726250a6e993829b07a9310607880fb018e115421c43d5aad20f5236cc8270fc24da21eacc4115350a6e993829b2ad20e14443816d06a221f48da917d19960cec7eb438595460bc453d429baad20a6cab7950114f50a6eab484e909ea022414d8385090a0f5443e887f236a1794c6b85272646050c26c810b29310f56443917515310e1654a989b19790a6e17e95690112636c085829b061a55b453d429baad2631c27485290ab221f48da98d710fe179408584a3070a0df41ea86e30db21b5c4408877011263940f093231cc257c400085d50f861f1439f880b0fee1c4c14d81b51f760b4c7bf58e589d214a42ac8889105e220443b887d102e46d41fc9569066e0d94c7298e7024a1c4c8be82f30e7e07b452758e797360a4c66258e589225c1c9bb58db85fa05b4a75985eb1af2a64c6ad17d1981631e6218a67313745f494ed29d110d5e5e19d9796a64f3f2c18b8d1d1a362a4c5d5833722ea054404394c110fa21fc08591b50fc2058c9938172b1270d4c19b8fd6b0df5944359586d86763492990c53d2641601e0888872af7f0a1c5d9576786b63ec2ab7c31309d255bab95c5d905261acaa2dc4853135509619b92a4a72b1c3c19d978131261e729bfc75f26b14cc606380f8a4b711cc7ef4e8f8216029c0b149cd8a221e9a17ec2fd31ad2116034937485fb0bf4b4280091a1a0bf44e698c702a2635427286df0a6200248ba943d10fe0df43f085e524ca4aec998810b29821dc43188429090a21124e6c2fd2d0a0024c6a98c71a1a122c0a886df0a6245d4a1e887f06fa1f8493292bb308210a2422d8c50e5e183c6b2980717790f9632b8256876b0e7c1df837d07c90ec61a1817285fb00242a483b105fa35bc27884970dbe1394ae28d5d06ea35cc2eb83b5199e04943898737117646d4434839d073e35b423e85630a1e0cf42268aa7018e05440bb43b59ae6175c278812d0ad213c422a847d24b635b217ec3b10012152429a98e7108a0bf424b86df09ca4dfc4e693fb06fe335cc3684a1024a1c4c42e97672a3221a4c37839f076a0ecc04393ff1afe0e5423e8e8ea6ff1b7c29a8cb90112123c272849709e21524092871328b663942ea937e939b0bf427286df31ce14d40048d650c662734a60810b2e564cc24e6cd650dbe1cbc3078bbd0bb23f94bdf8fe085fb2114c738535076200246698d890e2618ccc6d8d6109d62734bbc82fd18e5273623285d70c6627344e784f1272a2f0c04393ff2982052c08c84d90256009cc75847d284963ae2329537284b50946bd53958bae18cc389830f05124e52c6dd5c507614d369d288bb102e4d32422d8e7076213c429a8009025a5db4c7584eb31aa1b7c9fd837f178e12842ee88630296211403498dab1d7002409693231a0963a655785d914a1639e1ba83b0b1cb022439b85d52b974c8c26c95cab1b713aca8c84bb07850f061cf84570781634e1a98302b19318cc38982fd86120bf2c21c3e730850ec61d898d2a6ff546445d837d10d20e741ed43b18012341c1d8872f00124dfc0a898e531923fbcbdf8feb0c66343ac64c4e9311e21f48da80090dbe63a2ab4c0892ad14dfe55598c9155e0224233941126eb042c0a143b189d200242a498e726ea2a9c6678d6f024a1c4c24b86df287a623c43e888126fe21a443b83b11ab94dd62749375311e63ac9bfc87f0bca21f48da81510a5613a404484f526fe636c063810b02de4cc40928cd2b1d713a4c47888110ee21fc2f2852b31d61b7ca1d9331199a042c9c194c1177963ae274988f10fa46d40a898e9a606334a9bac52b09d2152455598c914fa1b7c248808909ea0494389945b26ea180c1878a50b1cf0024683800931cb04b49918d0b28963412c71c05f03b94d36092833d2699638680f8ba8b1bf31b45c694cb1889637637095029033049419e88192605636e43e91b502a202249bf8145295f031ca5758d9873e62260679888b1af002468958d58012342ac67c84f075550961f3839f284953d633694d88fcb633c99287e529e9633e29c98ceb1a7002468658d187de0fac06d58cf8c724c9499a8774a5e311cc97858cd89220f82c65c459019e576ac64caab28962a92c63c00915216316397860f1fce630e2eb85dd178d2e86184831517412fb66dd85dd17d963062bf86629b6b36d4234845d1a6d36d668c84611a3d263e4c3845d131d36b66d6846908ba37926d6cdb508c236b2c5bd8b711894dd627a852b09d255d4ae3958302160df422a9374b17f0d1c1b858bd91ba21dc39b58bb810e03eab3fc0fb01e211fc063967f1af5629618a98a4b173507c92598a8b16f4adcc5648138a62204ac5ad2b72cd5561e318970b045e08d483c50f18116))) (q (ReplayFast.packedGroup 6 0x31cc231852929a60dfc2ab810b1102530442197fd17195e86054956cab83570453e56b5829a05da5f1c0a91a1a2f8cb5a8ce69207240c02683daad6b55a4054964faada0e126b0c5292f9d2f8e6b08be2ab13139408995889ac302a46b080891a0935866b0964eacff464ca79564f8152341a6b0c3c71ac20f1c0a1810b0152343c2338d0b285631629bac4672f513eeec67887c9ac313a405482fd2c9e4dd47dd8c6d199a0c243898d612b12044c55253758ebe1ca4ab587a51f8619b49ba564f85fa13a43af80a90e5e050ca5387a50cda1a149ba84f509224c8c26c83e107b617d4b218751009a593c3c453758a524dd46af55db8a521d7c66987290f4a3f0c3368d7b26eb033c22c95db294a155a944d28925413f661a08071861e01c25f1c0a91a190f7e15096a8878f02a468683df01520f1c5f1808718a12f8e1ef80a92d6a2f8c0a143c78152341c1d7937500fa0e54043806909d602a423185290aae220442197a109d60f1c1e08fd90bba11fc5e053758152341c275852908c6155c43f87e110fa213c054967f26ea534ab3fc14302162f8c0b180a72cfd529e26494a6a9eb1d7c7e187a529ea35f2bfec5dd30b20f1abd0c37f1a155ad629684eb0ab221fc3f081432c2f042ca7955c1a99629425f1c10b154e534c55543df81520f7c5f18ce7011213d4a7d95c090370c3c44f8817103622ec1ce97a127495706686956d89d232e4bad8d1497c70f7c67380a92ada2f8c686559f8bb24e92ab8c127023205125f1c08909ea53ec05484e90a5a156443e887f236a1f846878be331c202a465c4be382a22f8ca57d4af264555b604484f529f60bf40b6849130be13d426b94eb0236240a673c0a91a092f8e04394c10216339a1efc0a90a922aac24b84e52ada2abc5538aad154a14bc233808909ea585ca7d887d10fe220453e884f0bca21dc092871310d20e741ef8be2aadf19bc55443df89ea022427283de97c702a404484f529f629f455393a514a24ffcc2b8be287bf1754c7483df29820df408584a2aadb02a455584e52ada2ad45538aad154a022427a849129f629f4092959f117621f4ab796170baa1164ab88aa8ab3f0d0c38791b525021e74a28866d0cf6141c554980102ed55be9d290f114a155b617e80a902da55b426484d7154a022424883e107b653ac2fa959eaadb617c096932315494eee3369312a72b1cfc39b82c502c94e2e3af927ea64f1d7c9bf93bb0f494c4e13386b29883029c62052b98cbe030c19197e690d72f2c5e38bc10e1e21aa90cc3232ff93f0e3af88c899ff02640624ce7a572058a628c3af318921ae23292e50cde0f9c1cf8853291214044354be387562aa23d4c7a90f4d2a2614298d892ef11a42338d5c92eb11746bf43a78b66477a1c2c0a915210a6e05482fd26422aba087cf8903c63e5a054c29b0152175c087838502a20e9c27582fd2ea62a247e18be30a7a5a14278856308aa11f44ba833b277e0c4c6249521189525d6ba992188153043c1c283a7053613ac17e975315123f0c5f196852642339c67f8c5112ea25dc0544be3aea62f8c9898361105a4adc4439326a6275d4c19d921998ae61e467a4fc39512043c1d383852eda5304278810b2ada3f0cab7517fa4ee1b641b04fc3867605b41a98a831f8533de082804b02392f8e18994c1312e313a544c2fd2de6043c1c283a72982042cab68fcb15070c4c631410fa72a486417e96f3074e53040858087070a054414d84eb2ea655b419b8be3150633dc544810e97c705441b19605104e031c3f092b902c12a26394812d2de6042c9c582f5150637e4c1c9391064606dcb5a4a83ab823f4a538d23f307645fc3c4438585fa0a6c1d3838514e22a24c2698670a7a5a14278976d0ac6115423e8be3061a2a3c540952115052f8e17e84f1074e29c4c26976d262605b45f1586794e22a6a544d84d09d62b8c577853d2d0a13c4387833b15925db42b18a8908fa049456a839f2eca2174a60979f15b96136b798a9aa9a353442264a71853661342758a71111220bc19b926ab09b0e1454e5763809a536ab04c29106c557de11b8fb4a663229c1b14a7188d21572537ca5d05222a721c2c3a71f965304085808706260bf4990829b2bee0e145388a79067629bc8ba94d310fa29acbc0848b26610e1617e829b074e3f2c18683132bee4c840b69609070a2a1ab04d6092ece0d4c7e65609aeda132409694c1059e5aa2afbd4c1010e3f4c53395c19cc61d7c1d793ff05b20b7410a820f26b259ec1ca814b1fb613241dc87a50d763f7a423c087317603c422a80c72cce5e0443e481b8e1e206c96b884711ba5d8a1eac8bb07aa2312a83c5bb07314e2e109938b041d4e560b69892874f0a6c1d39395075e1cbc3078fe70bae2ed2929c5d724a54e5617e9321074e2eccae082fd05360e9ca839395110e2204421887f0bca1f8443e91b50a5a05445dd833b2f022ec40b880c7097a57c45d6848b02ce029c07b55f188c66132ae0c3a72a0e221c43e91b522fa2e6c17e829b074e541c0a895c0a72b221c43e91b522fa2224417928102a22e6cae09395177557063af872911922ebc1cf845d3095541e1d38a4ea93f0e7cb33887d109e527a9dfd3bf06c15416a82882ca77f489cae08828a55f1c3c90f873f09f6541a90fc70f277d2f5619d8aa2979f14fc061865f0e69) (q (ReplayFast.packedGroup 6 0x5a144eb8d0c881b1fac2ab43df955e31dc8ca8d88870b11a44ba429b95561b9caa0922b314904262068384812f01ec27580712d0a02a404b8109010e0a6c66a8bc50e261774187934c853704240438069012e0bf4038807b09d60ebc054872f10d60a6c30798c30a5a1564440887710860f7c2348fdd272e11cc66894cb178121ae03e83af0916194c435842907322a4437f937f2ad921ae27580a7152210360a8852d0ab2559443f4109815201c4b428d0d00f613ac084829b02a214b42ac887f0fc2050c085816487bf335ca658bc6871b0ebc7ee8cfd08d211741f58d7e8537025c038807b09d602a42a488f914fa2aac47b8aaf024a1c4c24b85270aaa21f4440886910ee0e741cf95c1155253049ff847307d654dc08c94d0821302a404b82fd00e221acb27409785fa01c403d83af0a7e5a14054872f02da025c043838d13a627445e285dd07be183c6c88109081a11542398d7d073e2a22084c0872d0a2f144e889d3075e030c05e80eb01ba304c98e829b051e046408484c721ca147c22f844d1af90f7e096853f0916103414d80bd09924c7499383de871b025c04382fd00f613ac1d7807101520e141c68c50881b01f467e837b0a3e0fbc206438d80fa14fc24586532aba0e3467e84290a3e0fbc1cc857d081b0a6c98e814102110e36296855910fe1f840a892ba812f0bf403d80712d0a02a420689d71b22175c04b845508e635f45ce92b907192e7603d839f00e25a140548d910bae2f14544c2893111025e07d96851b22274c0a1811b023204b4a53945729f61314261816d018602f460980271512025c07c4a898a7e05b43af815f0a460fac6be845f1511275e1c28143021601ec27589d58a5a542a4e5c5d72e950ed6275853f1b1235ec2eb83b4881b0e140a1810b05fa01ec27583af00e214fcb4280a902da21ac20680a71a1a2316296950902c510362458143023603cc67e809731a10e365448c1281a7545c2524097a94e04b402f98d280f701ec0388ce7090a103203dc07119ce1214b9684f50112025cb4280a905fa1524a7d957101a601ec4e88cd51b22361c0928533138e042c08d88c5071a2f12462c4e5092e1c4c2ec88c4938f02240a1407b81a60544673808900e2121404b872f09d214b42ac887d10fe46d43f0807b0216058c05394af01e501ee04484f52ae21214b9694c100f605149ad811f07c20f6c0b7980f071e031c9e9802681a7339c04484f52ae253ec17e8071090a5cb404b9685015215245558aaf14fa2ab447b8527024a034c085811b138e0e36b74932309a2136409583e1071a009c2f883ef017a51ec04f80f2938f1c4c2728497155e2944c7488c5861e567ca8988bd073a1794a4c40d389ca23dcb428aad011213d4a7d8a7d2ae21214b9694c100f64d6c52883db2b3e0e3c4628027256e034caa084611551211e2308d5e90371f44059409780e2122c6738097081b13d404481432646136409383db071e047204bcce709ea022420682fd00e2122cb4280a90a9255c4423886b2f4227446cb8cd51b0e0d0409284e51036025c5e2486ba6fe4e2c16e8142908f339c27a80892ae20bf4038840d091655740548549155629f447b84e5024a0cf44238ab51036294404bd3ff012d211ea539326881b04b49918ce6878f0c949c5429ba9f648e403e80750232009c1f780bd19f901c605482fd0a92211c5f184eb00e235c46b7853d09e25bcc9908563092e35e46b9845508fa1c3c6b6839f0cde5e64a35407197c602a417e8bcb078e14f427896f32642158cbbd845508fa01c49a18d8f30ea3622038c3c709e22f8c17e96f30a7a158c22a847d053614dc0a880a917965dec99084eb00e2175c4358b9d010e271ca908d7b19a253041bf81250682042cbae885d081a46d405397c502ed271e6c78d8529ea5302435c5d710d654846bd89c719a2272c7ec486baef613ac2a48d8f19ba361424b8125061e61aa038c3c705fa14f4278856308fa02a45e596f32ef64c845f184eb0a9236246ce8cd713ae27546bf8341024a0e7c038976510d62174bcf94c0878f2f2c42380a9078e31d45568cd51b0e0c24389958897972f8c05482fd26da4eec29e84f12de6158cbb6845508fa2f2caed85d72a4235eca7d923900d2042caca55db9b122f1caed8d7e9797363c5e58d852bb748e42ee94f5873e042c9e253bb97c6211c05483c718ea36446c393958dce4fea9b6c84717c602a417e9321078e31d45568d870dce044c9b2815110ba219c2f2884f25021fa445e95b7314a304c5e286552eda1324a7a8d970e1e0d0cbbf879d0baa19b433d96651af92f8e05482fd17c614f48d28d04973b13ac2a48b9d024a21aa5c6c28926d90a6e054829b156a548455448478152211c5c69395199e5e946b75395971a211c2a98be30152118c29497b519a613a42ab887d236a4e745554b8d908e154c5f183af078e13a40548c6f18e6118c29494d30aae042c44088772982637a423c55317c60f1c0548b8d108e35bc5539195a32a45d2423c0a90aa60f1c5f18b8d09d20bf423185292f6a155c43f88810fc221dc55593951b1e1c3cbd48bc32982042c0b18343014e211a9cac15109d214a42318557110622b4440887710fe1f8443e91b52f6a0ba43af87292bb636242eb9395097e05c40b7832f27761eb2bd4c5dd062a1cfa5c6c4e918de) (ReplayFast.packedGroup 6 0x3f02c98c5ad073164be20183b9070d20e627885688ddf088c332469b893e0e2441c86ee88d71a6c219846ab25b088c10c4f8785760afc7c3592b8cae10a21e9c3d3323964a611e96d8b24f1a74b6259258d365b120dac5a5058e00dc0da56d5805e5b54036429d85da0a72c91c1932b896486067812502e9647e34293152a6564762d6860cb2370664996549186825242c8cc3492c61635e06c847f31ad645e094814b2e8a6456072991382b60602c88c6330a721d5497292cf10a1643e0cd932cab2f11f4acb576f8256062c06a81808f7b116cbb746f181fe127c36581170f7a1bc27adcf5b05820aec87e4f5b9ec60ad47ad590da0763da415d9100b2173a341dd9130b1230b5c8b8588987e2114a5cbc69f0d4a45a242fcb97172a2e4c5cc885f171d60be081815eaa03065c0449197024e6244095982f26364584c4481432a020034b99811cb05f065c0448143232e04b409384f5305e5f94c84c1b90239574637595d0a86b0544a1a855ab20f0544a9e5891832e0224a2d857d0b0a0044c8191df011213d48cb971d09b26244304590582a21c4c40c5903834a069c10756d5adaa067ac80c12b264563fe29b85391bb143ee27490fab1fb1f8443f855ab1f71764455543789d250dab77c1512ddd63e60cb9716b1ef065c4e356e5832646922b8c2872dc90a763ff880b03a215c414e56878b320eec0009687070d63d6bf18253038563ce27485d70aaa48ac39b58f1831a04a438e92c8b1df13dc02cc14b028e016401f96689f9306947e481c8b1db0104c75c5af039163a662781cf1721639e18781cf05024142c72d4c1010e227410758e1893a0472a1cc7872871637ea608087113a0852c6dc58d00260abc08e94e305fd636636782aab1af04a4948818101f2056c98e580385be600ac69c05331a300a4036565d8142088275cd65d1d71235e3aa833b02a21fcc1b184bf11ad633e42792810875534638f871b0b2248dca6858c78d0a52f2c62c01503b5630e1668239308e0abc00e964ab14b08e410c58a183f25a32c4dc091016540ae807902b03da3fca798cf31057e40bab2ed89b2cba08c4777589b846e08cc76a4eb9a06e3ae4b2e58978ba25472179c71905e5624e315821ab11304a40c6919692c30c8c4b054ed8a8a14a4a764f759eea4484160904ab0eb0ce4a0352a5869e6132258c331254910d6258843510d961ae39487ac887710f421d84bb28d1619e39482210c561e92acbc0d92b2e064c2878513089a617e26c8180a61b1e74986843eb0b305d40b984bd097e1414283843f261a1e7ac26c129031e061ac23c00f001a08e410e8587055d608e1dd8386b01f08f4be5580185520aac00b858103bd5ff619981252f9f05443f957c589265052734ce6902b65d12bd9c71d29ad493e256924eaf53188c8fa57a7832e5db2bd2c18d025a465c04288beaf4714b42ac57a18dbe48f225cc33b09715e7e4b59799825a1c84a2b5797860a0d72bc6c34d24395d86951937e8bdb17e42f692c489734a048da84b887bf05d40b984af07bd0e363f8838d10aa12ac21e575d8a56156aba6c45b2f195acebcb96b2ab2f064cbb0473d89d61cf28f7c4e12b2d31d62708c748c5b138cbae40a58c5a02928f6c2f523da47bc11054fd89d653f2a90c45b2a415a66295974cad135a64b4450b9856642e2a18c457286104ce0978132ab171394ac5552389c6548aa88c5472a215dfe1f6862eaef70b54bb2c6cf0e114bf626392fcae971bac6a1559d868619c4ace56e98b9e4842b27c1252a255876199833b19e9576ea32955cab83042c44d45b7acde010c1cc85b70e9912e60b981750a0e12e2327c64f0d91235e46b8824ab3b21f4ac4d1b525021e6c3ce95718a0e5c6295fd281257d22be19d8825105a22bc94092b72b3a12e2ab6c5db2e953ae611a8eb8aacb1c7c3a7555d90fa156aaa3c5af2a87012c0e5553f8b621c22a8bc7550ee921d606392b886cb0c2c1b246ed90ea1bb2423d4a508710e1642383851ac9211e2348846aa271c648c2550b8c6a1dd2a7ac3432d0153462f987489adf15341f584713142506233bc4e91add0f5627483d48197032c33b8872a95f11e4bd354998bea5262a00c37f2801528619b9348a93317a42c8547b86265092a35c6590d114f4e27a93d6a7771264aa1536d85060d8a9a6c68517c54d0e18b9846a67b1b7c6a34c9d993a379a989c5d70d554c2e09696a8a60314ac90d52b988e63f661f5844e9adf149cbd14ce7a3221dd266bd7b319e61b9c62a4c758a4e1282639c313260131461f5847108552f8e1f595469797153499e4b9d909e46d4283850329412a2641a889493af09f498949758dbe1cda3f5c3eb08da53e21efc4fd0aad0ed639483470f550e363f891b510aa21f4b0e42fd87d611c4a9f41098c0646f2054c47f2a7d025e07686c880f70ea44474071815201c4b42807b012e1fac043810918ea5a145e283150bba2ab46c3829b8dce4d9498f8738821304243f5808700fa01a404b807b09d60ebc17e80710a7e02a439789750c1e630c1ef846913ae0a6c29691950aaa0e3443e8881110611cc4278843115a0ed214dc29b14a1275e6399175071a22042398843272e31c24bac08700fa14fc245865310d610a428e83ef23a60e642db879130460c92084c0a700f613ac084486b8a7e4c2a3f5c0710152))))) (q (q (q (ReplayFast.packedGroup 6 0x1174a3e4fa1868e0c0a7cec71d09e617b43a74f9ba0ce07e48284f9989c612927c5c33d32413de626c929e9e3f042cc7b4f01890a10aa72fc71d326e54e43d348b78e3a64f481c48a5808a2292449c54f2d9a5fe428c94ba872b01341ca480b83325f123dcc1d92d9a1c9c9d346f1804200940af93ba8d9711dca7c469b8e26044c29993c08bc7543c1ae45c1833a521a1f1c35d251655021c4c5a90d6e198a037c5ad291500ae015806e81ff538c81c4039807208a47dc40399f3a03fc7d0859f0d360ebcce08f79044600e47cf83e30386071402085af2e3900e67cf99c11ef203fc7d0859f0d360ebc1f181e10c62088cb148f99336a011ccdb8fa90bfa16bc7d286a50e66178c44a883500723c7c45b808b1cbd00e601c838887c71bc416c80391e3d03fe34d83af33823de411185bb009e46f40e581e105663e7407f8e5f2db2081c7d28f991f16165435285c10bc23e7c44999b7059a1ffc4058fa91f361b2c1f140ff9f3a67047bc804f044603fc7d499b71f3d03fece08f79044646f40f0869b075e03fc7c582091f323e943528733053b178c44c87c9000103fece08f79009e088c2dd81cb056646f40f0869b075e01543dc8f1f005601bc3e180ff1f360b347cf40ff81fe0a723dcd9c11ef2088c2dd889d1f3d1bc616c82db1e3e3ea41c482db1f52127c1668f9b0f723e7234dc69b33823de431882232c5266d40238f9f0de2070c16c81428de3088cce08f790c6258a4cda80471f323e7ccdb8fa90d36397c0f086f1113a0b642d785bb1f4a3e841dd86a5116e20ec44c99bb0bc522de017982307f2047400e920a8de367047bc86312c5266d4023869b1cbe3c7c37895071f411bc601581e1044667047bc86312c5266d40238f9f336e3ea424f86f1107a1f2c7ce87b900023e6c1dd82cd1f4a16bc2fe46f18056088cce08f790c6258a4cda80471f3e66dc7d4859d071222dc1dd86391f4a16bc0e582b3059a1bc47cd469bb3823de431882232db23e942ca96291f3266d47cf869b040e3e2c13180dd1e011a6e1118041336e3ea4b1499b52db23e948de81c31f420acc16682d91f363c7c7ce86cb00721ccc34d83b701d63e8ace0c22d1f5566fe24f8fdab37b010ca9259bb8e663e72753d9bb1d4e089475259bb8462089c7bc59b99d5e3ee41138faa8da70b3436959b785b6569acdacea91d5a08a475359b3810e461acd8c19900e14cc60a8852d266166be19d9588b337666c316548191221484a4059ada8421372cd5c72109ee4eac8f4874a98831ca41814857873e0f9c6208856b353021c07854298cf650a2a33d4672a81669e38c999cb34b1c3ccce59a3a5ae4d9acd0c1510fe60d8c25f8825104e4a043f093690f31667e3b0946cab6b14e4ada599dacd619ec43e884f250251a6a348436a8671b7ca19599b90ba213ca6c5999833a4632cc0c605330115a627781950ad1665e0a89698b32b46d4a8f599389ee39a2cc8c1991071663e0a8833b02ce1f7c8da92812a3e12fca0e525d8e924eb42ea925c918b042c05388c4b31b020c0a45363910e0c5c9b1598b8b56171c30559158252062c948991526394b8618b92e0b313021c0a459878b5a1d1acc2c127253d660e28f8513090a0e3c0608426a99314fc32f94c8b30313cc1f0597f888a1a42c01c5b93005273638e89cd23190bee0d581a705f5608e2cc9822b2fb1c3c3ce597bb27a1afacbcc5310dbe4c62cbbc4632a815d9639084f727561d2c2d59764b2eb02348cb5973824e046494f5971ab5a0934609525da9c6529c085806924b9460e8dc8623230522ce0a888b2aef30ccc663574b98ce2dd6ba58d5692bf2dd44af4b15962a0dfc58c4dd389360aba512c1290301248e491800914492c863758dd2963f2dd458f495faef22c824aac95512bd2dd6cb88b830dd62dd2cb8c6e10dce2ddac60c33706622c8abbcc6df16315c062a79700945328a47bd4ffd845e3ff26fec575318128a67cc822b1d512846bbc8d9f1b161bac63c495f9422257c3758a289947328c7048caf0dd637f2cb7c12d02520d32461c70f1185489e19d81510eaa49dc25f9226b2db13c40cc976cb2d7624c81187a4a3ff182c304872123fd598606c9660aa2705740c0510d824a0544a895027a2821ccc89d4f5d9eba409c88655678c9a559acb4c67f29f1659e81c85ab2ded4e161829228a65b14cc9c2406189ee1c740948551031e4cb428685110a261374a5d8061030165960c78838b2c71aecc9e59618b4208dcb46595f909e4a049d184bb0f2d657638798f2b2b704b417f4819861e2062a85c5392a156566233855ab2af4a549f6803f023965562ba85c90e121d32a3ec39f28f9654e1979450a5930d240c681292c76061c96484c900b16546c778186aaa313dc09687210a9655440cd967d321e20e481c93ed23ee14341e585ab0b8e0c04105860ab29f04740a4594d8eaa49caca5c30506c16526bfa887c92c319544b059478e1e61d2a24c4e928915416a828362a60f0c3498344b1861a12c2ca2c28b2b49650e12982d904a1650638c833522fd64fe03281dab27b48ec3b294baa8cf633c43e48af904a22bc4539281095a519ac9dc6712b1117163c687490e9617149a35939a27a40ec116909aa61f0cecac4930eaecf16a43a44fcd9f9a5d9c7e059378e3a1eaac9ac5c923b164ce7928fd1058a) (q (ReplayFast.packedGroup 6 0x2724bcc96f13620ac44c2972f0336643ca0a851129761aecb0842b192de26c4158854b2e050ac61588968926305440b942b18036160c0ef80210f7a036c19983591322163401280cf05620d347898f0505da3c523decf7313621ef44d084ef03264b744988979130a064c936857b0b1213bc96e96210cc226441bb85830aca1a2c5138a2d2b8a5bd4339863322a525e65008565138924c6277819325ba58844c885890b061e54345898d2c42064c936857b0b1213bc96e86610cf626a48b489b48f7b3dcc4d889910b12160c7dd8795126227e44b796210d1613bccf8926d2c4219ec3de8979127625f24ffc9a9136a24ee29a98908f7b006c2c184ef33e2077c19a87192c421e541ac92a533be031c4ff87bd127527fe14381cf20b927e60c9896f9ee62682498c93103262682498c9a10f2a13bcb10926d25ba67c44fc89ff12de682419a88e3105e4e3c4984fbb9f763dcc4d889a1131a527e29d819323193eee4d899fb07f23dcc4d889910b12160c2bd8a212c42064c513868b24da28b4330867322d13dce4d88fbb1ee667ec4de4f73932226c4ba78fbb131a3dcc33d84590a520f9cb2f94a50f3a0cd44b499f109e6527c4c44f7393221e5422c80130b1200942c189850cf6689cb9399f313322544d0589892aae23d408e868b1ee55576c67955ca94b116429484ad0976155ca5293a29f775d3c4c69a291f7626a28ccc08923313eee4c884590a5224547dd855ab45324544c889b12e9e555c4c6898909ce5f3443e884f3101682e27394d9109e682ad13c52907ce597ccaf879710fa12b42ab5a09940249f44b7574fae9e26c2d03c71928d167de33787190f2d51a63379468ae9f154c4c8972d13120e7c273845d11ea681cd0489850aae21f48da884f250267dc4b4917d122a67ec4de927d2e9e26d4b8a89a8b41313dc0cb9a272eda6822d13c553340e23d4b9689691322262422e84e70aae21f48da99a7137a67ec7709631122a047c197951eae9f0cd4ba75a25819e0ec27b9c1131ee5688e1bb837b091214ec213502f8a9e40bad10c6df141d687e0618662a05f6464817528b868a4a2ad0ec197317d686e1a28370b0336064d0cc3492c75606694d9818a63713d4bb6931ab42f1b7c4a35a158316684e0949322b42313d4b8043bf8bb60efab7ac1932b7e5bd2c0cc1293031683e0c995beb41b426c86a8229227964ae24580c332553d862c485830d1e52024a3c77324ca251a798c4e128753cbe7b08f2f05720af47985a0b90fa5f32a33c45d28cd68262c680250b06006c09697030e424a540ed8301055e0b3c72a54c5a98a547a832c4f70e424a5480a90652465681ecff89050a66283ad02c66f11b1680e1ac978cb403062ccef4931831e5a14cef8930b3ff14b429399f8b3fb5c3447d59fb82523b82aabc4912aad55ceab98fe6b3f3004c0128021003615cacfbd6a32e0550ce274810b286567d62749432a05f1d7c3784f619e5e3d8415b82bb205d63b610698ecb3e7064497f59f18e42154409a9648ade30d0cb7859ef8a1614342e351bb8c2a168431d91bb2d215ebe3398d848ca31944bd7577b80960b640e148d9873e0dfc46c4ec78b725dea1f4c239059a592a1d0c39f07420fa2207c54507ce21bc207497589c6175c4ba44399da63adc1128ec687830e7c1bf83e707824e8421c59eda506587a42bd88f095a50723dbc6010d8113062a28457073e125c297837f0f6e21a4260884b107e215442b59eb865e57a2cf4c6570d8957e6afc81c8b3cf021caaa4f5fa1f23d7acf2c1f520bd41ce0e79072b3c7171c3a657f7afee567aaaac20f2aaa0852cf0c1df2365677e09499b2b3bb4ffccedc34f233d6766230866f28cd675e1459328b3ab180436459d38e320cfc6b059d18302147c96048df91be2154a6c579baf361ac2538c75f14e1673e27793b0ac1b0e7c22f866f2c1a5172a91c39f2a4567360f290beb33f1bdcccf4fe38bae3f8ace5cc23339314f4c8d59c78d2243d2376c5a30dd967168cd8694b38713bca6ac72129a9651619c9944b383147c21259bb801a072acdad81501e160ae37387130612562a93dd9af24f51f061cf8457051619ccc1587c1274564f61359588a623049498882f2b2430e547ed5897811a461ac48c45b0c661d54a8b985b8cde608ecaf88ca881f2124207581d82520d3c0c1548789e2521c9c4580d89ca1b7cc2d57d58e321e72994d3290f3558a6ae28c14a2d318cc8b44857878201a442b562183265f12a18c719067e50c2a8dc6d72a354a5e2ea9296aa8b0d2cbea544590d22174c384395872a51140a155398a76643aa87c47d3321541e30e981d292d52e68ee989680e7138c1bf8457073e01caa43c19b282a5cbcc87851129761aec91f871d32ce58e4ae2847d0c161a3ca60858706e60b7438443d98bfe0f6290ac15129e648540b8547d893a57729e0c0c132610f6627b903909ae1d241ec83e10df255128c5c301217b082cb5f50698a7e462a830d0691fe60af48304f998a623e62832c12d23ee0c02814c6cf31213dde7ca81fd1eed4056096980c8bcf1c7c2f3874e9fef3fdc85e906503c640a27fbd3c1202a07a47fb53c183ca07d482b472b8b021cac9ddc2af05fd4a2e0c883709f53022499199010286049cb10440d8a5a05442064fa5805e608a327c197297117d62fa864e9f47) (ReplayFast.packedGroup 6 0x5c9484d4f17a252097c1358f16ae9f1e848954c378ebe0d64193875f186e2ee2b9ac18b0ebe6212b93c7650ece14642a7812d09ee4eac7ce88b72962171ccd54f179e2e597484857258442028478c4dd3893a374ab91d35329655c6619d971928395c860cc94c0ae171a74ae34241848220c2b84cf0123895bd634e8615081218f2b77c22320455b962e781db2d730054349553589361264a9a5687842207f45c3565f8b2a18f2b24c2072d8520ee20494348bc320ec45188990ade1782b22c49d09a2130cca743a780860e9aac3c5a90d7a182a2d6c5ad07b5433e02298e09d2f088c1148ec9113a3a5a76ad0cf1daa08bc83d5007ab0e5c2c113908c9d97561c8604ebb9d7608c411a8227200d3aee7588ebb044a3b2a758c22904663ac2715c231046a38aa98bc317061a2be2934c5750aee1a328a6c4e3262d3d9e27a808d24d13d7626b87a308953bd60a896049dcb3b9477a914d080e4552772cee522b6101477e4ee58806102477b4ee39dca3b8c7734f33869a055c1a94e3d9eba38f479982c31ecd3b8e2018ee28c7f1efc31f5189a3120d328f8c72523e158f617a98009d4f0edc01d443988723a9c807822720013a9e118822b20f128a67538a28ac2b0e4ca869986ab331a24a5e545f8a5613a4acc945e915f1b7cc3844b7867622ba21ac4b7086958460c89614a86b00bcb4353278a5a50d28b7c46522dd4abe27492aea1db5c549934e738a6243b201dc03b1ce5573601496b8ab8f14e4a8b40738a5e01ca620c12d1881570e0cb99a8aaeb1ca4cb55559ae2a5d82a93c59f325d53ae38e9966a98b08c4c504f318a523cc282cc49d20b10fa6a2283e8871318741c454a587e265a2a22c2cd308d50be29698fe80131dac0045401ae460ac29b8d72505614776124963c8ceb5c2415840cb8cea032a14fc53f053d46bebb697e4a2df1394a0043c7a6660f1a069c4e501a543b627295c6a0cf154c876505989a24dc2815c52f285d0f9606183e49ff30cecc344ff38d665944aa04ff1ab1a077c03191dc9f371c7c2e490389d6f0864811821b002a46bc2bf81de9d4b3f2c7dc81ff1d4a5b3c7314ea59f723f2c0f48f969d0314b4a624e738b4e549c0cf4e6f8b4245ba083c2d1020e46da735d20d2335081611982351d4907ce81682351d6d07be0f781f3040a08040ff8e6e83e707bc73590510406419a0f7c1ef03e607ac0f68e8083e707bc73981f3217d07be0f481f103de39ea0fec1fd288a40ac0f481f1202d07f67f88f9b03ea07f482c4ff19fe63fc41008ff8a88b078c0f399cca71f14fc1954fe1838a070c2bb957c9d3b5d549c74b218dc22c8274dce9d1d420ae474d4fb78b425a427d9cfb71f661a7434f8fe09f673ed434c8fb2a87713d40428144a71f061498dc15d0431410e77b915b046e410a96ec2bb058e0b0485798d9218548b609a9808a35f3ee47cb82651fd93c8679092b51f5945a65a98b4b0dbe2d428a9c52d2ddd417619b8b289fc70ce4ca64fbb810e52b27b9c0c30cae122cc9586c32cde03d27b0c19906e93c5627b818d29453c4e0a88f05819e61fa500c28d26c527fed108a1e932306dc8d749798b1215ec4bc473b89ca125c2a2839f28891a2ed12814d144d0eae26493a685631cec4d083ab0d1666c4158473b87562614345899111ea27fc4d484610e7527fe47a97211312117439dc52d019e0cdcb7743ab832e0eac78983ab05621cec4d084e90d16264422e855d1fbe21f4245884f310226321d5c19705621cec4d084e90d1626a447a97a310fa213c4c884611fbe27fc24283ab131927fe4d4872f1312605cae1473b93320ac4397858d0af658e44da87010e631b7c0cd8fee8d17245409487310aa20ac439785890b1a15ec4d084f1031e5924386873b130a1a2c918964511ea26d4186853913321c04aba980d09ca1b7c08595c729d64cac289853b0302263406e84091dfd1a2e15881290aa213c4b24818f0e5e16342c189bd0e5a1a2c9de89b5133227fc249856293ff4a6419799788d1726f44c8868b0a7a14ec4ff898c8d1726444de89a90cde16242c1868b0562063c4d4872f2dca2624c0b8fe290a7214c46e960c8e771544278818f0e5e6064289990e8e6324542a882b10e5e16342c1873102520634500873b131213d4b24991926361cb2500c18d02521544158870d0e1e5924ae689bc8e77264447a852d333a64644de4731922a23d44c2873112861624010821d13220ac478289bd110e2224417887f24ca0ac498389691332062c01c93db140226d2398c9910562261478289bd11ea221c440884310fe17941bb849906f21cc418689692e0213d44cc8989073e57c44c6818b32563d82398c2b111ea221c44088770a5a04a4274855106ee1cc439d87390e1a592427a8999131250ec2eb898d325626a2398c9910562261478289bd11ea221c440887709d21cc439f871312d2266436f93db13691cc636b87311e2a254491689989e2b221c44088770b1a2664aac89b506463c5449581b727b6591a78ac5d90bba26a4789d72113113c1647a870f110e21f49408a278cf60ce43ce4a018dbe1dc24fcc67b28bd1ef619c997885631ef4158891492f35cd4d0f9a2292df0674be2480f833a5712158c2b1136225bc4c8898512f226f447a81510a961514b1c9703321e5c9c4b4853b133226341f3880f0fda))) (q (ReplayFast.packedGroup 6 0x41e2083c1070a453e3e7a08f3b04663caa7c1c3e720553ddeb16823304623bf2620c5c92d86465a0f8c3471881079e0f38f771f1d079e0f38fc503ca3e0a0f3c1e703e23dfa1d5c3ab277914ee29d8566a32f04b49f691970c1d5016394813506064b7ea409695030d48b62e896c29f7b2fdc2eb8bd69e4b3c947de92df23ee50127ded22d1e4b3f047de82b505720adc7e88f8130063c92c97d80331da1d22a2ec6e10eaa19c4a2e85392e7150167e08f8105823c92916d22d326646dc0079726a45b012cbfd857903910ed61da94048e57579c09a8187245a1cac8ec58ff83125f7ac75cb9b067e2eeac72d63b0a264caac67c71d03121e9ab8cc19700fa050aae3d4ad01d24a7a8e7c59d239d12ce19d941d0e2a1c5c25987550a8e14e40a8924911ae5c64cc787ed24ca21b4ae386170b3a08d420091ceae330544b8c58b7831a04a4ca893f2abeb2bec5cd8a4f176657d45d856b5851633129f4c4f527d14f860cb808731ca083c2d78212a6d764ac8e283e48f3f112c226866d018e5ad43cf52bd8556636436893aca2df65b40cc808709e2193cb90812b024e5554025811d05b20dca021c51f0a26030423980d9084e010c079508187d64af280cd2a327c11aae9b586aa908b21148b74ed79d764064840822b1dad62861b18825105a215e94092b710ad6206a5c8300b0e33b7c812822b21155de6bbc8b3eb0d3352c8ba8d42a0970ad415c904aafb3630465c833d16615e2e52683171515430e861978b216e0ad480d578b85860ae480650c3a186403c15e90aea7c313cc38e93e0ae77133c8cd92d2a75f13dc9d7572785aa5f1ab62c6992d895b4e2cf8035070d518634c9460ac5f554c07d817d01b557f62ba96d2a81f1bcc36a442b8a7e10aa9efc4f307b54eee1049694a76b16d4123889ca67f3ee41b490d4a07f40fc15a9102876b1d9439497d9076a173c0ed8017026e4eea91dce3d2ff6564a2d6c5ad0c1d1d9e3b28767254257f2863c7df095e6652841d0d51f3b3c644bec26320d9251e32b80c308551dde81882b720491dce27093b48bdb5dbc9ef43fdaff60c020c4c5ed03121d4c28883fd18b25c9c688933f323634321fec3fd0bda25f43b98f9d1a921d943af8753267e61a46a847738a22251cccc89470e3a1ddc3b2899d13421dca4a3c7770bda251c4be90830dc214842889a19321e2cec0a8962f1a7d420e288990f1a951dde4be89470bda1d4c99f85390a3a144484186eb02261384252940f276a219c430845502a21fa446881610eee029c318840708562cd4c788d2ca1071d946a18999132a61c24bec5ed0ebe25f4633870518c21b7c0cb8fee92fb0ff4632871d129a1d944a88773a47640e21fed72707f91dbe8418b3287fb17b44a3853903121d4c1fe8d1118b21b843b988d310ca4d9468543fd8bda251c29c85210a3a1d4c28890c718ce3e74631854309d2686458881512f4621fc2f292652a162ffc63086df09420ff43b7837d18ba18c44be56b1a606310a863c5ed128e14e43a98511218e643c6a586e10ee6234c43293651a7d431e290875334324cfc4bdcb3f2e86350a4a3c5ed0ea625ec8638a67153614acbc58a9d2d622a7c37084e9310229ec38983092a06251cac188bd0d465ceac40ca670bda25ec8638a9b2f162a74b588a9f0ea6620461b8a92b1031b8429592670aa9251e54f84e90dc214ac3898946ad6323d447887650ece5cbca7594b11cbe293cb58834714f6073c183906aaf1723d447887652f162a7cc38d23b2e5d5e2eab49a1d14f555a627486e1316e540a863c97b1f3b1444c87497d818610b24bdc189152117b63af8aa10a4217b4d0c95688bdb1d7c2f681891a261d7c288990f1a9917b63af8b412f16431c3af95690bda64dc70197a310fe17946ab93651a8917b63b287670ebe14642a7832f068e61c4b9784f729d63e744bd897d0bda22dc2c88ce3198a171c2738469023e3a027cec75f136a26cc7ce88b71a46354cc3fc4e708d21032c38c1511aae332427493f7236a21f4bd1567f821659fac34d6f729d61c222f6c75f12f625f42f6578b8f4258c4ab4574f8dce355a701c4e909c2380aab4c1890ebe344aa21c0c32885431e3af8c68986f065cab441898ebe30dc0c48c689e2f5e2c3ba4189986e1d7c1ac832703125f94c23834d0ece5d3c78b90c6b08f062c7e95819869a44aabf2c3311885062629097e5026a0d2c0c4875f06b20c9c3b3965d303244aabf2d7e5186e0d643a98c67162266c46338c63247a1b7c63057e5afca30dcc0097e5065e64dc3af8359064e148409a832f031257ccc0cd09b04b64352c00c33716215f963af8359064e44ac3d09724986f5c9c61b57618e3a13bca4985ab0e9d5cd615b8f68ae4f1d9438e875f2dee40e42d58708ae4b153cbcc97032e4d58f698e8144986f30dc3af8359064e1c148a086e116e944a62e683aca1a31c148a041838252063c0c150b1802e077a829d4cd20d9404602598ea986f40443d08c36a0231d7cb9a8f4b06b20c9c8879129218d3d2e19b8b40986f1d7c1ac83272e6a443c8948c370eca1d9cb92965d21a241ec13790532c7a42c415c82b7056a434c7a590112b5206ec3845725869a1d7c19387650ece4344786827504f641ec82981a930ce086c17a81d5004242c42c882b503764042894c76706b65d3c89f825f04d6) (q (ReplayFast.packedGroup 6 0x4914716902d025a4a540a194e301d642f4759830117fe3d8c2d5954a9c5b4e3c35d847f056238b40d4819706e2050ca71991520dd38b60cb92ff064217d492294d11c5a4234c6c82a91d6553460cb92ff064217d49229182a71f17d4190810f032e1b248ae94d1271e0f6430685790b564bfc19092450286538c85e9529025a0c041578e4b1d66569e7b18bfeaa530c849229183055638b29c7d2ff0642491494a92bd230638b671689c6a3075c4c5c345f5832e53021ecc53f0c1a64742d595ee821f065caf183d901864bfc24885f50bfa57dc3298c3729d2180cb3b8ead021d0f6624883d9032e54048c150c3ae6a4402825d04b20620af48905099a08e42647aa50898872422486142a985520aaa844c2b505723af27ffc2b1213e153406c86f09e7b3ffc84482c71e790aa61548761003a003c9ac80c4a1330ae479a498baf96569c3c54987933a261c231898a9ccf54a48228e6704064072784cf1904ba42641358f08a13f0dec9c7506fa74e0d5a76ad0d504c33b5484d425b84c241bc12d904c84c30964130909eae275c4ca9496cf03ca43140f1906a83cb0794cf25713a06240740ff81e91cce5b3c7fd56e1aa5240c480e81ff1ccd54a6a948e8303ea39f2a94c1fb2a515b6e84a8225219559de2e496cf31c603e202bd09b00ae4352b1dc37906f6112c1584c07863e301aabec37906f60ac423f957c980f271c60355f78916194c8dc86c50ba621aaabec44b28aa46e4226555faafa071aa6fc205021d323664b84591919534636294552c6603da9fbc66d16b2682c5b553f58a5e45329f8c83131261e3a8aec6c50b861b22137d0a322ba09bc838538f86f247e4158401f803e5b8287cc4631d01425e37d955e9fdb03d4af986c49dab089c7794ec99daa3b247f682271ddd3fb684b8ec9846a08a47644ea184d63fb2725c01d001e031270cceb30872088c7978e4b1ba6386487c4e4b85863a82716c2bb1e6a3d5471682b71c95043e5c38fb91f2e043c0f692451fcd043e0878fb8a6ef421411990aaa677402c7b7901ca3f311fc22651938f06065c18f9079245e4a7c008c011004604728c1c49126ed43e675e901a9f6b19343bf8783032e0c8404393e131be17acc8194a705ea1b5461e4f359e6a3ed2854c4f70bce48dca6893aca0f31e1c3c194dea0ef0504c709728a05b30dcbaa883120465b7c10d86c12b8615fc8329774914b4ccc0cb8321063e530404393e1294e4e9ca66940b114a570a809c01700160472754c52d242a059c08580a702863aa44188a2900825f2a754cea92c554016be18b3a9f8b0becb3082b1233d3ed67e2900e9eaf40147ab4fa79eb260ba7c2c1c32ef65c6275dd2d30e953ab601c8ebb1d5a3ed275dc0391f4d3ab61128f849d533e3cb6f82059d5208147c282311d593aa67bd95f71d513ace75d8eb2a0030864baa8ffd8146060275bc42d0929271e18f8321032e271c588963918c664646358951129a299c8008c67316e490478a834502163ff475b8c4314521c6405381610fbe4a04197933f1f56097c3ce5001825214b4b0f887d10fe220494087e110ee400462190072013053c28399532c75401e0b2810b028e050c27a808718b6532c5c55001825225444a683452536579c0c3814f3012059402f810b2e3223024e3c31f14ce05440cb8321200e40043f691b50fc221f49928c5d271e56fc631852d29e6059c08580a72012271c62d500989ce40b42ab5007863e065c5339007015a3174adf8c6318864ccc6358c61202640246335013a4c2404a816c45508d21174632933b18bd404ea79810b2529402663084e10a661c3cb0f887f11021f8443b94f30216530461b8b8b0286316c2ee8fe70e6e59bccdf500798864ccc635815118c214cc0b387df109e4a048038c630a7a4fc42e099992726319462f8c672c1a316a803c1510a6649840b3500182a25eac9fb4ffd80825b64ad387489e9f08d483b4e9f858a3ba274cce99044e08bc7a74e999d3208a474f4f8f843608642bb99ba9d97401c7654f6f844a08a48244ed7844a08c4767422b84564072761c61d0d6e47e2759ced71d6608dc7fe4eb39d6608b47614f5f867e310a7adc22d21e53d5e7b790129e6b5c4c79a4ebd9d7a089c8044f35a00208a48164e4b9f1e08a479a4e39820a588a716c2252e2608cc16190792151384e7168e391c25390e11990f91eae3d7a3bbcf5b0eee3ce271dc2331dba0ad47734e399c7208cc72182b51c9538e671d82b51c7138b6b6d91831c5a08d47105183856a08dc72150db8ec24fd48d050d98e420c0a857c08d0c0a0852712c7e12575388e7118e249e9317442e381fc8577436486d8f49057642ba86dc2c1056a3d1a86cd00f2cee3cb283ed32523265f32115d08504563b6a7bad0f3046e3b6a7b7d0d9045a41f27acc00d1eb138be04d920a9c4738bc6e982b91c453d4675f901d044e402a083cdd3020d386616182c51e5a386474a9183044e3caa750c2c11ea208c411982251d423dbc9028f429ec73dd47b182c3058a3ce27b1cf63058e40c284ec5af113940f686d90baa00b401481e8225213940161149004b26716e42fe5201a402086286dd0db057242cab88d0b9211e089411482272062447cac88ee8abc301040e1519789ee48ca846c2ab0552161caf05079835a423416082b51f1e47dc7aa4fc5ae22) (ReplayFast.packedGroup 6 0xd1478a924109ee39a4d00992f17625b0431d45018a5a054445b8d0b066e1404c4a8d408a0322dc685833702a214b42808fa11a86221c453887d10fe4d248da87e1176224c4063808720913e8668583371f425ecc8208bb09f431c8427b812d1a160cdc0a8816d133226542968d4706a6665c92382ff1a8a1d4c29f93b121524d6493f8e5907da041a280c8b71a1605b44cc899519820d348be91b510fa221c6a184f71f4214046a34fa1a2fa46d443e88871a8605444cc899525a24e146a290eb18c122de4cc89950a5a22dc6a08ea9198204b47d18d4726660d1c6a286fd0e5248847d08d43315a21f44278d41133226540cb8c371a36175c234870b1a6611cc7ee8c41041617d407c80fb020a0304be4470b819e1c2a37ec34709ee1bf4c674fa38ce20d0cac4887d0aaa30dc68d4ea98a5a4e748da887d1d52221c6a14ea9a36a21f44cc89950ab6155422a84611a3634cc0448197074652bc7d493de916f22dc09d8d451e9268746a348b782a23304092833d273a1fb48da87e110fa22dc6a182f1315a351c6a2938b032e0c7c1908ea9183522de660833d024a05444cc899509ee179c09d8d4525a2351cb9794eb0e3a22dc2ff92c529de19b468d8fa31a65441e1898366a04b13dc2f394d7204943f614398a0a1d714fc37d9356a16f030c32e8250a11b16bc2dc874ca0f30fb4816504b99ea665c679504982a24aecaa95047866e6252822d4f1036e679a820c287266140b6329853f091621ac9e08424a04b076cb61800b329d4086b5a8362a02b30a4806d20500ad114e22982b0a01711a4ad24db5839e0c3c83541158906045209ac34b026a26644ca88912902061c8cf866d018e0364cc18d331a3636d4a0b48cf919e1d227ffc3391a8d3fee290920e9f7b59846994fb590fe5e8a7c3c33705164cc27bec48b33a93d2629696f09e8f02f49cf4f3d96ee45f46c64f35afea232a793c6532eae350a78ed2830aa93a461a1993a8a034facc6744ff8a0213fa73ec18b04953906338828b261d38b62ff8e1981124fa245fc18f09e253ec45f803f2cf930260c793dd2655301ec5a88e0980b3ef45fc42f9868a467a17bc2f705f252e227fc4ff2911300e3aa927918034b3c46d4bff873e0d0c0679428927f19c43398df6914b18dc87542a98ce6508a0a2c4f1031e04a40a24185ab5a09345c3407b8d0601ea099c4632ccd043e91b878a81e7043c06c909f08fe062c094824b0302061c28f91f901e604cc1b9851f23f2135c3429457069d03ce03e80f32c464d6a087c0d90316043c23f909f0552061409980f9007a03da43cd09f2bf603e2326d23726ad18eeb8981fc8c1b5b348ce888e87b3101c77142c788fe1b12154cfc3064d06160c5810f01b20aa426c813523f2147c1a78184855303640c081870a3e0d3c8fc84d728ad043e06c909f08fe064407c80f7007a04cc1258685021d092e06c847f089e223c28f985e8267036401381332ebe57b2087c68308fe03640c880f7014e03e408795970afa04a49c0808703020cac0a7851f0496030c8fc86c9098e135c3068147275a042c36b88f1285e05a43f488d5136626e4980899c843f392cb1141e5adb640d209dd6ed021f065c97f8321043e079429f9715091653a432986c522ba42741b8810f0276021c9f09903317617dc07c80c1017a433c9a394cd00be0d14b348bcb01b5043e19081e52bee087ca74909d0ca6065c97f8eb31c723d544e3848b22ba1b14b8a853f021e3cd415c90472ec6109483483ed05520b1c1ec42a9a152008cb1141e5843e0c84087819725fe1dac154863b03ca3ab471782048c77065c154821f06424bfc84e889d1f0a45cc36486c10aea11fc163c8a50d2907961ac86970276078404382150bee4bd40f29041209240742cf8295100a21e48c0863b2016184c10d41e583ca0a5440387f9033e3a447db915483cb43cc73e85a11f6e46ec3fe90f50f7e408c8c090848277065c5c396e100fa01d409d814131c20b1c32690c51c8207947a4901503b9193616396e103ea078c0fc8e4d20d644747a490152d9d0b1eb709031203a08040f49045217a3fea154c7870efe3ffc32083212406043c0cb92ff043e5ffc326810b2c720dc48c982a9058e0af495a97fb1f6a0bd42c0860d2d0d0b1e1908c0718063014a698c00857b412c87e90250586441a154c19725fe087c19097ff0c823d6410e920b1451087e190819725fe17d45ff86530c82480c3c3877f2c4a087c816812d2e825c640a384c519fe569c70c89c6843f2ffc329810f0c820c84901877f0f0e3ffc2fa819725fe5894604821f05520af45c394d11e5e24fa15ec3210bea065c97f9625138e0af42fa9625032e3cf471682251e8e0b1c85b4e2dac4a3df2604cbff0c82194c19092030bea065c97f96251812271c7168f2e857b3e1c78e82bd1e4d38b66048bff064217d40cb92ff2c4a42345144c0997fe1e1c3bf8fff064217d40cb92ff2c4a19043299203021e2e1ca688f63127f0c843299863127e300c6028c0120f25c7c6044bff8bea0c840cb92ff1c5a1b045ff938f2c663f84b6694de9d6b3ad4806823520414e3e5ff8e2d0d824e3c190819725fe17d40cb8f8502865b34075906f9d665a1a5ffce2d271e17d4190819725fe40b47c28371028603ac7598bff2d0e0bd43bb4e2da71e17d4190819725fe)))) (q (q (ReplayFast.packedGroup 6 0x2dae278819924625a146938b6b240661cc1458cc11a8a46746995203833213c48fcc08729452dae1458b2916ee2dac186919d866218cc22d86732f360d7a83ccfa31a3609bccd884f1033265b483c93bd033246ecae295972fd2183c3488de522c941e6cb6819909e247e483c959715fe0a2c2ec919ca0f313c4cb6907923f35c3c394812d06260c5ca2b8b8f1cd22bfa83cc28b2d0a349c8fc88cb11aa213c417835f065e2ce46999079309947e60cc96f309e25c3cb428d271a8a5e144ca8c611cd22ce28ddcb792d0a349c29b8b773322624423e8b6aa33b04b4991860f217d3e8e68d8fa31a7e221c444882f096233028a9c1cf26ce567a7d1cfa31a3634fc4438889105e454c59c8bb103160c5c9a893491a8e0cbca0251538516441c4ca899916723184839c18b2eda131ca608087025a4a449ff8119233e5ee401382f501aa019a7d1cd1b1f0e34fa74ed4d91a4d346e1378d0a98370fc4317426f84de2a62600c4f5171b0224c2b48a78bb22e3241cc12b029509be137813b1802229c6a28e9d1a4e09bc60088391a7e350c2748c1b1982346c9ea8d469a3726644ca92c8907326640c696390aca123441c90091a8a351c68d847b19821d548ce4de982365c6260dd28b180309bc09d826f1672300469f837583360dd2600cd4518023d246a34c0184de3a746938537343a33049ce87ed236a43b443e8c1b110e156c3b18d4308b2062438e94ef1a6522fe08585f48ec7065cb99426f9a82300474e8d270a6e1d8cb1c8d3f3232351c74e8d2708ce0634094826f1a8619c4274870f2c26566c43e832f109e37a40c347639d3a349c6a28c010ec615946a387550aca351c4cc8995117e063474e8d272b8a565c8dd47639a8a34fc2338fa31a8e19c43b1945f1a853e8e69f818d025263c41a48d43030e13a4b09887d109e37a606380d92e9a34ca600cd41180258e46f48e9d1a4e14dc59c8d3f08ce156c43e94651f463302600cd411bd23a746938537167235143aa863318024b32754c1b7235d3806a9788ca9bd337a4b1c8d411672351c69f93331d5233026f4c1971a822ce46a38d450a9e37a469f84f12b8a521cc87916f1a861434c5f8bb10c1e5fa4bfc9073198137a674e8d270c6614dc2338ea90ab6330444186fd186e22b46a18d1b2626272c134826b22a537966f4867b0ce237926f4cde91c0146ee6608d1b233b50c46995193b1fe0c74bd8518b8e3a187eb36861ea313054459c5181a5024b6a8b9c4672eb943b693287e1264a141cada455f815a157a861c685049541e6063974c99bf36e46db93d119bd41969e88cc49d3b3a74adf819d1d3b0fe402c8d3e8f533a7401c47678ece1ea2824c301217a4eaa820c2dd232d4096932950aa0130d1417d88bea00f443c7b490c3058a3fee8db91409fc704b427b93ed0e424a5481c874b23ee462a308c08928b50f1e394854f0ebe4dfc9fc83c70c221e9a7eec5512f325c0ccc94fbd89ee1d340a490bd06053ea67fd88909f430c04812801703b5310646781e6932f195c245992b0186062c62099430cae122cc95818b2792265a6b7c6570252122cc9580c3031635ba1e3c729078e515c2674dadaeca62026b7d323132f31044cb46118cae122c061992b0856264c364851707de58bc1e486108a035e64b8a8500988303ec07b966f2be61b0a4cbd1c504a10ff67fb818484df0ff40cb971709ee04a49208f1533e6684cd009001007e5b0408e8023004a056cc8b818101b21a446d6826e87fb13dcb8292330de60ff24c9c48b0cae64acb3786c8919f0224b9f46fd89ee5e64b8786fc87fb1c849d5812d09ee065cbd3929f18820ff2460d3ab0c0213dc2f39064916f1c8429f97152762667c37d84cb28ae233a267d38b06464dfc37b86ff0ebe153cb8a86530a7e43b43d492a1099e4c548c483ed2efe4c6c29147939fda094202cc059153114063909287215241e49d5413585ae1d3202fc189297501664cb89930a5a349c2808b3900be342c02c8d41116e156c43e88891106213c940882f115a230466087931a8e062c09a479385160ce433894071fc658243cd86b30d621c5438b875d0b2a1e4a460c52d0ab62224417847185160cc41b1405980be342c2808b391182350c7d08cc100b2351c0bcc7290696062c9f985210f4d0166443887d250204a44cc899506721c3ca0f8a2732fa51446a28d330cda1d4c29f847117c650646b784c702f201627d0c8871e4f222441793069183017c6858501167226644ca99933402062c6308bb106220a1c7d7405f8a022ce44cc89950a5a063402f8d410ec6350c27488b70aae21f4427928111823304bd28d1b1e4e04d46a34f27ac1a3ef2460d2ed3232351a45bc46908c2346c9798d328ec726644ca852d316e63c41a28d4719824bb447092b70aaa685468d405f8a022ce40c68129133226543b188b7068a4a6caf39213030e0164264830300be230498e80c1307d22de6a18999132a330445b92c91a8d22de274833f116e4f546a248b789d20634094852d2c3e0f5443e887f25021f8480494510ea64d6493f86d7063e540c80347638a022ce40c6812913322654c5b924131e23c541a28d4719821d8c6a293d509ce346c2ff98970e922ec4b60980303cd1d8e9208f15007e1cbc2a88999132a14fc79390a9023a63843b183ed2bb9229e4cc8995316e) (q (ReplayFast.packedGroup 6 0x43b44134365851a0d92789c4c91e1b136ccc4499780a2265cbbc8cc71a96641c59f4dd782a20a0c9ab49979bae265c77ac323308d265e4cb80511aad38960288d4a9bdb40047cf4dd780a2352c69b84e10a660144a828283184136b62ba85f700b9286e0c594c0932f014469b8dad1c4a014450d8051050e0a2cd0a818b1a422edc6a894c1132e042ca698d2c9437286c50e828b050e38145f78997010e06dc0c59a1531ae375c10a81431b7a37b42ea810b073e115c9e24e258ed60d6419498469b5b0d8c41692b730d134de1988cc69883046ccc64b1d8312483a385c45f0e152c2e394834b2dfd058678692c320f501460b08050960306a40d288851d66122c00f48338d2657cc7fe41c58a6631d42538113163505860b08189297619f4342871d0a9e07149439039275a0ac427b812d2f3242a4a9a8dac838b1c741ac818929761a0433e8685319e5ecc2a7985d32de0714008818b253d071681c86b70be64a1c9d682b109ee42a4a9a81c5064e137441996b90759273600b81272a3920ce127982104a5071619681c5139a460c2e98eb882c324e441986750dea259c09283590e3a5ecc81c8939106605b4c2e86750dea06a40d2853302c205443d086b7066e3d5ca8f91830fda389412849cd849e64e48c149398a9e5e64b8186f4906720cc33a89110de920ce27b85e70e3a4a1ccfd86f5003220cc1d686851cf920ce094871d275a13dc2a784dd03164f0c70d482b8666207e185928e90373264641999b191d2006933988e80c30544400405180c201423e6d66d0f99200699690c7118d1f3629e86f90f111ab62c092ce80c301840aac35902a9058638e87ab29765c941a641558e3a13dc3a797610332646c4e68511247e233c9f6834c80c313dc38e854f02520184cb2932b0a1a13741e592fc80a313dc2a7805102aa05840c486ad0f9a52f4d01812d2f325c0c9d59197247e1b5c37986f9119e1a240a4810b23de21748da8b3d1e2634da3e6c6ad09c22c743d9d74318c91ab6d0086ad243a52f4197834b0cda33140c58129176a319414393b9039e4b6c412814f10020604063827e8d5b062c1ac832702f233147928fc106162e4a0b0c71d0a9e5be43d984f702c204b435647b389ee68040c599fb1cd2528c2be8585034e069462089388d5b13842998559111220bc43f87e1167a53cc0859989066e0d8c1438bb482c3331427084f70a66156443e887f111246d43f085e524ca20bc8be8b7f06624ee41b18b010506021c5859777036e0854aaa8605001653c4095806516ba64c408584dd26d20584316850d0a2e1dd405394bf16c5076e36b919682ab3524028c3590a661ab42708559111220bc415805102aa0a2c1b18f4b2e8e60020aac4f7243a52f4cb7834d2756465c2e186d70df2226c46794fe82a713842998559110622b443f85e50fc2226c25181630dae168c01a874d0f5e17543e68833016645e4a4e40518a9e5be414584e10a661564444882f1dea5c0c096887f24ca17943f084f70e3a0d8c1b3832f066e3d2c910890f12260a8440f80510dae0b5c63a97830ee24a540a495c706fa2cd431880ef08510146096830309ee14cc3a68fbd0b92042c0ed84a302ca4da40b0805102a60554a858775006a1ecc319881a903f5e6409682e9056614cc0f08087295a473418d810b0236009c40f84a326d2058404787cf2a161dd401a863301653bd627085330ab2222441798c106c520aecfd81e7031220ac0bc84e10a661564444882f05160d8c23897e526363322415c4f727121be441541e78316680427b8e69294615f42c281a7034a233c0f38928926f146c0c0482bb40213dc38e874f342a530a3a3c51303011ab677a8359126e633ccb7832f031213dc29986ad069a4eac8cb923f0df2233c0a4810b05160d8c41387e102ca054459d46ad9dea0d6449b98cf32de0624a5d866d065e13dc38e85333402062c7d4983711264aa40898cc3060a0d7c41288271056200440b85e5115a1ab436b84a51766073c9b346ad8e8e175435686b30c621e249aa85130302031c06c827f039e2f6c22d8be4a55363a47cb4ef5926e0d6419392a8926f1c74159935109ee0a2c49b935b025a0544299937f0216043408899890292466403483371dea5f3c1b194cf0192033425784bd104e20a49328843133e266c5d98d1d0f66176c1e187d1093e0dfcc5880b2a6ff05440b287e131054d6e0a89357198524de59d84f73402062ccfd8e69342a15f42c281a7034a24dc30581e6a6b30c2c4595357866604943f9535198c64d169d78d4c98ab33e4ba18c54a637044caf252f189de531a96dd32d27365e5a967c5870d1d4aee32f9354a573036495c4f17866211c436c8f16a543036497852838bb61aca93cc3332a7948ce3398436963b2dfcba38b1c81b7609406d521387ce033ca8a84bd28fd46ee37d94928d63119c3584f17851618cc78b5021866e1f7c3f091b5104e45f4810519da4ca212c3199783093e61f283cd32b0a26060a82ec33120b93e8e19b8b389bcb11fc06c96029a670c8cc1a4b6b9a822d666a1826f1a363e8c83c99b109e206645ac8b6b2b2e11f48dd853d0ac52daecd88b590d22379414590f496b35a14693819909e248c45b5959716522ddc1458713061a0cc4319835f268a2094414895f102e21dc8a992f715fe2d6404393ff30ad) (ReplayFast.packedGroup 6 0x61024d4da0116ce2e4414389a8970332b45cc881f18ad26a65c88cab189e0c2cb91481b8cf6519a3d9c7551c151c5664c867b1035076e6a78d5b263631aa0a9c1db1866054a386c6d70821054e0a9871513521c343d98b3c8e1b076c0a9870d13521c5402881531aaa138429990649353054c2a889a9198a26eebcc970304fd26a638a805102a635548ba8889105e34dc9dc89a934022e4a4d4c153134b26944d49992922709accd7490f86be488c513471582a63522386d7051989054e028853302a61c341458715121d079e19c828b03cd243e1458533121e138448949b7866e5412489d6a12a09243e6568b7b02a20cdc5d2932c8e1b054c028853305161c3438ac3390e2a1384a8247158db2044c631470d851614cc6a784e12a0a0cc44de89b9199609fe094855109ee062cba28b8102b6563a0f3d2ed060a4d4a0a9c1db0ed60144299835905661bec8ce917510fa4a040f3835302a60ce4338987525da49ec3cd870d0e2e1c545918913121e1d748fe827e82a745d4444882f05160d641a9887d236a13dc5a189bb136e3ff40a8833702e6547c390812d2c12032406681211f7a042c0a951fd825a042c7de41e7a33a45d443e928103b6079cc3a870d275d079e02881e6a3d31c84cad519d80a22ff46a78e41167545e638c953aa2ef174418051298a7e53da863c0c3299101fe03f955488e34bb49118470a0f70a5cb54506583462cf27fecb4322fa332a5fec99d1342664a0f3c9bd03cd2c5e095807502952c5658a8b1691ab0ceccd047e38eaa1f7c3f488d48ddb044c36c42e1a6f60b822e8c4dd0ba264fa251c8250a0e4b8a13fd17510fe1794270889b0dda128a0edc05103b65a140cc87e304fe04b4cb6929527da4c8c08580691aa634bc5dc876d1a4509fe299827f17fa354c5a08bb919920a4c9ac4bfd833253040858b41242e332213fd597340209fc5fe8d529a5704a427b94a3253e01f400899da97fb34ec5dc8cc90cde0a4c18583350e325b9a13fc16d2d0a09fa585c5db2a45200e0cc854b2b2e2e023f1c1db0fc62ff40cc968509ee200c390812d32da4a549f69323021601a45858b3d1346269c6958d1f0966492c3164b0b9616492446b86d705261d345d68bab0baa5652585cb3515f61db4599480396ea419459e47e380a2076c5fe81992d0a14cc585812d32da4a549f69323021601a4401815102ca1f8c4308f9f9a6218b46924b0b80a2076c5fe8d5519962c2c5a14e0b861649d25c0c12909ee1c847ee929532ae685424e81053101076e5c081db17fa354c6a68b411bc319c493d41db97022ff40ed93d12492665c681c6d7232e330a0edcb3b22ea21f443f928124ca49f444581db16452ff627b818b02523f4cc42929f05ba528c9d687490e3e233c2bd857d33252e060288d5b00a213dc2998d4f137a26e46aa931b22ea31ac43e887f2d46664c8da87e124ca2d0c8be815129e6332c0b3810b025a4eac8cb80a7252a4664a5699890dae03bccd5807d2f0667bc2e38d310a2e33f246ad28111aa5c2c3cd493f8e9647a43a748039f3e2e0213fc3591a06382c5c28de12b2e4a94d00828b066237dc49f80c717fa5d340e78859100609fa5b3c5330dd6493caa6489196fe2d9c581876d16bd1b66145833911221b641b14f9f96d22c143b68b609c4b56142524d37822634da585c1992d0a14ccbfe92170526042cb90814317c20224585846517b1375e3388cc49a6f0c14ca04c5584d612e261fcf9b2d852fd60a88bf5067630fc627999718a930fea9e92d119552fd6656927918ad2dd633883390eaa675a448c6710672675a40ec4e106370a2ca824051903a014418d889106b20664b798705064e2dd47e84b0b82a214cc8bb9217233a1fb2448c051112238944bd881c935f0df4c954891903a01440c58e2522ea21fc44487e1105e4cb40a788911a6e652c66349ab8c06611240ec0510636319a32ec4f10a9e0664991991b2a1e052c286851100ea137489487a48637197418d805109e204b47b0968532da06646a88d2d176e051c0a59323021601a4690876d8bb6565218dcc3f06361db21dfc28b050e2fd218dcb0b02a2014432e87291a9661a4696887d110222248da8843105e0c6c9fc8f051a710c6e270865d00a226bc4d58151025a0ba415985331aa2119c19b8f05284a24c4a8f96631a72033406481211bae042c08891990f5e348440e837f077e0c6a6ebd4d3284e34841be84f5011211e48fe4b0b8cba375c4cbc12d0e52515c1a58b0b0316061c96f80d9056241ca3b6c997187e1db27abc68526951db6028865d025a2cfc2a481510ed930fe4cb8dd700a2352c61f8f871aa1375e0288b3e8edb14cc24b8d4b30d2355c696887f0fc2212c932816702ca042c8cc8d211e62118c1bf987d08021db44364c3f82a261a443e8337236a24c478280c7269a34e24cbc1790cbb265c32e81992de52c3627881991d5119760288cc7161a265c6eb84f100a23d840cc8ea9187e19745be4f17861648a261fc28b187d375e4cb80511ec2565c6a8968500a20a2c6ab80511a6e0d8c41385331a5a34e478b845b233930febfe8b3e8cbb48a41858bf48c9719743254b0d80a2331c4cb8f61132e0144299835906522c345c1c18f1fa52c365868c3f1bae2df2586d68503322c340a8921726ae042ca609788961b2c345c18b6508e2))) (q (ReplayFast.packedGroup 6 0x76e0e2819902a60cec0a884f100c2076c1df97fd11aa1fcc1b1810b097e209491c928130ea33120edc1c5033214cccb694c10216485c0ed42f7a4524f441858bf880a3018459f81c503325a14278854b00c201441ac959723f20ac430b84930ac614342898183069e685473489eb05ee0694502893d13f6115c7fb4617838a565c15884f10332054c0308617198e48e4734810b0db2288a30bc15305d20cd430b464d9d52021c9ff98bb288203e20a2c19902524a44acb82b10289185e0e284f1033247e409495970562054c03083bf06c6209c3f0861726ba4da230bc3bf0c2e375c9944617a4ea0c2c49e8e6883b71b646624145a63a009c08d8144838b01840e281db12f601840a981c503b645d443f87e102264da443e928106721bb4b40879b1aa234e43368e7c83b701840ed8c668be7644c07944db88c6435a259c50d27a5127e36b851325b10b8617082e287075fcc0db91612b5d076e0a981c522ea21f427080610a66076c19c950507062cfa0edc15303b6071427080610a6626b44d883392a0a0a1c8398bb68707315493d41db838a054c270806103b60e0cbad8b3e8707076c0e2815322ea21f427080610a662cac19d927b097209aca8241db838a054c030805106b226b44d88cc7066a062c947830b33ba2eda0e2c0611a95054e02880611ab104d619b8962819713d4b0c406182a6202c0304095b3865d9426d4061826a076c4a8815300a214cc0e2815106760254030927b22ea491ca9e887d10fe1d6c8da84b90bca547c09181212e86253c4a58c430e42465c94386d718b631d48a6838306fa0e0462e80cb20d2317a030c1c50676318cb7d8d0300c1025604a999707435d0c634436589ee3c34a6b40958676054427b83650e420254030932d16ce1b5c3f0874d104e18041b0831117e102560a885470d2e14cc24b8cab12ae256c92488d70eaa489ccc784b30dae1b7437488db11ba4f8c3a687e124ca21b44218c830baa18040b295170c2e02542718b91093e0e821b2c33b17ea5bec5b38cf8838b0d9439087db250e465c36b85f322ea495443f81130bca07142808b148be70d948cb86d70e424a1c1ac864d15f604b483d85f28fb72cec588931b1681193639084f70c024c2c3a686cf2ff62e021b2d6b306ca2cec947831106162c3a2f9c53316362d6c089831109c60b2226dc4f70bce04b43908fa086cb0d9457c8d3715ed0d96a6b84db09ee179c3008087042a084c0a4804b2162047209ac153101604d214ecb33229a2cd209ac1db12a2054c0288359053a1c8409a93af06ca0cec2f9864d124e49ec8ba866d10fa12e4063917510fa46d4a8f84bd1102210c43f87e109c204b4299928f2a0a53cc10081ff051a042c61191991ee6348c3ed83c2924f1c849a2864d8d2e492446b92270dae08040ff93e32492665c19d81510a66266c4cf8d1d0966138c46d88dd11c21f84421923502ca547c24f84bd078517ce5dc81db332e2eca1b2c95103b60d945a0833921fa2cea1b2c15312a20a741ac8051026a2bea14ec1db12a2054c028835906a25acc14e89650c9a249c37d8961275222142ff85f3124a0e4c1b28b9b051a451c8a1849f33410d960a8917d0fda46d43f08825264a0d945d64927ad66249c6644965853a254402896b302a653843268cc929c2249e0a8953d1a9919360ed999707cb4f44661429d92a20144b59835906a2054c14e8b411646538457d830b22210a760ed876b12a20144b59835906a2054c14e95f50f662c8a14ec69703c2180404383e3042a0ca48938e85053a0ebc1dd91c522450f8e3008a2886b7195c24583e532561b0c2ff91c483b725440a9805106b6202c1f1812d2f321c8427b8b4302a2076c94385e7232e4eac36b86f30baa2e9427088c727222594644810b215230f494a814901de14043628c950cfe01cc64f43e39686332cb7d8c6a86b701440a9895109ee0d641ad86fb12c24ea4a709097276217fcb59892507c650fc29e847b0d7a4bac1588b010c990f8e1ac94e112c222149d883e302a2249c99287df0fc246d443f917d19f665dc672492799d626a45f049258ca64d5428e902c87c70d64a708961110a4ec4492892716f62d845978b0521d60c2c1468b6908c60f8a1adc153101601440a9895106b22ff465681351a9e356c27b812d22ea21fc3f094f30216466439081490b6e4a5407781510a66059c053926509c22e4c1ad9505050e2eea1add86d1a62118c1bf911306b6437a5c9ca851726465a09ac12d0e4213dc300930b026a3eea656d6b31a9e0544a9e8cca97fb01444a88b42974b32b46e0811324852e0604393ca9453021cb7e46518e3e1c6c32849a9a2fa48941b24959850e235a4a8c05102a625444ac8359031604a427b81472946004403e811d004a09fc6954963850654124acc35929c2258444284f727624ea409483590316528cb6c834f2002061c06e8a2892a3054cb108051174a25644a88d5b18d226d44d98d3704fe33224a8c4e12636623c43e928112c649f44a84963a636258c4b29a0104fe5f945c04951988625344a8827e92b335346a7833916ce25744ac827f13512e960288bfd1fba2e921d0c401074207fc1e14ba5a2ea21fc3f0853306b22e92705c9b5136639a25d2c34f03162e9262bc33119952e9609493f3269e4a7a251c335299e128c1b14b938dae) (q (ReplayFast.packedGroup 6 0x13c429e87132de64e4c5ec976d19c906b602886db02aa1a5c5ac831309ca14cc08986e705920a5c16582b30e0a06b41ac83272b251906028831302aa1c3ca378b6b2d0a066424993211a4e19045058b768c8313c40cc85630a265a14693870f0252565c0c18181065e031cbb88de707ce19ec320930d1b6e0e749e4808912051b6ece486da8e8f1d1c99546db82aa285c159870506b228540c786da942f0acc7b08ca2942b01440aa855b0a664d9499b88610a0e2344bc88f6116fd1f8e78280cf0fc61fc2507c28b2f1d282e19c977090b3216458f4451ac761142502c18b23f127ee2ca96c493d70d2ca0249a9846a3ac24cad36300a125ee09d8fc292cb0b3c95a4963868e488211fc23f1c5d257e20496d28e071c6ca0742d585aa1c0a4acc02f2a4d2546ba98050929f166ca62494bb0f2014246bd35f00a122de1378aaa88ef11dca52486d910e01420aac72f02a91f66340867d0d0a0ac42c84401a97a19f434098c7056248da07ec7550a72014419d941f11b649943ba88b70a9205443879185096a21b420088d711c248d40b987e102ca00c411a809101fa5e54cbc87d8928f0094c6d493d8b02655249ac2b325b92476298980c91bf58eccbd48b78a72663a459c18b322d2166397895e8feb16fca3047ef9aa634ec69787c11a451fb62ec8c048b6f0144186833b0b6d1f8e42a84a28cbb3c6413190d48787175c27583c280a301440aa8d428c8319ec46f8a268b6f4c44459826522f1156e7b08b6a8a0314dc0568283299d128e1f387ec88e3139cc47445384ba426a1f0c12903164a44b1e43bf86f20dec2294365a57e49f217bc1290316051a179c46731fa4c920e6d4a70e9905560e6880b02a90a4e1438afe826f04dc0e9830082ab073461980511a8a01440aa83bf167235040e682930516014446b8d46852704b4390865c82ab07341df805105e60554b0e815105ee33cc6628cf50a72235c3f181650526042cb908b9e85ef5ff417b828b1bfd0bde78b853927a2485c5f5810b2e410bce5948b7302aa11c45bc41cd87c20bdc1df8051039a1c84179852d00b20fe459c84f7025a5e648cb94d70bce4a1c379950d0ab60d9419d84b70a120d840858311252a052449a80ef01d230f47724365839a1404390928729ae5e6459c82f300b214b42518359142e2fac6dc90a90622139c23185572cfe0d922adc3e105ee01441df84a318c114068cb979909ee5c3c95142f3839a1c842518359141e32845b88a0b02a20bcc096919729ae42a45f3831106ca47dcb5443658c821c8494393ab025a13dc94a814901de03a42db98ed0a021b146938629142a094419242f3b18e22dc6f188590fea3c120e6c4a3039a14b41799a032c3a156c3f784b7270a14241b0810b06220d945cf47ef894607341799a030ab64e1467a455b80b20fe42968c4d194e5d6caed84e7191a38b464042f380b214b45948b19060a0bcc5bc871924ea0cd41b08507104a209c41692810fc24adc3ce93250ab619b458484550caa1b12179c91d123e52f4c63901927ed07362518ca116e233c41828333024a45f43f787f1236a4b5c42a8825116e37ec17981cd127a4ee45f3493d8c02021c10948b79416283ca5e98c7203255643368de31d3a36ca251c35912c2538444284a3116e4ec469384df231214dc99287e110fe156469f44a386b22584a708885127a0164bc684a302a24c943ef91b531a9128e02c80ad0a5a2ca457f828d09462de249ecb7119e22f9c19989a887a35f241e84927856211fcb1d49138916251a46ac91309711fb622b94468f670d34c9b4753a9e61f8443f97a3066e12bc90a4543824a139c2348e8087f719ccc5143e1877e01441f082f71a7e0d6459c875307f604b427b8721064e153c0c485428ea733049c2922906163294afa99972f66329a2a1d765250e394c46498808a1353cc90a87e1095e3ed2254c3a327bd0f861df805107c20bdc69f893907f7351459c99971a8d0bde02883bf05ee2ce47c38d4087c3330446a8d3f07c20164296854323120d6438e985d0ea62ce48be87ed236a1fd43f0887d02ce5e8c2ad84a907f614221f1d2a729090f861f0904b16510f8627b80590a5a0f8c90b917d021646d443e97a30ab6139c22a8cdf011217fca5a83e087c72ddc5bc927d0f66236c57f90ed07c62c2246ac8d516e637e419b902129e64cc4143828302162fa48228c3891ab235482e828b06c6209441691b5256e249c5948f8719e1249e1ac97fd1e7a45cc5b848d5851601645b897fd19e11f6e19792728ddb1a14a5d43bf877e014437647b988c243a2079d53701e51bb63768cc1132a266413f46ed85d20d643ca834f066a1c6427b81293402062c0c392912bce036437682b1061624ccba246eda2fe26544cc810b2c790f066aa86731a790efe1df80511a8d0efe02883bf243a0d2c6609a0103161ee41e08f968dd309b484d46d984da41b2358c45b1a69185e22682b0877f01441df817906b20c9c2a88cc109ee68040c58e1b2ff23e441e0c1cf17610efe02884f733f6265473442f780a234fa0edc6330d61071627184570781054e940941c80a301440e2819909e24ef40e2819931090186337999a80a301440a9833b02a2071427880610a665a140cc81db09264c8432682f7077e48e408588d502ca1f7c8da9899335d0efe5d189591a01) (ReplayFast.packedGroup 6 0x16f629f847327ca51aca0c4179837e17dc2de411782f2051436d8715025a1ca4a2b8117029e05443eb828b05060a1c7038c2317e206dc04382150c061e4c6df47d78fae021c0a283370516352414180510a72051469f8c1d09ca1b7c0db82150baa180c68e88ab0942546442e84bf332922ae1be837f325634a23ebc1452f7d045e09682b3028a053c08b8d4c8f27287c1ac81b7042a5df40ab88c90d7637bc16587e31bb1045e0a2833702a2014429c97cf299e58141b184af097a12fc0908123018e024441388290fc2179443b884302ca042c01891991336267c68e87930f5e033c0f087c30fae34d4ae68117078622bc6a4934d1a511e4e68e92e117651c560a7814512a2330a125c089319905e60a781451a9a01440a2988718c5053e0a28b3b0033053c00c805110da21f4940870f144e61d41258317067265f4336817928a221fc3f093690216286a125c339251a21b20bccbaf1cfa2ed200cc14f0f2a00640bc88c30672062c0288145050626741258313062e318c8398bb284971c3c507835f2446092a0bcc79502520d6419c834f03164a4446195e7030e035406c80510e1e051438a879302f11c5638788ab27fe009c4b88a03061a1c52455c2830e1e61941af871510522f946768a0310ee532c0138daf023650ea0bcc1790e2b0a0c487417980a205143c98c9928de378a00cc14f0f2a05e445a8339118622ac0c581292522205c38a801920e5230e15880d9213e5002455c051028a240c0288145115522d61ac8795069e05e4094818b2522061caf380d501b20ac438a83590f2a0d3c094818b030e5b240a2805130ca330cb298bb28e2b021c9ff9903004d05e60bc8145183a05140288a830316051419c80510e1e04a4507824b11ba21dc45a80872eda55aca6084df02161cfc2ea8215037204740ad818101b2238c46187151ade32a2471c1451a7d22d60288145067222ae0c5870f141e092c471882f26922eca125c70f32fa289c6a4866d049634d2448c2872175205e08c82a12819121e99e8d5a829f01440a788911402121c45a89ed090f205c09482230316400401c886d111220bc0288a010a5a055450588ab14265304cba89fd090e0c3465d8cc50506272a455c223200200e44368889105e014429684e906b20c946f68fcf1156541488397e4902f062c0288a0106b2281c40b88b5932e22d240bc35900a2062c503886d111220bc5008a0b102e284e9838b9a94170d641a78c571fad281e11192b293db2c744f647879fd22fb2243cfc11f8e0b743c38a71090d27f61ac92b09157088c11282271f0254c47554817a982046450284c3010e529c9ff81292522154433a9903004e5dbc06a85130a4203c407c848b19fe06dc10a86bb0f4905e60a28cc300a21c4c631879328de34fa0a7c891115605e4028814f13fa3bd440b8c0a93fb21b4444882f00a24c1c0288c4306261fba0a7c86d10fe1f84028852d02aa24cc0c589fd29824ffc0858119029e2dac7e599f5061a33220a7c0870252062c94886753206009cbb780d5029e4de407849fd90da22244178051260e0b245cd493390da2224417887f0bca014498395d5188522ae4488051115624cc4f6c86d10fe17940288c6b11ae4d947ff493383163f2c18b88b5937226f48398bba91570d641a78c5703163f5a2d6c4550b5a22d2448c8911156265c36d4903862e2eca455c891163a1b6a448c1451986014440bc30d0fdf062c7e5479386260c3462746db828a353a326c33926d919063aa950a87970f2c3034443818660fa164c28713290a5e29985371a4d0a4e221868e828b67240a241c586b20d3459198c1061a44420a2c05106b266c40a241ad9e4603e20c1c4e50dbe38920a2c199028a0a5c0288f6132366644ae2818308aa2d7cca28b7e8307144c0cc968509e206b409495970306060415880c7052631a4a7d9a151cd201a44f689fd140e07145094293852e1e541ac834e828b014414b8155028a1ef45b54145833213c402881ad0926158c289829332da0b240c1832f32f2507c471882f26925dbccb68b8f12665b2c0a242c980a21ef457f8339062e0a1c9a9941e8527124c27881990ac6144cb42879506b20d3c0c196b332f2507c5948b1911c60c34326882f05260d7a14bc0510c8213c41648297035a3d84b4281990f261b6c604996d247253ec08580690112224236dc2c9052e01442728f610fde2dfcc608b2d05160c3436d835e8fdf0b240d687ef27264f24289976f136631a408c81448fdf565cb4282c90fde01423c9c4f1170a28ac5168e69196d0f0e27285d728a60f0a36dc71303322094414881710ee454c39f92f7160617545af80872b950b2602882c90c830d64cd842cb8cae264c06187928593014414b86df05960b24604968503323d840968b3d166a4fec9918b328593014436f84e52d0a06647b086db31821904164828b16791b6e0cc968509e2014429995970db6331445583172946021c5cd48ab80a21b7c65f8cbd0ce6116c3198a05115617645cd46db89e21b7c389830d291a042c17b464180a21b7c5938cc52f06234c468886510ee62a49a1810b29822be2165cb4309e206b4acb82b118d626e473442c9861a469cc1e429b8e0a0c9c8a0429782aa156a0d6c1ad06b266c402841ad80a20c4c0aa86410db61a5c5ac829b28de175c2ec81ad0332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f48da8123066e24c4063815102e212fc08f8889105e4db40888359003205140e28163010e427cc81829d184a0f1c0bc90f130090a7607e886d10fa46d419b8931018e2224417936d02a23c1443f87e1335e3064336835c838b006407e886d10fa46d409183371262031c0a88889105e4db4782887f0fc214b40e28167014e021c07a847f183107160a28111003203f4436887d236a048c19b8931018e05440b884bf110221dc43f87e100a213a40db8087213e640cbbb82150baa1cdc36b827b038a1ca4bbe946d05390716091833701fa21b443e81c511aa437213dd61705c907162438050828b006407e886d10fa46d409183371262031c0a88171097e2224417936d1e0a45f443f87e1028a058c606808706ba19b434299af1821058e08880fd10da220443b887f0fc2014427481b71a66029c0b1810b24321b5c39b85d50591051600c80fd10da21f48da8123066e24c4063815102e22224417936d1e0a45f443f87e10a5a021c0a28c0d02ce11fc9be41458222021c25f84bd01fa21b443e91b5024645f4440884310ee21fc2f2805109d206dcaaa82150016175430199310e6e1cfcc958cc10dbe338caf88ce88033048c07e886d10fa46d419b8931018e0544444882f00a24db4a508f0500322e1c0a281c5066e0d645d7897b08fe2f3c5dd8353175a66bc46a90d708c619b49a58baa838b044407e886d111220bc19b8051294221f48da8931018e0544782887f0fc22ee44958baf12525a645dd97c10d0a147c1f9835d2d964c720a2c1450245053e13d9054828b014407e886d111220bca508019028a57d2091c1112d4603f44368883115a2224417887f0bca21f4940805100320554091891512222cf4ca3828b09622d0c591812d0e52053c19787ab24420c0c33682a10b9e494c59984f5038a4734c2a8c41004e2dac08582d7059e62a4a578f4b166e1d7c1e18461053e2c1ca0d8b34838b173c3368b3d15f61744b6183170bb25cac26685ad1c8d053e00c812301fa21b4444882f24d62cf2091c11101fa21b4444882f10fa4a04028801906b2048c0a787950e1e0d4c513864d06722cdc583944932fa06dc5a0866d06463f34ad795a1014a11fc06f844e829f048c00c8b43029e1ca40e2832f2612048c00c891512222d0c0a78729038a0cbc088922105460a7407e886d111220bc028815506b228a4583832905060d9c8668733010e434c16a82148593021c10a429daefa17dc3ec87ac838b00644888915022203f44368889105e4db458381b7038a0c8c9c581792b5e5f44b8341c5803203f44368889105e01449b68b07022206dc43f85e50a5a2d0404382151672180c36f943d135e0a720a7c019038a0142091c0fd00320b2457d4111822214040a8838301fa14b48238c648223048c08880fd0a021d4c085985510da21fc3f0852d02a2059c0538383111220bc44088430bca21f48da8051066e3c140b8893106c212f4063808701ea554c23f814e8a0314041c1c0fd10da21fc2f2805126ca235c00c8fa2822303f41c18111171621b4444882f29420142088c11107070e0c143801915f5140600c8b108707014407e886d111220bc88380190706265457b438380a221b4444882f220e52845c5435d88fe223c07a8e8f2969053e63f8c8b2be2325a091c93301f9044607e833711ad03f6088814f01fa0cec0a880510e1e05143458501050634d4694930f2c0a19b443a40fd828a3074088814f06ba048c2b8808701fa667c028835900e20544387814502aa0c8c0db9777320607544d083c322f60e0c34595af2bb2046469a80ed296a518a07ec0fd028a35322b8c1450b6e330a091c051028a2a0c0888123029d0d760288145120604440a7833b0f2a00640a28bb306b20d4c448412386760544028870f028a49dc1b0978722fe1f7427d875d0eb6209441384af0242048ccd797810fc24efc2df81670b2e00c4048835d1296256c4ab887286bb28245068872822f5b243064111828a055408b8715025a053c36d872906ba021ca2b857116d6252c0889839305206dc10a83c306f212642f1da11302d0f0e043977703aa06dc10a999f2fe60c8c8bd82572bb245842bb811930aa181a088c35d0ae205545b58151066e1e1c08598550f26667c0968729010e178ca5a945702a21e1c085894b0a66021c3af854f003205141b196050fe6533c4138829019a032425e84bf014e1f842f2887710861f5c088853f0de216f2088c111021a07840a28051078627944f38da50f761ebc99287fb0f86309c0d88001064606dc73243c389ca175c1e193872b9a27d44f987b08faf28646dd85bd1baa4fd499286d7243230ea3c9c1451296318a3c3c533181d178e0a881451a9262bc69a4571825a1ca4a2b8151028a0d6433a93f9078e15c4c0281790bc6252c6f18d270fc636ca0bcc75f02ae19f4340999f309e1f6461e81788bc7326464787e3190515c6a55985486bb0544096814500a205542b88b6b0a660cdc4818145306e01440aa835d104e1f840b2810b2332183c3c390be8ae31ca43af812d028a0d6433a93f902ae1a0433e83c70bc615c43c9894b0fae667c19194572ace1f623ebc28717211e4e1438be68bc7051419b815100a21e4c4a5890302a204b40a283590bc60d7441387e130c2515cc279707110a4c940678dca8f272f9c6f183171291) (ReplayFast.packedGroup 6 0x88c0e685f5010e193ca53812b2aaa012c84681ca839b13dc111860d2c6e578492281cc8c1b4ab4887903b05860b048a090291ed1121e31a8755090e1dd22e8c1130a661c3c37380d328de17541648ba0894f5b7c02b4487a302232a23ac343289e6892208c85d10ce4a043f495cf0f310f1e14e801f80c2007cb1c819b04460cac1b9432da79e22ba0b1c2b51da1007e0e28061003e67241118019065a058cb42880b0cce0f940cc83c718f631bc9e880ad188a3bbc7259956878f088c196801908220f1c6c68d77022602b47b2821f1ddd0f1e14b81510eaa1dd460188d30fce0f1a208c19932da4fb494a9957221657840829037056a43fa1e3c01919a6333c08995b685471d54a858e911195058e111832d003266c4b4281631b3e35d40568a110e0a1a2c778821f2ba1007e0e28061078e30cc00c801f16262d4c5a585390eaa55343758487022612b427188cb11a62d1494088650f2e129c1be880b169e19bc5a4808908e9007e111832d09de0064401968510164dc4acb866707ca0a8c056801f1ddd0a8e00c8d7718de349c6b98d6d199e1d54151848687cb0f9431a86371aed0f966cd86391ae50f1e03099c9044600641968a110e0a0f1c7e8401f803e392c10f83e0878f00640c78b1316a22d4cba88b4a870718e4208427b832e49b20e2cc6b00c2353c111829f038a09bc0899639078e0cac95e910f1ed2440415c82b5228256a481d41c5853e09bcb1c87052c721264111832b228101860308c1d0ba20e0c0e281971fc507162e88061038a353c1f2910f257a440463182b704f6330a1f2c1c500c20e0c6a7832107ca35322f1c8450c5917461c1826f00c207146a5987918c50ffeabf85330226048c37380d319f633840a285d719f204ec662427b82a209eca3287df26d10e0e030829c8537030c5e84061b392018213dc3412c9d058ecd88c78812b00646844061838a02540b1827b033609bc278829b292a0e0c6348113101e0dd4a878d5307fe33bc674806119c50ffe6978d23292234ea1c1c19b04de4634292949507fe25bc407950f0706236c9778c49198a311cc888c4a87071d540cd918d0a4a1cbc1c143ff8eaa125c0a8854902261bac44588cb11a64a0443787e710ca4bbc0b484a707fe32f213dc1c504de066c278827b2cfa53ec08580690ba218342f19685101e0dd46498c872ee632c2306c4f1033653ec034967d02165a14407837532da377c6e38e090eda2fe22f1c70f28de0c54cb68bb88ba314cc0c18c672a9a138c4078d2084f7066c382826f04f63fbc6348151266e4cb462994650fbd09ee0a885e327a2310a0b1cc6b038a025413d8162853704b439094fb2eca412213dcd5b04de044c0cd941508aa54e440783752a1e35546928d311a7a18cc7c14163838a02540e2815104de4cdc6ac409587e609ec14f829b078602540a896850eaa14e40b185e31a4e18cc0cc87750c1a4a520b1c0191b12058c2e8429b8032284414d468bb362362a306c8d302164a4a13dc019053e09ec405868b0c1909ee14f83c300323fe413d8d108d1700649e88cc52d0a0664ae2950f199e3334326d91119a1183666d8d9b2d0a0664ae2950f1aee35a4a488d828bc71bac2e8d32d266a222a2dbc25d1e3116b6338867b1afd165e46e92d7113d15c6836826304b2099478c909b0a0357cc89f407f801606e403f44ff8eaa3562266c0191a1507160e284cd09fe30741908b3b031a0dca27fc1c5099a0a72258c70f0cde12c41cf84fe899b58e400c936f166112c638785470bae214c1cf94fc89331bac3738e0c890f1bac44543c38032344a151d24d33ed07160e282a3053a4a2c59d42a385460fcc1e18b1087e7006462c42a385460f0c5a18b41078e2cfc29c967d0216060c13743c783362304aa843c3833604b41a2894720110a8e00c8b310032344c401829f05460d7213fd79904fd0d7600c8d108547063c13d832f25324caa14fc0191a2907160e2829f1986353c6a68c630a720cfc1ae429f838a0a7600c8d0c838b07140cd829d06ae0dc214ec375053e0a741518cc51992310c29c8755198e490408598e504de204c19786eb095a5ce4a0342a3853a0a7c1ba82a318d23d7c0cd85390eaa52cc46d8383a4ca1dd46328c670c66525462e42a389e20cfc1c189b51aae26cc15143838a720d76a59826f11b61bacb9b429d853e0dd414e8c43198a5174664429d853a3d7c63482e5828a0b5e36f826e853b1c3c14e429f999631ac14f84f11ab226e44de82a3916615a214fc713053b048c137427b8dc205120e2c019166205e61a7907882e30064687416398ee1bac6c441559b3218cc6ba41458a724c62091c30928dd04460dd8dac81fb44fc8298f1880a31c4c186873e8033048c0a880fd0a5a0064028904701fa21b419b8889105e4db460f405182aa014407e852d10da21f443f85e50222048c8da83371262031c00c814502c605c45b584e9036e0c8c17081ab010e0f0c10a83790932178ca004171803203f44368889105e048c19b936d02e23e1c60f4171803205540a280fd02460544436887d236a0cdc0b8811102c6021c5b584bf110221dc43f87e100a213a40db9777042a175439b86d70dbe09ec86e828b1aa5058e07e812310da21f48da917d00323e1c66241458032048c07e805110da222441794a11f0e2ed200cc0fd10da)) (q (ReplayFast.packedGroup 6 0x3640d882952b5e180451c8ac1310e2afa0dac3970b5207dc016829308c6117423483b911fa23fc52a80b914c22b1456491310fa21f4c322865501b217ac30092f50ff22024c8f8acd14762b2c7b481b5052a2b3c295976a80df067c89c8e8d21aa40ec0fb806f14a608540cf91391d1a01bc1498ab708ce2af486a83970d6e44fc806839713fa297a0cfce8d21aa40ec01683970f5a3bcc614819f227623544a7419f872e1eb46148ef31d1a435481d81f7005a16a446a819f2262549497a800f11291eb674690d5207607dc46b80e122623c6402987ad2276642c41182232da91eb686a87ad0486114a1cbc88b1de644f486a823510da44e4203888f14c21b148ae825304ae0e5cb2495f31f3924ee1318f18872f222c779913d21aa08d44369139080e298412b888f0d9216bc3628e8d01ea00a49dd80b920da1f440f5883714aa25640dc8603072e44c2436c86d12763a32436c45511163bcc89e90d5046a27cc43683af129244c41e6913b0406243e448899f1e3121b64458ef3227a243c43649f39de600a489e90d5046a40ec0fb996111ab1fec3e991eb1e3222460738fd29117224486a888b2cae235484d488b9d1a435489e903b005a07dc1198fb70ff61f2444589f3075e27b2505c25920d92826b289612940f1ae4a4b4a0383ee5b5402988b4904740ec2cd8e8d00a643540fb802d2262642cb5d96d50f96015c411969d1403174c89f47ad8b521af433294970c461eb489f49fd84861eea4fad7a91e3127ce89c806f13db5aec45a49e78d325a6a4f2c25f227e26be12e82591e3241b41039694800b00a4002499f805247acbc996ba800b1f4c3e480af000a01b2437d09b10de098c12f906d126644fa4cdd0d51de644e44cd82231daa5b64b2c913b0d8e238ca2a80911e31266e4ab859922762656c94897192a2426a4afc94f12b71fec3e991eb10dd255e01a84052a5a02e24a2c203112e1f1cb4e806d2d7644fc02a8f19258e41b22f4c3af129244f42da81a5006a0df489c83dd080a02e43e88837070e168c8a089512136188cb2c823d0cd217a43018945309e59524a8c25920da09742e482091297476478c4949806a08d4204895f237e02e24a3cef321aa00d481d8c2903ee067cb6a87fb000a5aba495c035113e251c3e88837125644ec2cc83b7070d24ae35b9929110907d681d819f03ea443a3aec09311c644ec495875c928f227c05c493b81de3f4a499c2072d4d24ae2e1820d279905ae779802921aa40ec61481f70b4e05ac05c490fa27200a41498553046a167c20480b90fa21f5441b87c70f7e3e94b7a913b227e1aec24a84451e32443c0ff95cc912b3da4487903a8fef080c12f909b0c460eec2cc969d112a22643fb87c9129e634c81d8f19047a47d2487ce49036a0acc7fd990c91c70edc471490381724704c9248e3880a1664b4948d78b66522a037c3bd077244ec037913091ab097445acf191167037c7e948ab84d644fa44fc407080a44f4cde9130912303a47e9443388662b52447c4070d4e2b22445c0ed1fa522163ae909a90eb029c89e8257081221b2437c0e51e3121b68e391308db31b6478c4853a49a60ca260c4e30981211622291a2907705f47e94829ad72502a413c26520d90a4e1498b831535204eab78ab490072a44551833514f51f7e3ef8a908fe72a443f3c33915451f8ec85913a8fbf0cc453d47dd8a7a5ef230fc6710c3d1d1e09487468faf59d46d784651b950a4e1498f6115351eee12f909a8f632b3c561845715b51eb613a909a8f2728ec51c837f147d1e1e1bf8a928c3f2bbc3398ada81fb096412e825f01f90a4e3c387ad0f0e187c3af8a9b09e214f4a39878f1ca61e4c0ab97010b9a0a4a3c9d7d930311e1e30f96391535187e3c38a35153613c43c9819900e2571430f8ac915ba2bac55e837f0e3a5854898461f833257140388793152a187c54f42938c3a0a4a3d7c93b15ad1e4e5488bd50f25187e38e84ef0c3e585489e91310c664cba1cec84f073a4e8a30fc71d09de187a3d6ca910f262f5451a47ab8a6a545a3cccb470c662d4a3c9c35322551e1e54d819d1fa51db63b68a63159218e4576476d8eda672c31b8acc8edb18d4a95475d84be44fa315c62b0ed11d4e3878755342d1c5600c85370a7235da36dcd9f00e22d4a345cafd061e2c920b4c5333152219c43087e911a205a428398328c1b116ccaf45d18eaa138c6108c1f0e1e175cd0b441189e20f1a1ffcd0b1a221b7c68943c782524d820e2c0391f9d01863aa8f352a15007e00f806118c504ae11189c7065501861e38197038a3f8c0e283c707fe04ac03043ff878e071427b819700c2088c7f183ff27c2021ccd98f9b294e58c42688ff087ff007c0e283c7032e0184111832b1fc604ec7c28bb3035e40c41838cc5051e40720e2c3c7032e0dcc1e38197003e07140308223065604ec1ff8c370ba207842fa93e1010e042c1b8826f065e0bd485c860d27fa56a4bff8411050a3812208c5330e1e1b9c9b280d31d26455c8b5883b08211836bf582bc8ba30f1c1ff8c3700c2088c195813b003e3e1430785d11c0a36f45f785db035e0a3c80b45d1ab022eca1ffc01f1a9601841e38223032e071430685f5010e0dc419785d127fa4274b8e83ff04dd17462e8826e8c1b088c7c28ba1206206bc5d941cd822609ba095c4f7032e) (q (ReplayFast.packedGroup 6 0x1478c8fd9086500ee89e90d5207608cc00283f900763bcc12b803300d641b402a913b0d4a07e44a7968f0ff6185430c87d3227e426c05b808f0cd501ae01990d50466001c0f1895b1cdd015685e8006807703ac003402b81ca24ea003d0d5000a0fe4746803b000e00ac111816b227200bc77982610c46015489d8203077a01ac8fa8f1880d700a404898d32f2602c202ace8d000a435401d80070056088c0b59139005e0984035906d04ca44fca2a893a805f0fe421091dd226207841dc802f286a44ea017c02f03c20824887906d00aa01b43e187c50ffe20d41c3856b0b4607448a082e905da472c880416b844600141fc8417083a44c47798261005e05ac89f94551e32024405887d1106e3e9489d819f12f905ae002841d1de6105c89887f72276209c035c5c9041263148e4402b800e00ec74690d5000a0fe4015913900d63bcc01480b90fa21f1c0b5913b04060ef4000416b807643540b58970833f1adc2e1861d277608248f2918f0d1d05ae003800500764354746802b00d605ac35b823d28aa07d20b5d0d5227e1eec11e97a901e901ae746802b22720014210824923ba44c41dc806b07ba297a035c20920da09940da913e805700141fc8417083a44c4779802f01721f4441b8fa5227600ac8368265227e07dc4b8402b8d7a105c89881a507f21724104958724120ebc23683870562168c4a891412136188c9539654800f00ec74690d5000a0fe489e816b1de600a411a80b90fa21f5440688970f8e1efc1cb909b033e44e421486a70b76013c2b78007005644ec2ca82032d3d00ae7798235005200141fc80b90faa1efc3e887c7072e426c015906d00aa07ac035402b8c52170c10498c50441001e89c913d21aa44fc362992504ca27ec2b6859d20da44ec8a085c90412600cbe397270c16443c7b482b322020ebc0ff800700550e5e11a861912a244ec352965e833f0fe411a819f227e07dc89d82032be6573478c41f78d76170c42281f59e3225f42e185af27de08248c7860a833f649c4fd859f0b3a44ec8989141009e0f34a6d416ba27a00ec86a816b044668342e98e8d03ee44e400283f9227e07d48de81e1033e44ec2ca83bd13ce226442d846b07135d5478c41f7800a106450081f5a262167c746800507f207d489d820332163e9454489e683eb5b740cfc209104d05ae89e90d502d644e4353819f14c61b14364803b03ea43520b5d13d00763a3486a800507f21064898859f033e05ac89d86a50406642c2f08fa482d7435489e816b227e07d6b6e820920da06d62e98259213505ae20c91310b3e0fe4c9388a1106e09947d2906d2276172410496dd0476426c12e894a80773a3486a800507f2394c72a903b005a07dc0da803b1de630a40b5913101720ddc2d987d10ff2253cb488e49227616948a0839703ea44fc30e83890d6e170c3bd84452136096483680fd034e3b0c8f892372cf60f24c1d44459ca65154b448f9c83eb097c0fa909a872f0ddc86a803b20765fc412681f5227e170c32586cf255644020fac26b23563c6201dd0d5207607dc01683f9083a108489c91310b4e0ee401d83870446015c41e87cb2d7627d20dace8d21aa40ec0fb802d000a0fe489e82331cde1fec3e981b501723bca0dac00507f2435489e903b0b4208cc746802d03ee39bc3fe87bf036a44e4353863d0c261864aeb909a836b00141fc90d5227a40ec2d082331d1a00b40fb8e6f0ffa1efcc93913f033e038478c825d0ba6426a0d8ca0b2135067e0618005800a0e5c0cf85b5008206c40da808b038d06d60cf8005072e435411e89e5213506c60da8ef303ea44e40d8913b033e00148e3889f22620edc55b41f5800a067c02083970b6a43542228a07038e07d489f4445800a067c1cb90d5047a21ba1d3c1c703eb081c41341b1833e4354002839732525b64b2d909b044609248988ef3036244e44cd83af12561d720d8c1b1033f43540028397033e44e40da8ef3185207d41d3913083eb40ec019840501721f443fc81f4836b435400280dd1e320e5c9028452833f40ec86a800501d63bcc6148033033e0f5c4af913a833f40ec002839701d63bcc0198c2921aa66f4898810983ea1fec3e991eb00df3c640718fd2800b3a34002806f1de6067c89c81b5021252a41ee410980de067c1cb90d501ea111408497a904c104260cf913921aa0e5c2229207227e1a84746800500de3bcc0da85e914c6042489844459d1a00140378ef3033e44e40da90d5044617a4a549130852707fc88741b5a38e44c420283b9156d067e74690d500de3bcc0028397033e0ebc0d8913b04061244b2c8ed5121d06c61cb90d50d7a59644b8419f9d1a43540378ef300520e5c00285b5238e44c40cf913b321616644a287d10362281c3fb913e8363088c11e80af0126426a0cfd0d5072e0a4c2a986bd2cb2125484d825f227e479422282090db101be86a80052cae426c1cb8249008e51042db4005a1aa3a3481d81f700de0ebc0cf8ef31852251c00291310ff65a340da8e48833f3a3403790d5072e40341d7903b03ee00b45019131033e5a440d881b58b4a45043a88f690582443a0cfc7fb0f9227b2037ce8d21aa40ec0fb819f227201bc7798c2901ea06d489d83bd129e00143fd41b598523bcc86a903b03ee00b414981b5156e294c0028a5f08ce419c3fd8809157a) (ReplayFast.packedGroup 6 0x3c641b99695326a039c363402d800201b486a8e8d1156014c34b8005003200a435c86b7227244ec1de802d0f92202414a825d0446408c84d4001800244fc2d280fc800303f40f0806d0d2e43547468005003200a435c86b7227244ec1de821506e6167406f8261052a201c3e3800081fb01b486a8e8d1e3222ac78c90d501fa44ec0f08697000a006401486b922720ef412f909b240a3bccc6987c910125bbc14a425f9e32097486a40fd80521adc235406d8b4601b474680fd22764354014836d227e1a7c10180050032097c84d83a7af52167411183a720750db62b5836c80db435478c88ab21aa3c642d180290c3a173c133825d0d1a01b489540fd8b4603f489f83c90b4b435401491ab0f750f2689f83c91e3103f686a802906da3b0c1a3882901fa426a036d09b068e20a2016c02931a201b4779802d23ba40ea2d1d08320da435401482592356426a017d0d50052088ca2a949700ae00bc13045a1a24a44dc13990948ad718742e7868d068e53320cfc19f0ad5167611e97a88b37188c11e85b52abd093e127846308b2357a280d2d3246e14022cac4c709ae59b22bfc49b0eca0f343d345719b320064575456f9b6236ec6ea84571bd5112630e85c323ca1a3c22493de879b153c3d083cc8adb48dc75d456ba2663a241dd912c8a034d1c36a917a88db368c3eb43a78b360e9a225c12f322510ce1bc837b0c2d0e262258f5d075254ca127cd6308ae35f20d8c5b12ecd00a60d88005227a0064127838921aa11b40f08209040e44ec74686a50a0202c47798235052a201c40287c70f9e57cc78c90230052435489e823531a6626c1d784328a0344f41c481b108da082489d859521aa1a941038e8d03c2001400c913f0a020dcc1358f1901be3bcc0738235052a44e440383bd112e279a280c389036211b4104913b227e44f412786c121aa1a948878005003236442358f1904d244ac8f691010a0206dc63b82b70a1220ec5a74501800a0064609823511663bca236c1b1049e5b940d8824f227e0f2478c91d90afe5972235d13f079309ac86a4389849e0e2431495d6871311ac86a913f0792093c86a913f04d60e22235d03b227a4354119824f000a0064609825701361a4c0028019207644f486a82331826095c89f826b11690f2612b826b1e32037c1b9424fa27a395472981b107921a5c11690d50d4a44ec104846c845b0f2434b909b000a006489e81b1207608b486a824f0d4e1a9434e8c13227244ec89f836d085e3c648f1834732fd0f2684d8005003244f40d8846b07920784280820721aa68347468373085e3c6406f8ef3012600a414a88050f9e02cc20380e72271140689e909b207608b41278c1f036244f484d846b079240ec11690d50b421404364821501de0dca280c1e1000a006410583a71d1911b62d7806380c638da235c00500326834609842f116a094a1e4d09b036243541e496950b6d0f2644290d482c33c240b04065a02653c2031c5c92d7a019403141b1a0da43541e481b0888b088c10e41b183624352219c3f910e910be22990d487af139c87c43cd8a46028c34943c984c609942808f18874f00b48eb439780825f1a176c6f70fb1092628999c084771444a4141f9803235ca0fbd27f0a3a10aa0facbc7003229620f1cd9100322b8a015c02b20d9018e03191fe83a316bc8ed41b5a5fa66020cfc19f225e0ef4743419f876e0ee47454109821244d20b5d8930f49042684a822d206902e6314948e816f18a48d194af044102d62e185cb0e9d0246111821a811f0694953982080df1544cd6406baaea10ba02ac2110b9e017201dd1d5060100de023804f0859000e05a8003017100ce0c78746800f18f48e0800680571ba478c4007812608bc05b4005a1aa001401d8037000e00ac2da8041047a5154048402b935e426a002c037202a40ec86a808f227607e40159139006e00141fc8032807700dc00390d5227e00ec1119015008216d41d3403ba1aa44fc3dd802b227e00ec02a86c7006e44e486a86a1047a298a02ac037000e265486a403b805644e401b90d5000a0fe481d803b227607e4019c0331de6108475391308077435401d8f1900aa25f201dd0d5227e209c01d8006805701ac00390d500de00aa048c1c71e32081c4be406f806e01ac2da80070082435412f909b047a0e9a035c037000a10746148ef3082e44c401a80070212435201dc20b326900de00390d5000a0fe489e8037007644ec048913900d63bcc11a816b227e24cc836826300dd05ae2ca89fb1206228c00187d3016901ae86a8037000e05ac89e809100761b2486a913b0d4a001c06e806a8123435401b8007012200ae89f89330055024689e8005000e00ec0758ef321aa08d489d83f913f6228c3e9800507f2039478c8091016905ae499906d04b2426c058c23b0ba500ee01d8007000a02c4b378428816343540038037041a16bc00280b1005700ac83640b187ae1724245860a8077435401b80072db208ec84d820d2d7e282a01bd13d21aa00141fc903b0466023c89d80371de600ce0199259129d00de81d90d5011e00ec364913d22721a9c11980370162093c53140b18c5257642e94037a1aa44ec0fc91390d4e08cc2d0800507f244fcc9287f50b7e22841d783b70ff2225c8988e6f0bbe443c01b90272ec63da2047d0d500aa15c2035d13f2272)))) (q (q (ReplayFast.packedGroup 6 0xc9c0a2801902f23684b428d790e2a00b42778d8f092e0a545aa8549085e35ac271837f1ec214d4a8799911b3a33746c284550c6604941f3839f069e4a5c420442f891e664214ac145003205e401689e113c6664a0bcc1450aa6007cb4281450e2a0064016842f02f2202c0cc99912a1e571422a82950b6211046c685a71b1111060a88547003216dc3aa85e10e32049422084971aca156c6bf45e1803233343268cc48b6f125c2a38d691b36336c6c184e30e3204949db45b18b6e2d3a14acd5d1aee333c5a38d27052a35b22adc4e310e11106bdb832c885f00b427787210e9e1d2c16882dd025a4f2c1bac301041630fa0a2c02d18660dd40a2802d1566202c557842f2d0a11021a7c3e7073e115c4348849081505161a7802d0a6a06640a24535b23614340cc95c51ec213bc2a593ab232e04b4cb6998a869f66440cc802d20f200cc07293ed069d1406a8692cb0e91069e29a81a687071024871437587922ad20a2c33930a1014e3aa8aa0805b154c01681450bc200b42a98053003d0986056838280a70dd42809685005a05140ce880f00a60c746ab826104de0dfcc904261833a203c6e48dc304c266421bac37502891406b4280531a590516016835d00a76724029406d8032341a029c553005a007cb42805300da0c740ce8d5b1a623d840d097e081fb03ac77e406d80a60a7c0164053805a014c0ce826f00da1b7cb98814480db5a14029826f033a203c2788f613322543c1ca845500da56f4691406d9b5637742588dd080a700b4b42806d0ab61d5400c819900a6571407e406d805a00644ee89df2d0a0664cc895c501fa6454031402dad0a16c401699c915962bc429a8a7515e601b44078abf15be069e1bf84e30dd65614250406d95e21aa4579402d80da58e4016806d0b625a14137880f034e2b3c57a8ac331663d8457741a7901e09bc34f8acd0cba3d84576402d80da16c4b42826f0e0a203cacb802d159e2bd456187b1302262cc8af849315dd00b62d8806d04de565c40796851ec200b4335865d15d901b6ce496850b621ae4306806d0a02069ccd88a48834f0664ae28071034d1ae62d8936f064d1aa67b0950f0f5e15c22d8ca9f2d0a15fc2d8831f1542203c551869f86b222dc36f84e500da486c46588d32502219425098310f2516c634f857f2d0a66447b099b1091e16c4521469f8afe6724306d9b10c1915fecb2803301ca018a1e3cf29337e3fba0c1c31f15e100b636f990f0a4a13c401681832436042c465967d078e4a042bf8545283d19ae6938acd158a2b243aa806d10a651d20d3c019147228c427581a68cbb2b049ca8a768c8b04b41804617832628d2309caf10032367a306cb530032291a165c3293256471416543c18ce20f02305c4ef0e9d1126b5984488bd3006465c45e1863e007a2efc019152516fe00c8aa08b6f2d1c5aa8b4516922d2cd028b5280db14c403644118f361e743aa87191991014e02988d310ca62a40858410885f28dca4f842e8b6316c42d998b3147516ce5a58019147d16c65a28019147116b631b88a5229e0dfc5eb426188fa16b432088cb109e09822d6d629186a644461845a79b1e1d546c78d271af619bcc11832c8b4b13c4a7d45a39e8e10a22cec151166115fe5188309146515ae2bb95fe8ac316b4bd744499a2a3fe4224444188822a9a2a2c34114f51406cd88a3688d71514c4f44539a0e62cc6824449ad562c92220ce01065910be51b8aa7156a565c31987ab0eaa2aa4409860d1195107e00c8a9e85ff006451a42cf859e0bfa1e4c01915450e9e6908d431a720db633988d8865b18cc3d54295873e125c2719510852700643f342658032299a130cd391a5a4b94690425f80322a5211ec7c115b1063e00c8a9c80c7063c03140fd80e21b6c5a28b4b168e1d5407e41b5964232420d3c7550e1e158463940fd865a014a036c5351a4d01ae00c8a7a80c713c4a5140538a6260ca017c01915862afc56087bd157500b629886df09ca2332014c4e50ea5001630c863c800300b486a80011d1a001400c802f005241b4b4a913f00a644ec101869f178d014e017802d005264d48364029805e00b486a80011d1a001400c81eb178e00a489d86a9112244e2014c001000a00640168e8d21aa07ac4968bc5178e24bc01780290b52224489c826508ce118489f8bbf178218742e1964307d6164422492d304b23b0c20f857f213500be01690d500023a3400280191e32420c017913b04062f1c34f913f2dca114a017c02d005216a48418e531caa018a016c02d03c243547468005003200a40299139005e44ec35483a7005e014c89c90d522761aa4000800500323a341de8d6507ba0df46c88029036a15c40358d7f08b235cc210826116d6304ca1e865f1b3501ae89c90d522761aa40028019077a3d9c6b2402f805a00a40178209235600040028019116665c2017c0290b52014c89c802d21aa00047468005003241b4132913f005e304c12c909b047a083a029c891005b435478c88ab210600b478c8029085e5ba4035823d042900b678c90d511563c6400080290cba41b4104802d085e481407a402da21e40ec0d385c3005218742d490d5000a006472a8e53085e5ba49f7806b0882099c89591ed079a1e843d19101083659ec15a967307961e0428082e312a5000674690d50526000403685a3005a) (q (ReplayFast.packedGroup 6 0x18d467398ac82ab00e47f5414585023e3207ec0a70c6208d410282cd1f5901ce0168c1c80673534016c033005a521c0aa403382aa58e40aa814504de203c01685651ec25a1407e81892fbe05e40da950f332245bc22a8073006632cc6e38df516162fe2039c189092e2df46578ca31b8633146f885490226138c9fa8125073e666c42e95c910d100cecc88455005a05548b7950f036a5a140a28f6101fa05e41378297101e18ccba58073022600cc6904073990a2e5464d85db00e506d6b42802d028a3d840aa80fd02f20624bef826f101e1594a8781b504c2328c6628b7f1b8a0db46f94261836a3d840aa880f005a45bc307950f2d0a051407e817903125f7c382826f033a15943f6916710b21b9c66b8c9d190e1c4c26041b581fa1c140aa873104dd05e61378297101e15940bc8c911bbe376c5b28da91642044c27184a510ba543c427870b1b9d05e60c497df0e0a09bc407916f0c1e62740bc8bdf192633a418a869a82f306d48b341238e26048a07ec155101e3d8419680fd2a1e355c1d38d5081fb0cb40aa831d028a09bcb42880f033a00b42b28f61332262fc22a839522de03f46628713069e05e4130815110322fda1a7c60f2c522e249cc42618dbe098468f40fd9ec205544079685063a0cb40ce916f0c1e0e54333826f01fa672c3f685ac81fb0554cc8831d028a09bc0ce86df316618cc8b5962905ba02b407e8142865b5a14696815504de125c407819d005a15947b0968509ca543cc5f832d16c637746d38dcd198a152436f839f0e26049443488bb10ba1cf4c5488bf17b90cb6b428d2f02aa09bc18e96850dbe0cb431a8c16865b3d84b428155063a199c407819d22d60b74a2c94c1313a458a0bccb5d16fe1b7c1304155b3920c9c0a28019065a05546888323005a1d7c29e968502f105561968f61028a00b4b4281993236543c21799910a2211540aa92f12976524cbb091db05ba53020aac715003236646ba861302aa36046b38b6b07ce0e7c1bf84e311b240ac420866d0216176c3d28f1317910cb6cd88145003215fc598429584460ca20dacd270dbe06d211ecf33281105160a2802d2d0a062411e819d052a14f4190813b075649b42e095070f1257ac34785752b550a5611e819d028a00b40c49685052a13bc38e896f2976505423e976129261d3c384923f259d0a56137880f03125f7c2b2990f2a1e3d842928295065a0d3c1c18a9f0dce62cc2eb807315b10e0e5218cc515d6328c56a836d8e26049439d434f95822afc53f8abd0dd61394c64432d959228ec5408acb156e2b141848713024a11aa14aca7514d629dc53498b314e508f6ce48145064d060e76d838321e5051601681992de620440cc95c51ec200b40a292f10baa505423e918d0a2252ec33681830e3a13bcb429615231608f454e427b8a6a0d3211eca93285a2a620c1cae115da2b0456c84e3073e53649d09386828b3d840cc95c5102205141378183153e2a74c598a92830720440cc814504de14bcb428f61063a1db433395c5005a060c5768ac1265e139423285d7047a610c56c423d88ca170423e8511047a452c91f91ac828b05140cc8071153d08f62eb8465229230aa0d3c1cf20b505661438a4e810b04b408d8085029105160168617028a14f42b3849308fa0c8c1d5876b33962044b4295072fde2a720a2c1450c2e5a14277802d282a4bc438e918d0a221e9435d918b10222a849f38a9c828b185c408802d02b257140a28a3f148e291452198b314710516ae285651f5205145588ab3116e2abcc598aa4828b565c0d3814515be2afc2b8836d15ad0516acb81a7047a051418692032f1508f65688add0f822aea0a2c1450e2629ea0d3caf115da08f456041a188123faa0acc617102200b4b428159091a068451f8a47148a28f451c87930a5e1b7c1f38457115e01ccc1388630baa19b4426840b0c62124c35f41a1805a3ea497c987b0a22144c26484cb0f4a060441994cd1f563e5c12c8fb882f34bc4a5e86fb240e1e220a2c7871ce500b62a981a7005a007a019c62d20562184281957a805b0cb41d78145005a11041379685034e505422a803304f60c7428097c508fa199c0bc837f052a06848aa429586fe138c6fb8c23015a0a52196c1450066203c6924179806605e20d3caa30067154c0d38033003d0a56a8d925c80670cb40d3829504f600b40a29685063a14041378497088200ccade8151282a115429b9629015a11f469187550c72103c68c4033805a1104a0a8455028a09bcb4282950a020c7419681a704f600cc599837f2f8a199c1a7976922a90d3e5bf8c2324ba18dc056870c865b069c2a9801f034e0cb42a3834f04f600b40a29685063a09bc24b84e3033a5054aa88d2f08fa1d5465e951125de0e7c46d8dcd204a30b22a3c2952d0a345a196d68500662cd213dc14504f600b20d3c295006600b40a29685069e1104a0a926d04de151c196855b034e5a14016814500660a541a78441282a49b42a3832d04de0dfc18e85010cce1db48aa455b8a8e09bca0a926d148e11f429a8ad9151a1c64260c12509810cb622a8ac1157a11f43aa832d30b62ae20d3c47d034e29ccd028a6c8a8f505422a926d156e28ec566875508fa2ffc5624441833a05121a7c02d12de051214ac80f028905e6b428d30806700b40a285691e2a03940194145b392) (ReplayFast.packedGroup 6 0x18d460142058eaa0c7413784e1040a123460542058eaa14ac38c975b160e190446588d325024adccfb87970aaa584c59b866d16661fac59a41fb8a562a8c6aa8b43184a18d40cb81e9298263dc5dd8d25051e55b2030c16b134a0c74295806114f6121c52e406180c225a44b3999280c30c7413784e100c2250c4a099eb316d05ae4dc89bd3325051e0188d151972342c27093d4806714ac0188033028e0c740fd8755059608140b58cc4840b00c40fd82cb09d2081459e975b1539081601881fb05960c7417887550a5628d45838641040a63dc3b742cb953e331c9e88b3e83f714ac6658d59154635545a1901f03d217d45dd4147806600c468a8755028e32e42748b312eb62a420a3ccd915622d441a0910c806700c401981471aa25f5c0bcd7a104dd051e18e852b03f61d5416581790eaa14ac094818d040a051c13784f50ba23052165ca9f1842018466341fb8a56332c6ac871302520634991826f1a4a1b7cc79416b82f2302a019cd0f197200c42958d150066121c60940339a222a440198b6b07fe0d3c5d440339a2200ccd0a845316d500ce0db818b010e1282018c03300320cb40188033003205ac0fd97b3127219d437a890111ca23ac41588e883f700cc00c816b154214ac00c82ff153a2a6419b881c834f0cdc18d416b80621c7425282cc806300cc00c8031153d00ce01681fb063a00ccb7b972f29d61bf416e816b198626744d08e5f0dea0da40a190bd183a35241428d4d0c6a17d44678bb31bfa069a0b5c1fb006609bcb7b82dd0dfa63c438e802d09c205ac94386750dea24444788967081a261c4c782fd032e3de20b5c1fb063a00ccb7b82db05ba1bf4a75972f0e3a13dc2fa98f7127e476c6fe993702d6102c8c141fb806200b40fd82cb1b2627444e986f4859707ec1658939081d0b2e0fd840f0e3a4eb494382dd059a19d437a896b122e23dc19e8125137e0bac20683d708aa0b2c4e142cd89ee0bda0fdc073081e07ec16681fb0e5240e2166c4c10e52129409694ad253e022403a80ef2d7a0c041668ba91a1e34142348ff689831ca425284f7170107ee0fd807288af18d422b877124ae0162175c4e12d6d07ee260834d0982138c264802d2bea5b340fd82cd05d507eebec84cb011207ec0e78cb883f7418c7fa81fb1cd9138e20784c10f65132e65c8a911a1e2cc42a18d04899301cc194840f098206dc65c8a911a1e2cc4857987f1a09130620799fb1302664a175ccb91752343c14481cf20aa4144175904e894b0b749d644a1818666d2246c5270c6a339c8ba446b8a56200222bc635015a119c3f2444188c219cc7f9440f80623442205c3691d590eae00c832d805a2a6a018c32d005a00c41d3c01915350e0eaf98250865b1cbc019803100e700b4686403180e600c42df4319861a4a3a039c72f0066344c018c319006214ac274872f00e662b443e887f110222248da926510ee20bc00c8a5d003228d4a508337149e06dc04382150baa2a6436f98332ae21cda18cd8ad111220bc0188019260e265c53d40318e5e00cc54898ad10fe1f84196872f006601cc6098b3129e614ac0a881670062042c1c18cb9025a25fc4c1888110ee49942f284e92332341418c8ba90bba0ffc685923d0ee231d479887370eae1d642cf84bf0e2250dc3da87d131350c664bf8983315a220443b887f24ca1794274872f0566078404381b7042a0ffc68585d5247a1dc463a87390e6e1d5c3ac859f06321c444104383b15a21f48da836da73a2cc21a7c7130a5613a41879383123a39ccc4688bd08aa100c2f292651a0e030c02a432d8e5e00cc196899719710cb6c56888110ee1cbc01984e903160ffc685889b2706098608594c11751080624599e880e7088c019832880ab139436f8741094100ce18e803314ba015418e9919160d015618e8c21063a01540cb9a1d05022e1c7e58fb91d4a08047f34055863a065cd0e807309d207a444398f7298222045c38b8910ee4e94605403380aa355c02a8aa100aa00ccd0e819705022ee41308cc88503065c18e85f5010e0b64c0a955501f203c400a848b2415098618797ba806700cc29680551bd2065cd0e8d53136a26cc6649611168207a480f94c117710516c7b94c10fda4dca019c03300ab015454f8055005a26b44d88d4b25922cfc0cb9a1d2c62331c1978125242a042ca608143176e5b040a241e9821653cc930826e80ab07a41309a1d14f6034c52785f500aa09ba069c30f3059015636f8a7b0e2600b454d852b02160b64a08958b01a6115418785d5149e0154363426183d200b454d8a9d0c6a09bc29586df0ee2234c95b88650aaa62a478f8a92840b042c92f826e83d307a4c8c8197343a0984102826e84c32c8ca60814315f65b046da42058dbe042c16e82d92b7205a20f4c02d02da08140cb9a1d2c620cbc13085091f723f2c08594c1028657d4b608ea5040207a47ca4261ac620cbc0cb9a1d005a330c0928281021609841374281998653040a18bb32d82639a130c151005a62a442e8867236a1fa40bb95b7018e033c694934d1a6908160b68539005a065c102888710fe22043f0887729e6042cc7b94c1317e57d41308cc52996347a130c4e90c6a567c14789cb197508160168d490c6a6874661826f005a1b7c48e8771061e234c5d98865315617d20dac31d14b901ce18e807282f3))) (q (ReplayFast.packedGroup 6 0xc6453d40ab80324f6c09a8a34813b00a40188019064629741418031003202740a38a9e813b0274018801900520c7ca7080ab1006293c53d830b03c74a3c54c409d805200c400c8323013a297454e8a9f15320a44274852722ea54144448883065e20bc4568367062e0c345278a7b025a078c3af872930d60b3c336985324a62a4a0f1c1470061021627a8084813b00a40188323013a00c401496f90525059e19d8204813b02741b1882d256e45d40b2c0191531051e00c87e706c63984551409d803229ba018c029063e2a440a38029063e2cc40a8898100620c8c6098d0b09c20594014831f1a1613840a38b3102a214b41918c13013a341ca849324813b00a418f8d15028e2cc40a880310a5a14fc329809d1a22221c387887f0fc2059c0538c5108ea34220b2c97b1a1241f42678d06813b1bec9d481e3124900c60a3852d00520c7c1918c131662343c0a8803105e6341a018c14700520c7c59881510a5a342c8ba887d10fe46d43f0816702ca029c085809d1a2208f468a803106da32e2018c029063e342c8ba8883115a26144c083231826667c09681ff233234240188d04847b00a418f814716620514685409d828e00a418f8b311a1645d443e91b52df202ac68a809d197107fe29f87350b7a0ea4323414780520c7c0ff8d0f1a160c8c6099a151a0a14b48ba887f0fc2212c0a38d07015a4c94231837f28e1051e0c581290ca6051c7f541ff8a5a00a418f81290646304cd0a83350316341468885d7028e0bba0f1c5ff275105e60bc84691a0905e623084671a124bcc68340558ebe08f2018c2850ce6494a014c029005a353402a80290062356a0a9c33b02a5015602a81790052344c014831d184600cc01881b51c0609bc2938aa10ab221f443f87e11aae2d04387834302a211d4ac49781264a34ec33680c717c634ba0dac19711820d5cb184179805205e4689802904de149c6648719005226d44d9818d00666854c6b818f9a46667469d41798052344c030c18d02d5015600c8aa1005300a402a8031005a353a014c179006601540308029005a352c54d8055006200b480282e48053065c016816b342a0a0413785311a9634740148bb280c301840bcc05505b903f6482801913a5034e66a8019150d0186016805513422674019818f006213dcb188e6906ad01560188179079200c40bc806100aa3452055c12d05b5015601880d302f22d0c2958033056630945518151036a3564c5681e910fe22043f085e524ca43b443b819731ee17d4a7981671a6234945dd80a701560b5c24594cb00aa1dc414c80fc836b00cc0c780d3032e0be20c7c2cd118105fe524801916a905e6069852b006605e400c817f146a0cec25b92713142078c1b09517031e29ec9428a98831f006419d9449153e13dc47988ef0dae1a5c390925127c617543008a991526293c270917524f61b740ff92fb1102185425d87171086473c23183c482ff063c0bcc0d302fe034c11181b506521d541658f4902f22a7a165c75504de1384942846b0dae465c7a48a7a836b1d545988179167e09bc270846b0dae465c59197592bd1063e1ac829482ff05fc5988f49152105fe18e81b51e922c1a069c17f006226e44de803303166854cc98d251ab2351c36f8f311a6235bc612832902d6332c14080d3177505fed0a817f06b200640198a99065223d44788a931ade664c54a944b153d05fe16c875502fe063c688417f863a09bc3aa852b2f4230848ba817f05950cd64c0898533250b660c58129253e0b64cb984f7294668047ee80330062179c17e831b925207ea014c5dd00510bf60ec863a85f30dc4018835685ef088c115883105d73ddc7ba962c845708ac76b8f5082ff088c0c8814700720bac0bf9023267e3a8478142eb84461ea20f1c8cb10ae234a0a3c223028d00ce01680331a9a00cc018802d1a9e00cc0f182dc85472d3400c8a4083c700cc0168d49063a078c019802d153630741518b3a85bb00b414e832c85b7465c9d5872105ba0b441ba94ac83c70b6c01982eb005a2ab45ba81e285d700b4019829d05b700cc0168d49006600b454d802d063a307432088cb250206449769a1b198508161b18153904a12dc8da928109fa13ecb8d4145ab3a45d2019c14500660f0c0198aa0828b00cc6a9820502a600cc5508d57168207a40cb8144840b00cc0188d5b040a054c019826f09c22a845a0975b1991054e01980311ab6054c0198d53063a308c6ab8285136a26cc094818d1bd24c8c8cf8d23065e402a0a9c03309ee382a0a3d001007100ce0a9814700660bac16d857128920ce468742eb82a6051c3aa8033040a05e46a84205859a08120b8c17115390b6e8cb86d705a249bc19791e883f74a44461931c82a7051c3aa803303f6465c36b82d12602054c23542cd86d2465c16891e885974644a8b4153a3d2232c256832f02a50816820929483f7051c5ba81470eaa07ec18e81791842123413741fb9a22051c3aa818f87fe48f20b5c3451bd23f120a3c147006235520a3c031079200cc0188061028e063c0b581fa831f00c468a414780c234544dc89bd1546356461281971bd20be46a38b430dbe054422b4061863a3452019c03300c2063c00c8a7b066a1d541b2406180620f24019c0310066051c18e806103f6081459e8cc527a22a72102c31d0a56081453d8a5d146a) (q (ReplayFast.packedGroup 6 0xb6409a852d003226146888d0b18b2044ca158179342a343c141832a86cf19c4acd42d989ee0c8416c8135025214b400c89851a1631640c5818d0226075c65c85130a3614840ad83e1023a588c1e1818f00860d9c68243c38a3e34241e18d053306674c68343c3a9a659ac683887d10d6213c9409a071a1d0e662ea92ae865304a40c585ec86430c8401882d9026a04a42968019130a342c0c59a151a0a0cac06c81810a26146c29080431a0e127c79842d9826a0ca400c88c31a2a68541cc8135025200641ff8d0b1a0a062c06c8f310302341c289851b05b10e6600c852d026a0cae6888d05334a3422194c1350032345409a8321099a04d427080191a26553462c429f826a0a7a190c4f7118639a218dc4f708024e22086c10d300d0b662908042853306ac0d282e28503155423485db30dd07ee0c5812933661c7427b9a150e9e48fc49f41d7831660720c7c0d933a106362a889ba826b646409a4185a7663efa09ac553251600440eb813b031a14b4d0a813501e606140c78c6b199655a46ad418f8a5a1c3c0fd82812ad2063a140cc691ebe51220fdccc92682310a0c2c185198d075e09d818d02523c5409a99b303ad05060a08d5683af5b0403e8075342a063407988c30aa213dc920992f2dda179cc70863b063a0eb414082d10046056c328991513261b142a099c4830b34846ac99a71a71050663384ff24c500460c28011251606340a08cc503ae5304085826f18ca60ac6a841d78022075c044860f25165b040c28141176a0a64af081fc83af00440c2814125162ed40c69a150286183c0f7901303ad0506094818d030a0504008928b0a5a07eccba864f010e530426f810b04de404caaa91c500960474cf0815b0aea16040c081cb0e0e031c06c8321218e36c42ab887d10fe4a042f28f9f33b24bb465f41fb83f60a660a0818d2e2d07ee0089a150c1e0614945852d03f65b04af081fd2d0e63ac14c8b99174e2fec5ec97dd06120dc214cc285176e402c5d541fb830a06340a18bcd25164ad41b996e1170e04ac14290b8830b063497f8140828f1544b6489372ff1050609a8011251606340948147010e02240c280870112183c03a81d700fa230c094818d252215441b981fb02820a640d2824503923f24c8a85750af203dc39680d905ad0a6695a810b010e0224307807503ae07f438282bd10bd0a060438129063507ee38281fb2bf250347e441fb83fa3d8c5c541858c1e0c74af090012276015c5c44147a5160634094852d342a052c0a184df02164ad41378185002e579c197818706e607ecaaa824501f611542ab887d10fe4a042f291ef1946051c24c9813196907ee382860f03ae07bc42f82bd048a03ec22a942b26362fe20c3c31d06e5061638292b502160474005804b057a5554b70885e80234a2c00899f305310046945852d002206140c3826e80234a2c92082b31e2a00fc27b818d025266cc9488b17050200440c0815b03f63f242be8585119e0b62008c4f72516063409499b30502004216cc1fd12510a6627b81290aa2490478a803f31c20a640c699b325222c5cb8b81df325e086416c818102b6047216cc0dd0c7608ac5c341859e2a063409481850302056c4a681fa830b154409484f7031a2c5c9208f15007e6384b0380119e2a037407280d9118604a40c69291342a66cc920803f09ee15442a98011023a63bc19583290a820614214976332621d220c2c4f72a7e5f8c8d581850e3e67bc3a641858c960b6418e8577119e0612195c4f70b021c6c16b432980220374072803f31c20ca41958db1073218ac052852287330e64c97825087330c74af083fc865733f421480a507324714c9890b720dd0ca6a9f97e3235618843b4852307ee0b6438f99e285b3164432585a9063a06120c3c4e1031a04a4cb9803124823c5401f84f70aa666ccd0a81fb33e62c5c0eb81ab0afa16140d281a90b16163c1cc88cf05b20cac34685e510fe550422a81850302144c28f844f0652109ca218424830b03740fe818480c306340948345030e4a6c030920d2c4d0ed6089974f1135043e341867f021d04be2ff984481e711fc1da84d9025e03ca1dac0d9252217ca1bac47909510dc623485d721f50a0614081d886d300c432b80c33256122c364915d04a60da41e98fec83ef195406181f686db00645d4436980625f9a1b3d4d31a0d0d9677d8ee90e663bfa1b1d027221d0d5e36b810b05cd0d3e98b868a86831a5c2b042cb846a0b2a19ac0311cd50cae0189646865311b42b7412b806204aa193c031003d092e27a824a864b00c41b54323805a0dca18fc26f0b650b9e01882e685c700c4171431d80620caa17cc03106490bce018832685df1d8438142e58062433a170c2232e210b76159900685b700c44c8403380660dca16cc03105c10b5e24e89cc85a300fc83b42cf80623e12083c2d1020d0b36269973a85973a5c4d442998e3e4e32149c34707690a0e0c598d685031c7c49e402980525d2211ec4ef0f99086e1598e22840b3b3475e41ff85663c9204ed6df1e0202720a3c671082104d60c880ab86e600c6016803101562a6a04ec53f237220c404e404387d611ccaf68bcb02ba056c0218026815700b40188029063e0a7204ec21b04325b7c2168577001a0e62018c031003200a4191831f013a2974b7c8a99153e138429380ab0fbe) (ReplayFast.packedGroup 6 0x64248d74061adda00c40c4854f005a07b41a3896303e20becc358dd30b9e018406d80bf018602ec2a086f1066a173c0cb80310d1e08042fa810501ad08062e796a52d860ca206dd6ed006207b44b18189068e61ac0f885cf00c21ca40cb8031040217d404391cd2b863d6406d42018b9e5a54b6180f083db5bb401881ed0bea021c22b8245202655520f6d5012dda00c4016860f2c620d24afa820106d6431488e81ed04060ffa100d6ed006200b40198201053e1092100ca8b04022baa22bd501032e00c40c480872b86529c3d294cd236648fc1094453953a119c54a444d85124a0a100c2012be900ee0078025020a00ea150cf1d259904c624e8131054245da1d0ca7b07422a721e8c3d1056211e4b1d44258066299a14fca7b06120a7a208c1272cf1103e9a3960a83b33e6c0ec440b8e1e13a487d84fb243d100eaf5822087ff41acb608e8286af4fd41ab94d287fb100cbe943e180662a821e9c2ab31b21b443a543c58d4643321e1d593256a38f21dac5ef2ac901e603c883885cf0b9cc5c871915150b9e173941d3172236c53a8abf0bca1bac7cc42e78a622a3c53c8af306121baca4642e385ce041417143a18e325584549428185022a7a1b5c36b1a950e768da8343327a0ec21c1d01302910e0618781cf25da0cfcbfb99a311b9032627b80c90e921d2cc7694a685032a6c533831505010dae18a980a8653404c0a143258e26206216cc70f0dbe62f4a0f406f8a324d1c2e6806e853f2a6c54f8a7b15262a7455087130a560dc2100c1cf0512080214dcd4b1986641459d4281953e2a845518a670dc24ba2100c20120bd09fe53d8261867e2a8a100c87b2d9a5b2484290f504ea3c420f4c44d089e0ea490841ad9496295c52d8a552f6a294a0bcd22b0e71051e092859725dd0516bfc8f928283030c32b848b3256080414d98bb23a60e0a090d1f7232d03368c78c00806709bc0198145024202ac0c497df028204ec066414180660484055826f028a633c19781890cea5f7c0a8826f2a7a259c0864121806609bc0558179028a04ec8ba887f02a2138409081410ee6051c6354179815609bc019814502760e84019826f028a02ac0a8877304c231aa0a3d2650a5a1b7c90d414589c204d4488891502762d040a28b4301562c440c481130dd65f7c8f78b230bca22f408698dd167d04360c4854f02761c7402f84f72dee5cbcbd9928729de1a0435b86bb05ae04320a2c13502762d04270954d01562c42086c4f72dda065c58b831d019245841c181ac8193600c1cb8142806709bc019810d028a05440649631065e54f46219195198d03368ba887d236a054409087732d610326137810d006603240a280cd02a24ccc3828121186e065c3b98c6718b61b7ccfa85d702163f942fa860e828b04d459e8b11167e044c091942b164611a40f44121876a31a2086c0c90066062413796f729d65cbc91f86d7032e233cae081428067065c97f8197006502ae0cb80aa819309bc0bc8147019203340a28d59232a31aa066cd51232a3192064c14702a205e4137827f019203340cb8c37199654f41978324819b355413791751102210c43f85e510fa213c6928469032e178c69880cd0e1634f2066c19724b503261378179028e09fc270975b050233140648c371a3d032627089a3134e45d443f85e510fa46d40a8852d06860ec492395892a3e0334064861b0eb619e4090810d0dc60e0463a410d90e60434a3b428184de05140a3427fa2ea21f46ac8e911aa1051e0bc826f026a14b459e8b3f1686051c58886e70246657459181e9986e2cca0a3c135122a244459e826f09c214b40cb8de903d263dc61b990102322c8c0139949028d07a66f48197167e1c3c48a8911167a2ccc2aa995d0bae11a443e887f11021b7c42792810bca210c5a094690bc62cdc59a8bcf0a7e11cc1f58b072bda33f47a381190bea2bec307828f21c905e6137817903d20984ba18c6a84c309bc270975b032e3f8cba18c4283d305e413781351622044c0cb8fe3257a226c7e582b91f7d05e6137819725fe065ccb98de9006204d40bc8b4302a245d443e91b503d24c0c66541e9826a2d0c0cb81e9252905e627b8197162e13840bc917510fa3a447a48d5282f304d42968b3d12222d0448a8755004e051c43e92810fb60daa0a3c5570aaa118459994af166d04d60a3813504c205e40c793db003234446858cb9024631620bcc1790062098400c813505b234549c58d0b1a0e062cd0a8d052c9a56f2130c135028e00641ff82f31a26342c16c8d151a2205e4296818b21863424868818b342a265c6828cb908ba1c4cac19411061e09820bcc18f026a0064687852d028e04d400c8d1109d205e42ab8883115a220443b887f0bca062c4c289811a164d9462c8031342a265c6828cb92996175c3898ba90e6e2814a6093ff0dae0ffc263810b0232534c1948d07185e4a843188d090ce64c4a0c7c2d9053d051e0a384f705b204a409a8551003226044c28d0b1a2a062c13f9a010e3a52f44498cb917520c6c33681cf1a1e05e4140818f1a1241c47199541090a137443e839d1a0d0a0600c813505b23454d008ba913020c6c6878289297a19b429682811a09051e09a84f7025200644c282f3031609fcd00814719724f1c5d4432b8226534a190c5830b121a34b1d42d9826a00644c087950642))))) (q (q (q (ReplayFast.packedGroup 6 0x6c48589090dbe15ca07ec0fd0227044c48281130022066c17882d905f618d448342fb802216242bd819505b2198c008819b0b1a06d42bd81950e021624010916b12aa00c410e9a0c85b30bc408981b50cea249c33688c305f60184137890d1212239c476849709c2517c1a1951105b25cb41d988fa85f70044abe819506750bc60898169832a242a089c011033606540198a1f036a28744ff826f0b1a15ec3808013004a0bc4018811d12ba072c9b2811310c23cdc0b488d1046e1dc2178c195006606d450e89ff0b1a15ec3809140832b06d417d82f10032065450e803313b50656178801905f606541a2832101fa24644f1888702a221f48da8e9107622764063909e86430bc417d83450022066c019813b064228640da82b10b12160c2bd847308f227dc33296410c0e58fc31b80ad1df10bc617d8195068a06d400980250042006c48689090ae6239c482836700c20bc44764367836a242447c807124f619b4b1d80e7077d0bee1a29371056211ec2789472832b065447a81351341065617d801103360ac40098589004a00842bd801b0a7a0654abc85672dc611bc332815485f70bec47a43478516494a197c32f0f4e1ca4bec434591ea0bec81780330a7a268217dc019130906d617d8011004206d42c4857b068e1994b20834485d70044175819a868f0bec00881b505620ddc2c485830af611cc219963b0d1a0d9c331842901be0d1a1b3c53f205d0bee0da82b105f611cc1b3943f12f10d9e15882fb08e658ec0da85890b0610cc34680c706f24a8407e836713b223e448c8ee12e1a047c4e08469264d0d9e15882fb08e606d400c8907051603f4874846933f90bee0da82b106ee0bec07e83670032241c47f99f908ce0a2c87190e906fe11e447d436785f603f40da89d9138a23e423381351232273c27082b10a9a1034b81896c86c3278c47c89df026a3d2448c42fb836a0ac42c4857b005a11f4a1f84332c761984a0a80df2be6094a0dac80b06c219d446182fb036a278a17dc36106f20ac433a88c308fe15341bd83671242274cb818343027625cc17d8a1f120a04943aa81510f3d0d9e1b38361056219d4461854d2e0606d41b5433b802216242bd96410cd20cea1b5c91911f225b41a18f49024a277c1eb971513890d9e1b086751186555c4e089e9123627c409d89ef1e9223ea1b0d557003223ec00c8675121a00641ac82b10cea230c2a680fd09ce5c0ccff88e7034623b21a4c96103350d1e008819b0036009401080132dc600e42c4857b0cea198c7f54345843a0cee008819b002615ec1298eb30062072a19ac01106390c8e0c486ec862b13dc8fd903884a73b24129819a85f725cc38c8a208487090ca0142e7883a4b9a12ac2552006066a150c2a1066e5b1a150cb4306722cc20a9c15306764ce214fc15306760d820cdc29f183a297400c819b0646304a14fca5d003200cc609419b8336304a0a6d4f5029a616214dc12d23310a4e1b68a4e850335c400c8ac684ff00645624261883e3442101c9d1026a23da100cc6d18ee31f463884b118f107c600c81351a1907b605e83ef085505ae57e8019145d0506043820e81af293c09a801e80c300cc0a0933315464a2c030814102762a7409697a7186e065ccd9826f09be2a4c54f852708d2035c387836680c301840c8834502d61caa030c1971fc6050409d8c3700664ccc54f8a9d1546035c03041d99f1206bc527414182820f820d6c2c31fdd05063b5810d80220c74b7640a181424782079d3fd09162a1436485f70bf9036e11790848193129c17b40b78eaa11aa008c76301e6004409d819d1a9a02dc06480f3033a036a05bc011016e065c04394a729ae17d408580c901e6067400f836f15ca2ba419798b904dd03ce008813b00662a8400880b7032e021ca5394d70066032455185f5021603cc945826f153e28d41a198b881e700cc0648aa304fe004405b8197010e529ca6b80c92a0217d408582e704dd032600880b7032e021ca5394d7320617d409d8675343a06241b987a5022225943829288816f02dc008819d0276353405b819d18c606b40088197118207640a096312b1a13dc1e98b170bce032405b819d021a64640799a1524823c541d682d1198607b45f98bdb17a62f94bed943083db07f40e783070e864182086c1ad002202dc0ce81b50cea267408640b7802206b40cb80c90066230405b8a4e835b07b40f8801f035907c60f681ad033a646414995f506d60a6a0f6c033035b06b40cec19d064506b60f69501032e004409d826f02820a040d641edb232464cafa826f03da00440cb81412a0204ec382839514ce448488b86eb265d07b60f68a65062a2a2a0f6c307061e29d206bc34314690046c7c801080c32a4c5278469114d00460f6803315420184945801080c301840088033186e14ac5518a35153a0a84549401180220184b76832700220cb4b76401181ae01840088aa100c2035c0089a150a562a8c54e8a7b15261d5438c82612ac1035e06b81ed80c25bb401680db864e2a6a06bc033154201840198197153a14ac5518a3514f61d5460185450c660e843088a94816f18ecb6096e080c35bb40188189032e0184a5d84f729d65cbc58b80b5119e050c0a584d9024e479c06b91db0192516c05b83db231611e412882b10d1e162c8b040d789ee052c09381430062) (q (ReplayFast.packedGroup 6 0x6e60dc819a8397088c0e54245848a066a11cc2390335085e10b819a836f06dc0cd41c78446071a1cac65703350e261118666818b088c062425784ae066a128c25103350e1632d819a837706ec0cd41c18382066a126c24d03350c761118662860f088c18e42f984460be205dc0bb033502fe05f819a851f197c0cd40138026066a061c0c303350a160ce8d4883b3544c01341afab5216e4b6b814280c300c40cb83850062065c008819b138e018409d81af176a0a140ec41af832e00440cd89c7035e3dec1478cc5060e3dfa0eccfaf1ef624d415a8f2080c3065c008819b138e00c41c298ff00c200440cd832703b10e16008819b2c4a58d47f0962a86f704ec01c40138026103a037c01300dd043e009810e8087004c021437980260e221bbc0130ad9023e009808e86e7004cb0d436f80260f8a1b5c0131e8d0d9e00992d2859b004c16642f580261d9a177c0132b310a0e009828285b3004c89442cf80265082159c01332c509be00996108483004ca4c421b80264f6210cc0132ef9081600994b083bb004cba2418780261de20b4c0130d11058e00986f48257004c9a34113802648da086c0132629032600992c4815b004c734409d80261642013c013004d00860108197004b00440cd812b06e500860cb8011030e065c1b982b3019204ecb1c809d010e17d40088021033658c408684f504de3d64012933300c2075417a82190226427444e93fd24d2352cbff95a90159044e10a97eb30764262012c09d05660092086c09d032e5db401240c9813a021c2fa80110042065c06494a709ee3f8cb188f9b1fe10276089810d013a58e45d941138066027452740c9898613440a540ab8026168a04ec19706e602ac0f081970022066c1679631066a271c04e878301923f8c61b860f03fa0bd415e40c9832e02ac0f08011059e0cd404e87830192058c3bf819b138e06bc10d82410cb200c408981690b0207740fe860909ee0f4c17741698026070c008819b040a0aac7a391f302063cba064c1e109aa0b6471393230c1d02760f08011059e02ac0b183350a7e03248dc809c819300440cd8335138e06bc0f082cf267502ae055836703c200440648fe102d1032600880c903350d9e008813b06390d865de8bc3272a2efa10ec25504ae08721a2cb47003228ea19dc3851ac635f422f8d90865b0cd41794329a2e20af217dc02d00320bec5e242e185c23932190c32114a20c1c53e432186220c1452642fb80320164ba18afc85e3393471882b51c890b8671882c31cb90b2e80e90c5058643da0d6cfcb035a3e22156c4f70e99081621c820505c20b141619171055a0b2c79642eb9c6a38fc1138e14855b45c41568f3f1e86003c16197cb1e550b6626284d30e950b2e1138e94815b1b9c852916d22b236ea01cc163002200c47c781970022066c01c80ac845f08bc16c82b705963cea16ccf4f1d8908be74c8229045e0adc768423f9d960b6415b823e85b342d476e8227210d02b60cb80ad1fd508fe74c8f40846f3ad485a82311db9058e0b181cd8022066c4e3831c82c707340b180310022392c8db821f1ec5073605682ea82c702b4008819b02c63acc0188011043e1dda0b1c1cd002202b40cd831d0f0a1df40b18237047e5b7c008819b03e73ad40f98f38847f00440cd8163237208fc70982d9240108de00891b91c3e3884900416385e208fc17d8321046e058c7694321a16a0ad486042fb846238ea178ce43057507ce15b81f285b3387c7158e10839b3cbc00880311eb20862056c0110cce066c4e387832b7600c405682af2ff6003cbe58f62815b0bc416c80110336199c4e38783065a02b415e80312b224ed40e68e9a85e30044333803104de0bc49da93fd032e1e0c1e342f180620044add80610556066c33389c70f060af2170d08930e10b6654a802d006634a2102c2051db2406a158c6550335070e0e1828d803223c20e1c1c31301080618881af051a403a0edc1a9034a5fc4ad6819a8387076c0e180110336271c0d281ab057a1e0c0d482e121723d5415a8f6f1029076e19a81c3929a06940d592ac836b004c30e85cb268e1644366878c836315d4abb4195a18a423c114911e82d358940e1804704a5044e03a8328804b00442fa808720260084012955481fb318c29e9639186613c40cc96f32d0a4c842b1939308aa11f4100801914f229d45348a6d14d654845394025af5a550a010c2132a8e083a00dc0130f1606c429e84ef0b89004e009950f0561004e0ca81b505620dec08980fd0036004c4ef89db139e271436f8f31138200840d9836080430654089801313be06d44ed89cf0dbe006c4e2858d0af61c042c4866125aa2762009c019032a242c00d898d004a0064158837b00421b2c00980fd13123cc44cc4021804a0ac43428195036a19b4010801901fa67fc2c6857b0e020ddc009890d22ae517c19c83fc804b03f401084e90032006c012866d02d223fc483828b1412076a0b4c01902d1009600c819512160efcb1d81b5022606542bd801b0b121984010858d0e020ac42c180d908f2039c303892300e2456436f891e804306d44d8401b87f203f40da8195022616342bd87010042009447c89cf003646544a980312281009600c88f4804306d4484801913b5006e07e8113032a06d400c805913be1b7c4ed4013832a06d400980250042) (ReplayFast.packedGroup 6 0xb8416581c31eb2047401f96e102f64f5c1fb943903ba60ba0bdd83b042a07d41458361179105867b1813f0359056e00c80591b0d054e20d8412822b1a5c233846104fe4dd42308d6c821b00b419d80f3021a35245ae845d16dd04360168115021a117c5ad411588d211845ab410d805a2db40798d7c81f32c9451b812316a103de2a785fb0b8e081406497ed075903ce07c84f701e60eac00c8031038603dc18d94c727122a742ea85ab0de62a64145844105de2a5a07cc3ab003202ac54f831315320cdc94740f3875603cc00c80ab01f229ec54f8aa309ee0a7c1888a4f29aa390454e40f9875600640558153154503de1ac82f281e702ac1828333003200b40f18a9a81bb006455f40d58366147437640b78a62486a055c1cd006201da050c4e9016d01de1f98a6680df062ca51406786623432029c29d153500be00b802f031e0c9c029806708e603641f592a125820ea40f4868d0c3a47142149a0d0185019e02980170d21014e0109a0f002e00cc0178019031e365c0298327227d014e336866f257235f2017c017006600bc33692b90c3d00be00b8033341e00840178ae9156a0a2c029847307d64b04561805b88d243a2029c0330516671a017c02f002e0084d078a9b0eaa1fcc3cd88e1256e00cc2958555342a2a4a017c0170066683c010802f01aa2b9c57a8ab315c219c419c917510fa4a04029879a805f683c01784a100ce006400b803305161a4430f90f4805f008417c802f002e130c0208000805f005c0198067052201bc00c802f006201dc2da8ed50182016c20e87b9152d01de0189a0c80df0e9c033c06700423432033c021026a2a4202dc3eb258200c405e91c50a7e069423980d91fb20fac95095ed210206d4263806f035d00be29f802f051e030c11c84c9014a5c2411d402f8a7e12dc01884a480571ad4b28855c802f005c06180a10916130407a4017802e122c32980a1015606940f682cf031600aa00bc0a10916069400b8191089603dc07c805b0057122c05080ab034a01dc0c083c701ba092200bc0170916028414a80f32dde04d400c802b0b9e592407c81931a19005e050810d01e6122c0d285cf052a02ac00b964901ea019c32180dd08721adc8d4841508421f8c1b792c1005e2a42033c0f32dde019a086c0a1052a03ccb77802a80b7016c1b54077891603dc05e807681e7028407980bd060e64b40b040f38916028407a840d0d8d02ae023804101e901de2258878802f069405080ab017a03041378017325a0a540b040178156005c0d280c104de02f433e844500cf0a54d064017818202f4050848b034a15442da842301ba105403386810fb20bd4064849b035e148c00b817b10f1019e0d280dd059e122c079806704321b1a033c0a1091606940d7801700ee019ca5b887881e7122c10486c68157028424580f5015610cc54283c701164712055c48b014203dc0c8829501ea010412980dd040e0a5401540a181a202ac1ca8497014214fc0798191052a108c76a40f381a202ac1ca84970142108c2da848b084e03ea055c0a1015614fc18380f301be2a1412983c7238a0ff408a40f38916028429f80ab060e1b141fe81c481ab006409a8d948157121c8e289ab01a203540d28487009e009c05091c50b76030c29f91d300620a14129836927c60d6c314836681430284055800f01ba03cc26a848701860fb48e980312cba094a079c0a10156003c06e848b038e16bc36440dd8b6a071c1ca40ab891602840d280d506d60344013804f090e10a41f1803101a20b7a050c0d101aa122c0d282230142009c02780aa8143088c24580dd0d8616bc0508115001e072c8e28486814303540688223036e06f40d2802702b6154424e80a1036e00c412980df0389037627d822301b2034406a848b034a138c0798031036e06fc0de83fd004e094c06e817d0d2a027408680c927160a9416a86d482fb17acc0d40f38916088c8ae82230916138c07981bb01b2069434a86c905ea63b40be844289fb004417944fb84463df2271c0d101aa189c31281ae89bf22dc5568aa51552206c55a422381a20e5424b86530916137cac884390082088a26fc0d101aa06940de802709be037c08c94c089bf0344018839505bf125c76a42d585be0b54a0644278082072c0188ed4850b0b7c763940c844703ec0c882951da906be2a8947d034a009c1b5804f084d05c676f8ea3057e3bfa090c121256900ce54e817100660a120cdc223035d028611180a080ff01fc0cd40f3844603ca088c11103351366ad9819a89ab244c0cd40118022066a0fbc1f703350da61b4819a89a7088cb6b44d184461db2221c44303350d6e1ad819a899f2c340cd44cba576066a264d5df0335131611194408987088c4c5421f8446087a260c993033512de11193f0895b088cafe44a98446436a253c223326512961118f8e89432f3c0cd449fa6d6066a24cc2232dbd125e11191c885b70b6c0cd448d84465ea2243d92b033511ee11199b688df088ca4b446d84464ff2235c2233125115eae9819a8873088cbe54433844620c2212d7770335107e111964a881f5c1c0cd440d84465b621ffc2232db90ff6111945487df088c85c43e3844658921f0c2232c010f5e11195a887a7088c2e943c7844646f21dfc22323710ece111888c8763088c8d043a18c92066a123c2470335))) (q (ReplayFast.packedGroup 6 0xcc018802d03ce07cc0798977003e03320f3c44906a245120a0c08709ee1d2c0a0819705f201bc00541418062404c27b93ed294601940c89554827f04fc35383c4827f44cc35290ca82730b4c67b40f79dc610141ec91148097012c0f540cd815600b455680d303ce2ba2051c0311c71011627b812901ed003600882270282011409e800d2dc20482022c0ab044e082c110400d8156089c196822123ee0bc43be8785007e00c4022800d31c2028a022c22702820cb4c1780ab044247dc137813f02720bc43be87850b5600fc01887072bd6126c366852309ba01140528250808b04f402280c301be03b41fb8447019a1b14bf5426f8156082e8fb8100828309ec0a0822704de0b9419682210f0a02ac8fb82f10efa00c4b1181030a4609ec04c820b2bd6070c14284f5027e5fac221828307ed0a16105806e84f700c40e1822704de0b94055832d044247dc17887850efa026402282cf005a00440f890132d7a089c11091f70b5600c438386cd06025c4c527426f846e089c11080311eb2100a11bc03f04a1088611380ab057a00c401f97fb1c723d642c3822104a108ce2ce8a90844f02ac7b1817b0b5600c4aa540a38132028c12841f38546119c1a241bd837a2ac41848a7c81bb2b2ca6980dc839700d42cf8409238506be0f982ba833b622c98f867682e33ddc0b88235044e44f485580ab032245ac0d7804b288a06720d7c235227a00c40c8916b0156089c85581cb0af2630c88282b9223d05c67bb81af1de600c405581911dfe05c40e5857931863b7c15c8ee882e302ac025944502e108c68b48b47168a2d2c7988b4c83e707cc11882331dce0ad411b40a3814646c212bc4f70769004e29e84ef005a0ed400d86f3002508f620e838884330f9400c84d0829b0d0c0a641d18d561e720dac7210c15032628e9671019106c60da8bc4833b441415f8f70830f63b43a740b9805a1f7205ac19d09de3d84b4180b52316524c38e802d030e648c0c99597231a1444a5d86ad03621c240d4874f01720744d0681b68353095c10c418784f606a40c340b589de5a0ca4981a91ec21c74016875f0a7a08f4a5e86f32f7a11bc05a801284cb215421f42578c52187411641d19ec200b4a5d91db23ca07442bb82188353070c0d481a51ec213bc01691bb03b608b4173918a849b18a436042498d7a5962123ceb9093264e211fc497001a603a11dc37d287900961328c59004a0044055823b094a6834ac88ed4847700440559015002202ac11681c701da026c1f041e985621eda054c6ed0a3a1a1405488df0b2a07a2117c3e708b20cdc067807902ea0f7c25e8846844722a4458884f256e48cc27c8554843f52f49c480b50d0e044a10ec52932b106fe17181be8077007401d41d78042075a0fbc48b03ed077ec7a81de8433575c11641bd862606f20f6c021336107ae759825083570a640e1409d83561b3c04e41e183c20bf20f4c37906e5078e3c38a9883bf3b54126414d819e19ec0a641cdb0c652a4a7383930aee08720e3ceb904ad05f60be869481bb03746b341c580220d720dfd23b07860a9cac941b5826a29420c8c307032211ec0068031094e02ac1eb87830766629411f4191836a18c40c88031094e02ac1eb85b9076608ba0dec019060a2a2a0dac47b001a0fa40c88031094e0f5c05581bd046a06d20dec3ef015506d676f82b71d4506be76782291df906b67578feb046a3ee20c8c1910f060c1a0c8c47b001a64b401884a71d95063e39082ac830b335409a8a7c826f123407a40ffa6aa087a03cd1b510fa1fc442a97cd0956504a005c01105e61be4018807931b2019436b80ab01fe600c1cb81c9062a002cb68834d2fb204dc85990bb056e3d3209bc121015604dc1908e7f03d6418a09bc02d099a04dc2708052826f0064055859d118d03fe018807931b203fa090c36d02c103fe008834d2fb2444481f80aa80f313dc0328031002204b407b82f30de61e143be8121275604b439084f7006201e407f814880f304b401f8031002201e403a80a52d7a0c0c82c8353079a3cca090d3ab0e4200c494a80ffaff6404cb5e864481ef600c1cb814880f303a412840658062019407b807901fe4eac086d6792052661203cc07900ca049ccd9407980ca13dc03c80f70062070c090821501060432090c06509ee01e401881c3037204360138f5929c903fe07b8065007e04342dc80ff02423ecc01941218062070c00882f30f0a3e9c1669038821b019408080aa81ef019407b803102421d1494f9239082103de0328031015603dc0558031028663b43bb40f781ee04060c28fca81ef06e4c76811d0202461a032c03f0062004427b80650e4204b45c080f705ca63847ac804b02420944b54869330cd03de00884f700ca2e040c786052ec61804390803f021a1814096872109ee00c40e182f302421bcc3c296a9026e3e9c07b410d805a04b426e850b0a2a15340868e5b01da3ada0c7d3ab00cb0044179801100fe021c27b803f0062070c3c2877d0df263641a697d900ca0ed41bb955503be396472b823904261d0c302818f2336148c60d83f505ae009a0c7c03101563e9c8818f6b056e44420c0c3b70b32255a0bdc777015500fe01f82b109f9058651780f314a100fe196824700220a3c1d080ab0f063d8c01882bd2ff6160495a8725275a05840968dd3020a) (q (ReplayFast.packedGroup 6 0x3ce001909281cf000c86440dd8006393a06dc0030f21035e001878e819b000c89b40b3800644fa058c003206502be0018e648157000c11640a38006383a04fc003219502760018fb08137000c73a409380064242046c0032129020e0018e7080e7000c89c406f8006443a033c0032281017611a802c80af000c7e940418006015c020404b803204d46be400180060002020c003051e030c12a403f8006405201cc7df003204d40338184803f000c00f80b1341900de0018e8c806b000c86a4031800606a2017c5ab013900b6001913c803b000c0f240158006015a008d663309500360019a0c8017000c3c540078006091a002c01f0007000c002810b000e062c0a140058016001c002803f000602ac0c58143001a04140808007342a0014008802d003a00c40c5803f0006050c006844b018e005458e80d909be02ac01781651f960c4c06e8ae4801b003401896230096047200ec015000a004405581bd0fde001a00ac0050022006403980078016001c51a80050022001c0798a90800f0014008802d00a6001c055888710fe17949b28019000a00446854007838a001617c8003001a00c41968197027600e4002801505d6385c07880fb04561dfc0a98439013e003c0af9919005d00161968007000a1e0c00e4007832e0034018959102a9000e001803501d2001c01e80ab006204740828100806b001c00180ab01d2446a003c003001a00c41229591032a000c12280312b22129c01a80ab058a017401b80310006564412284a7000e02ac7a9804107dd01760558003048a00c4ac884a7006a0b1415c80071ee24414020c295020a1b4c07f40378156000c12280312b22129c01a82c5057200341148f450272422a001c003001a00c4767806f00823b6c12c8ec1040e5f1c77f803700b901be0018ee901563afc1608ea3006f04f475740078006003401880ab0022001c77480371d7e0b0c16082b51dfe3a8cc388105236d00de003801100820232003c007002200c4ac8800d01d2055201ac00d215a45ac11490f6800f001c0028010800f001c00ec0ab1ec6028c15e40078f060cd2002c00d267600749bb40038006029c006822b0006029c00682368007029c018804131da023401f808303925f1c8e985930136024c00280370c3200d400180071dc900de049916322aa238c8ad800781de001a01ac0ab21ee438c0e586eb006d000e30c803f00061f443ea88370f7e18f4066806e800f3ee47f58fe71fb6186435280350812001a002c09b008200c404181c90b26474cbe380a7011a00fcc768005015e060c772806f01de0682057c019012600fc00880ab005a02bc037803501661f443ea88370f7e0e1c06691630bb606c417d40cd8156186435291d122cd02be049803f21e6438c30c803501660cb43ea876b0c7d0016053803131da01040468011007e020c8e98019015e03bc7dc80051fb502be36484291dca35ca002c09b008200c404181c90b2615d48e980a7011a00fc01a800508123b940778fea800b024c05987d50f7e0964b61800520e9026e0208031010607242ba91d3014e0234c76800d210a026c05780e51e16098cb24904c815f003484290a7007e42ac35290a10022029c85186c9085207e40c04083801a081c0419085209a098c78580e31f55026e00680a70082023401f90ab07f2101c20490a3079e4282041c2070106417c1368f1101c63ee2046c03108720052041c259040e097478380e31f2d01760558e9f1d450076006933b1ede3d6a00ac00d02e243cc06d8eda801b020c02e80150016007411c800d03fa5a9c046408380ba005400e82392dc10176005801d0472003404d4015803a004409080150062035a00ac01500ba04a40c58832802b0054041801d047203340fe80ae819b0054041801d0472084200ac08300ba1a4c00a809b2d4902be005801d002202ac0b5816101e605445e493371785026e00e82390591020e005801d0472003202ec32d0ebe055c00e87a50e4e002c11c803f002200340f086c1010601740fa408d803a00fc36080330107020c8b291630d3a43ba01bc035071646fc057401d85f210cc1968031011a14fc01b8499325a007404d91b709521e2204dc0ab00623d640d74037877e11b401b842d0136107a046c37b0659020e5cb90f30d321a9487a4013805a06d4aa7801280cb093412940618c460c7200fc17121a9002e196801f00c2002c0418065006206340c5810c80e704d4039408381060084032803103860624196800b080207ea041c02109ee00c40e180830016075c0ee81032819020e00f84f700621c849d5812d06021724b6183832d79002e03282f9001501be8aa86a522a1019600f919709ee00c405593ad0e9248bc38d806520220ca2032c0ab00620524c7682ab1e5d007e27b80ab003e01943a4922f029208347b14065865a007c010806f05f201942a8803f01060234a78825709ee00c40e1878502261df437c86f3019a5034013815d07ea085c317817b059a061a066c4f700620aac15781070e420fc416b406f803e13dc0558031295a4f2c094812700ca59e40c88776803f13dc0a08087003e1d0c10a819100de019200fc0310e9218140e181410e36095c19685fb05b2404c102871d290a021ca5381970e4245c426b80ab005a680400f80e7092a6224314940b06aa112412d903c803f) (ReplayFast.packedGroup 6 0xc01b85f10b86058c0598044806f000c016801f006e13b4277983a806f007c016968328e60e2200ec0450106007404683b9044a02c2016c01f01ba017c0b1849103ea068200fc02d01ba03cc00f8219006604fc0f580c1326203cc10c803702c5086600f80f3005a000424084ed28e6086200fc0f301ba07ac00f80370342058c0fac0032b620ffa079c0f3091607ae06e81918342595c00640f381ba03b401680012b7e646c29e8218811b03cc1dc808c81bb037400241058a7a000206ec15d032204da051c0a301ba0eec082419183220004244965905ed06460f581f5092206440b181a1238e017a0fac0f507fa1b1a0f5c5a90c46123407a86bd0dde122400040b380e61a840594191882e1af4241819102c5017e02f819080070f74001816283cb12440b141d9889607620e4c313311501460f280191479004604d803300221ca49fc8108802300cc7b0809b27b605f4019809b02724f6c3af8233046a00443948051049a06c2028c4310436484a008c72903ea07240f58297049a014400841c782da00cc0e3816308ba07342458072838f071c0e6424d806a0734019824f02a214b4274824d0211093e34286cb0746145cd08424daf9a21f443f8245909e116406798cb28262e7421a41c7806604e412281c7315a21fc09685e5116e62a4123c10b233109160be84f5011213a49e581a9821627520afc2b102be1b1207bcadb0032079a025c0f703510086010804a8073008401c409580420252118c021046108ce010823282b700840ad4219804208620c2c021030908e60108344846f008415140f9804203e20f8c02103e10456010811480ef008403b423580420cba116c021054108ae010828081a70084069406d804201b2114c0210bd10156010805482ff00840bf422780421332111c021069d0886010834084370084127421780421e62108c0212fb108360108a1084170084bcf420780422322102c0211391080e010891683ff00844e841fd804233720fdc02112d507e60108d7883ef00846b641f580422d1a0f9c021199d07ae0108d7083d3008463841e7804236120f2c0211691078e0108cd083c300846be41df8042363a0eec02119a5076e0108d8683af008465c41cd8042341a0e5c021130107260108aa6838f008455941c580422ad20dfc021169906f60108b2482fb0084598417b80422c4a087c02106a102be0108d968157008468a409b8042344a049c0211a1d020e04d80af044a020a048c4330561019638786df0a621d54b9e947880af024c0b1401f803e190c210809102b9007e002801f015610641e986c4803f106400f86c4801f0ac400583490276003c1cb99d501de015a007c2b10692070c087802f001e18040f4806502f9003e158800b0df20d24012813b30060724007817a832f301cb40418d8042080a0bac021156a04d46cb416f8112058a0afc2ed081d05361ee81628213008404a8a9681273f9c7ef83b71fb5012623e84f100922e32040c62d27ea0b141af4071866e033c2308673071a05d478283df097a1414423404f829a141c027405382a214b41c6816f095e12f4aad8556809f033c0a69a2508ea140c3f884bb04c9012627683a301020f6c0278049071e0e44287853d29f259cc09d405188ba058a021c02100e100d60108a90802f062c0108093006a058c00b801915420144029812927b64a4453d830d00862a5c06c8a9d02722a540cb81e3222d03662eb828b04460fea021d3db14f61c4c3af88f112f6036454e8a2506e2144c28d852900862a52049c021002e344c548813500a601460c996f2802f008400b816300a602d413080511ec2343c01095971a125a141548d0680a33d84010959700322a5c05a8261153a19cca118810802f00840b1813509ce14ac00b8a91153a00d42aa85d71102220c43b88ad00a229ecaa2866d068d005e01081351522005c01a834b021229ec0498e7d152d024e0108a910a56058c793966a802f006408481631bca2a5c22e803502c613acb07887f0bca21f442780190212024c0af8a95031a122c00b84330932410a0afc019115e2a62049c39f02be122c54a84a3274609f413a8092821314ac0b1866d0d0a2a5c22e839f2cd621f443f884f24ca4e8c21b8a950a06063424580170eea5bbc3188108806b061cd00808f050e00d20c3c02104c1006e37d81ab0035058e2ef80211a0905060db8214821f11fc158810f0d89028636f80a081ff058c017408f80420a4a02fc6bd006d011604f809b0772039a01bc0ff006e0ee4039402f838613dc38e854f004a0c8c02f86810cfa4a1ca63860105661adc3a5802f05ae01143bb9623027501163a58045011e5f1c0c396eb01e902960528140836b00845538135050106c60108052835f00841a941a9a22644642048ee2834300fc003419f886605720b8c1711db5000e001819e827f000c09f4065800601920cbc0030399065600181be8213000c084419180061f8a0c6c003093d062600184568037000c00d4183800643320c0c00303b505ee00182dc82d7000c26c410f8006043a0b2c00306c5058600181f682bf000c2d0415d80063b520abc00303fd054e00181de8283000c129413b8006071a09cc00327150486001821a8227000c70e410d800644ea083c0031dd904160018e508207000c77541018006442207fc0032261)))) (q (q (ReplayFast.packedGroup 6 0x5d6c7a484e900f6003a021c0190196010c0b68151021e014c06981fd0a5a3d241a1800f0016061cb0f887d022e5e041ce814f2b11014e065808f064a38b40c340438196023c00c8045008606fc0bf95a31c5a061c18783991c31010e00c818d050500b67b0801702c600b406a81b30196143c047804303e201140c38019037e080c44381211102003c43b979d063d011600c81850089010e065808f0366145c7ab80c701aa061c23b84f50032054419281fb01a650dc08f93d70e46090470c402d9ec2006400e802103c6081402880ff273a4a740c3401780a600b402380190086005c27584e7030e07fc07f8d48802f06c400c801703ad0176342801900aa00c200bc52d005a0ebc00b855910fa46d49ce80408053003c0c3831f286600a202bc01901f20c7a021c3af002e006405781fd02fe139c98240178032005c0ba402d80a6015c0f880470f2a00cc00c810f005a011411b8719067e14b4273805d000a002c158818700c208e41ea84632996566c047866d08fe021cb3290d70baa09ac20580431e35018600284a080bb011411b93d5001d00b63ca810f03620d0c0a8804700660064273802d2f465d6c00284a110fa07cc23f839d09b5015e00c801d0042078c273975b00a1014e023804f9ec200ca024c67b009d011e02b81870d2e2dac1148053008e017400786df024600640cc81ed2d0a05ec10b82393166058c8d280890092000402884cf0ce6116c047822331f501760c3869716d6048c2a98005033207b407e96f302fe133c1c0808e80af014c0cc805d010e5304cd98001024e133c02b405d80a606641148047016a043cad18697003201742b3847d04421a447ea405d8452011c02980b52b46043c277808f039e06642a5850d0289011e029992300a6683cacb81930452058c00b805d030e49b402385db00c1011e00780190442018c07b80470e320cfc232863303a1018e00c80631152213c94094d925da07e2031c45f089a0186d00808e80bb005c0b18053341e565c11480190e26175c275805d117661240299597341e058c00b8019045201742eb84eb0e2622ec39f8309107e06ac030845f272e01a40314061ab2e07a427880ac80bb0884427928125da34c4a6c81e680a707c41148041067a014c0d89907273a46d443e821d1a4d015e000807f0239014e1148041067a0fe40ad99070361010e1849815036e05ea020c01902f900f627b821e802b11843398014806f0064002875f099607342f291b5026a08cc0be81cb0a664e7412281d7021204b40b481c1070a0d5c06d84b302c5007e3368019026a05f40e586ff0dee05a40848461002b033c0294007878200ca002c007000a03a4000400d87ba058c0068015003e39e200ac3b7077a39da006c3dd001a058a002c19f000900368728e7b07724382002c005001a00dc0c880bd0085001e01e801500e6001a01ec155002b018400a80bd092e005432c800100ba010200ac061000203ac01e8243002a16d48ee808b081a5a2c02b406180c206b203dc00b030d01ce01b846b01b60f5ca60819a80c310cccdc405d810e134a023c27f03ed010e1d880d6806f011c29f81a12952010c0308073006e058c03d83b702060174073407b8306017408340378a7e010c02380610002143c29e8073035a038c22a944d006e1b240194073808e14fc0c8406183421034000404783421e0429f8043008e0574b2c800b030e01cc0ae8455026d011e0d085b50f0214fc021853d0a1e011c26280610016061c0008073881a0592030c455006611bc22780368087010c03080a70009018602180a70a7e1e0400082f70b6a10340ae84d32cb252140b281868087010c00080eb00e5010e0b8853f0f023bdc0ae82f7049259640058365030d00c6016816d02c6003c238887d236a213c018804301ee0714067845d073e128c21e893103f209a4139827909163c3c83f8e2920ad010e01f818702121a5c06784a31f16071c0eb403f8e3a00bc07f97b3207224e40d29713011d00c60078163005a11c443e91b508fe00d49ce8031030e00fc10580a8807f13dc0b1847110fa46d49ce81fd02da139c01f847f02da01ec02193cb118a03d2021c12d0e42021cb6181af060500c60168031015500fe063822d126100c602180312f82037c0c0808c80630fac01a800f02c60734a258226805b003c295834302da08ccb5640118022061a007caa10032026a005c091001e00fc005812f02c65374016860133aa025c0758060805b003c37d9821011e5b84018802c812300fc00586fb0342129c002403f80161bec158803f034208fc0ae403f8562028c01f400b80160ac40d080a302ba024400540a3ab2253848ee409989ea058a046c6852a92081c23f86c50b520322030d5731cc5017e10a8e67011d01165198019037900b607586c4803f437c1dd90e48007123c0b1400181ba007c1cd802d0006000201bc1150d6208aa00ec1e100322b4a001c02d003e037401b8045000616a402f838900c2108c00e8083a726058a02fc037005a007c06e805f095a4814020405f808a50fc00f802d020a000c9c9983a808b00b4019801f01ba03b420e848f047a49b42568163030e60ec2eb810c806f152c016801f01ba069402385b5006e03b420e848f047a49b425686ef018a058c082812b0ad6028c04c403781ba007c8ee802d0066) (q (ReplayFast.packedGroup 6 0xc4c0bc402f8032000402f802b0186000c0038035006e00740d8803308a60a2c04f812d01da4fb4a538113079500ae2ea8007006a00640008003036205ac09d80f101ea18c435e818b08aa00cc00b828b00e200ac08484e70049006e05d8026802313dc9e5400380320664b42801f3322000c249847d0066042400d818700220aa4007401b806613c405a93ed002a0074a519491002d00460cc84f1246214f400a8563002211f40844019810e006403b801b01de055a00dc02f0036066429d401b803600bc00c8077010e023c0d8815702de01f404380e9027a00e4bf198a6807308047b6813b08d20e54019402f805e66440d8402f803e006403b8087011e05bc231802f062200e401d807d010e04f40a98f6d0b36474c025403b82ae01da01cc01900ee021c0748156805f007c00c807702de00d41958d1a8033006400dc0070069006603a807d002600bc0cc8019025207640729964803300bc0cc84f1010e006491c801a8033005c0b78087011e00bc0cc803909e20064034810b153200ecbe280332b2a56fc00f403b8076061a00dc017011e0074185803f016a006c00a8147001d00fe0c38017007700249de800e807317742ed81872f8a00ca017c013006e007401d81b1010e05bc01f80ef008200bc02d8032805f010400b8037003a06c40478167007200bc00a40418032056201fc087011e0a1c04e403b825a01d403e818b102e076406880268073061c18b806e806f00640d88013153213842938037002e61dc0d18187002a03fc0d38032806f00e400c8a99006e06c4094818b3366207c047403980322a6401b81b10632061a01bc2e900720842011c023007500be49c802e806310ac002c005051d00b61d7860e805312140b1402588f2058a010c60302c5007e12f81cc803b01ac0eb401785fe05f200ac3c90155004e14681ca8023117c25840078032001c008817c800f004c0d88007002a3d241a1800f000a005c0c3888710fa3a44ac480330cda0ac41634017802a3d24007800b00663a4443e9175043a016200ac01d02c6139c0d4801f002e0094394812d28ae14b400e816309ce156444188ad000e153400a84f701fe00cc94f94ad08d2021c03e80e301de023c09884510cda113200ac025003a001c008805d030e14b400e816309ce156444188ad110221dc43e91b5002a003c00c8b6b012625d423485d7097e50dc4eb951e803f009400b8729025a515c00f80ff003a058c27381a909ee04b494f8149010e03bc019808f08d20a2404f401f802a0064382820d00cd00760128007002e04b427a872927ae145c0d9849d074600542a6801f0536007408e82d1009a0dd200fc00f002e04b40c38b6b048e67d200ec017010a0094394812d28ae006414d810b1a36005c09684f5004a1ca400393d70936127444d86d7031e17e40b483d0802b00940038017002a5e6401e4015800e005c39493f90066061c5b5919500ee221c43f887d002e1ca4ccf93a7003e00da009c011003205f400b8011000e11f42a5812d09e20664cb685a50ace14340f6922d030e436405a81ae800f001c04a4011800e0254acb81f0800f00b409a8019000e00cc00a817c800f001c0d880170026004400e8019026a05f2008c69700321dac0058010803b033c0a880130d2e005c00c80312ac6061c0e39437110e116425a887d173a53b2009c019002600b409a801d004200c40bf401d805a14b40098163000e59ac43e9281109e11741cf84310cf610ec21b93a3019e140c0148197091600fa009c02d0026003c005818700421c3c248801d0a5a19ec21884591ac2557401fc26704e209dc873907f2d2e415a00ec135003a00140b04021800e002c0c38005003205d4057817f0a5a13a40a897a310fa21fc122816103f1004e0038013004100b600381b0804300640ed81df026a3d2418f4013804a004c2ff84f30eaa001c00b92510dae0084a7a81f1008100a600c81b50471008646d9265016d004e33d818709ca1b7c38789f900ca2374318887729366112003c007001e004c0c38021085e058c7b082a90065001e0098187004214f4014808f000e02e401686310ce6116c14485d9007e1aba003cf610052023c29e8013030e00842188033000e116c14485d90d6600fe454884f29b2020a016c53d000a06240194029b2da005a009c02107ce14dc00b804f0ce6116c014848f02c65364428884f109622a42af844d011e00b4c88800f0026673c0e1402d816a0092014c0b5009e19cc21886970d22008422d80cc804b00640554021ad0a01b200ec0490471005e00e8f61005a005c0d881350042010c04780870002007400c8203030e00fc02b8025036e04440af8028802f06c409a8021003a00641018045002e124424581630472674cd05817f0cda03fc02a82308087008402281b10a5a0074016818709d21564440887729964e940b185d50112092c1d281ee807f008402281b10a5a04d400b95a302fe67b4021402d803a00840d88135008a002c01f800f2b4605fca5988e1256e45d418f4021804200b40d840438cf65f52016c33d02a2005c067812502ee54f403c8058804300740a880170032034c296804903fa00fc0c3888710fa21fc12281f30272003c01880890002077411d8486803b011c0194017808e00cc00b816300323d840168043003a00840f180f700a2) (ReplayFast.packedGroup 4 0x1c002808f1532001c01a82870622000c01b801d025a06c400c800d27da050c0a58187021602642ee819c801b001c01a80030362062c8ba80170dca2222002c0770006001c01a8037003a00640d88013001a2a64002801f0042062c00b8337045e0424011917501ea21f444480c7236a20bc25c8173002a141c39488b9001e4fe401e80390065008e22a954110fe22242f2882f08fe0094019828b0101008609693ed0296061cbda8098800b000c0038035006e00740d88019000a11cc2458029021200cc06c8071030e005c0c593ec800b001c01a80030362006407a80fb018e062c8ba801710fa0cdc8da81730a0e22e40078005014a00c2006c0071532006400080c3000606c40038077005e06e40108453006606ec01a8037003a55048ef8881111221dc417800d0baa08240e481870e4200440119622801b001c01a828b0032000405d8003006e00740098213001a074c07080ed004e112c9f68017007351ec0c3402180320004061801f037606e400180070362008454c91df0072534c1bf8f31058a040201cc1e50299008600181b100320004061801f000e180401081872f6a2a62017c019000201dc0018007006a00dc00e81b10026083c02f81d303aa175401580c3017e02ecb22801f004e065436b85ab005e180401081870266))) (q (ReplayFast.packedGroup 3 0xc01a8037003a2a640968001036200440478287062e00340a5809929a600b4221801e80230014007811b0232000c0038035006e007400c8001002610940db81d3003600aa007c0070032000c01a8037003a001454c8001036200449e58143030e02640c59175002e21fc44485e5105e528404781b700be00ac1ab80c3003d00260038019000600d401b801d000a2a640008013001e002421281b703a6017c01580bf0176009c08c801105b500260038035011e0a1c00181b10a5600dc00e801909c200240c393ed031626dc00b4009800e00d40478287000600dc00e81b1062e02840068015001227ac00b400580ee) (q (ReplayFast.packedGroup 1 0x546f080168003001400c8001001e05040078187000e00640018035006e007454c812d011e0a1c18b800d0296607c04c400f830e003c08580070032) (ReplayFast.packedGroup 0 0x6400181b1000e00d401b801d000a2a64004800127da002cb7c818b0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38017 : (runProg 6 (evenMask 217) (s38017,get4 s38017 0) p38017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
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
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h64 h72 h76 h78 h87 h88 h92 h93 h106 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z7413 u92 92),(R u1 Z3 1)⟩,⟨Z1007,Z4648,Z1007,Z1007⟩,⟨Z1953,Z5434,Z1953,Z1953⟩,⟨Z2672,(R Z5859 u106 106),Z2672,Z2672⟩⟩,⟨⟨(R u72 Z180 72),Z3760,(R Z7574 u88 88),(R u72 Z180 72)⟩,⟨(R u23 Z1202 23),(R Z5130 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2086,(R Z5619 u106 106),Z2086,Z2086⟩,⟨Z2818,(R Z6843 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4166 u78 78) u106 106),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R Z1410 u92 92),Z5204,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2307 45),Z5705,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2993 u106 106),(R Z7055 u16 16),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z772,(R (R Z4514 u29 29) u93 93),Z772,Z772⟩,⟨Z1745,Z5309,Z1745,Z1745⟩,⟨(R u113 Z2512 113),Z5771,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3201,(R (R Z7298 u16 16) u30 30),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7440,(R u65 Z30 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4708,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1988,(R (R Z5461 u29 29) u93 93),Z1988,Z1988⟩,⟨(R u113 Z2713 113),(R Z6304 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R (R Z7617 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1283,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1283,Z1283⟩,⟨Z2176,(R Z5638 u106 106),Z2176,Z2176⟩,⟨Z2850,Z6915,Z2850,Z2850⟩⟩,⟨⟨(R u43 Z525 43),Z4236,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u43 Z525 43)⟩,⟨Z1560,Z5245,Z1560,Z1560⟩,⟨(R u109 Z2327 109),(R (R Z5722 u29 29) u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3035 107),(R (R Z7176 u16 16) u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4536 u29 29) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1792 43),Z5358,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z5788,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3252,(R Z7325 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R (R Z7473 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1130,(R Z5068 u78 78),Z1130,Z1130⟩,⟨Z2025,Z5505,Z2025,Z2025⟩,⟨Z2762,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z286 72),Z3861,(R (R Z7648 u88 88) u92 92),(R u72 Z286 72)⟩,⟨Z1321,(R Z5163 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2225 43),(R (R (R Z5657 u29 29) u93 93) u106 106),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6958 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4326 u29 29) u93 93),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u76 Z606 76)⟩,⟨Z1591,(R (R Z5266 u29 29) u93 93),Z1591,Z1591⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R (R Z5739 u29 29) u93 93) u106 106),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3078 u64 64),Z7223,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z927,Z4556,Z927,Z927⟩,⟨Z1859,Z5375,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z5810,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3337,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R Z7512 u92 92),(R u65 Z127 65)⟩,⟨(R u23 Z1153 23),(R Z5094 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2057,(R (R (R Z5602 u29 29) u93 93) u106 106),Z2057,Z2057⟩,⟨Z2781,(R (R Z6769 u16 16) u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z383 72),Z3885,(R Z7668 u88 88),(R u72 Z383 72)⟩,⟨(R Z1354 u92 92),(R (R Z5181 u78 78) u106 106),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2243 43),Z5675,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2959,(R (R Z6992 u30 30) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4464,Z7844,(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5284,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2482 u128 128),(R Z5755 u106 106),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3137 109),(R Z7255 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z989,Z4586,Z989,Z989⟩,⟨Z1888,Z5396,Z1888,Z1888⟩,⟨Z2651,Z5837,Z2651,Z2651⟩,⟨Z3452,(R Z7388 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,Z7421,(R u1 Z18 1)⟩,⟨Z1019,(R Z4673 u106 106),Z1019,Z1019⟩,⟨Z1962,Z5440,Z1962,Z1962⟩,⟨Z2676,Z5869,Z2676,Z2676⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3764,Z7586,(R u76 (R u72 Z185 72) 76)⟩,⟨(R u23 Z1208 23),(R Z5134 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u72 Z2090 72),Z5624,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2830,(R Z6850 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z455,(R Z4180 u78 78),(R (R Z7734 u30 30) u92 92),Z455⟩,⟨Z1417,(R Z5216 u106 106),Z1417,Z1417⟩,⟨(R u45 Z2312 45),(R (R Z5710 u29 29) u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2997 u106 106),(R Z7098 u30 30),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z776,(R (R Z4520 u29 29) u93 93),Z776,Z776⟩,⟨Z1755,Z5324,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z5775 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7447 u92 92),(R u1 Z36 1)⟩,⟨Z1099,Z4724,Z1099,Z1099⟩,⟨Z1992,Z5477,Z1992,Z1992⟩,⟨(R u113 Z2720 113),Z6332,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z256,Z3826,Z7628,Z256⟩,⟨(R Z1301 u93 93),(R Z5150 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2210 43),Z5643,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2859,(R (R Z6920 u16 16) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4270 u29 29) u93 93),(R Z7773 u30 30),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5252 u106 106),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2331 45),(R (R Z5727 u29 29) u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3044 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4540 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z5363 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z5793,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u128 128),(R Z7330 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R (R Z7485 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1140,(R Z5072 u78 78),Z1140,Z1140⟩,⟨Z2041,Z5590,Z2041,Z2041⟩,⟨Z2769,(R Z6552 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u23 Z314 23),Z3868,(R (R Z7653 u30 30) u88 88),(R u23 Z314 23)⟩,⟨(R Z1330 u30 30),(R Z5168 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2229 107),(R (R Z5661 u29 29) u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6962 u30 30),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4352,Z7818,(R (R u76 Z615 76) u92 92)⟩,⟨Z1608,Z5270,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5743 u29 29) u93 93),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7228 u88 88) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z933,Z4562,Z933,Z933⟩,⟨Z1866,Z5379,Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z5815,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3357,(R (R Z7360 u16 16) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R Z7529 u92 92),Z141⟩,⟨(R u23 Z1157 23),(R Z5118 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2066,(R (R Z5606 u29 29) u93 93),Z2066,Z2066⟩,⟨Z2785,(R Z6794 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z390 72),(R Z4126 u78 78),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u72 Z390 72)⟩,⟨Z1360,(R Z5186 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2248 43),Z5685,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2963,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4472 u29 29) u93 93),(R (R Z7850 u64 64) u128 128),(R Z696 u30 30)⟩,⟨Z1654,Z5291,Z1654,Z1654⟩,⟨(R Z2486 u128 128),Z5759,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3153 u93 93),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z994,Z4604,Z994,Z994⟩,⟨Z1913,(R Z5404 u106 106),Z1913,Z1913⟩,⟨Z2660,(R Z5842 u106 106),Z2660,Z2660⟩,⟨Z3458,(R Z7392 u16 16),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,(R (R Z7425 u30 30) u88 88),(R u65 Z22 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4684 u106 106),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1969,Z5453,Z1969,Z1969⟩,⟨Z2680,Z6042,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R Z7597 u30 30),(R u1 Z195 1)⟩,⟨Z1216,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1216,Z1216⟩,⟨(R u72 Z2094 72),Z5629,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2837 u87 87),(R (R Z6868 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z477,(R (R Z4210 u29 29) u93 93),(R (R (R Z7747 u64 64) u92 92) u128 128),Z477⟩,⟨Z1424,(R (R Z5236 u29 29) u93 93),Z1424,Z1424⟩,⟨(R u109 Z2316 109),(R (R Z5714 u29 29) u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3007 43),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4528 u29 29) u93 93),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1773,Z5347,Z1773,Z1773⟩,⟨(R u113 Z2521 113),Z5779,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3209,(R (R Z7311 u16 16) u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u1 Z40 1)⟩,⟨Z1107,(R Z5060 u78 78),Z1107,Z1107⟩,⟨Z1996,Z5485,Z1996,Z1996⟩,⟨Z2734,(R (R Z6348 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R Z269 u8 8),Z3831,(R (R Z7634 u30 30) u88 88),(R Z269 u8 8)⟩,⟨(R Z1306 u93 93),(R Z5154 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2216 43),Z5648,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2864 u64 64),Z6933,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4284,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u107 Z554 107)⟩,⟨(R u23 Z1577 23),(R (R Z5258 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2335 45),(R (R Z5731 u29 29) u93 93),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3054,(R Z7192 u92 92),Z3054,Z3054⟩⟩,⟨⟨Z904,(R (R Z4544 u29 29) u93 93),Z904,Z904⟩,⟨Z1840,(R (R (R Z5367 u29 29) u93 93) u106 106),Z1840,Z1840⟩,⟨(R u113 Z2553 113),Z5798,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R (R Z7502 u88 88) u92 92),Z88⟩,⟨(R Z1144 u88 88),(R Z5078 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2047,Z5594,Z2047,Z2047⟩,⟨Z2773,(R Z6582 u30 30),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z328 72),Z3876,(R (R Z7657 u30 30) u88 88),(R u72 Z328 72)⟩,⟨Z1340,(R (R Z5172 u78 78) u106 106),Z1340,Z1340⟩,⟨(R u107 Z2234 107),Z5665,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),(R Z6971 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4428 u29 29) u93 93),(R (R Z7826 u64 64) u128 128),(R u45 Z622 45)⟩,⟨(R Z1621 u93 93),Z5274,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5747 u29 29) u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7236 u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z960,Z4570,Z960,Z960⟩,⟨Z1877,(R Z5384 u106 106),Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z5821,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3375,(R (R Z7368 u16 16) u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3722,(R (R Z7556 u64 64) u128 128),(R (R Z166 u8 8) u12 12)⟩,⟨(R u23 Z1162 23),(R Z5122 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2078,Z5610,Z2078,Z2078⟩,⟨(R u23 Z2796 23),(R Z6809 u30 30),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R (R Z4146 u29 29) u78 78) u93 93),(R Z7683 u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1384,(R Z5190 u78 78),Z1384,Z1384⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5693 u106 106),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2971,(R Z7007 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R Z747 u16 16),Z4494,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5298 u106 106),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2496 49),Z5763,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7289 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z998,Z4620,Z998,Z998⟩,⟨(R u109 Z1930 109),Z5410,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,Z5847,Z2664,Z2664⟩,⟨Z3464,(R Z7399 u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R Z7430 u88 88),(R u65 Z26 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4696,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1982,(R (R Z5457 u29 29) u93 93),Z1982,Z1982⟩,⟨(R u49 Z2688 49),Z6176,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R Z7602 u30 30),(R u65 Z225 65)⟩,⟨(R Z1275 u29 29),(R (R (R (R Z5142 u29 29) u78 78) u93 93) u106 106),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5633,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2841,(R Z6905 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z488 76),Z4216,(R Z7755 u92 92),(R u76 Z488 76)⟩,⟨(R Z1434 u12 12),(R Z5241 u106 106),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2323 109),(R (R Z5718 u29 29) u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3018 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),(R (R (R Z4532 u29 29) u93 93) u106 106),(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨(R Z1781 u106 106),Z5351,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2525 49),Z5783,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),(R (R Z7320 u16 16) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z7459 u30 30),(R u1 Z44 1)⟩,⟨Z1126,(R Z5064 u78 78),Z1126,Z1126⟩,⟨Z2018,(R Z5495 u106 106),Z2018,Z2018⟩,⟨Z2754,(R Z6452 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z273 u8 8),Z3854,(R (R (R Z7642 u64 64) u88 88) u128 128),(R Z273 u8 8)⟩,⟨Z1311,(R Z5158 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2221 43),(R (R Z5653 u29 29) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2869,(R Z6937 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z592 76),Z4298,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u76 Z592 76)⟩,⟨(R u23 Z1581 23),(R (R (R Z5262 u29 29) u93 93) u106 106),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2339 45),(R (R Z5735 u29 29) u93 93),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3074 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z921,(R (R Z4550 u29 29) u93 93),Z921,Z921⟩,⟨Z1850,(R (R Z5371 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z5806 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3324,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R Z7507 u88 88),(R u65 Z115 65)⟩,⟨(R u23 Z1149 23),(R Z5084 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2051,(R (R Z5598 u29 29) u93 93),Z2051,Z2051⟩,⟨Z2777,(R (R Z6628 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z335 72),Z3881,(R Z7663 u88 88),(R u72 Z335 72)⟩,⟨Z1350,(R Z5176 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2239 107),Z5669,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,(R Z6980 u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u45 Z633 45),Z4450,Z7833,(R u45 Z633 45)⟩,⟨Z1625,(R Z5279 u106 106),Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5751 u29 29) u93 93),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3113 45),Z7246,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z984 u87 87),Z4576,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1884,Z5389,Z1884,Z1884⟩,⟨Z2646,Z5830,Z2646,Z2646⟩,⟨Z3415,(R Z7377 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3741,(R (R Z7568 u88 88) u92 92),(R u76 Z175 76)⟩,⟨(R u23 Z1166 23),(R Z5126 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u72 Z2082 72),Z5614,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u23 Z2805 23),(R Z6823 u88 88),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z4152 u78 78),(R Z7693 u92 92),(R (R u72 Z404 72) u88 88)⟩,⟨Z1404,Z5196,Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z5700,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,Z7027,Z2983,Z2983⟩⟩,⟨⟨Z752,Z4500,Z752,Z752⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5302 u106 106),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z5767,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7294 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z1002,Z4636,Z1002,Z1002⟩,⟨Z1943,Z5415,Z1943,Z1943⟩,⟨Z2668,(R Z5853 u106 106),Z2668,Z2668⟩,⟨Z3491,Z7406,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R Z7414 u30 30),(R u1 Z4 1)⟩,⟨Z1008,Z4654,Z1008,Z1008⟩,⟨Z1955,Z5435,Z1955,Z1955⟩,⟨Z2673,(R Z5860 u106 106),Z2673,Z2673⟩⟩,⟨⟨(R u76 Z181 76),Z3761,(R Z7576 u88 88),(R u76 Z181 76)⟩,⟨(R u23 Z1203 23),(R Z5131 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2087,Z5620,Z2087,Z2087⟩,⟨Z2819,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4168 u78 78) u106 106),(R (R Z7711 u64 64) u128 128),(R u65 Z437 65)⟩,⟨(R Z1411 u92 92),Z5206,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2309 45),Z5707,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2994,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z773,(R (R Z4515 u29 29) u93 93),Z773,Z773⟩,⟨Z1746,Z5310,Z1746,Z1746⟩,⟨(R u113 Z2513 113),Z5772,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,(R Z7302 u16 16),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7442,(R u65 Z31 65)⟩,⟨Z1095,Z4710,Z1095,Z1095⟩,⟨Z1989,(R (R Z5462 u29 29) u93 93),Z1989,Z1989⟩,⟨(R u113 Z2714 113),Z6306,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R (R Z7622 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1284,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1284,Z1284⟩,⟨Z2177,(R Z5639 u106 106),Z2177,Z2177⟩,⟨Z2852,(R (R Z6916 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z530 43),Z4240,(R Z7769 u30 30),(R u43 Z530 43)⟩,⟨Z1563,(R (R Z5247 u29 29) u93 93),Z1563,Z1563⟩,⟨(R u109 Z2328 109),(R (R Z5723 u29 29) u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3037 107),(R (R Z7178 u16 16) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4537 u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),Z5360,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z5789,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3255,(R Z7326 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R (R Z7478 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1131,(R Z5069 u78 78),Z1131,Z1131⟩,⟨Z2028,(R (R Z5587 u29 29) u93 93),Z2028,Z2028⟩,⟨Z2763,Z6520,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z289 72),Z3862,(R (R Z7650 u88 88) u92 92),(R u72 Z289 72)⟩,⟨Z1322,(R Z5164 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2226 107),(R (R Z5658 u29 29) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2889 u88 88),(R Z6959 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R Z4328 u29 29) u93 93),(R (R Z7802 u64 64) u128 128),(R (R u76 Z612 76) u92 92)⟩,⟨(R u23 Z1592 23),(R (R Z5267 u29 29) u93 93),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5740 u29 29) u93 93) u106 106),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3080,Z7225,Z3080,Z3080⟩⟩,⟨⟨Z930,Z4558,Z930,Z930⟩,⟨Z1861,(R Z5376 u106 106),Z1861,Z1861⟩,⟨(R u113 Z2602 113),Z5811,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3351,(R (R Z7354 u16 16) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R Z7523 u92 92),(R u65 Z128 65)⟩,⟨(R u23 Z1154 23),(R Z5098 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2060,(R (R Z5603 u29 29) u93 93),Z2060,Z2060⟩,⟨Z2782,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z384 72),Z3886,(R (R (R Z7672 u64 64) u88 88) u128 128),(R u72 Z384 72)⟩,⟨(R Z1355 u92 92),(R Z5183 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2244 43),Z5678,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2960,(R Z6994 u92 92),Z2960,Z2960⟩⟩,⟨⟨(R Z693 u16 16),Z4466,(R (R Z7845 u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5288,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2483,Z5756,Z2483,Z2483⟩,⟨(R u109 Z3139 109),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z990,Z4588,Z990,Z990⟩,⟨Z1889,(R Z5397 u106 106),Z1889,Z1889⟩,⟨Z2653,(R Z5838 u106 106),Z2653,Z2653⟩,⟨Z3454,(R Z7389 u16 16),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R (R Z7422 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1025,(R Z4674 u106 106),Z1025,Z1025⟩,⟨Z1964,(R (R Z5443 u29 29) u93 93),Z1964,Z1964⟩,⟨Z2677,Z5871,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z186 72),Z3765,(R (R Z7587 u64 64) u128 128),(R u72 Z186 72)⟩,⟨(R u23 Z1210 23),(R Z5135 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u72 Z2091 72),Z5625,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2834,(R Z6851 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z459,(R Z4184 u78 78),(R (R Z7737 u30 30) u92 92),Z459⟩,⟨Z1418,Z5218,Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R (R (R Z5711 u29 29) u93 93) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2998 u106 106),(R (R Z7106 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R (R Z4522 u29 29) u93 93),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z1756,(R (R Z5341 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z5776 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u128 128),(R Z7307 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R Z7448 u92 92),(R u1 Z37 1)⟩,⟨Z1101,Z4730,Z1101,Z1101⟩,⟨Z1993,Z5478,Z1993,Z1993⟩,⟨(R u113 Z2725 113),Z6334,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z264,Z3828,(R (R Z7629 u64 64) u128 128),Z264⟩,⟨(R Z1302 u93 93),(R (R Z5151 u78 78) u106 106),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2212 43),Z5645,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2861 u64 64),(R (R Z6923 u16 16) u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4272 u29 29) u93 93),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5255,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2332 45),(R (R Z5728 u29 29) u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3045 107),Z7189,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4541 u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z5364 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z5794,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R (R Z7488 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1141,(R Z5075 u78 78),Z1141,Z1141⟩,⟨Z2043,Z5591,Z2043,Z2043⟩,⟨Z2770,(R Z6556 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z315,Z3873,(R (R Z7654 u30 30) u88 88),Z315⟩,⟨(R Z1333 u30 30),(R Z5169 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2230 107),(R (R Z5662 u29 29) u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),Z6967,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z4425 u29 29) u93 93),Z7819,(R (R u76 Z616 76) u92 92)⟩,⟨Z1617,(R Z5271 u106 106),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5744 u29 29) u93 93),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7229 u30 30) u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z934,Z4563,Z934,Z934⟩,⟨Z1869,Z5381,Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z5818,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3359,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3718,(R (R (R Z7530 u64 64) u92 92) u128 128),(R (R Z162 u8 8) u12 12)⟩,⟨(R u23 Z1158 23),(R Z5119 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2072 u8 8),(R (R Z5607 u29 29) u93 93),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2786,(R Z6796 u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z392 72),(R Z4142 u78 78),(R Z7678 u88 88),(R u72 Z392 72)⟩,⟨Z1361,(R Z5187 u78 78),Z1361,Z1361⟩,⟨(R u43 Z2250 43),Z5686,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2965,(R Z7002 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4474,(R (R Z7851 u64 64) u128 128),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5292 u106 106),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2490 49),Z5760,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,(R (R Z7271 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z995,Z4610,Z995,Z995⟩,⟨(R u109 Z1918 109),(R Z5407 u106 106),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2661,Z5843,Z2661,Z2661⟩,⟨Z3460,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R Z7426 u88 88),(R u65 Z23 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4686 u106 106),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1972,(R (R Z5454 u29 29) u93 93),Z1972,Z1972⟩,⟨Z2681,Z6044,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R Z7598 u30 30),(R u1 Z200 1)⟩,⟨Z1219,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1219,Z1219⟩,⟨(R u72 Z2095 72),Z5630,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2838 u87 87),(R (R Z6883 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z478,(R (R Z4211 u29 29) u93 93),(R Z7748 u92 92),Z478⟩,⟨Z1426,Z5237,Z1426,Z1426⟩,⟨(R u109 Z2317 109),(R (R Z5715 u29 29) u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3009 43),Z7120,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u72 Z812 72),(R (R (R Z4529 u29 29) u93 93) u106 106),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1778 u106 106),Z5348,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨Z2522,Z5780,Z2522,Z2522⟩,⟨(R Z3210 u128 128),(R Z7312 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7454 u30 30),(R u1 Z41 1)⟩,⟨Z1108,(R Z5061 u78 78),Z1108,Z1108⟩,⟨Z2006,Z5489,Z2006,Z2006⟩,⟨Z2748,(R (R Z6398 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R Z270 u8 8),Z3842,(R Z7635 u88 88),(R Z270 u8 8)⟩,⟨Z1307,(R Z5155 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2217 43),Z5650,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2865 u64 64),(R Z6934 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4290 u106 106),(R Z7782 u30 30),(R u107 Z556 107)⟩,⟨Z1578,(R (R Z5259 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u45 Z2336 45),(R (R (R Z5732 u29 29) u93 93) u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3067,(R Z7193 u30 30),Z3067,Z3067⟩⟩,⟨⟨Z906,(R (R Z4546 u29 29) u93 93),Z906,Z906⟩,⟨Z1843,(R (R Z5368 u29 29) u93 93),Z1843,Z1843⟩,⟨(R u113 Z2554 113),(R Z5802 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3321,(R (R Z7338 u16 16) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R (R Z7503 u30 30) u88 88),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),(R Z5079 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,Z5595,Z2048,Z2048⟩,⟨Z2774,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z330 72),Z3878,(R (R Z7658 u30 30) u88 88),(R u72 Z330 72)⟩,⟨Z1341,(R Z5173 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2236 107),(R Z5666 u106 106),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z625 45),Z4432,Z7827,(R u45 Z625 45)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5275,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2435,(R (R Z5748 u29 29) u93 93),Z2435,Z2435⟩,⟨Z3105,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z970,Z4572,Z970,Z970⟩,⟨Z1879,Z5385,Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R Z5825 u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3378,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3733,(R (R Z7560 u64 64) u128 128),(R (R Z167 u8 8) u12 12)⟩,⟨(R u23 Z1163 23),(R Z5123 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u72 Z2079 72),(R Z5611 u106 106),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u23 Z2797 23),(R (R Z6819 u88 88) u92 92),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u72 Z401 72),(R (R (R Z4147 u29 29) u78 78) u93 93),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u72 Z401 72)⟩,⟨Z1385,(R Z5191 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2276 107),(R Z5696 u106 106),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2973,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z748 u16 16),Z4496,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5299 u106 106),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2505 49),Z5764,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7291 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z999,Z4629,Z999,Z999⟩,⟨(R u109 Z1931 109),Z5411,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,Z5848,Z2665,Z2665⟩,⟨Z3465,(R Z7401 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R Z7432 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4698,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1983,(R (R (R Z5458 u29 29) u93 93) u106 106),Z1983,Z1983⟩,⟨(R u49 Z2692 49),(R (R Z6258 u16 16) u30 30),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R Z1276 u29 29),(R (R (R Z5143 u29 29) u78 78) u93 93),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5635,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2843,Z6906,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z499 76),Z4220,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u76 Z499 76)⟩,⟨(R Z1437 u12 12),Z5242,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2324 109),(R (R (R Z5719 u29 29) u93 93) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3028 107),Z7146,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z4533 u29 29) u93 93),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1782 u106 106),(R (R Z5352 u29 29) u93 93),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2526 49),Z5784,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),(R Z7321 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1127,(R Z5065 u78 78),Z1127,Z1127⟩,⟨Z2020,Z5499,Z2020,Z2020⟩,⟨Z2756,(R (R Z6456 u88 88) u92 92),Z2756,Z2756⟩⟩,⟨⟨(R u72 Z276 72),Z3858,(R (R Z7644 u88 88) u92 92),(R u72 Z276 72)⟩,⟨Z1315,(R (R Z5159 u78 78) u106 106),Z1315,Z1315⟩,⟨(R u43 Z2222 43),(R (R Z5654 u29 29) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,Z6942,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z593 76),Z4300,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u76 Z593 76)⟩,⟨Z1582,(R (R Z5263 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u109 Z2357 109),(R (R Z5736 u29 29) u93 93),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3075 u64 64),(R Z7215 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z922,(R (R Z4551 u29 29) u93 93),Z922,Z922⟩,⟨Z1853,(R (R Z5372 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z5807,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R (R Z7343 u16 16) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3694,(R Z7508 u88 88),(R u65 Z116 65)⟩,⟨(R u23 Z1150 23),(R Z5085 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2052,(R (R Z5599 u29 29) u93 93),Z2052,Z2052⟩,⟨Z2778,(R (R Z6672 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z352 u87 87),Z3882,(R Z7665 u88 88),(R Z352 u87 87)⟩,⟨Z1351,(R Z5177 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2240 107),Z5670,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2950,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u109 Z657 109),Z4451,(R (R Z7839 u64 64) u128 128),(R u109 Z657 109)⟩,⟨Z1630,Z5280,Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5752 u29 29) u93 93),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3117 45),(R (R Z7247 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z985 u87 87),Z4580,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1885,Z5392,Z1885,Z1885⟩,⟨Z2647,Z5832,Z2647,Z2647⟩,⟨Z3417,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3756,(R (R Z7569 u30 30) u88 88),(R u76 Z176 76)⟩,⟨(R u23 Z1167 23),(R (R (R Z5127 u29 29) u78 78) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2083,Z5615,Z2083,Z2083⟩,⟨(R u23 Z2807 23),(R Z6824 u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z4156 u78 78),(R Z7695 u92 92),(R (R u72 Z405 72) u88 88)⟩,⟨(R Z1407 u92 92),(R (R Z5197 u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2300 45),Z5701,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,(R (R Z7030 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z753,Z4506,Z753,Z753⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5306,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5768 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3189,(R (R Z7295 u16 16) u88 88),Z3189,Z3189⟩⟩,⟨⟨Z1003,Z4638,Z1003,Z1003⟩,⟨Z1947,Z5416,Z1947,Z1947⟩,⟨Z2669,(R Z5856 u106 106),Z2669,Z2669⟩,⟨Z3495,(R (R Z7410 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7415,(R u1 Z8 1)⟩,⟨Z1009,Z4662,Z1009,Z1009⟩,⟨Z1956,(R Z5437 u106 106),Z1956,Z1956⟩,⟨Z2674,Z5863,Z2674,Z2674⟩⟩,⟨⟨(R u76 Z182 76),Z3762,(R (R (R Z7577 u64 64) u88 88) u128 128),(R u76 Z182 76)⟩,⟨(R u23 Z1205 23),(R (R Z5132 u78 78) u106 106),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u72 Z2088 72),Z5622,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2821,(R Z6848 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z440 65),(R Z4172 u78 78),(R (R Z7729 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1414,Z5207,Z1414,Z1414⟩,⟨(R u45 Z2310 45),(R (R Z5708 u29 29) u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2995 u106 106),Z7087,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z774,(R (R Z4516 u29 29) u93 93),Z774,Z774⟩,⟨Z1749,Z5312,Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z5773,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3203,(R Z7303 u16 16),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R (R Z7443 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1096,Z4712,Z1096,Z1096⟩,⟨Z1990,(R (R Z5463 u29 29) u93 93),Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R Z6310 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,Z7625,(R u65 Z239 65)⟩,⟨Z1290,(R Z5148 u78 78),Z1290,Z1290⟩,⟨Z2178,(R Z5641 u106 106),Z2178,Z2178⟩,⟨Z2853,(R Z6917 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z531 43),Z4250,(R Z7770 u30 30),(R u43 Z531 43)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5248,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2329,(R (R Z5724 u29 29) u93 93),Z2329,Z2329⟩,⟨(R u107 Z3041 107),(R (R Z7179 u16 16) u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4538 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z5361,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z5791,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3258 u128 128),(R Z7327 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R (R Z7482 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1138,(R Z5070 u78 78),Z1138,Z1138⟩,⟨Z2032,Z5588,Z2032,Z2032⟩,⟨Z2764,(R (R Z6532 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z298 u78 78),Z3863,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R Z298 u78 78)⟩,⟨Z1323,(R Z5165 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2227 107),(R (R Z5659 u29 29) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6960,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z613 76),Z4340,(R (R Z7807 u64 64) u128 128),(R u76 Z613 76)⟩,⟨Z1604,Z5268,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5741 u29 29) u93 93) u106 106),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3092,(R (R Z7226 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z931,Z4560,Z931,Z931⟩,⟨Z1862,Z5377,Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z5812,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3352,(R (R Z7357 u16 16) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R Z7525 u92 92),(R u65 Z130 65)⟩,⟨(R u23 Z1155 23),(R Z5115 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2061,(R (R Z5604 u29 29) u93 93),Z2061,Z2061⟩,⟨Z2783,(R Z6784 u30 30),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z386 72),(R Z4122 u78 78),(R Z7673 u88 88),(R u72 Z386 72)⟩,⟨(R Z1357 u92 92),(R Z5184 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2245 43),Z5679,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2961,(R Z6995 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4468,(R (R Z7847 u64 64) u128 128),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5289,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2484 u128 128),Z5757,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3143 109),(R Z7261 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z991,Z4601,Z991,Z991⟩,⟨Z1890,Z5398,Z1890,Z1890⟩,⟨Z2654,(R Z5839 u106 106),Z2654,Z2654⟩,⟨Z3455,(R Z7390 u16 16),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R Z7423 u88 88),(R u65 Z20 65)⟩,⟨Z1031,(R Z4675 u106 106),Z1031,Z1031⟩,⟨Z1965,Z5447,Z1965,Z1965⟩,⟨Z2678,Z5872,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z187 76),Z3769,(R Z7593 u92 92),(R u76 Z187 76)⟩,⟨Z1212,(R Z5136 u78 78),Z1212,Z1212⟩,⟨Z2092,(R Z5626 u106 106),Z2092,Z2092⟩,⟨(R Z2835 u87 87),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z466,(R Z4188 u78 78),(R (R Z7739 u30 30) u92 92),Z466⟩,⟨Z1420,Z5219,Z1420,Z1420⟩,⟨(R u109 Z2314 109),(R (R Z5712 u29 29) u93 93),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,(R (R Z7109 u30 30) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4524 u29 29) u93 93),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1769,Z5342,Z1769,Z1769⟩,⟨(R u113 Z2518 113),(R Z5777 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u128 128),(R (R Z7308 u16 16) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z7449 u92 92),(R u1 Z38 1)⟩,⟨Z1102,Z4732,Z1102,Z1102⟩,⟨Z1994,Z5481,Z1994,Z1994⟩,⟨(R u113 Z2726 113),Z6336,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z267,Z3829,(R (R Z7632 u64 64) u128 128),Z267⟩,⟨Z1304,(R Z5152 u78 78),Z1304,Z1304⟩,⟨(R u43 Z2213 43),Z5646,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2862 u64 64),(R Z6928 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4274,(R Z7776 u30 30),(R u107 (R u76 Z548 76) 107)⟩,⟨(R Z1571 u78 78),Z5256,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2333 45),(R (R Z5729 u29 29) u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3047,(R Z7190 u88 88),Z3047,Z3047⟩⟩,⟨⟨Z883,(R (R Z4542 u29 29) u93 93),Z883,Z883⟩,⟨Z1833,(R (R Z5365 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z5796 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3263,(R (R Z7332 u16 16) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R (R Z7500 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R Z5076 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2044,(R Z5592 u106 106),Z2044,Z2044⟩,⟨Z2771,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u23 Z317 23),Z3874,(R (R Z7655 u30 30) u88 88),(R u23 Z317 23)⟩,⟨Z1338,(R Z5170 u78 78),Z1338,Z1338⟩,⟨(R u107 Z2232 107),Z5663,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),Z6969,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R (R Z4426 u29 29) u93 93),(R (R Z7822 u64 64) u128 128),(R (R u76 Z617 76) u92 92)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5272,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5745 u29 29) u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3102 u92 92),(R Z7230 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z936,(R Z4566 u106 106),Z936,Z936⟩,⟨Z1875,Z5382,Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z5819,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3372,(R (R Z7362 u16 16) u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z164 u8 8)⟩,⟨(R u23 Z1160 23),(R Z5120 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2076,Z5608,Z2076,Z2076⟩,⟨Z2787,Z6798,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z394 72),(R Z4144 u78 78),(R Z7680 u88 88),(R u72 Z394 72)⟩,⟨Z1362,(R Z5188 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2273 107),Z5688,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2968,(R Z7004 u30 30),Z2968,Z2968⟩⟩,⟨⟨Z724,Z4476,(R (R Z7852 u64 64) u128 128),Z724⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5293,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2492 49),Z5761,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3163,(R (R Z7282 u64 64) u128 128),Z3163,Z3163⟩⟩,⟨⟨Z996,Z4614,Z996,Z996⟩,⟨(R u109 Z1924 109),Z5408,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,Z5844,Z2662,Z2662⟩,⟨Z3462,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R Z7428 u88 88),(R u65 Z24 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4688 u106 106),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1979,(R (R Z5455 u29 29) u93 93),Z1979,Z1979⟩,⟨(R u49 Z2682 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,(R Z7599 u30 30),(R u1 Z201 1)⟩,⟨(R Z1227 u8 8),(R (R (R Z5140 u29 29) u78 78) u93 93),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2096,Z5631,Z2096,Z2096⟩,⟨(R Z2839 u87 87),Z6902,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4212 u29 29) u93 93),(R Z7750 u92 92),(R Z480 u12 12)⟩,⟨Z1428,Z5238,Z1428,Z1428⟩,⟨(R u109 Z2319 109),(R (R Z5716 u29 29) u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3011 43),(R Z7129 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z813,(R (R (R Z4530 u29 29) u93 93) u106 106),Z813,Z813⟩,⟨(R Z1779 u106 106),Z5349,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u49 Z2523 49),Z5781,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R Z7315 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7455 u30 30),(R u1 Z42 1)⟩,⟨Z1111,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1111,Z1111⟩,⟨Z2008,Z5491,Z2008,Z2008⟩,⟨Z2749,(R (R Z6446 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R Z271 u8 8),Z3847,(R Z7639 u88 88),(R Z271 u8 8)⟩,⟨Z1309,(R Z5156 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2218 43),Z5651,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2866 u64 64),Z6935,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4292 u106 106),(R Z7783 u30 30),(R u107 Z557 107)⟩,⟨Z1579,(R (R Z5260 u29 29) u93 93),Z1579,Z1579⟩,⟨(R u45 Z2337 45),(R (R Z5733 u29 29) u93 93),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3068,Z7198,Z3068,Z3068⟩⟩,⟨⟨Z907,(R (R Z4548 u29 29) u93 93),Z907,Z907⟩,⟨Z1847,(R (R Z5369 u29 29) u93 93),Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z5803 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3322,(R (R Z7339 u16 16) u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R Z7504 u88 88),(R u1 Z91 1)⟩,⟨Z1146,(R Z5080 u78 78),Z1146,Z1146⟩,⟨Z2049,Z5596,Z2049,Z2049⟩,⟨Z2775,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z331 72),Z3879,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u72 Z331 72)⟩,⟨Z1342,(R Z5174 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2237 107),Z5667,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R (R Z6973 u30 30) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z627 45),(R Z4448 u106 106),(R (R Z7829 u64 64) u128 128),(R u45 Z627 45)⟩,⟨(R Z1623 u87 87),Z5276,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2456 u64 64),(R (R Z5749 u29 29) u93 93),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3108 45),(R Z7238 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z971,Z4573,Z971,Z971⟩,⟨Z1880,Z5386,Z1880,Z1880⟩,⟨Z2628,Z5828,Z2628,Z2628⟩,⟨Z3380,(R Z7374 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3735,(R (R Z7563 u64 64) u128 128),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u23 Z1164 23),(R Z5124 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2080,Z5612,Z2080,Z2080⟩,⟨Z2801,(R (R Z6820 u30 30) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R (R Z7686 u64 64) u88 88) u128 128),(R (R u72 Z402 72) u88 88)⟩,⟨Z1397,(R Z5192 u78 78),Z1397,Z1397⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5697 u106 106),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2976,(R (R Z7021 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z749 u16 16),Z4497,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5300 u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z5765,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7292 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z1000,Z4631,Z1000,Z1000⟩,⟨(R u109 Z1936 109),Z5412,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2666,Z5850,Z2666,Z2666⟩,⟨Z3467,Z7403,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R (R (R Z7433 u64 64) u88 88) u128 128),(R u65 Z28 65)⟩,⟨(R Z1091 u87 87),Z4700,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1985,(R (R Z5459 u29 29) u93 93),Z1985,Z1985⟩,⟨(R u113 Z2708 113),(R (R Z6260 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,Z7608,(R u65 Z227 65)⟩,⟨Z1278,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5636,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2844,(R Z6907 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4230 u106 106),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z510 u78 78) u106 106)⟩,⟨Z1556,Z5243,Z1556,Z1556⟩,⟨(R u109 Z2325 109),(R (R Z5720 u29 29) u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3031 107),(R Z7173 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z4534 u29 29) u93 93),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1784,Z5353,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z5785,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3236 u64 64),(R (R Z7322 u16 16) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z7464,(R u65 Z62 65)⟩,⟨Z1128,(R Z5066 u78 78),Z1128,Z1128⟩,⟨Z2021,Z5500,Z2021,Z2021⟩,⟨Z2757,(R Z6476 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z277 72),Z3859,(R (R Z7646 u88 88) u92 92),(R u72 Z277 72)⟩,⟨Z1316,(R Z5161 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2223 43),(R (R Z5655 u29 29) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,Z6944,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z602 76),Z4302,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u76 Z602 76)⟩,⟨(R u23 Z1589 23),(R (R Z5264 u29 29) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2358 109),(R (R Z5737 u29 29) u93 93),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3076,Z7216,Z3076,Z3076⟩⟩,⟨⟨Z923,(R (R Z4552 u29 29) u93 93),Z923,Z923⟩,⟨Z1856,Z5373,Z1856,Z1856⟩,⟨Z2574,Z5808,Z2574,Z2574⟩,⟨Z3326,(R (R Z7344 u16 16) u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R Z7509 u88 88),(R u65 Z117 65)⟩,⟨(R u23 Z1151 23),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2054,(R (R Z5600 u29 29) u93 93),Z2054,Z2054⟩,⟨Z2779,(R (R Z6712 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z380 72),Z3883,(R (R (R Z7666 u64 64) u88 88) u128 128),(R u72 Z380 72)⟩,⟨Z1352,(R (R Z5179 u78 78) u106 106),Z1352,Z1352⟩,⟨(R u107 Z2241 107),Z5671,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2952,Z6988,Z2952,Z2952⟩⟩,⟨⟨(R u109 Z659 109),Z4452,(R (R Z7841 u64 64) u128 128),(R u109 Z659 109)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5281,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5753,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3119 45),(R (R Z7248 u30 30) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z986,Z4582,Z986,Z986⟩,⟨Z1886,Z5393,Z1886,Z1886⟩,⟨Z2648,Z5833,Z2648,Z2648⟩,⟨Z3418,(R Z7383 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3758,(R Z7570 u88 88),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u23 Z1168 23),(R Z5128 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u72 Z2084 72),Z5616,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2815,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z408 1),(R Z4158 u78 78),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u1 Z408 1)⟩,⟨(R Z1408 u92 92),Z5198,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2301 45),Z5703,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2987,(R (R Z7033 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z758,Z4508,Z758,Z758⟩,⟨Z1731,Z5307,Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z5769,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3191,(R Z7296 u16 16),Z3191,Z3191⟩⟩,⟨⟨Z1004,Z4642,Z1004,Z1004⟩,⟨Z1949,Z5417,Z1949,Z1949⟩,⟨Z2670,(R Z5857 u106 106),Z2670,Z2670⟩,⟨Z3496,(R Z7411 u88 88),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7419,(R u1 Z9 1)⟩,⟨Z1018,Z4666,Z1018,Z1018⟩,⟨Z1959,Z5438,Z1959,Z1959⟩,⟨Z2675,Z5864,Z2675,Z2675⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3763,Z7584,(R u76 (R u72 Z184 72) 76)⟩,⟨(R u23 Z1206 23),(R Z5133 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2089,Z5623,Z2089,Z2089⟩,⟨Z2827,(R Z6849 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z449 65),(R Z4176 u78 78),(R (R Z7732 u64 64) u128 128),(R u65 Z449 65)⟩,⟨Z1415,(R (R Z5211 u29 29) u93 93),Z1415,Z1415⟩,⟨(R u45 Z2311 45),(R (R Z5709 u29 29) u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2996 u106 106),(R (R Z7094 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z775,(R (R Z4518 u29 29) u93 93),Z775,Z775⟩,⟨Z1754,(R (R Z5316 u29 29) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z5774 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3204,(R Z7305 u16 16),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R (R Z7444 u30 30) u92 92),(R u65 Z34 65)⟩,⟨Z1098,Z4720,Z1098,Z1098⟩,⟨Z1991,Z5476,Z1991,Z1991⟩,⟨(R u113 Z2719 113),(R Z6312 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3823,(R (R Z7626 u64 64) u128 128),Z247⟩,⟨Z1296,(R Z5149 u78 78),Z1296,Z1296⟩,⟨Z2180,(R Z5642 u106 106),Z2180,Z2180⟩,⟨Z2856,(R Z6919 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4252,(R Z7771 u30 30),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5250,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z5726 u29 29) u93 93) u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3042 107),(R Z7186 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4539 u29 29) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),Z5362,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z5792,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u128 128),(R Z7328 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,Z7484,(R u65 Z67 65)⟩,⟨Z1139,(R Z5071 u78 78),Z1139,Z1139⟩,⟨Z2034,Z5589,Z2034,Z2034⟩,⟨Z2768,(R Z6550 u92 92),Z2768,Z2768⟩⟩,⟨⟨Z300,Z3866,(R (R Z7652 u30 30) u88 88),Z300⟩,⟨Z1327,(R Z5167 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2228 107),(R (R Z5660 u29 29) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6961 u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4350,(R (R Z7817 u64 64) u128 128),(R (R u76 Z614 76) u92 92)⟩,⟨Z1605,Z5269,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z5742 u29 29) u93 93) u106 106),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3099 u128 128),(R Z7227 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z932,Z4561,Z932,Z932⟩,⟨Z1863,Z5378,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z5814,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3353,(R (R Z7358 u16 16) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3715,(R Z7526 u92 92),Z139⟩,⟨(R u23 Z1156 23),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2063,(R (R Z5605 u29 29) u93 93),Z2063,Z2063⟩,⟨Z2784,(R (R Z6792 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z388 72),(R Z4124 u78 78),(R Z7675 u88 88),(R u72 Z388 72)⟩,⟨(R Z1359 u92 92),(R Z5185 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2247 43),Z5683,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2962,(R Z6997 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4470 u29 29) u93 93),(R (R Z7848 u64 64) u128 128),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5290,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2485 u128 128),Z5758,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3145 109),(R Z7263 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z993,Z4603,Z993,Z993⟩,⟨(R u45 Z1892 45),(R Z5403 u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R Z5841 u106 106),Z2659,Z2659⟩,⟨Z3456,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R (R Z7424 u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4676 u106 106),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1967,Z5452,Z1967,Z1967⟩,⟨Z2679,(R Z5994 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z194,Z3771,(R (R (R Z7596 u64 64) u92 92) u128 128),Z194⟩,⟨Z1214,(R Z5137 u78 78),Z1214,Z1214⟩,⟨(R u72 Z2093 72),Z5627,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2836 u87 87),Z6863,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z476,(R (R Z4209 u29 29) u93 93),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z476⟩,⟨Z1422,Z5235,Z1422,Z1422⟩,⟨(R u109 Z2315 109),(R (R Z5713 u29 29) u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3005 43),(R Z7112 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4526 u29 29) u93 93),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1770,(R Z5346 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z5778 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u128 128),(R (R Z7310 u16 16) u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z7451 u92 92),(R u1 Z39 1)⟩,⟨Z1105,(R Z5057 u78 78),Z1105,Z1105⟩,⟨Z1995,Z5483,Z1995,Z1995⟩,⟨Z2731,Z6342,Z2731,Z2731⟩⟩,⟨⟨(R Z268 u8 8),Z3830,(R (R Z7633 u88 88) u92 92),(R Z268 u8 8)⟩,⟨(R Z1305 u93 93),(R Z5153 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2214 43),Z5647,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2863,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R u107 Z551 107),Z4276,(R Z7777 u30 30),(R u107 Z551 107)⟩,⟨Z1572,Z5257,Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R (R Z5730 u29 29) u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,Z7191,Z3052,Z3052⟩⟩,⟨⟨Z894,(R (R Z4543 u29 29) u93 93),Z894,Z894⟩,⟨Z1837,(R (R Z5366 u29 29) u93 93),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z5797,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R Z7501 u88 88),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5077 u29 29) u78 78) u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2046,Z5593,Z2046,Z2046⟩,⟨Z2772,(R Z6574 u30 30),Z2772,Z2772⟩⟩,⟨⟨(R u23 Z320 23),Z3875,(R (R Z7656 u30 30) u88 88),(R u23 Z320 23)⟩,⟨Z1339,(R Z5171 u78 78),Z1339,Z1339⟩,⟨(R u107 Z2233 107),Z5664,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,(R (R Z4427 u29 29) u93 93),Z7823,Z618⟩,⟨(R (R Z1620 u87 87) u93 93),Z5273,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5746 u29 29) u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7234 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u23 Z941 23),(R Z4568 u106 106),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1876,Z5383,Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z5820,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3373,(R (R Z7366 u16 16) u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3721,(R (R Z7545 u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R u23 Z1161 23),(R (R Z5121 u78 78) u106 106),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2077,Z5609,Z2077,Z2077⟩,⟨Z2795,Z6801,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z397 72),(R (R (R Z4145 u29 29) u78 78) u93 93),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u72 Z397 72)⟩,⟨Z1383,(R Z5189 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2274 107),Z5691,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2970,(R Z7005 u30 30),Z2970,Z2970⟩⟩,⟨⟨(R Z746 u16 16),Z4484,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5294,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2495 49),(R Z5762 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3179 u64 64),Z7288,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z997,Z4616,Z997,Z997⟩,⟨(R u109 Z1925 109),Z5409,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2663,Z5845,Z2663,Z2663⟩,⟨Z3463,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7429 u88 88),(R u65 Z25 65)⟩,⟨Z1078,(R Z4692 u106 106),Z1078,Z1078⟩,⟨Z1981,(R (R Z5456 u29 29) u93 93),Z1981,Z1981⟩,⟨(R u49 Z2687 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R Z7601 u30 30),(R u65 Z221 65)⟩,⟨Z1254,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5632 u106 106),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,Z6904,Z2840,Z2840⟩⟩,⟨⟨(R Z483 u12 12),Z4214,(R (R (R Z7753 u64 64) u92 92) u128 128),(R Z483 u12 12)⟩,⟨Z1431,Z5239,Z1431,Z1431⟩,⟨(R u109 Z2322 109),(R (R Z5717 u29 29) u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3016 43),(R Z7137 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),(R (R (R Z4531 u29 29) u93 93) u106 106),(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1780,Z5350,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z5782,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7457 u30 30),(R u1 Z43 1)⟩,⟨Z1114,(R Z5063 u78 78),Z1114,Z1114⟩,⟨Z2017,(R Z5494 u106 106),Z2017,Z2017⟩,⟨Z2750,(R (R Z6448 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z272,Z3848,(R Z7641 u88 88),Z272⟩,⟨Z1310,(R Z5157 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2219 43),Z5652,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2867,(R Z6936 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z558 107),Z4294,(R Z7784 u30 30),(R u107 Z558 107)⟩,⟨(R u23 Z1580 23),(R (R Z5261 u29 29) u93 93),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2338 45),(R (R Z5734 u29 29) u93 93),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3073 u64 64),Z7200,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z920,(R (R Z4549 u29 29) u93 93),Z920,Z920⟩,⟨Z1849,(R (R Z5370 u29 29) u93 93),Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z5805 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3323,(R (R Z7340 u16 16) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,(R Z7506 u88 88),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),(R Z5083 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2050,Z5597,Z2050,Z2050⟩,⟨Z2776,(R (R Z6626 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z333 72),Z3880,(R Z7661 u88 88),(R u72 Z333 72)⟩,⟨Z1343,(R Z5175 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2238 107),Z5668,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R Z6978 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z631 45),Z4449,(R (R Z7832 u64 64) u128 128),(R u45 Z631 45)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5278,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2457 u16 16),(R (R Z5750 u29 29) u93 93),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3111 45),Z7244,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z983 u87 87),Z4575,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1882,Z5388,Z1882,Z1882⟩,⟨Z2645,Z5829,Z2645,Z2645⟩,⟨Z3412,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3737,(R Z7567 u88 88),(R u72 Z173 72)⟩,⟨(R u23 Z1165 23),(R Z5125 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2081,Z5613,Z2081,Z2081⟩,⟨Z2804,(R Z6822 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4150 u78 78),(R (R (R Z7687 u64 64) u88 88) u128 128),(R (R u72 Z403 72) u88 88)⟩,⟨Z1403,Z5195,Z1403,Z1403⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5698,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2979,(R (R Z7026 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z750,Z4499,Z750,Z750⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5301 u106 106),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z5766,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3183 u30 30),(R Z7293 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z1001,Z4632,Z1001,Z1001⟩,⟨Z1939,Z5413,Z1939,Z1939⟩,⟨Z2667,Z5852,Z2667,Z2667⟩,⟨Z3489,Z7405,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3582,(R Z7434 u92 92),(R u65 Z29 65)⟩,⟨(R Z1093 u93 93),Z4704,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1986,(R (R Z5460 u29 29) u93 93),Z1986,Z1986⟩,⟨(R u113 Z2712 113),(R Z6302 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3811,(R (R Z7611 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R Z1279 u29 29),(R (R (R Z5145 u29 29) u78 78) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2175,Z5637,Z2175,Z2175⟩,⟨Z2847,Z6913,Z2847,Z2847⟩⟩,⟨⟨Z512,(R Z4232 u106 106),(R (R (R Z7765 u64 64) u92 92) u128 128),Z512⟩,⟨Z1558,Z5244,Z1558,Z1558⟩,⟨(R u109 Z2326 109),(R (R Z5721 u29 29) u93 93),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3033 107),(R Z7175 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4535 u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5357 u106 106),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z5786,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3237,(R (R Z7323 u16 16) u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R (R Z7467 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1129,(R (R Z5067 u78 78) u106 106),Z1129,Z1129⟩,⟨Z2022,Z5503,Z2022,Z2022⟩,⟨Z2759,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u72 Z285 72),Z3860,(R (R Z7647 u88 88) u92 92),(R u72 Z285 72)⟩,⟨Z1317,(R Z5162 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2224 43),(R (R Z5656 u29 29) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2887 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u76 Z604 76),Z4318,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u76 Z604 76)⟩,⟨(R u23 Z1590 23),(R (R Z5265 u29 29) u93 93),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2363 109),(R (R (R Z5738 u29 29) u93 93) u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3077 u64 64),(R Z7217 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z924,Z4554,Z924,Z924⟩,⟨Z1858,Z5374,Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z5809,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3328,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R (R (R Z7511 u64 64) u88 88) u128 128),(R u65 Z126 65)⟩,⟨(R u23 Z1152 23),(R Z5093 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2055,(R (R Z5601 u29 29) u93 93),Z2055,Z2055⟩,⟨Z2780,(R Z6766 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z381 72),Z3884,(R Z7667 u88 88),(R u72 Z381 72)⟩,⟨Z1353,(R (R Z5180 u78 78) u106 106),Z1353,Z1353⟩,⟨Z2242,(R Z5674 u106 106),Z2242,Z2242⟩,⟨Z2958,(R (R Z6991 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4460,(R (R Z7842 u64 64) u128 128),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5283,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2479,Z5754,Z2479,Z2479⟩,⟨(R u109 Z3134 109),(R Z7253 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z988 u87 87),Z4584,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1887,Z5395,Z1887,Z1887⟩,⟨Z2650,Z5835,Z2650,Z2650⟩,⟨Z3451,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3759,(R Z7572 u88 88),(R u72 Z179 72)⟩,⟨(R u23 Z1173 23),(R Z5129 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u72 Z2085 72),Z5618,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2816,(R Z6840 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z414 1),(R Z4160 u78 78),(R Z7701 u30 30),(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),(R Z5202 u106 106),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2306 45),Z5704,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2990,(R (R Z7036 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z767,(R (R Z4513 u29 29) u93 93),Z767,Z767⟩,⟨Z1742,Z5308,Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z5770,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3193,(R (R Z7297 u16 16) u92 92),Z3193,Z3193⟩⟩,⟨⟨Z1006,Z4644,Z1006,Z1006⟩,⟨Z1950,(R (R Z5432 u29 29) u93 93),Z1950,Z1950⟩,⟨Z2671,(R Z5858 u106 106),Z2671,Z2671⟩,⟨Z3498,Z7412,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38017 ok38017)
