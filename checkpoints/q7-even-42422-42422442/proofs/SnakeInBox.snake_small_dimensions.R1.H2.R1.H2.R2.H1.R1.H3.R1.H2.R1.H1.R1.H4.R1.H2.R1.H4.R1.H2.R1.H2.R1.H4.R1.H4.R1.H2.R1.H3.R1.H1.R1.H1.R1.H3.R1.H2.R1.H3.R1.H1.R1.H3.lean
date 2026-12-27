import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30416 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100065222246416) (lf 90117) (lf 90117)) (node (lf 31339370061833) (lf 9371900851529957670964) (lf 31339370061833) (lf 31339370061833)) (node (lf 15638012101) (lf 1062977066146562152) (lf 15638012101) (lf 15638012101)) (lf 16846332147)) (node (node (lf 13624500363) (lf 954846689523728408) (lf 13624500363) (lf 13624500363)) (node (lf 4362477585) (lf 6494001586253917896712) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 8781505954281794551846) (lf 6510223433) (lf 6510223433)) (lf 139104597410012)) (node (node (lf 97317584773261) (lf 138550008840236) (lf 97317584773261) (lf 97317584773261)) (node (lf 101167352135846) (lf 8560081960708442816524) (lf 101167352135846) (lf 101167352135846)) (node (lf 1810525) (lf 9003074054247129382960) (lf 1810525) (lf 1810525)) (lf 3424585)) (node (node (lf 105014166282383) (lf 6715389548831227346974) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 9002803822876323872788) (lf 69823350956063) (lf 69823350956063)) (lf 1117020816129425608) (lf 878288798956634136))) (node (node (node (lf 1335443) (lf 9371657637358869921808) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 8265069192104676802624) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 6789167521225479897124) (lf 59928820162629) (lf 59928820162629)) (lf 139104933028069)) (node (node (lf 7527046280383705464964) (lf 8264961083723387158552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 8560117987306438590472) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 8781451913285289263146) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3514795)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 129751768203276) (lf 66524816023605) (lf 66524816023605)) (node (lf 778271) (lf 134152767569976) (lf 778271) (lf 778271)) (lf 3424599)) (node (node (lf 864779649745617040) (lf 9150512888952648220702) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 139650863194270) (lf 828752502127525924) (lf 139650863194270) (lf 139650863194270)) (lf 8389501029) (lf 12215148598))) (node (node (node (lf 13221666949) (lf 8265042144118633463824) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 6493884492663606050824) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 97867541135396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 66528440295481)) (node (node (lf 113809185431687) (lf 98966650126366) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412501) (lf 720654015100207116) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 8707908131370195288106) (lf 581655) (lf 581655)) (lf 3490073)) (node (node (lf 954862087049461892) (lf 123158724870216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614280857) (lf 8781451897892126474254) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892515) (lf 8781713142954398154832) (lf 1892515) (lf 1892515)) (lf 3408241)) (node (node (lf 88255274414894044026257412) (lf 954873077803057192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115221553312) (lf 936842191719497770) (lf 106115221553312) (lf 106115221553312)) (lf 1067481769849749676) (lf 16913031292))) (node (node (node (lf 684626317392527492) (lf 123155503644696) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2886000655) (lf 738678308946083848) (lf 2886000655) (lf 2886000655)) (node (lf 130855776895118) (lf 134151425392676) (lf 130855776895118) (lf 130855776895118)) (lf 17114833147)) (node (node (lf 10035389073414974177288) (lf 13690830888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 828761849185206420) (lf 7010501415318493364236) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1007709) (lf 8560145030894435418160) (lf 1007709) (lf 1007709)) (lf 3522863)) (node (node (lf 12416458905) (lf 136353669906516) (lf 12416458905) (lf 12416458905)) (node (lf 1024065) (lf 1044923084413141012) (lf 1024065) (lf 1024065)) (lf 16443613413) (lf 3187075)) (node (node (lf 26940786663461) (lf 7822239241346715402292) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 1044932980823097394) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976937) (lf 1008919579315667022)))) (node (node (node (node (lf 1106053) (lf 113259361976336) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582280) (lf 9372080995515052818484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035209) (lf 1071986464424575084) (lf 128107132035209) (lf 128107132035209)) (lf 2007157)) (node (node (lf 9887652990688889487364) (lf 6715389545532692463640) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 91268592222216) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858317001) (lf 8707800042780114944038) (lf 114912858317001) (lf 114912858317001)) (lf 14093884496544365527102)) (node (node (lf 114909770817673) (lf 109963242962996) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558581) (lf 97865930522636) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 9002839868166017318962) (lf 6241820749) (lf 6241820749)) (lf 3375437)) (node (node (lf 104464343359630) (lf 9150359766565317345310) (lf 104464343359630) (lf 104464343359630)) (node (lf 516127) (lf 9002812830075578630164) (lf 516127) (lf 516127)) (lf 136355080077512) (lf 878301993096364056))) (node (node (node (lf 1409359877) (lf 1143993478645350416) (lf 1409359877) (lf 1409359877)) (node (lf 3288703013) (lf 7822347338732888768584) (lf 3288703013) (lf 3288703013)) (node (lf 100344827939109294114947140) (lf 8707628904894762926116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104664461493)) (node (node (lf 1171471) (lf 7600923333064909127704) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 104462731952136) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 8781478934883053535274) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 46732801155093) (lf 139650191573046) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953443865) (lf 792721504877281294) (lf 35737953443865) (lf 35737953443865)) (node (lf 193520556818524) (lf 9003056047545201262654) (lf 193520556818524) (lf 193520556818524)) (lf 3391835)) (node (node (lf 1008911880453030032) (lf 9372062969021915398174) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362592305) (lf 1098968479770247204) (lf 4362592305) (lf 4362592305)) (lf 7315497005) (lf 13423108168))) (node (node (node (lf 9597689991) (lf 9150539902853831098384) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 720654014831771656) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 9002839860469435924516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13872496543863466164280)) (node (node (lf 711647915559436422) (lf 112160789856286) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 8707529812508821061644) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745097) (lf 130853293113386) (lf 1745097) (lf 1745097)) (lf 3440927)) (node (node (lf 2080563219) (lf 113263388508236) (lf 2080563219) (lf 2080563219)) (node (lf 1116998273120780440) (lf 8781505941087655018510) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990851) (lf 129757942218856) (lf 1990851) (lf 1990851)) (lf 3506545)) (node (node (lf 1026919682631049378) (lf 1144024264971190312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 1098971778305130538) (lf 1613893) (lf 1613893)) (lf 8523735119) (lf 900827138461597726))) (node (node (node (lf 900803498022609030) (lf 711652306692849688) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449403407) (lf 828750301493657608) (lf 7449403407) (lf 7449403407)) (node (lf 5436465229) (lf 6567833615037838524454) (lf 5436465229) (lf 5436465229)) (lf 17114816747)) (node (node (lf 88520417992845) (lf 16643981352) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098979476296204436) (lf 8707601870102859120652) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 679963) (lf 8560172052492199690288) (lf 679963) (lf 679963)) (lf 3506487)) (node (node (lf 253979) (lf 138553498501216) (lf 253979) (lf 253979)) (node (lf 8389140533) (lf 10738630676) (lf 8389140533) (lf 8389140533)) (lf 16443547813) (lf 3359103)) (node (node (lf 31339370061863) (lf 7600959377255090946100) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120453641) (lf 855785095008075832) (lf 44535120453641) (lf 44535120453641)) (lf 7449944113) (lf 5829855753602429288464)))) (node (node (node (node (lf 1597573) (lf 138548129792016) (lf 1597573) (lf 1597573)) (node (lf 128654404575394) (lf 9150539923744552026166) (lf 128654404575394) (lf 128654404575394)) (node (lf 5302231115) (lf 6272640672762163413028) (lf 5302231115) (lf 5302231115)) (lf 68727329169461)) (node (node (lf 112709673787531) (lf 7084360455804573614104) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477609) (lf 93467615510536) (lf 4362477609) (lf 4362477609)) (node (lf 114912858284177) (lf 9003056034351061729318) (lf 114912858284177) (lf 114912858284177)) (lf 17114808558)) (node (node (lf 7674566190327676371080) (lf 123157382692916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558569) (lf 8707745985290935238668) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305037) (lf 130853829984306) (lf 15101305037) (lf 15101305037)) (lf 3457359)) (node (node (lf 123705863954585) (lf 9297969747952281223198) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341879) (lf 104463537258516) (lf 8523341879) (lf 8523341879)) (lf 15906726091) (lf 1008913529116033048))) (node (node (node (lf 4630683653) (lf 9150395787665754980368) (lf 4630683653) (lf 4630683653)) (node (lf 3020201997) (lf 9371900865823608832078) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301381) (lf 7231916400593078714404) (lf 121510062301381) (lf 121510062301381)) (lf 9298276040563618382004)) (node (node (lf 5301739535) (lf 8265096191712208519192) (lf 5301739535) (lf 5301739535)) (node (lf 1089970077883973778) (lf 114358336749576) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544308438262509879316) (lf 104465013653546) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3522833)) (node (node (lf 99516071190675) (lf 116561118134336) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719541) (lf 6493992582353198022670) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 114362363281476) (lf 1892581) (lf 1892581)) (lf 3440993)) (node (node (lf 417827) (lf 1116991671687872552) (lf 417827) (lf 417827)) (node (lf 106115691389089) (lf 828753601639153702) (lf 106115691389089) (lf 106115691389089)) (lf 139104127639725) (lf 14228414548))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907596) (lf 6567680476157833232392) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100948774286038799349235726) (lf 8707800041680603316260) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905641238713)) (node (node (lf 927828394254614662) (lf 136350046027806) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101716973740197) (lf 792721504743063564) (lf 101716973740197) (lf 101716973740197)) (node (lf 2040033) (lf 97868346441776) (lf 2040033) (lf 2040033)) (lf 3178789)) (node (node (lf 31337759285257) (lf 138552156323916) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 114358739402766) (lf 417835) (lf 417835)) (node (lf 7315693637) (lf 134156257230956) (lf 7315693637) (lf 7315693637)) (lf 3252619)) (node (node (lf 1368103) (lf 1144030862041055272) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 855780696961564720) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 140203773485263) (lf 918841537910636588))) (node (node (node (lf 2885787659) (lf 7822131139562495524888) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 1062937482117349384) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 8781442903887011250214) (lf 6510223439) (lf 6510223439)) (lf 8389566557)) (node (node (lf 97316511015049) (lf 100067101294636) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407855654) (lf 6494019602851450667020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 8707800048277673082928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440961)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 8560027921910960783380) (lf 532543) (lf 532543)) (lf 15638257831) (lf 3473791)) (node (node (lf 57728185999399) (lf 9298059832039456702516) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 1098979474886524984) (lf 57729796874249) (lf 57729796874249)) (lf 7315529777) (lf 7600743184681767469072)))) (node (node (node (node (lf 1597575) (lf 6715326490739862650896) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 9371954895824997842998) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 8560036937906308562980) (lf 15772278987) (lf 15772278987)) (lf 139104933028083)) (node (node (lf 112711552868493) (lf 9150395792063801491480) (lf 112711552868493) (lf 112711552868493)) (node (lf 12886352044) (lf 7674638242969750470664) (lf 12886352044) (lf 12886352044)) (node (lf 123709085556881) (lf 7010555475006696325162) (lf 123709085556881) (lf 123709085556881)) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 66524279136297) (lf 8707908114877520871436) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 114361557975096) (lf 16980353229) (lf 16980353229)) (lf 3391829)) (node (node (lf 106113677861009) (lf 9371765731446508404766) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117047) (lf 747687708834709540) (lf 140200686117047) (lf 140200686117047)) (lf 16040943787) (lf 11544059948))) (node (node (node (lf 10000375941) (lf 8265006115321614434320) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 9372062998708729348180) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 9002803831672416895012) (lf 130306960629957) (lf 130306960629957)) (lf 8523817079)) (node (node (lf 81605370651179753903570950) (lf 9371954879332323426328) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3557187621) (lf 127552476479496) (lf 3557187621) (lf 3557187621)) (node (lf 134704470204565) (lf 8560226092389193351210) (lf 134704470204565) (lf 134704470204565)) (lf 3293461)) (node (node (lf 810731505810817156) (lf 139650862661696) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136902151184567) (lf 7010555459613533536270) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 8707908152260916215888) (lf 1876131) (lf 1876131)) (lf 3539297)) (node (node (lf 1466531) (lf 1116992771199516712) (lf 1466531) (lf 1466531)) (node (lf 106115624272048) (lf 792727003643379754) (lf 106115624272048) (lf 106115624272048)) (lf 130307497500845) (lf 16643981347))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288686607) (lf 9002650693891923230728) (lf 3288686607) (lf 3288686607)) (node (lf 130855844045002) (lf 9003056033251550101540) (lf 130855844045002) (lf 130855844045002)) (lf 2056315)) (node (node (lf 44531361898509) (lf 12080021544) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 10738565132) (lf 134702322573461) (lf 134702322573461)) (node (lf 2039961) (lf 8781478938181588418608) (lf 2039961) (lf 2039961)) (lf 3457321)) (node (node (lf 1261038683667202056) (lf 136353267253326) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8254808107) (lf 765699907515662356) (lf 8254808107) (lf 8254808107)) (lf 15906709733) (lf 3449251)) (node (node (lf 100066766635142) (lf 9371765739143089799212) (lf 100066766635142) (lf 100066766635142)) (node (lf 117111747289221) (lf 1071953479075741744) (lf 117111747289221) (lf 117111747289221)) (lf 131407344877774) (lf 954873085252239432))) (node (node (node (lf 11476770955) (lf 810731499300388888) (lf 11476770955) (lf 11476770955)) (node (lf 401453) (lf 8560027915313891016712) (lf 401453) (lf 401453)) (node (lf 5436448841) (lf 8560118003799113007142) (lf 5436448841) (lf 5436448841)) (lf 139105000128748)) (node (node (lf 114910844559503) (lf 113261241024556) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015777091751) (lf 8707628891700623392780) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056395) (lf 8781695110963702595632) (lf 2056395) (lf 2056395)) (lf 3260741)) (node (node (lf 10551960982613777367054) (lf 1008893184392364062) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 8560036929110215540756) (lf 35738356211743) (lf 35738356211743)) (lf 8121032745) (lf 10939924496)) (node (node (lf 57727649128485) (lf 9150512901047276126260) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532530700077006856) (lf 13154648132) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1657385143260282928) (lf 86871082516496))))) (node (node (node (node (node (lf 155653) (lf 105562780467216) (lf 155653) (lf 155653)) (node (lf 57728186064937) (lf 9150593965840568942644) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490495625) (lf 1071984265401319528) (lf 13490495625) (lf 13490495625)) (lf 16443662515)) (node (node (lf 7453250302387237781643) (lf 1116976278524985368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532529) (lf 6789149491433807593480) (lf 532529) (lf 532529)) (node (lf 53331750363153) (lf 104464745218086) (lf 53331750363153) (lf 53331750363153)) (lf 2089087)) (node (node (lf 114909770817677) (lf 139649520484396) (lf 114909770817677) (lf 114909770817677)) (node (lf 104465954168998) (lf 8707655913298387664908) (lf 104465954168998) (lf 104465954168998)) (node (lf 6510321749) (lf 129754184122416) (lf 6510321749) (lf 6510321749)) (lf 3457353)) (node (node (lf 87971601793166) (lf 7379472335485979164702) (lf 87971601793166) (lf 87971601793166)) (node (lf 516151) (lf 96766955749396) (lf 516151) (lf 516151)) (lf 136355080093924) (lf 107212584583192))) (node (node (node (lf 1597587) (lf 819734300642836496) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 8265096213702441074752) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 7010528450110397169700) (lf 44535388872717) (lf 44535388872717)) (lf 139104933028053)) (node (node (lf 918828891648401546) (lf 9150404799263056248856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3691421747) (lf 8781478916191355863048) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 97867943788586) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3547567)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 130851279847436) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843297) (lf 8781587032269226901566) (lf 1843297) (lf 1843297)) (lf 3473751)) (node (node (lf 1008894837821472912) (lf 8265096195010743402526) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139650796011678) (lf 936838893184614436) (lf 139650796011678) (lf 139650796011678)) (lf 7315693645) (lf 13087719478))) (node (node (node (lf 13221798021) (lf 9150485859658302554128) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 8707493781512778776584) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 8560118002699601379364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66528306077753)) (node (node (lf 113810124972175) (lf 100066161770526) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639461) (lf 7674485122781442850828) (lf 3825639461) (lf 3825639461)) (node (lf 974871) (lf 127554758180906) (lf 974871) (lf 974871)) (lf 3522841)) (node (node (lf 954862087250813060) (lf 136352864600136) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 136902151184537) (lf 8707691943194918322190) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990891) (lf 129756331606096) (lf 1990891) (lf 1990891)) (lf 3441009)) (node (node (lf 99517413499013) (lf 1008916274136809512) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 1044928582776586282) (lf 565315) (lf 565315)) (lf 1135037413930401964) (lf 17046986878))) (node (node (node (lf 7379382255801213173892) (lf 136349643374616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449436199) (lf 747685508200841224) (lf 7449436199) (lf 7449436199)) (node (lf 1712209) (lf 6494019617145101828134) (lf 1712209) (lf 1712209)) (lf 16980599027)) (node (node (lf 10035389090457605750796) (lf 13825065000) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098979476296319140) (lf 7231862344203410636812) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 761883) (lf 8781505959779352690736) (lf 761883) (lf 761883)) (lf 3162419)) (node (node (lf 12416393353) (lf 138552693194836) (lf 12416393353) (lf 12416393353)) (node (lf 434221) (lf 1062937482922655764) (lf 434221) (lf 434221)) (lf 15906676933) (lf 3375485)) (node (node (lf 31338833174565) (lf 8264961099116549947444) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 1071954578587369522) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449976913) (lf 1144030866671910996)))) (node (node (node (node (lf 1138821) (lf 116557896908816) (lf 1138821) (lf 1138821)) (node (lf 368683) (lf 9371810780636921724982) (lf 368683) (lf 368683)) (node (lf 15638012041) (lf 15839002732) (lf 15638012041) (lf 15638012041)) (lf 68727597867093)) (node (node (lf 9887797121270329483274) (lf 7527046284777389129752) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4362477613) (lf 7231889363602151653384) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573325) (lf 8781587019075087368230) (lf 123709085573325) (lf 123709085573325)) (lf 14093884494345342271550)) (node (node (lf 114910844559497) (lf 112162266251316) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772813353) (lf 8707691942095406694412) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369941) (lf 101167015591986) (lf 8389369941) (lf 8389369941)) (lf 3391821)) (node (node (lf 104464276209806) (lf 9371720695450234617886) (lf 104464276209806) (lf 104464276209806)) (node (lf 1040447) (lf 97866467393556) (lf 1040447) (lf 1040447)) (lf 7315742763) (lf 878307490654584856))) (node (node (node (lf 4630585349) (lf 6715389541134645952528) (lf 4630585349) (lf 4630585349)) (node (lf 3288702989) (lf 9150539933640156676168) (lf 3288702989) (lf 3288702989)) (node (lf 100344827939109294114947084) (lf 93469494558756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664330421)) (node (node (lf 1140973575) (lf 9150449835259330035736) (lf 1140973575) (lf 1140973575)) (node (lf 819754100241744018) (lf 8707745983091911983112) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 64327135043605) (lf 101166478721066) (lf 64327135043605) (lf 64327135043605)) (lf 3162383)) (node (node (lf 10182836929063844724740) (lf 109964048269376) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023593) (lf 828750301896310798) (lf 66524816023593) (lf 66524816023593)) (node (lf 193520556818512) (lf 127556100358206) (lf 193520556818512) (lf 193520556818512)) (lf 3318163)) (node (node (lf 303139) (lf 1116987273641295912) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 11007164452) (lf 4362543153) (lf 4362543153)) (lf 68726792233005) (lf 13423370312))) (node (node (node (lf 11208302727) (lf 9298275985030361579536) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 6051171642093026263048) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 101166076067876) (lf 1695823) (lf 1695823)) (lf 1693419988264484920)) (node (node (lf 927820697673220230) (lf 113260301500446) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3557072917) (lf 81373255860236) (lf 3557072917) (lf 3557072917)) (node (lf 2040021) (lf 134151828045866) (lf 2040021) (lf 2040021)) (lf 3473695)) (node (node (lf 3691241495) (lf 116561923440716) (lf 3691241495) (lf 3691241495)) (node (lf 1116998273120764056) (lf 9002866869972572291086) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 8929278100447367282850) (lf 130857453863016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178869)) (node (node (lf 1026915284114751620) (lf 1144026463994478632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 11409817642) (lf 46734412161093) (lf 46734412161093)) (lf 1040495) (lf 107214463729704))) (node (node (node (lf 900803498022609028) (lf 6346391613663047041048) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449600015) (lf 855771899257929736) (lf 7449600015) (lf 7449600015)) (node (lf 53331750412361) (lf 6789194543922755797030) (lf 53331750412361) (lf 53331750412361)) (lf 1144052860663513322)) (node (node (lf 97316511015053) (lf 16912449576) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 90169349013516) (lf 1499191) (lf 1499191)) (node (lf 1007691) (lf 8707746005082144538672) (lf 1007691) (lf 1007691)) (lf 3522871)) (node (node (lf 10671579283) (lf 139653010145376) (lf 10671579283) (lf 10671579283)) (node (lf 8389042221) (lf 6493992585651732906004) (lf 8389042221) (lf 8389042221)) (lf 15369543845) (lf 3383707)) (node (node (lf 26940786663433) (lf 7822320306140008218676) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 1044936279357980728) (lf 57729796874309) (lf 57729796874309)) (lf 7449747505) (lf 684626310882066448)))) (node (node (node (node (lf 1138823) (lf 139647641436176) (lf 1138823) (lf 1138823)) (node (lf 1053936882281627786) (lf 9371900852629469298742) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893214411) (lf 6494001601647080685604) (lf 13893214411) (lf 13893214411)) (lf 112434676557187077582389300)) (node (node (lf 112711552835723) (lf 7379508360984463310872) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288670225) (lf 6789194527430081380360) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573265) (lf 127554489745446) (lf 123709085573265) (lf 123709085573265)) (lf 17114808510)) (node (node (lf 7674638247921714299016) (lf 136351522422836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737953558553) (lf 107761535320076) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 104465953177656) (lf 16980386013) (lf 16980386013)) (lf 3490127)) (node (node (lf 106113677910161) (lf 7084369466302363254814) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216672799) (lf 8781695095570539806740) (lf 69823216672799) (lf 69823216672799)) (lf 15906726059) (lf 13087522846))) (node (node (node (lf 9463472261) (lf 9297969740255699828752) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 9371954909019137376334) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323589) (lf 7674638258362913259556) (lf 130306155323589) (lf 130306155323589)) (lf 9150688575524852891828)) (node (node (lf 2080497675) (lf 9150539907251877609496) (lf 2080497675) (lf 2080497675)) (node (lf 1089971177395601554) (lf 8707908112678497615880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443416773) (lf 7674728333653995716650) (lf 16443416773) (lf 16443416773)) (lf 3178773)) (node (node (lf 117110136283283) (lf 123158187999296) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974297) (lf 90169483231246) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925349) (lf 127556503011396) (lf 1925349) (lf 1925349)) (lf 3473761)) (node (node (lf 1351843) (lf 864791188308672552) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 1044926383753330726) (lf 106115691323553) (lf 106115691323553)) (lf 130307900154029) (lf 14228676692))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062944631225090188) (lf 6789041405042750504968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 114360215797796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712114361)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 882793497290637324) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843353) (lf 7674674293757002055728) (lf 1843353) (lf 1843353)) (lf 3227941)) (node (node (lf 1261021641035644936) (lf 139651667968076) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 417819) (lf 8707908115977032499214) (lf 417819) (lf 417819)) (node (lf 7315693605) (lf 134156391448686) (lf 7315693605) (lf 7315693605)) (lf 3375481)) (node (node (lf 3691323431) (lf 1144037459110920232) (lf 3691323431) (lf 3691323431)) (node (lf 117111747322053) (lf 936845490254381104) (lf 117111747322053) (lf 117111747322053)) (lf 140203773452495) (lf 954870335466537012))) (node (node (node (lf 2885804043) (lf 8264852997332330070040) (lf 2885804043) (lf 2885804043)) (node (lf 3288703017) (lf 10738532360) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412305) (lf 9002803832771928522790) (lf 53331750412305) (lf 53331750412305)) (lf 14020088513050675347548)) (node (node (lf 114908697059465) (lf 105564659515436) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 7010528436916257636364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 8781587024572645507120) (lf 1810635) (lf 1810635)) (lf 3506497)) (node (node (lf 10551960965571011592206) (lf 819741997224230942) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 9002749779680795328532) (lf 4362592287) (lf 4362592287)) (lf 16040911015) (lf 3506559)) (node (node (lf 57727112241161) (lf 9150503893848021368884) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532530700077023300) (lf 12349341752) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 7047094321) (lf 7822104113566684741648)))) (node (node (node (node (lf 1204363) (lf 7379409277394614468624) (lf 1204363) (lf 1204363)) (node (lf 3288703019) (lf 9372062982216054931510) (lf 3288703019) (lf 3288703019)) (node (lf 13893197963) (lf 8781397866791225835556) (lf 13893197963) (lf 13893197963)) (lf 136905641320629)) (node (node (lf 112711552835717) (lf 9297969744653746339864) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879678096) (lf 8560081958509419560968) (lf 11879678096) (lf 11879678096)) (node (lf 123709085524113) (lf 8560081977201117233194) (lf 123709085524113) (lf 123709085524113)) (lf 3260675)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 8781695091172493295628) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 127555697705016) (lf 794719) (lf 794719)) (lf 3473749)) (node (node (lf 123705863905425) (lf 9371810767442782191646) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200686117023) (lf 765702107344224292) (lf 140200686117023) (lf 140200686117023)) (lf 16846250155) (lf 13087637548))) (node (node (node (lf 11074117765) (lf 7527172381168909221904) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 1310803) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 96768029491236) (lf 130305886822541) (lf 130305886822541)) (lf 8121147447)) (node (node (lf 87420906365067) (lf 9298275989428408090648) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187605) (lf 129751499767816) (lf 3557187605) (lf 3557187605)) (node (lf 1098999269653250196) (lf 8707800044979138199594) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3375385)) (node (node (lf 954846693886673028) (lf 112163608428616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614297241) (lf 8560081961807954444302) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925351) (lf 8781695128555888640080) (lf 1925351) (lf 1925351)) (lf 3342701)) (node (node (lf 1351717) (lf 1135007169977434152) (lf 1351717) (lf 1351717)) (node (lf 106115624272032) (lf 801734202898137130) (lf 106115624272032) (lf 106115624272032)) (lf 139104127393965) (lf 16644333688))) (node (node (node (lf 84122371432581) (lf 112160387203096) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288653839) (lf 6789068426640514777096) (lf 3288653839) (lf 3288653839)) (node (lf 114363102478478) (lf 127554355527716) (lf 114363102478478) (lf 114363102478478)) (lf 8523849851)) (node (node (lf 26939175854089) (lf 12214255656) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 6272631652368769122316) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867118911640) (lf 101166881374256) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3522857)) (node (node (lf 10805780629) (lf 138552290541646) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532353863706) (lf 801728704534691860) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 16443580645) (lf 3473785)) (node (node (lf 126456052375714) (lf 9150485875051465343020) (lf 126456052375714) (lf 126456052375714)) (node (lf 8412670172896167502018) (lf 11812470832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139654017663182) (lf 1008916280780783688))) (node (node (node (lf 13624254603) (lf 819738698689347608) (lf 13624254603) (lf 13624254603)) (node (lf 4362477609) (lf 8707601867903835865096) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 8781478932684030279718) (lf 6510223437) (lf 6510223437)) (lf 139105000128732)) (node (node (lf 88520417976457) (lf 116559775957036) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015642841255) (lf 93467883945996) (lf 105015642841255) (lf 105015642841255)) (node (lf 1663131) (lf 9003056039848619868208) (lf 1663131) (lf 1663131)) (lf 3293509)) (node (node (lf 86441664369572064459407374) (lf 1116979577059868702) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 93468420816916) (lf 69823350956087) (lf 69823350956087)) (lf 7047028777) (lf 13087408144)) (node (node (lf 31338833158153) (lf 9298086853637220974644) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399365) (lf 1062963872007028816) (lf 14027399365) (lf 14027399365)) (lf 1657385142991847472) (lf 9664004112))))) (node (node (node (node (node (lf 155655) (lf 109960827043856) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 9298276004821570879540) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 1099005863165591656) (lf 128106595131529) (lf 128106595131529)) (lf 16846315699)) (node (node (lf 1155085) (lf 1134990677302902808) (lf 1155085) (lf 1155085)) (node (lf 401425) (lf 8560036922513145774088) (lf 401425) (lf 401425)) (node (lf 5436416017) (lf 107763280150566) (lf 5436416017) (lf 5436416017)) (lf 14093884496544902529118)) (node (node (lf 114910844559501) (lf 100067638165556) (lf 114910844559501) (lf 114910844559501)) (node (lf 104465887019174) (lf 9002803818478277361676) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510321741) (lf 130853695766576) (lf 6510321741) (lf 6510321741)) (lf 3490121)) (node (node (lf 104464343359642) (lf 7527046288075924013086) (lf 104464343359642) (lf 104464343359642)) (node (lf 4228309023) (lf 6789203541226405904404) (lf 4228309023) (lf 4228309023)) (lf 128108541542600) (lf 878296495538143256))) (node (node (node (lf 7158066364012550996100) (lf 954842291477217296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234859) (lf 7600977402648716738632) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162573) (lf 7674611236765148987428) (lf 59928820162573) (lf 59928820162573)) (lf 139104933028021)) (node (node (lf 918828891447050372) (lf 9371765728147973521432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 101164197019656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008921229187940496) (lf 8560118005998136262698) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178765)) (node (node (lf 97866870849683) (lf 136351656640566) (lf 97866870849683) (lf 97866870849683)) (node (lf 66524279119913) (lf 134149814779916) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585320401457348688) (lf 114361960628286) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490135)) (node (node (lf 1008911880453079192) (lf 9150539910550412492830) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 1044925284241702948) (lf 1581121) (lf 1581121)) (lf 8389501005) (lf 12886237248))) (node (node (node (lf 1006706695) (lf 7600977371862391160848) (lf 1006706695) (lf 1006706695)) (node (lf 97318390243469) (lf 76974940848136) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 8707691955289546227748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1693419988264583272)) (node (node (lf 113810124955787) (lf 105563719991326) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639445) (lf 720657313635139596) (lf 3825639445) (lf 3825639445)) (node (lf 12618104422855913029654) (lf 9003074050948594499626) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3359007)) (node (node (lf 2080579607) (lf 138551887888456) (lf 2080579607) (lf 2080579607)) (node (lf 864792845495992472) (lf 8781478919489890746382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925315) (lf 130855843250256) (lf 1925315) (lf 1925315)) (lf 3457393)) (node (node (lf 125906229502117) (lf 1117002666804314152) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 1062942981286101034) (lf 1614019) (lf 1614019)) (lf 1135037413527748780) (lf 17047249022))) (node (node (node (lf 900799099506311300) (lf 138548666662936) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600043) (lf 765699906710355976) (lf 7449600043) (lf 7449600043)) (node (lf 44535523156041) (lf 8781415882289246978086) (lf 44535523156041) (lf 44535523156041)) (lf 16980599019)) (node (node (lf 10035389090457605750792) (lf 14227767336) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098979476296319124) (lf 7674584201973245181964) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 680011) (lf 104465416306736) (lf 680011) (lf 680011)) (lf 3359031)) (node (node (lf 828750302635262088) (lf 139652204838996) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1024053) (lf 1071944682177413140) (lf 1024053) (lf 1024053)) (lf 15906676901) (lf 3391869)) (node (node (lf 22542605918217) (lf 9150404814656219037748) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 1098976176351641650) (lf 5302198343) (lf 5302198343)) (lf 7449976881) (lf 1144037463741677664)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (node (lf 129204227498123) (lf 8265042165009354391606) (lf 129204227498123) (lf 129204227498123)) (node (lf 1044949476249731208) (lf 15973220462) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 68727597867061)) (node (node (lf 9887797121270329483268) (lf 7600833261072361553944) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288702993) (lf 7674611221371986198536) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 114360350015526) (lf 114912858316945) (lf 114912858316945)) (lf 115457101795695841518534718)) (node (node (lf 114910844690577) (lf 113261777895476) (lf 114910844690577) (lf 114910844690577)) (node (lf 31339772813337) (lf 101164465455116) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369933) (lf 104465550524466) (lf 8389369933) (lf 8389369933)) (lf 3359055)) (node (node (lf 88521357598865) (lf 7822230222052832739358) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 9002839851673342902292) (lf 8523341855) (lf 8523341855)) (lf 16040960235) (lf 900827138058944536))) (node (node (node (lf 1409392645) (lf 9150359758868735950864) (lf 1409392645) (lf 1409392645)) (node (lf 7315267629) (lf 9371900862525073948744) (lf 7315267629) (lf 7315267629)) (node (lf 130305886871749) (lf 6567833613938326896676) (lf 130305886871749) (lf 130305886871749)) (lf 9298276040563618513108)) (node (node (lf 2080514063) (lf 7822320290746845429784) (lf 2080514063) (lf 2080514063)) (node (lf 1089971177462849698) (lf 107761266884616) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 12544308438262509879364) (lf 8560145027595900534826) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3375377)) (node (node (lf 10182981044251920580612) (lf 112163071557696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 1071944681774759950) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101206689) (lf 130854635290686) (lf 15101206689) (lf 15101206689)) (lf 3375457)) (node (node (lf 319523) (lf 864790088797028392) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 765703206855852070) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 110016824868412175078228012) (lf 13691805772))) (node (node (node (lf 11208351879) (lf 86871619387416) (lf 11208351879) (lf 11208351879)) (node (lf 792728653582860428) (lf 6124958618387998687240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028197556239) (lf 104464611000356) (lf 61028197556239) (lf 61028197556239)) (lf 1693419988130267192)) (node (node (lf 927828394321764490) (lf 116558836432926) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852171301) (lf 738678309214519308) (lf 7852171301) (lf 7852171301)) (node (lf 1745049) (lf 8560090987698906873904) (lf 1745049) (lf 1745049)) (lf 3490079)) (node (node (lf 1253401) (lf 123158993305676) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 8560226076996030562318) (lf 516147) (lf 516147)) (node (lf 1876069) (lf 134155988795496) (lf 1876069) (lf 1876069)) (lf 3277173)) (node (node (lf 1026919682161262724) (lf 1008922871206674472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 801737501433020464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 909391) (lf 107214597963816))) (node (node (node (lf 1138699) (lf 6641539518842936737816) (lf 1138699) (lf 1138699)) (node (lf 11142328850567661961230) (lf 936836692550746120) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 5436465225) (lf 7010555472807673069606) (lf 5436465225) (lf 5436465225)) (lf 2072701)) (node (node (lf 114908697059469) (lf 17046683688) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 7674593209172499939340) (lf 31339772796967) (lf 31339772796967)) (node (lf 614427) (lf 107763951239216) (lf 614427) (lf 614427)) (lf 3391803)) (node (node (lf 10671579275) (lf 138555109113976) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 6567779561946705330196) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 3408255)) (node (node (lf 57727649128487) (lf 8265042163909842763828) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 1062950677867495480) (lf 44535120437257) (lf 44535120437257)) (lf 7315726417) (lf 6641512492847125954576)))) (node (node (node (node (lf 1204359) (lf 711647908646338576) (lf 1204359) (lf 1204359)) (node (lf 1053936882281627786) (lf 9150593966940080570422) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 6789149506826970382372) (lf 15772262603) (lf 15772262603)) (lf 112434676543674628493180980)) (node (node (lf 95117487743109) (lf 7822230218754297856024) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477585) (lf 7010555456314998652936) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556937) (lf 130853024677926) (lf 123709085556937) (lf 123709085556937)) (lf 17114710206)) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 66524816023607) (lf 8560226075896518934540) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 8707800052675719594040) (lf 14832804045) (lf 14832804045)) (lf 3539279)) (node (node (lf 123705863954577) (lf 7822239229252087496734) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341855) (lf 9003056024455457079316) (lf 8523341855) (lf 8523341855)) (lf 16846282987) (lf 1335336))) (node (node (node (lf 11074084997) (lf 9371765723749927010320) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 9150593983432754987092) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 8560081973902582349860) (lf 114912724033677) (lf 114912724033677)) (lf 9298276040562678857908)) (node (node (lf 2080497671) (lf 9298113859841822457880) (lf 2080497671) (lf 2080497671)) (node (lf 1482805) (lf 8781695088973470040072) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 8560172049193664806954) (lf 14295802005) (lf 14295802005)) (lf 3227925)) (node (node (lf 99516071190661) (lf 136352327729216) (lf 99516071190661) (lf 99516071190661)) (node (lf 136901614297269) (lf 8781397854696597929998) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990885) (lf 129755526299716) (lf 1990885) (lf 1990885)) (lf 3490145)) (node (node (lf 1368227) (lf 954863182198259752) (lf 1368227) (lf 1368227)) (node (lf 106115288670369) (lf 1071947981517602854) (lf 106115288670369) (lf 106115288670369)) (lf 139104127590605) (lf 15033720928))) (node (node (node (lf 40133852274697) (lf 100065759117336) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693858444) (lf 7231763262812585050120) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644900102929432590) (lf 8707908128071660404772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712016057)) (node (node (lf 9346855575561) (lf 139648580960286) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 1044923083876270092) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040009) (lf 8560118009296671146032) (lf 2040009) (lf 2040009)) (lf 3162407)) (node (node (lf 1261038683667218452) (lf 116562057658446) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1007667) (lf 8781695092272004923406) (lf 1007667) (lf 1007667)) (lf 7852564549) (lf 3408249)) (node (node (lf 88859811120682653817520134) (lf 1135043453861691432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 1044931881311469616) (lf 125907840344261) (lf 125907840344261)) (lf 1144045712696983758) (lf 1135014321366990912))) (node (node (node (lf 9597722763) (lf 9150296712871999160344) (lf 9597722763) (lf 9597722763)) (node (lf 4362477613) (lf 6125057697579801018376) (lf 4362477613) (lf 4362477613)) (node (lf 5436465169) (lf 96768163708966) (lf 5436465169) (lf 5436465169)) (lf 139105067245805)) (node (node (lf 97317584773263) (lf 109962706092076) (lf 97317584773263) (lf 97317584773263)) (node (lf 93696104730989123407757334) (lf 7674611223571009454092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 114361021104176) (lf 2056413) (lf 2056413)) (lf 3522881)) (node (node (lf 10551960982613777399830) (lf 900806791724859422) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 90169885884436) (lf 8523358271) (lf 8523358271)) (lf 1908841) (lf 3539327)) (node (node (lf 31339370061861) (lf 7822347327737772490804) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101424440460528091144) (lf 1071961175657136190) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1657385143260479568) (lf 9150269686876188377104)))) (node (node (node (node (lf 1335435) (lf 8264852992934283558928) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 7600959383852160712768) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 91270471270436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104664576213)) (node (node (lf 774698310208405636) (lf 7084369463003828371480) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105564995944592) (lf 8707655911099364409352) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322191048) (lf 8707655929791062081578) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3318163)) (node (node (lf 3422724115) (lf 112162400469046) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 127552744914956) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 8781713129760258621496) (lf 778319) (lf 778319)) (lf 3539285)) (node (node (lf 123708011454617) (lf 9150485867354883948574) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200551833759) (lf 792723705108496420) (lf 140200551833759) (lf 140200551833759)) (lf 15772246187) (lf 12080930868))) (node (node (node (lf 13221601413) (lf 7600959357463881646096) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 15570108499) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 6789203550022498926628) (lf 130306960629901) (lf 130306960629901)) (lf 8523800631)) (node (node (lf 113809185431691) (lf 10603528222) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852171315) (lf 130851011411976) (lf 7852171315) (lf 7852171315)) (node (lf 778263) (lf 8781587021274110623786) (lf 778263) (lf 778263)) (lf 3408153)) (node (node (lf 954862087250813074) (lf 113263120072776) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288703129) (lf 8781442890692871716878) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990887) (lf 9003056057440805912656) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 29140078370853) (lf 1144014369366392872) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624206496) (lf 828755800662409258) (lf 106115624206496) (lf 106115624206496)) (lf 1135037413930598604) (lf 16643981379))) (node (node (node (lf 110510650499205) (lf 113259898847256) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449485351) (lf 8559955857719852957704) (lf 7449485351) (lf 7449485351)) (node (lf 1071971074416656526) (lf 129753378816036) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1024123)) (node (node (lf 26939175837705) (lf 12885426216) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 6493992581253686394892) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 7231979457584931782704) (lf 761939) (lf 761939)) (lf 3359023)) (node (node (lf 101715094446217) (lf 139651802185806) (lf 101715094446217) (lf 101715094446217)) (node (lf 532533) (lf 828750302298963988) (lf 532533) (lf 532533)) (lf 15638241477) (lf 3506553)) (node (node (lf 126455045701766) (lf 9150512896649229615148) (lf 126455045701766) (lf 126455045701766)) (node (lf 7822338331541218279556) (lf 828760198708920370) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139654017630414) (lf 1144024269602144328))) (node (node (node (lf 11476787339) (lf 864774695634141208) (lf 11476787339) (lf 11476787339)) (node (lf 3288670225) (lf 8781388844198808289288) (lf 3288670225) (lf 3288670225)) (node (lf 53331750395921) (lf 101166210285606) (lf 53331750395921) (lf 53331750395921)) (lf 139105000063196)) (node (node (lf 97316510998665) (lf 123156845821996) (lf 97316510998665) (lf 97316510998665)) (node (lf 855785096552530086) (lf 7231916387398939181068) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 2056347) (lf 127555160834096) (lf 2056347) (lf 2056347)) (lf 3375433)) (node (node (lf 88521357615247) (lf 1134993975837786142) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592287) (lf 8560081965106489327636) (lf 4362592287) (lf 4362592287)) (lf 66527500509225) (lf 10939990040)) (node (node (lf 57728185999397) (lf 8265096207105371308084) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 1071971071261786192) (lf 128107132035269) (lf 128107132035269)) (lf 1657384043480219696) (lf 94567664025616))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112159850332176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 9372062981116543303732) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638077641) (lf 15570567272) (lf 15638077641) (lf 15638077641)) (lf 137455330025650)) (node (node (lf 42334217707533) (lf 1143997876691861528) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 8781397851398063046664) (lf 3288703017) (lf 3288703017)) (node (lf 6510223377) (lf 8560226090190170095654) (lf 6510223377) (lf 6510223377)) (lf 14093884496544902398014)) (node (node (lf 97317584773257) (lf 105565196386356) (lf 97317584773257) (lf 97317584773257)) (node (lf 1515577) (lf 96766418878476) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 134152230699056) (lf 8389402717) (lf 8389402717)) (lf 3539273)) (node (node (lf 855771900802187406) (lf 7600833264370896437278) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341879) (lf 7010564470111323176980) (lf 8523341879) (lf 8523341879)) (lf 136355080093896) (lf 878300893584719896))) (node (node (node (lf 872488965) (lf 1116971880478474256) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 8265060189303468556360) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 8560054952304818077732) (lf 59928551661581) (lf 59928551661581)) (lf 136905641205941)) (node (node (lf 918828891648401540) (lf 7527136356769936703512) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 100617462112403) (lf 8560145008904202862600) (lf 100617462112403) (lf 100617462112403)) (node (lf 696403) (lf 8707691958588081111082) (lf 696403) (lf 696403)) (lf 3244301)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 8707529813608332689422) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585320401457348688) (lf 8781695118660283990078) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359067)) (node (node (lf 1008911880453079184) (lf 9371900839435329765406) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362592313) (lf 1062939682751217700) (lf 4362592313) (lf 4362592313)) (lf 8389500973) (lf 13087801408))) (node (node (node (lf 2617368583) (lf 9150512881256066826256) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577765) (lf 5460875831733246869512) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 8781478931584518651940) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1693419988264583224)) (node (node (lf 113810124955783) (lf 109961766567966) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852204085) (lf 6493920523659648335884) (lf 7852204085) (lf 7852204085)) (node (lf 1843413) (lf 129753781469226) (lf 1843413) (lf 1843413)) (lf 3408159)) (node (node (lf 3691192343) (lf 139651399532616) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424628740248) (lf 101164599672846) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925283) (lf 8781713156148537688168) (lf 1925283) (lf 1925283)) (lf 3482023)) (node (node (lf 810742502000967812) (lf 1135017065582231592) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 1071950180540858410) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 878296495940796446))) (node (node (node (lf 900803497552822404) (lf 139648178307096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449436175) (lf 792721504474628104) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412365) (lf 93469628776486) (lf 53331750412365) (lf 53331750412365)) (lf 17114816755)) (node (node (lf 79724190736521) (lf 15033172008) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098977826827436180) (lf 8560027917512914272268) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007699) (lf 7674728336952530599984) (lf 1007699) (lf 1007699)) (lf 3424567)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (node (lf 1024045) (lf 1098966279941685268) (lf 1024045) (lf 1024045)) (lf 16443547845) (lf 3416479)) (node (node (lf 57727112241189) (lf 9150449850652492824628) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 11946688562) (lf 1646665) (lf 1646665)) (lf 7449944145) (lf 83572547584016)))) (node (node (node (node (lf 1335429) (lf 136349106503696) (lf 1335429) (lf 1335429)) (node (lf 94569476931722) (lf 8265096208204882935862) (lf 94569476931722) (lf 94569476931722)) (node (lf 1663051) (lf 16375873652) (lf 1663051) (lf 1663051)) (lf 66528305913909)) (node (node (lf 95117487743115) (lf 9371720692151699734552) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416572945) (lf 8560054936911655288840) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573321) (lf 8781695105466144456742) (lf 123709085573321) (lf 123709085573321)) (lf 140204578824383)) (node (node (lf 6493974569610265067656) (lf 116560312827956) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 66524279136309) (lf 104463000387596) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305045) (lf 127555295051826) (lf 15101305045) (lf 15101305045)) (lf 3440975)) (node (node (lf 106113677910169) (lf 9150395795362336374814) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228309023) (lf 101165002326036) (lf 4228309023) (lf 4228309023)) (lf 16846266603) (lf 954870333587488792))) (node (node (node (lf 2483134469) (lf 9371720687753653223440) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 9298276015816687157320) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 6789194542823244169252) (lf 130305886871693) (lf 130305886871693)) (lf 9298276040563618513076)) (node (node (lf 43432789811215) (lf 9150485864056349065240) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 8560226073697495678984) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200348022960848916) (lf 8781505956480817807402) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3457297)) (node (node (lf 10182981059645083369476) (lf 113262583201856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279021593) (lf 10738581518) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709823778976) (lf 134153170223166) (lf 123709823778976) (lf 123709823778976)) (lf 3408225)) (node (node (lf 352291) (lf 900818886352863272) (lf 352291) (lf 352291)) (node (lf 106115691389105) (lf 792724804620124198) (lf 106115691389105) (lf 106115691389105)) (lf 139104127639757) (lf 13826023502))) (node (node (node (lf 91268995678343) (lf 10200875032) (lf 91268995678343) (lf 91268995678343)) (node (lf 1062946280693907620) (lf 6272532570977943535624) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465414) (lf 8560226089090658467876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16712114409)) (node (node (lf 927828394321764486) (lf 123155906297886) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7852171285) (lf 765699906978791436) (lf 7852171285) (lf 7852171285)) (node (lf 1843401) (lf 8781451916583824146480) (lf 1843401) (lf 1843401)) (lf 3522847)) (node (node (lf 31337759301641) (lf 136353133035596) (lf 31337759301641) (lf 31337759301641)) (node (lf 516139) (lf 8781587005880947834894) (lf 516139) (lf 516139)) (node (lf 7852597349) (lf 130857722298476) (lf 7852597349) (lf 7852597349)) (lf 3309941)) (node (node (lf 8412526040113556504708) (lf 1117009263874179112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 828759099197292592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523735119) (lf 107215269134376))) (node (node (node (lf 1006739467) (lf 7379409281792660979736) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567661928462) (lf 1044923083607834632) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 44535523123217) (lf 8560081975002093977638) (lf 44535523123217) (lf 44535523123217)) (lf 8389566573)) (node (node (lf 88520417992841) (lf 98967589650476) (lf 88520417992841) (lf 88520417992841)) (node (lf 93694038668630720082395158) (lf 91268860657676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007643) (lf 8560226095687728234544) (lf 1007643) (lf 1007643)) (lf 3375425)) (node (node (lf 86871821664394) (lf 139654620758136) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592311) (lf 6789140490831622602772) (lf 4362592311) (lf 4362592311)) (lf 16040927463) (lf 3441023)) (node (node (lf 31338833174537) (lf 9150485879449511854132) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1071957877122252856) (lf 57729259970569) (lf 57729259970569)) (lf 7315726385) (lf 7526956208386795044880)))) (node (node (node (node (lf 1335431) (lf 6641539514444890226704) (lf 1335431) (lf 1335431)) (node (lf 128654337392778) (lf 9298167919530025418806) (lf 128654337392778) (lf 128654337392778)) (node (lf 13758980235) (lf 7674593222366639472676) (lf 13758980235) (lf 13758980235)) (lf 112434676557187076642734132)) (node (node (lf 112709673787525) (lf 8264952076524132401176) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751766673) (lf 7231916385199915925512) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 134151559610406) (lf 114912724066449) (lf 114912724066449)) (lf 140204511707326)) (node (node (lf 7674638256168252850312) (lf 139650057355316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 31339772715033) (lf 114358605185036) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353237) (lf 8781587028970692018232) (lf 16980353237) (lf 16980353237)) (lf 3375445)) (node (node (lf 123708011454623) (lf 8264961087021922041886) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372703) (lf 130851816718356) (lf 106115691372703) (lf 106115691372703)) (lf 16040943819) (lf 1597480))) (node (node (node (lf 13221568645) (lf 7379562399781945344016) (lf 13221568645) (lf 13221568645)) (node (lf 7315234829) (lf 9371954912317672259668) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 8707655926492527198244) (lf 130306155323533) (lf 130306155323533)) (lf 8121147507)) (node (node (lf 5301854223) (lf 9371900836136794882072) (lf 5301854223) (lf 5301854223)) (node (lf 3825639475) (lf 9003056017858387312648) (lf 3825639475) (lf 3825639475)) (node (lf 121510330671253) (lf 107763548586026) (lf 121510330671253) (lf 121510330671253)) (lf 3277077)) (node (node (lf 117110136283269) (lf 138551351017536) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719513) (lf 8781415869095107444750) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876163) (lf 130855037943876) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 1400995) (lf 1008906378532012072) (lf 1400995) (lf 1400995)) (node (lf 869299194036617376) (lf 11141382182) (lf 869299194036617376) (lf 869299194036617376)) (lf 139104127590573) (lf 15033983072))) (node (node (node (lf 40134926016521) (lf 105563317338136) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288686631) (lf 7674485120582419595272) (lf 3288686631) (lf 3288686631)) (node (lf 131405666967695) (lf 8781695104366632828964) (lf 131405666967695) (lf 131405666967695)) (lf 136905574121656)) (node (node (lf 26939175854093) (lf 11543085096) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 1098966279404814348) (lf 134702322573477) (lf 134702322573477)) (node (lf 1646745) (lf 8707691961886615994416) (lf 1646745) (lf 1646745)) (lf 3424553)) (node (node (lf 1261038683667218440) (lf 123159127523406) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4228276267) (lf 127552879132686) (lf 4228276267) (lf 4228276267)) (lf 7852564517) (lf 3424633)) (node (node (lf 127005875298439) (lf 7600878308063751618604) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 1062946279820984368) (lf 112713432342661) (lf 112713432342661)) (lf 139654017663206) (lf 918844288233209928))) (node (node (node (lf 10403029131) (lf 9371657641756916432920) (lf 10403029131) (lf 10403029131)) (node (lf 3288702993) (lf 6493992579054663139336) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395977) (lf 7010564480006927826982) (lf 53331750395977) (lf 53331750395977)) (lf 1139548161054703836)) (node (node (lf 114909770817679) (lf 112161729380396) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015777091763) (lf 8560054939110678544396) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810587) (lf 8707908134668730171440) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 10551960982613777399822) (lf 918821190502776862) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 6494001592850987663380) (lf 4362592311) (lf 4362592311)) (lf 8121032777) (lf 734170311808974864)) (node (node (lf 26940786647049) (lf 8265069185507607035956) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532530700077023240) (lf 12751994942) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1657385143260479536) (lf 9371630615761105649680)))) (node (node (node (node (lf 1597579) (lf 9150296708473952649232) (lf 1597579) (lf 1597579)) (node (lf 3020251173) (lf 8265042170506912530496) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 6494019616045590200356) (lf 1679437) (lf 1679437)) (lf 139104664576181)) (node (node (lf 918813498284261508) (lf 7822239225953552613400) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12886352016) (lf 96766150443016) (lf 12886352016) (lf 12886352016)) (node (lf 941365585509941392) (lf 96768432144426) (lf 941365585509941392) (lf 941365585509941392)) (lf 3350935)) (node (node (lf 10403094675) (lf 113261912113206) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 9003074034455920082956) (lf 35737953542169) (lf 35737953542169)) (node (lf 1040479) (lf 129754720993336) (lf 1040479) (lf 1040479)) (lf 3359063)) (node (node (lf 123708011454609) (lf 9371846796239801221150) (lf 123708011454609) (lf 123708011454609)) (node (lf 1144019871287656606) (lf 801730904363253796) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1941613) (lf 13087703092))) (node (node (node (lf 11074183301) (lf 7822320286348798918672) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 720652915320127496) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9002812838871671652388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2039929)) (node (node (lf 87420906365063) (lf 94568603549726) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412517) (lf 134149546344456) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 114360618450986) (lf 974919) (lf 974919)) (lf 3424537)) (node (node (lf 7822230218758660702340) (lf 116561655005256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136902151184565) (lf 96766553096206) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892547) (lf 127557308317776) (lf 1892547) (lf 1892547)) (lf 3375473)) (node (node (lf 88253503491431971867082756) (lf 1116998268757737512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194036617376) (lf 882798996190953514) (lf 869299194036617376) (lf 869299194036617376)) (lf 1135037413930598572) (lf 16644595832))) (node (node (node (lf 110511187435657) (lf 116558433779736) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449485327) (lf 81372987424776) (lf 7449485327) (lf 7449485327)) (node (lf 130855844044942) (lf 130852890460196) (lf 130855844044942) (lf 130855844044942)) (lf 1040507)) (node (node (lf 44533509398537) (lf 13422362664) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 6789140486433576091660) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 7674701315354766327856) (lf 761931) (lf 761931)) (lf 3457327)) (node (node (lf 101715631349897) (lf 123159530176596) (lf 101715631349897) (lf 101715631349897)) (node (lf 532525) (lf 855771900063236116) (lf 532525) (lf 532525)) (lf 15638241445) (lf 3539321)) (node (node (lf 1035927981061849222) (lf 9372062976718496792620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 855781796473192498) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1144045712696983758) (lf 1144026468625399884))) (node (node (node (lf 11476885643) (lf 900803493189976088) (lf 11476885643) (lf 11476885643)) (node (lf 401449) (lf 90169080578056) (lf 401449) (lf 401449)) (node (lf 5436448785) (lf 8560145025396877279270) (lf 5436448785) (lf 5436448785)) (lf 1139548161054703836)) (node (node (lf 114908697043081) (lf 136350985551916) (lf 114908697043081) (lf 114908697043081)) (node (lf 104465954169010) (lf 7674638245168773726220) (lf 104465954169010) (lf 104465954169010)) (node (lf 137453719077018) (lf 8781713125362212110384) (lf 137453719077018) (lf 137453719077018)) (lf 3408201)) (node (node (lf 105014166282395) (lf 1144001175226744862) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 8707655917696434176020) (lf 8523358271) (lf 8523358271)) (lf 136904835915977) (lf 13087473688)) (node (node (lf 57727112224777) (lf 9150539922645040398388) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 13959954512) (lf 114912455598217) (lf 114912455598217)) (lf 7852679219) (lf 98965710602256))))))
set_option maxRecDepth 524288 in
private def p30416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfca728c6231ca13a861718ea105c938a62908e288b8b06dc2e24ea7828a0552752c05302ad356e29083931ab53a8e1038a7e9d4300fc0e546b18dee1ac274fcab514fa079c543470d8ed61c3274ec03301393a5e28f86391d2d3a6e74a85fa9b3b06dc6ce4e9987223a1a74bc5cb0bf61a2c74acded0e7d1d163a387449d27146433b4e918af2192a747c27b06fe0eb2746c6e50e5935d663782071ae93a2e28c867c8dc31bdc3704e8986563a12743c1d305e93a1613d83ac9d071dc436fc7470dbd39de32e86391d011d9673b87649d030e346b6c51f1ad939fe7328646826f1dac3b48e7c826704dc09980249cfb0e2c3434e7b8a2e19fa73cc41309fd375e6ae860f1bad392e28d85070cb6392a73bc7670ea939d671c86449adb35b40ba4e73872e0cdc1dd4e7186620eea737c4a70c1612c2736c5770bf539ae0ba8dd39ba60eb2734c4570199399e27b81849ccb35fc3aa46ed8ece1bb2731c4a7079612b2372c76b0dc936a66d486e49cc337b43a9471f87ca1dac38f84c49cbf37c41d64de789de379a72ec2b917411bd637b86f49cb70a041d64e598ee21c463a387109caf19843494e5580aa055a729c62b1ca3145c33d4d618c760c3c6b04e4f867a0f02726c51b0c76197c1c38e4b8d0e37bc2944e4987062fda723c5770c95391628f83951bc9390e04280e29c8312042924e3f818635ea71ec5710b0938ee331867a9c7312fc1fb4e378cb6379a71ac4c102a538ce02a81529c4f147c31e8e269c63157c0e44e2f8906149a716c6f30e6e1cd42944e2b8b9617ea714c529028a1ce40ba86cf8dee1b3a713c3910d0d389627e867a8dcf1d643734e238e6238863ac86be9c3f1bbc379876b0e6e1b1439a817509c614a26e8cdd10ed138761cd8e1b830a13f43494df78a3605a4293872d0ed605141c48df69bf337e43624e198a3605a470481749c2f19a4333854a9c2b006c0524e138186116a708c48d08261102707c5590b7d0eae5f483ab17a1383639b87349b8316346e04e0b82420aaa704cd7102a901ae0a2871880d301a4004806a9c0f144c33d4e0586260eb2701c5590b09380629080ad02f1186e30d86270a9537fe14183ac9bfb14841c481749bf70c341794ddd8a3e37726fcc76b0e5937de36281749beb0e5c0c24ddd8a521cb43b586c50ed237726f9c16d0176060a6efc4a71bbd1bae37b86ea9be31cd439b86f29bdf1cb46f6c76b0ed137ae28f863d06f61a1a6f4c72d1ab9379e28f863d07261a1a6f2c5cb0d1134361c18d0c9bc71d9c3b247198a420dcc0b481748dff0fe438c87670dfd378625384b11b0235726efc4b102aa1c643b386bc9bbb05d426186869bb715bc3484dd98c3218842a546cd8e6e1b326ebc6471bab1cd439b875c9ba71b146e8c76b0ddd373e0b681849b9b0cb40ab4dcb8b32175a091c5430a8e048c1584dc98eba1b0639b86c09b8f01e404e4dc58ab2160a6e1c55b0b0537062ac85c0848703ac04e42158b2601e412182149b7f15cc2eb40a780fe13fa051c0a30016029a6dec593042136ee2ac85710b0536d60dc8db49b7315c46cf4db78ade175a6dac12105b2365a395c07d04251bee39586fa8da31b54368443d885e10f427f4db3824200e409c45ad847601e4107458b8b1616b26d8c3af053d36be11d8214879f0f0c25583ce9b5b16342df4dab8a3219ea6d4c76b0ea5369e2a185d68d331a640034da58aca16fa3a8c59b09fd0f8e1e2843b07c51ad635a87510d4d1b8e3b086e28d87055c351c6a30d851a7627c84448d031854097869d0e9d19e633c84f50d01368e1e283e29b4315bc2c143d187860f4430a86f90e9b1cf43a64d9f809a07726cac1d903b6004c29d82168e7706cc6ca469f8d3e1cea36ac7610da916460d980430ad607322c7c58f0b2213fa224c1b31b3e072c29885330891367e004800b03ba14ec1094d9d8b26084a6c1c3c5008615ac1ef46b9878a010c2b583e08d3b1a7435c4005836207c41768d83000a0a92224c1dd0026084a221c44909e6110a6cdc1b3008615ac0e546d38ea21b4a6ccc59d010208526cbc603056136562b48603056200340e745c58b32084a2e1c5c30a6617126c9c6ad113b1dac36240cf8ade1602066c0cd0026033a422c60305ae18ca41ec83d090a11e4422483d913a2114234883c913b11fc23a8a2490f70cac18a832d10f5212e18c832f1139212641888490c22212a6c8cd911a992dc6418889900aa27ba422c84508da20ea4edc2cd059e2dc24d5c9ab0af6276a6c8cd510bc2354a6c7c07d0b26085a4cec3ad0eae1d6437845898b1225d42bc899c9b1b1d6c381c7470e0516262bd857712f5161e2c485310b0d29e60f681e114f1362e2458d898826116a0d7c1ad035606bc6084d878b3217626c2c59b042516562ca85d49b0715b40ea45958b2e165427f4d818e5e35fe3b387188e2705b404146a18d421c4a6bec19d118912f626184bd0d0d35ee209848908b535e6209843e9aef18141584d7595022a4c0f88a9a8bbb166410b45db8bba14ec2ed4d7382ae35c6362876b0d7535be29081690cbe05dc6b6c6871ad71b3439b87729ad305ac0c54d678ab616022d7c5af0b6a152a6b2c35f11f9358e2d885b70a95358615182f29abf0c6c3234d5d8a36140c2944d5b829605d26acc51b090e14aa6abc07700f613fa6aac121055d) (ReplayFast.packedGroup 6 0x19742784fb5898619127d9c04901951a6e34d875c9f6305cc36585cd0e221152317c53d0c5d3ebe367875e9f5b01d404e4fab8b5e3b8433b4fa98e4a3b647164fa7807a0f727d2c4fb08893e8e2b383e09f430f946ca4f9f8a0611dc1e58f2a9f3b0f842b184449ceb015c2be8e749f37074c1044f9980a20c1c0b24f258c7a3c9279dced90e4a3cea7cbc41308c118d61f286349f2b15ac6d14f938e221cca7c8c4671b293e3e1c281691e193e3627681729f1716342e04f89873a06127c3c3270c8d3e1627c867e8dff0f2c28486ff095d39fe73f84b09f07171c3424f81871a3b9a7bfc03d07bd3d7e7af87709efb113c72c86849ef738843b34f7987ca02bc3b38ed907ed38d61fc83f7095638d27bbc50b025218442584f4f8c1212ec1e483f91e9e0fd27bac4f9088d3dce01b80629ee30e7434b4f1d82d23c727b2c6391ec93dbe349869106da171c0bc84531edb1c443654f6b9dc213fa78bc1291e2d3da632d86849ecf0c9c0aa84c30c8d3d962e486849ec700e404e46078552181a7b0c4eb0d09379e44e8ded1ab7379c6ad44c5898a1c0c1fb4f5f8e22114a7aec65b1eb718e43424f59815a0e540bc8d6b0d0d37267a08dc91d893d5e35187749eab00cc2204f538a7a18b23b3c6c90e1e1d9a7a8cf411b92357a7a7c4c10c86055a7a6c4c107e93d2e2cf85f89e93197c7a3c6390d0d3d162e7868a9d8b0c6c7624f43882e11027a0c1470636055a725c6391c953cfe1f284509e7b00dc1ee4f3b8c163ce62bb8e749e6f0a140724f358ac216fa799c89d0e5a3bba798c5030c1635746c0cd8109593cbe6f78eee9e2f140c3078f169e5b115472c86889e5712bc6bf872f0a4d3ca622785f50d431a843a44f278c723c9632d86869e4716942fc42a7854e0492790c41308b13c7e289852e8c6b173422a46318c6a14d43184f1d8cbe0e146b64f1b89da114278cc5030c163c5e2938d8109613c562b981de9e27167c33c435586aa13c2788cee71e1f1b343b98f038b961a2a780c55d07bd38b671686449b7b15dc1fc46b38e4a36f470f83c90c1212ea34cc6990d653a663058d5e9cef010c2b581ce9c5f37541524e2d897e0fca70fc5770c9937f644e8de18e5a0a926deced90e4a15dc1f984bf0c9536be33086909b2b10442274d7d828a37f26b7c5c9089d29e632d8e4490970c5c780476b8b9a17e2384c429089e1c3438447678a3a3c0a28dc51b1c3d155628d8e2c87a315541e8476182d239da3acc63d1d311d5e2818de08e8f0e346b7473d8a3638ba39bc1b71b291ca60db8dbc8e4f06dc6d746f78656212a295c1eb14f10f360c88d7c82ef14840bb42a58a3614aa0d8c1b1054907061e183cc835706ac0e044518a3a1142258c4a7096112b625384ac8d0f147c343417b8a4205ea0b9c52102e505e629081788d13147c34446858a3e1a12346c51f0d19115628e8454889f147422744538a3a114a0dfc1ab037d1b6e37b86da8d371cdc34d47058e6e1c12357c7470d5d1b663a386d88e431d6439046d78eb21b5a392c7590ead1c8e3b387228e171d9c38544f18ed613c236ec76b0db91ade39e86b68d331d8434c46ab8ec21aaa278c72709e11c8e39484f0898b1c8c26247218e42131234dc7250989001e34d80069d0318e42b6c65f03ab05a474041ad8ada06b40ea4e418a363902786c14b02eb14840ba45278a36149a785c01b05611a2e28f868a9abf18ec6af4e0b8372382a395c1b70e55367e0da8d9e9b1f06dc6c748458ad221126cbc1b91b2d1cee16b873a9e1315cc6c34d85836e36126bbc1b91aed17760db85dc839f06cc0e741cd836607321edc3c507b50f861e283e0839306cc0e441cb8366072a0e3c1b3038d077e0da81de841f06dc10741dd836a07720edc1b503b507660da81d8883b0f1c20e43dd878a0f721efc3c507bd085e0db8216842306dc1084213836e084a158c1b905610ace0dc82b2855f06e415742ab83720aaa156c1b9055935560dc8d549e0f0e6472b4215836e08526dcc1b51b7136660db8d98889308e42244f0588f616946a14f0382e613b42284f01828e149628d81571c461492361c6c30e7138660a28e189dff37cc0124efd9cc2191a77dc03300c1042608480689df30e747334ef7828e0bd277ac6611d853afe0948ebe9de70e447254ead852617ea39ac5fb0e033ab438046bf8abe1612294c51b0a521cd439887370eb21d7435f8ebc9ccb39943244ef1817602fc0124ebd865e01642be8ebc9ddf146c2944e77828a39da776c32f00b215f40ab8dc90c953bae1c58e4a9dd3104c288848b087d3b9e290814502e93b9624085fa9c6306cc7184ee39ba20eb2770c6650cc6152a76fc48d087d3b762bc86390c953b6e27b84fd0cfd3b663ac87009d7b3af40ab4ed786ee0eb276ac64b0ea61da63b5851f0ed21a1a769cdd50c953b463b587691c4d3b3e3968ecd8ed61da4765c65f1d930e2c6f2c51f1bc9389e32f8e26826f147c32f86390c9604dc3a94e138922384a763c3191d8b18ec3254ec3873a1a4a73ec65f0a3e39f2760c097004912be25384ae9d7f183c6ef4e6b8a4239aa362c521075a1bbc378876b0eb21b143ab81751d7b130c3254ebb8b8e117a75cc57919f93ade2bd8cfc9d6b0f2c6994eb387ca0fda758c5fd1d5f1d5c756c7590e853a161888e849d5706cc1714ea98796)) (q (ReplayFast.packedGroup 6 0x6c09d50d788f640c286accc3043e316a869c01f00220292868d0990d95433e2b281caa19b0d3465847e18fc2120423d87d68fc31f6c23687e0a1971ac439c50c9831e0612863c319142943162b481c8959f400c2c14acd959e087c56650c38076071a860c385131d3d8e6ab8f62a17f30ec575822f18b9089e56c8c0b044e2f2a1abc357179540be817864aa17b166410850bb83a631f285cc1f3182528562bc8ed31ddd280e50182a3142942de00d8140a16b15940e450b3a13e3bba858c45309be149a857c5050a4d42b61cd8ef0a157141423d8526818b031c0628024a15301e404f50a7890601541528e231e81429629f85450bb1428e2b78581214314cc2ec5023829618ec1c9909f20463bba84fced10e593ff67fe8eeea13b11ec6fb509b99ea040c5834e2f890238bc72350998e8a17e2272c4e5089d425e28385269fdf3fbc3a950958d961c443648521015e0f9439084e508a1424e275844ea123358c33e4605855a18143494e618c8e3984342508f8cc213fa846c18b09f6116a845c4fb031542261d88bdaa10f096412f8bc6a10b15dc6a54ef1a0ee3bc40c45039807640e2823c483208d420e29a82aca103197c80d507f89f210fa83ec07d0bb9186e30d8f0ca0f7030422d4e4d9c9a245a83cce27134d41de0b58184824b05ac0925075855a1814301867aa0e71464838c5bb0cf92e1e1c18b86a0df00cc04f506d88ce41ae2088452a0d3093c833c25500f2085a832cd6120aa3e3a829c12920a534be3058d2e9adf11e420883e51add4176288905ca0c7124c2975061828e0514461505f8c7618e4494469b8d36192a732c39b0d251c7e28e871e898b14741f284c489633994258505d893214ba82dc0551e8141661e58bf89ac3052c6b050578a86170282ac6cd0dd135861c28d60a0a7142c6ef50518cd21a5a369c20f15b91a9e36986a6a09f09346c7825495bb2b74114821f04622bc256ed04f15ba088c60f504f843608ac56d504d8a7a18ca0e7c03f0ad2073a825c5cb1a5941262bb8e9694370e0c1c58a1a9c9b140c7264e09828a3824773504780aa1492822ce610c95410e373876f1c4d41062708eeea07f1a2c81ecdef0a4d409e28184b08dff11e437f50038ab6400a812d025204d40ee31e901ba036149a812c2bd204940e62b2824b039d40de0a38d60a04f409c5f244af879612ba81ac60f10652d2e0568b4aa067183477ec65b1dfa1a1a818c647205f3754293502d8e4a388432584c302a940ae3018d54a053002c109502785722ea2812c2cd173d408e27184e11ad91bae3758774916b183c30688b4a043357c80fce611c4d2b061f78bf894932b0452480dd1651407624385269fcf052c7f3501b8ed21cb20a1cdf91f8504f60a1800d027940667c98454a02f182c3234e7d8e5a37b473e5015862e344a788c639072a3c42809c00b00c5404631c8747815a1d1a807c38b1a2540363048f12a0170e0c68950099d9e3572803c03b013938ae1428e2aa00b189432b50038ab219e2800c57504e217f26d2c5931b493a961978ea49fff01e41094ffd9bce1cb27fdc6e50d753fe61e384fe9f0f18347c34ff78ad218b276ecedd1ddd3a6674c8dd51ab93fd602b80e49fe70e2c5544fd58e721ac40724e01872a38027e1c5030a4d186e6fc8d5c83ab23cc30d819f032e1ff445f8851028a3f0c28984d111fe133c47a80550aee3f544788f07120618e40ea86090c8a1d4c44e8f8083ab19ec32c81d49fab3d047e3cfef0d753f0e479861b10a223ec0cb88bf028a067c3fe890109a223fc3058fdd11ad3b260a2865b0c723d626adc4cf11e9186e47e88f30c36356c76488fb11ea140c24085270e5a37b47838f779d96240a764c85111f623d42818d5d09023f54396461b8c3623f23ccc285015a039230dcd5b09b618fc47988510f3223ec48088f50f363f0c6ae84810e5a1cbc3998ded1afe1d147bb88ef1f8e197430d8ec91205186e1cc86930d2a0c0c33485c70ae6186c32b85751fe617ea7e3cd5d0e721ac4396848110a223c47e380d303463fd44818ef38c7a3bca7fac05507361a4c27e818b015203947f9c27107713fc620984469fdf22747c74fd59faa3f1e478889d1f1e3f1a7f6c0550aee37227f3c38f1c013b761c281690e5a22747864d5b91e613547f3885111f623f447f85031dde356c3968ded1fda3b744814fed9dde1cc43928f071cae23c41cd83b306363b1445f8cdb0be637da7f5c28519b53fa619785790526014c1044d5b8762395c6ad4fe791fa135442888fb120223fc6ae860b0e621c947ed88d69fcb05a47f1c38902ed37760b4838d0cbe37727ebc6390c8d3b7631c8e7c9ab723ec4288d5d0e621c941838d5b0672235c4818edd11fd356e6ae872d0a063f5c6f6889d1f8e23c46ad89029fc30e3c6894fcd8ba63f327efca791ad63e027eec0531fb60cbc3ae86c102ad3f6e1978fd98af219327c6c0af1f1a114a7abcf5702ad3f5e2438fd591ae014c42588f09fa705c40d14fd1815e05ca7e7c72d113a35f60b48d7c9f9b0e6470b86929f0305a47c04fcb8b4a23da7e4c38f11e13f1e3fe8193117d3f160fb8cda9f87214447d890111fa23fc6ae833f0e5e23bc6bf8f769f83014c4254fbf99da12ac5c14fbd8ba617442a54fbb8ac60f7a7dcc16d018a060a78ec14b1e391d8e3b186729f6f) (ReplayFast.packedGroup 6 0x15843f1520f8b5217f2906c4090b0d439e87382e2a41701d406452098af22faa903c1210561481631c8f470af241128ffc57723fd480e1d78bf69a2f179468b40818102085a82bc53520ad48060d981b704993fbe7f78d5e9a170aec68551ef8aee34fa4dad1ef065e0c6c4da51ff850a3a5a8fec0530af237228fdc579138126be2bc89ae9e030ff47804d15a236073266bccd71a3a17ac68a51f98aca07328fbc5930b7947d62ac85810a7616f28f9c593042d47c63378d48a3df220418c889e906b0e3441a51ed809201828f3c65b23cd2fb61cc869294e329c45f651eb8a66150c31651e98ad23ede122914694e32d8c0a88a708ec719747db8762a3cf457c79351e59b3201e427f86690425478e2b085630975478629a85430b793ede2908fb6a3bf119c2e7903ea3bb014408b51db88ce42ba8ecc3952065475e2b481cca06718e481951d5863618ec39286e71abe0bcc30482a105c9474e64f82291855474636491cf9c423a927e3cfc71d494736330867ca0cf093c3329066a39718e48d851c98766344a8e3c20b193d47161c5901aa38706dc12751c183860952662ccc5198146fe1c68f48a37b0e641dd51bb997e08946a14f679dde1cc43928e211ecd46e60618186a36f196c80d404b80660edc18180fd009601926c0c4770796360429351b583660b82840c38d21013a9e7538e231ddd46ce277817691270c841968892a36305142b651af8b9a46ac35085f8a35b0a0c8d051ab8b9a41aa8d4c009001603226e9c0ad06fa374c0bc46c582d20dcc3624eb19d62192a8d2c89d1bda46928d3c16906e639aa75fc5091d7d46961c091a39e8e13bc77351a186ea3b8c8b74dcd86e605148a08d711b99467e196864a8ecb1d94339519d88220f948c0519b986e087c64e4cc5994e190c66251998b5217e28cbc5051c812c166e2855922792b1e58284ab158d465685a81c90ad219da8c9c3cb0afa34ca4ccc37313314646024803300c9463e3d887b3004946363d187a100492a062bb8a80a31741ac35085faa31337b48b751878b921a2c72c906a9f6f05a47db518585d20b8430182b2a307124422d51818c72197c2e48f7ca2ff16942bb847908220f94794517d8926116c27d8182895f1424257517b8af215dc43f499986de0dd44cc464986321922863c63b218d414e30890528fc7164c3f144b98ace12e28bcc56f1b8943f603c90fca2ef00d40e3517580fa083a2d6c1b70b5945ce11e87289e57140c7955171832e38720e7c2df039d45be32f83751e8d441672084810e661d142fe444f88d60f94227470988221c2279bc2e905c2180c31643ab80aa3cda1d4c65f22090e9e1d583a707522f3a8b6c6250cf145ae29f85370b05440631e91008fa316942d387d0a2bf1db46f186729d3f0f1c2a2853f0926457a55acab51d3e07cc0ff8c1aa2d334e467785e51a75457e2eb845898ff15ec63f50e98bae1182647c4fd0cf92ad655a8c8f03ca315a86bc50521ad29d624082791d2d14ae53a915f0a5630640fb8a8495eb43a457a5167871a1a1c8b2c4c302e9458e14b83c08a4b014c2925161837608cc574515f94ea2a6c61a81e518dd457609487b28287050c0ba4b8582522e123f1c23d0b811f7e12386788fbb1f7c3ee83cb0fc51c9e03c87268e031c042fe515b817a106c22d4f2388fe3c8a25cc4b907c1456614685a70bf1455e27084ef1c51455680f8ec487c700f42b183e2906b0e1441a51538012002c068514d841e0844005914ca2a314ec109451b8a360eb28a7c1b70426151401250cf8076433a8a6c5330395452e03c820ea293157c8a3c03b039545162b881daa28700bc891514182d23b9a89fc035039544f629d85c0a27724841c38964a2731fe4400880f1026408c4065137805e01bc891d1230355266e1c2899aa26b012c0ef51338ae6076a898c04d03b144be02581dca25b012c0ec512b8ae20772894c1a3052e0ee2893c38b12fd3c7631e8f1c86ab0f9c24e435386a60d52892c5071bb9448e3538088a243140c6ee511f816e05da88ec3e707be446e2998216a233012c88bc57303b94456069809e85e315cc6cf42ef85e2130c17751138b2608f439551118b9e1a22887c3e508d61142157c603055d289623d847109022892079c45908c203cc25242c996d22eac1648bf29ed714647b5510d8b8e1182885c4050aba00dc1f05109872e064c0c446498c7615f432451078aee3ea2882c4710b9240f434284bf0a4e440e7c9844ea203120480d5067a0ce084287fc0370aba10141ef4c098b26159412085c0980730245ec85ef180543f611f803b014943ee2bb87aa9cc318e473050f98afa235a87bc2b305cd43d610b824ca1e343c415250f38e8a1cca878d0990e6542e62b185670cf12a062bc88de935f15dc4d74a75950207e40f6820514e92a0685c81ff03ce2a02877d0ef21e142e685c8a76a1e330ec1188b06a1df08a41158aea984f43bc10d8229184d43be61a821f19352b9e8778b0104522b9a877c231045630d25d9ca6f176607945d24c7f8706074c63f49ab91ae15e44d550eda1d630ac1188afaa1d7088c10f8aeaa1d3088c10f8ae495eb2bd41188c24a1cf0ba4872c1210565438e56c823117552ba65748223046230a2574caf9043e2ba2870c5650cf1437e2bc8c6ea1bb0a6c56e50db81d6041422d50d98016))) (q (q (ReplayFast.packedGroup 6 0x161c29546b38aee4a8c2408731205a1aca963c5c70bf14b1620a8212a58702bc7c652c1865e28528ccc28d23313ce602a8f38a57f104c24492b9088a3d2e2e38f4a9f1b3e342608454a57b0e247144fe382d23f8a95dc05707ed4ae6209848908b14ade02a80e4a56b14146fb426d82ee09b436f86caa567138c29352b187321a52957c6cb113a1c4439690b09fc702b47f14e198252386275fc3271d7d26b62bc89ac9ecf11b47b352978aee441274bc27f1d2d4a1e2be83250c95224e94b8892a50335ac0bd51df8a0a477a93ec57d0cbe3b5293ac5791d8d487e31d83191d0d224e449921f125549162e4892ea43f135c0b9519388f246727ccc4911d7535be6ab80a489cf11e46b785c908220f943878f7d09ce1c826c1c4c91b053d9e13c92808e37140c094860f1ecd0f462b18da282e7224c31f92af112618fc42b88dd02e6133c2c3892b098e417490f8931125a3cf48c94173912649f49438173242e24e20b9c8931266215c93e92870e36483c49683d11262140c6ae92750e5a1cc4399892b113a38843a28661092e05140b4914102e63e641b680a904e21a5c6bd85c7125e11c42fd43d1a50e0ad433684a90c56132449583d12489483e282909c935b0a1c9074891935a21f41928890935b0c9c19789aca55f0d2c93e8bf2a55b2f2c1128c0aa4fb49f442b4d679bb619de91b8d670ced12e602084b8a5571bcc954ce0d05494a9e44e84811bc14a9649083cb12394a8e24082a48da31d4c368875ca313462439652a1a0462152772c5771dc94a6623b923c9127224c94bc3e7252d3e461f282a50e5a1c347c84ed58c723b5243cc519013216ec9304637807e071a190c32106560cb443c43d189020a9439887251db2192c25f863707e60fdc01583d091274a642698892a53f29cc5d581e5176d1b466f68e0d0da14a6644984d725314a76264890ea537357447d5299a5320cac46f5299912625041b984cd127e140c2aa83ad04f6237a879d0f30bf5224e44984cf252f18fc949c5871502301a449c89310c2496e0a2832d0506469a449d25b11264a4c39c86f524f60cac427529588f62ffa949cd5d0992217a948c579052217ea92dd25b11254a3e85c8da2a4b70cb40a28dcd06be1c648d38051113a09c439684c9215635744a588fb234b125c92d4e7b8c5639ea449c94110b246944498145251e3bbc271924ea51f1ce437a927aa50b0d7448451a5a34a216293dc37d1bfd469638d8145234a3574396889d0e3146968d2814506be1c6447a889d127e251c396862b0a2e1984855867f0b7624ea8eecd5d0e5a22740354f99828a47726c6cd8d1c8d1c6e362871b126d3cee27a86929e3317242ed8c0c9c3f014409381648e371c6c26992850c16142c362927b09ae24ac2408e411e321cc409387251e763e6470f52858e361334942528d872a05da945c319251315e431d8ec70ea61b9474352878af22372942c6c512611c6e38d86c510ad3a1e0a5838f1d0d4a0e1b28906a5030f9405b9250a4ff00e409d471b8e361b1449b4fb188da0f9405b8fb0a4ef158c2df471ba4ee4174362892d0d8a49fc498860b24ee133c38d8479125549fe26392768e371c6c495469b863618ec34d5277a4ee49ea93ec32f11b949ee3628932a4f312346c4435786ae2f9a93bc6c51f9e24da93ac8dd0a52215a939c3851c5149c629d85be945312042388a28a4d749ac3ae526f8ede49b63928644a4d7383492a5269828a35cc0b94e298a0e38a2931c33107813a9e2838ea69f9f141c735cfcf1ddd26ee30592468da341047a346c58da20d84934926b0da205a41b086c51cd615e44dd4f9d9f3a1102368c6d1065622161b088ea8da349249318884835b1b440d6488586c249ac36291a7028a15e4442526b86c2499a735c379029639aa934c315124d499e13d88eaa4cb074c5db526386662fca8eec17302ae02a48ee526188261234222502d824e40b2928c5cd24a13e862328fa0a34b0e0431c8145234a455c92fc72d24ae35b2737c1270a1639ba92ec4d310c9496e04c8118a4b3122c790525789c63bba92ac5071ddd440e27583e508d6440a929c6f10e4a1932928c5fb0d421152927c37d050639aa926c3611229492e1be8176a4930d841ae8914a48f11e438d52458c7e161c5408c04851f0cac14783aca4870c947ec51fb8aee47ea38dc509079615dc38d5241852215e419586c4a47f18a430f854a9d073a0c136523d8a120f2c256864307e538b66ed85808e47103c39147558c720e3432f92171e8e1dbc39282c70c891c6e256871b1afe1c0c3aa8e2c933b2674323523b8a6217626e9c32d028a374a91cc6ad01c91ade1ca91a28c3b3b8430e442b8de20eb2095c47f010e16a42154007800e1adc09552378ab2160291ac2e90ac23cda919c3951e4d374e1408dd2a34722746f691a2a46315dc23c85faa45f11a405b91aaa45b11a405b817b1eda46aa30ec67d0cf618746b1522b8c9a3abc2fa52298076475a317c5310c5d489e1658c48a38706cc8e150e98a6e14fc2c045418a7e15141e390e88a7314e42a08582a44b05c41d14881809203223f9c88100ae1fca7cac0431f29488e2be80571571488602a8a72a43f15f402c8ab8a43b01a4539521b8afa485a90cd0b907b5485e31c865f071a3b52567cddb159d4856299853b0b05484e01f81cca423) (ReplayFast.packedGroup 6 0x6940b94e7d9cfa3bba9c7c6611b551c5e38b870d1f414e360c983c0a7170a5c7a7c193076d027e009809e82a714442458440829f3d3c093815902a6190c0a753898a2e13fa9c3cd6322d94a3619e9162a3bf02b49464e0986fe477a2cbc1291c1110762cb841c8857388421553858c6234829c1c4d50b0938a60b48e28a7030e2c81943d789f613dc24b83d7012e11027a2c38b1e894dfe22b85daa24f0e2489353078ad24c1a17ec1b9036a0bf265ec38b11d932ce475838b1cae23b2645ccbd04c2322a546ccb307de2a32646cc8d04d22d429aac5cb26aa49ea9bec51507a610fa938c27f0b9a09ba73fc60f064e39fa756c5791d5940068b686570782167c8005251885217841f9512381624942568cad101aa299a2a9c2350aa6448a81ac53124e13cd68f58f3490932124405860b20694dee242857719dd4de634c90bd0d214dde200937587c2132c2c353738b0a13542c15371820203ac0c1536f818644229b6c0531ae645029b5c16d03054da605185191aad4d9e31c926f237d47c68f88d4ca44f0e5c1594acf8cc22b3a5b7cb6f059e489a61ec2cd18794d9615e8c48a6c70e6417f8d770d2546ce23a91b29ebf173c0588f5f0d094d863868ded1b2a12fc342535f86720bfa9aec3911a254d6e1ca91a29d0f344c16182c5189a4c1c5c8430b86163a1a9acc31b1c8d3bae31c8eeaa6af15bc2eb85330b05379632d8de4a6ab1a2c37753538c124c0a9a8c3151ec14d3e1419048a35b0cb48d6534d8dea3d829a5c4530e594d26797916ea68f051c18d8154a2cb459415253458c4e478e2ac8656907f478c25d843b09923dfa412c82516ba0b1c5b34825858a0b3c5f847f38fe6209402c8053107d1fce3f988ac87fb0ff41ed4c3f843217025c4c219041d2db608280a295d3004c005806485732ba416582cd05722e22574cae905760b3c61f4ae996da0af45b940618026002c0304adb95d208dc1128adaa687058c20580688cab19542038586836317fc0d853418d2e4cfe27e818aa43b034c02a921ca67b3964888533b8736395a99cc5a5050646ba99bc16b03054cd61818d9f05fe14f41585333831a02fc0c1518788d2461a1abc35717ed31060f281f718e92dd69998b7505763102999c2cb05722e2a6aac2d91aa94cc626a84d109494cbe00a801b01954cb62f485ef1a9d4cae1269329a3e60952993c11f02dd4c96281850512954c8e1b28912a6430d94487531f8f460e143c95319849e19fc3328216a61306648b150cba196038a982d30526114c5e739839b120a236498b93189bab15dc7208dd50c894c760c78e1ca637157c0e6531983a60e0c6415317809a39cc0ec5315a62a33f42f38cf4a62b17ac2f48d3e9ce7063c73953138cbe11ec8e24d278716172c69353118c060ab2987c2811dad4c1e16f921280fb01f410b50bfa60e42fa1fbc4c107ed053e260814f07ed4c361c38ed49a1306740ea4c49989230fc1618d0898930adc15c8c48a3134624152476989861da2229c70d1bda114a738c3971ce14c2e00981dc98870b748eb4c2f985e310c0f68c14a6132e745d0820317494c1e114823304622c0a982d30503f207d45f5530597aa07f45e753038cc2381a34cc59b042104b634c812ca5df35ec054829525dd4c06282847d0a4d4aa69548748a5ff0dfc78143ab890a0eaa95bc483256d4b561d288929ec30ddc6ff445388aa114c25f8f608b3b030c2ce502b88e646cc6f04c7385960b3415c8b7718e640ac634503da07a389a5c6c0d3106e121450f4b6f971a0b345b74dcd8b261caa06fc37302d2373477392d5113a037c6f052c39f1e37e492a42e185c20b92936c5070c723c9c80d91e70ede17b4936524b82d2492a25ec3811bda227425e52b3a56605da8d9c70d113a4b0a7c6c0af113a1c3478d836d0d2a171c7c651ab88e6007678d872d2365005e00b801d019146466fe9140a2fb11a48d5459d832a45f2073c0e7232102062ce8080a12b11bc84a5277a4ee110239ec5070e7914961918524a5fb1cb4277c39509dd3e0e149857b01ca0fdc05484bf1f06118297dc6230cf1459e0b48ded113a197c8b35165872a172c8b252f98702172434552f7860e0eb2977c0e3010a4afa277c89d09de4bba8d9c473054913be05691b2897b05dc0bc84ef09794bd624182a4a5e7015455847698ed21bba8b2c72d0d1722746f686890d1613bc8b252f18af644128fcc25123f20932977cded113a0e5425e8e00a5db1cb429349c19bf2149a412c82500aa2702975cc4b076a30ea974c3c7078a111a973c82700aa2712972c3ef22094b6e05b92da89c71aec710889d0e62138a228cf9308a14b8e18b8758a5c3014c9705157890e3f027fec3950b96455c34487731adb383436684e39dde138c7734393828a0e4c31e8ffd22ae138c6b6484b80b2212a970c31702ad4b7e064845a9e371c3444e80af02f205dc2608f1aa5bb05140bc4edd8a0a3b7292fc89d1fc5468e8ab81450c72468c92f515b8922456a6dec3cb1b794b6e1be81789e6714147998fe2a5b309f4072524f828a493a96bc32d0d6527d623889f48107105c04152d5828a0cb48d352d3a5521dca7fbc32b1fb10b867fb82e0906f120424388368beb15dc2fa52d1888e110c20984a2a36b06e48da52cf891a4b36209845ca59716ec33f52c99a3e0894655502d80d2)) (q (ReplayFast.packedGroup 6 0x427c6ae5083a2e2416e33086129cfb18e473e4ba7a7562e9a80fc39b0775400629f8019072e07741814e25832639c47124a5b80b2296a7bdc09700ba0462797d0cb0a4d323e27b8c8e9aab05146aa4a3f867e189480040d781ae28fa776c65f1e5e3d1a750c2dd21c2072a712c33f0c4a45b48b19345177637ce5de8de79d563a826edc57d1da9372684181cc93bf0cfc1e0498b91ae262c17581930c2e49924c5c8d71316277c18b885093bf0e6c481836d11ae074c4c5863d1c4e1dbc37382f5028e21424ecc3430781262e0c98df3041e136426b85871356262a4ebc63b063240ba4c5c8d705d6262489891331986352c1338b569313074c649498784fe31ba4c2d01f24e9260e06185da911f240c1f488fd111e3b2a4c0c35d11dd223e3b98e0d1aba4a8c446c8fb1117132447a488986263d82435c4710b92443a35dc3870d7520b627b8e248d7718f47bd8e2689cf060c27d8e1287d3240441683e909ce1aec0ca905d111206542688d5b0b3a144c269852f11fe118c4358902911306542688d5b0b3a45c482e88f311ee23fc35088f890d715dc09b89d706364674445482f8ee21c447d0482b8aee3b5235dc4e709a21aec3fe4677828e19da35dc8ff09a621447f68d5a89cf20b447843e989ce0fa4269819f1bb50fa627383e901a6148626981a087d3139c1f4885103361ff21f4c901105a139c45f814d034223c426388fb094e277428984cf11ea0514290863f212a15dc4818dc90d36359c1f283e911f2124c69f467780aa0c4c215c42b02ad139e41689010a26356c26883e70d7619dc4c48981130618ec82e89851056262c28f8d5b09a614bc4358493028e139c4c3482b89a2144c6b38c068cef277429084d11ab6144c44984d303624174478814b0c7620ac446888b0aee139c6038677111d20ae31d8eed11ad1aee2698901105a144c6ad83e709a2276441788bf0d7620ac90e88888d7713446ad8de70d76214447f905b0ff927666b389ab180d20be4ef89d9105e3fb4447482d920220b44ee89031e0e23cc14185131ab615dc31f83e71ace0a6467e4d678cc2359a970cef51205424e1f2846d0b92424c7ad4ddb898e376a934c1e319a9181e30f8606905b20b42698850a477172c6825095a39622fa13dc27b11ad20b6480882d09a2425289ac32f1549425645f81451d0223fa416c82d226a42544795135832e0e5c0c45095a35a277626888fe905b172c341913509a2425447991ad1ab61214236882d0b3a27728f4c37f269d44d62e58683212a23cc1bf8283226a06540c0829d1a5a4dfc66f513597b60a742ce80f92163176c5fe50958a26065c2979063a6fe303282ac38917ed3dee3758dfb828e0a8c6fd4f799aba397692f872c9bd31a2c6f446a187ca119414185cd24621a846ca4e158a22122c29747218072385409d44e9a12a1c842748fd09bb706841d281d49b570e7434a4bad815e11bc1f281451ef639520bdc145015a2eb40bd49d793ae0c6c4464d938b1a48ec7c546778cc2376c28984cf0ced355602a8f78930726242bb898298ef180c6aa4bc1828e4b8a5ded0e505660ba400681ca9777198c6d59056976329a48968bb0977339745ee4bad9b260eaa5cdc39906052db618b8c6a94cb31e40fc8c6a8e9f125c222461583a618523a6c2f922651d2e0a392e08df7051c97190551c011be682a8fe68dc744cc34a46d5a26636ba30bd13103111856151838318ed184e00f802302de3fe22ffc3b11cad0f3e23e8fc0844342d486286788383474470041b1833e418a01ac05302d249a2015c1931f110016029827d08e602c407286ad0d5e1c3439990b08007082c110859f04322e6c01a83e70c2a2efc0018bbd044e00ec1168bb9079e071c16d8b588007167c1108b9b006a0f9c30a8bbf0aa2185c5e48219044e00ec8a4822d058e19bc0e581c717862ee42988643079e2d6416a8bbb0bfe184c3a5874f0daa1b8c37d8005175a1be40e08003005606c453282eb22691be62cf8615177e0864113822d1772107c2108b6d17810f3e8a48bc300620f3a30bc2190ad2072c01d82268c2b08845cd82438432366a01ac2211736167c10c8035178645241134035806a29941108b9b0432366c5df859f07de090c01f81cf038e2f2416d8bbd0cde081c33c89c6848700d45328221173608646cd8bbf07de00ac121859f16b2089c1e7cd9b177e154401d91e9038e2f2415a84ab079e1be43a6866f0c2e185432185ff177a0b445dd4035806a090e1168bb8806b08845cd8219006a167c11380fd04854eb60318ae980260272121cae9013901d603a8242844308845e54ba7973608945d353ab8466087c5e253a9806e3eea9d3c22304622e6a9d2c22317954e8e4078087129d4e866078c070c862fca9cfcad917b608745e540a38432028a340c3e700c50b0608e85ff05821a028efc19b11250fde02a832d090a15dc1d686f11db238841fb8e548d170e043454e45a3be35ae6b58e449b7336e432b539d87ca3cb29cdc32d23411c5e38b84aea7333e2427e8f70a72f0cdc181479989de1ab43cc445587ca11bc22a4f2d8b9e3cb29cac5cf2697197c344510fa6963f0a81dc50320751c5623584eb221e1c34388872d0ee2149c2708f4689d718e427584df20351b863708714a7270c549c8d2ab07593bf630586391df9181e331860682e7) (q (ReplayFast.packedGroup 6 0x74c48247d9981a2ffc2f18c0a8faf0dfc6f245218a26148429747d58af20a1c2fd401d88e60072387c70f0ede424a3e9c4ab15951f3e0018bd68f9b22246f890aa8f97114c97647c988ce141425f85271f2636523e3c2a50d161cb200ec37d00391ebe282936125d91e7e1bb8e048f1b37e484b45298af63aca076c19f20b9034606887bf01da03443d780110a92008c00f853700321e3429184710f3e1f0429484cd231e18b426b860b21d243ec69e8c050332128a294c7c10a0e149c39887250022008c00f80190efe14a48c7860b1fb61e5a294c77f0f82141c3cb852909921eaa3cfc4711bc20044011801f003222746f6879b0f8a4cec78387931f1e46323cdc65f1ec91e363db80110046007c00c878d098e463a3c6c4d301a21e343d747918a26420a3c6c78d0f5a133c1e290e90f5643ec75a478d8efe004400c84cf21d21eac87d846d1a7e12643c6877a8f170cc41dc4787a676416a309c39b219113c60a2936c827f074c1398c6281db03b409f835989ae1dfa09fc01100461ebc3d3879106b2007c00c847109e2463415291890e5a1f1444e806b0f260d843e08661027d13c6152844d8e621c9493a879686b303b426787b685f7131c3db4167862a3b5a09fd0a51ee103b606887bf01da13343d386130f1603b43db877f0a2e0cb435987aa81db184c07687a70f221ebc09f85cd01a21f8424e90e902ce15dc8528d3a83bf42ac7c98fa082cf1f8424e87db0fb21f5c7e1872d0e1a1ebc8358545003e14fc00c82170bb20dc49178c8b1a461f241ce81de827f1f8424e87af078a151429f85d51a8a34c42e487dc81db1ecc3d584a70c261e9c3c5879101a243a43d7879f0a0611ac293872d0e661d143e3813f1bda45bc3d785190a3a0f141e385450a92008c00f85770f96111c21f8099020a03b43e2879b0206084c330828b05f63fe43c38c9b16760acc0b3844d199a0d6427847cb8b3e0a0c882413f8a320f1400883c7003e128c09f47c78f4e1e2c3c887af0f3e11ac293872d1bda45bc28c83c70046007c3e2816f211d1e7e30987b68f2303443df478f88e23f0c3988ed90e5e1c2c28183e508220f2c9288f908f171f041b087a68c2703443d387af0f16134c86587bf21d214740088023003e006428986610c263b0c3d590fb0efe46341f28a3d0d37051c34d478b81a21efc2a2853f0baa034487487af0f161f123c6c06300aa2ae23c5c5c9210a1eaa3c4c3131ca91e1e2368e6c8f0b065482e478386e6447a01ac32f0069177e31c85258cbe471217dc5450a7e17649cc42bf82d23ec212bc5230349050e1ce9340827f110421f85bb013904e61ce933f1d8503468ce84d901a2095c0a181390faa141c3c587af08e6149c39c86b10f9e014c05892d882731ebc068814308e6034c26c84d10022007c00c84d500c604e43c6878300ae032c05884a314ad04e626c80d10272050c26a84cb01a6004400c80630f5e0f142a48023003e14dc17d80cb0a4a0ce419f86530566073409f80b11496291c52a8a5114b20afc25587d28a4b14fc00c81dd0a8a007c10b854900462e6c15980b1149e294c5268a5105da098c00287cc84af438409cc5250272095c3e0833f0c4a177a3c0c5bb22d914960a187c50a0e37743c984d90efe050c28387af01a21f1423980110046007c00c903d231a034426c87c504ae034c0088019072e135403187ab00aa3fca17dc0550f55050e26887b6827313443db87c509b21dfc3d780d109a24ec43cf84730a4e1cb46f6813909863d1209cc5250f2d034606887c504ae136426887af0022008c00f801909961dfc3db84710f6604e48c6814705f64ecc3c9931f028504e612b81390f3e0cfc26c84d10efe1ebc3db8471276240046fb87928bbf14fc29b93730cad0bee2a2853f0736176434a413989b21dfc12b82b50046152415884d9002204e426585df22ba0bea2efc33907320bfa17dc0230a920ad41588011003e00648c682a31715095e8ce87a681a346743d3868309b213443d785450a7e0e2c2e785df0ef61f1c3c880d104ae02a426584d50f1e1e34235910e84af151400f82170a92008c29f801922120acc3c481df04ae0bec6508c6505460bb43c3833f19510bee105826104b21e1414b8c7084af2d2459b8b45166a0ebc12b8b3c81a314fc2a285df003e085c26c87af00321e0406880b7176a2d2459b820b0f0a0a5c17d47c78d0614fc2a285df003e085c3d785cf071600643e580d1176a2cb43e38b49166e0ecc17dcb3d06a2095c5a082fb16691f1e2a2801f042e02dc664820b04c209643e3829719c631c417d8351199d2ed62a2801f042e14fc00c81df07462d246408261195d2cb62e787cb0a8a007c10b8bc7165a082c05b90870f8e0a5c5ec47cb8b9e0e2c0c98bb50f96051c9da4bb5872e2fd23e5c1930b9e1524011853f00320acc0ef87cb276a2fbc5f182ed17691f2e0088023003e006419f918d071618f47a2876f0dce37ec97187ca968b2d045a282ed16692b6e8b08ada987b312461e82c718914ed60088023003e00648c653b1a7621eda9d9c1690f254e561ba9394a763140c9d7534f89ae1eaa8ced19d269e1eba560cac1180d4d3e9d787c506ea4e543b984d1269d4ebe0088023003e0064265918ea75705a430d534f9c1a35743db519d86c21f04870d0a51b5d432e1b087c0a12b) (ReplayFast.packedGroup 6 0x480a702c0e10d2537ee1d78bf706620e0c46d4de5867a01a202dc19900b605926f1c4970b76110a6efc5bb0a324b426dec0b11e59369645e88e72586236a6cfc4d9109d365630d88e48d1b116422d85c701524a043464d8189f613dc04b848d0186110401b81109aef030c08a4d7588263b7a697c639206213847304d0d8d5e1ccc2934b379c3e2cda541ce211506049c9a34cd58aee12142fd4ccf86ba244a4dcc8db06562492451c87d10f60ca418888a293670b5c8eb487d936621f443d8882936726e44d9831b137d26e6189887b1371333623d8860995f14c489e4ca18a321112638c4cb07c131ae2af8582989314642204bdf8736064c8dc4b858636344a5b3c31b2015296e05680348e3b123422c4159a6663bfa070c71d02b2296c070885316ce24141cc8c7125612d9e52d8b6711b213f407088530c26244c18c928911812d9e0708b4189b2214a0acca5b1682066438e87ff16ce24445c28159170f397492a4b8589fa296c5a0861302b20d944604b8186ca214a5b3c4d31683038438e885294b7312438e89068ce71204425430585463432070c15906ca296c48881590ce603846248907060a0e6c26a890902b2296c488850709fa390439c86b1168200ac3ff818b01520eaa5a0c905062e2362182c0e11892241c5a088c107361a541828d13067244cc3ed8c82860b03846248907168223041cd869514b6244427e8383120a00ac19c83050ffe062c24384571a312d0652d89111f9e056252dc4d101c30564624866101c21c744838913122245c44608a5b07320e2426386311a5e243a52dc71d01c22444489814d02b219841a389050636131c487860b270903860ac8c492506056438e80e10ce73f3c46040e196820e640ac871d1226296c283866909fa196427a802b0ffe062c92a80a90e5e1cc439c8de31db2388435884c91212015495b8483029e03841388673010a08ac03e859f04a223ba5a0c1590e3a244c52d8507120a051c18d8b4b11822d040c987ff208e13244844b4b82d249ca5a0c39b16810c161cc84fd00560c140c5932f1aed2d0627e818494b7056438e8913121e182c92a87310e4a3f6c46c471d86ca0566624866118d624dc5a0886514b625b41938b4b0e3a25145b38969170204f431889630252183c0ac4b8189ea1aca5b3c66114b61c745a08c6b098e23ac4b689450afa219409e863112c604a4307858717291c763308c49126e2d2c6358b4110ca296c4b68327099204f431889630252183c0ac84b1899e25a20acc66111d6409c2818ddf16ce1c7426183b50d4612c45c0820502b12d2e5c28b4b060619846248937256215cc17f8d77002a077252dcb85169619845a08865189224dc63583390996135409e8963128a04a49af8d77002a003447580670646296a5c2cb4b0cc22d044328c6b0cce0ab449382a3170a132c09e896302522e1a5c2c66118d62d0433382ad124e0a8c5c2886512da32844b4906511a62d2c624893717be204426490a712892e164328927061a04f41a38b8512c52f7e0c9838317bd32863308927189224dc6359171193b41944694b4b8cc231ac5a0886506da312449b8399124e0e6c469816905460c3477386c90dce0bbc0e988ea96831984624893718d613f430988d316820e64493906509b225b25a0c66109fa312449b861311a631ac26c896d16824ac45a54b419892198449b84d909fa184c4698c6b193a2d046384c9d92da2d2e8328926968319846248937033213f43098c6b168213644b684cd0c62258c307881111a62f1c1c48b4a990322747f24305860a31e6178818a98e30cdc9cb8b4105fe048488c816498d7198448a4c65871205ea624c661249130f61788694985f15942b08b6e983349dc2e142c180520b0260ac2c7058a1d5a1fec55d07f90ffe1ff8f3c980b0d844804c03843242f25fac57303ba2fbe00985dc97c7054442943d1806e0f42581c58d0bb12bc65818237044a2bc2581cb0304463272513c3291361210629885330bad20ee0e282528193006400f80c88dff01542bb81290dfd109e97e8d5c884b109423f847b1081109641d8487144d10862108b131a62109469a44218842350c2118b20884310842138b1697b31c947108ebc97af0eb46e88688978f005400d80c8976b2dec548815119552dce9b28c3c96df2dbc16282c3058e2dca5a4c3b301ea0a7a563cac715f90e061c09354968b0a0427780ad2471154e017855296830cdc9b14b3d832642b259dc65b24d92cde23c8dbc84af05c412b4b35892e3dea1e7c505079d2cb62828d80959709046d246c58cda1b122a0c54101a12a8674f80d0952709148a44a858496433a13bc28104ee23ca395cd9f0a761caa541c14723a9299623491ae94af11a48c54a539f9a4ac2448c47f23310c8619088908d0b1a14528ce5908a9293e01f82db038d293601e83e3087613247dd4a4b981a302c2f08c0684073efc68341e983d2292c6ba820304022a12525c1e9150631ac1028c7883d307a452581eb03da2a82525c1e9152607cc66a41e983d207c40f78a9a947b292c51e8c2f03d207c461a4a4b949629940fa81fd18dd292e60a8c130406306251ec1e103ce49a23f0c1c9038e14cc8144187a2ea061a355cc030d5617942f48c008d572f5c2f08bd4830f061c0b6820e8d4b1aac35247dd8ade0e6c6e547db91b2))))) (q (q (q (ReplayFast.packedGroup 6 0xd944878331173607447f488e49aef0e6434a83391d862e6c27e8c7885eb25946bb892105ea217c26c911f12c135de17a885f12ca35dc49884d912c2439426b893ea1cb12048f44d7785ea217c4b284d71aee136449f880b12c212041c591fe85eb259417a8fcd10150bd617a89651aee24c41ba865f0506172c5eb832911c935de87289650cbe1ec43d9839722124dbc0c98ef1030a02a44aa83d7071611c49ce893e85eb43944b2865f124244ec31e8e2705ea1aec3b98931121e38346ac880b0326447c4b08e2512c6141c1b3901b11f6118c2388099052e35dc4aa50e592ca233489e910521ca202a882d1670e5a3562872c4d7127e120487284d7127e0e3426c89611e921dc4388904920e209e4882513d919a3ff442f512980be469288fce270ede1c94887d27511c944164aa887911f543a61b0896285eb051c189836f0cbe37ac31e8fbf0ede3884373815705ea07ac47250e5a24a258a870c36711f5433e18c88e4a1930634813d0271f11430628c91cca16f13d427c844093eb026423185190b7621e465089f509f2189433f50ada3f6301a852d12f02c9270624389c11f1d424e89483baa11f14642dd91cca10f15e447250858a024bba6fccfe71bf23562841c0e10d2141c605b8634a0c7026c8e04fd7a1de085463142cf858a0b3c7eb505b88c20342823c1d3063231f2818c069154940a675284c32581409e27e8ec29d830244760500b886a0952800d34d0ebd3efe1bd83131f7d3fe671f89549fe7427c6ac4fd5890e40f27e6cecf1ab13f16198862522da195c18184d5268a38f26dcc339072e0c0c9af8df502d606247388d971b713efe7df83ad1cb713842aa42579ab237c472d40df829a0e9412b80df1126202a7dfcdeb06263b8a6c6cd3f23ea350a4eac46d065e363429449c7938e27527ddd14b217d3ec61cb8ef08a5301642944f91832641727bdc5cd22fd3d962888e789eb349344834f5395ba093446b4f3d80764c6a796cdd90cf10c7618e89e69dff31f468d81f315493b7e9928eee944f41ec2098af8863b0c8418f831d1105279e1908899144e279a61ccb6b059e30e25c5c2191ffe30a215bc2b7058a2e2a76bd131225a043a57cc00900260292130c26115f2327a130c21b04562bea100ccab168e098463e41f583ea312c61d820114fd07d676b8aa503ea2a7a76bc1fb1f8930de1e3845901a130a676b8c37043608b46144c37986e089460f4ed7845208cc8cd4e9f919e02dc4ab4e6380f208546c2867c9cc30cfc802484b90962392718d029039537be2848e629b6f0e2c1c189289b2b1ca434c867c98c7082c8e94c119822086c6094be78452087c6314af984462c1a578caf1043608b41158af8828300540048140978b0bf49b780d11de12ee60018bc4976301fc0c144bb8a2e12ea5d0d1a310a52da671886570e764d7a5aec0871215298e64f82651a09292e2c68db693cb43044f249cb890e40ba4e4c01b001a02724e2c00b216d06f60de8323189526f61c488d4936f14c47a9497985ba43124bbc399272d25ce243838902ed21fe2b79382904729840f38a628f1b014c18b8bb084d326dc1dd81ad07322fcc3c688e711b609a418d87dd89a6213a3c6cb5d136e06b429183bb07320e6c1b68da5117a23ac46d81690cc2394c6ca426989a223a20dfc4870f1906b64db83bb01560e5c45e88ed16b62ee2055c0ab098e0a5c0d68829137a274413481bf12fe02b459780cd23524dfc267925907ba272482c89ca84d314bc5ff851108fe272a0d6c9b717e602ac1dd82970b9630342ed884117422ee4269826926fe123c0d68b2f00d202b4539886905db01544ba4269898e14bc2688bff0a26133c6d0862d090a4e844e241ad835a236a055cbb9015623b20dfc9b717e60eec0d68c0d037e2edc8988737165e099c5e541bf981a09a41318b2f179608f403e8a4b0a6614ec2038584835b2e84899937f176e2cbc176826117ce2f2c913801b0bb902ae5ae89b707760ad414b821910fe208c2e58b2f181a02b4055913312e62edc1308bcb047208ec3ee8bab15b2301c01781ad037d21fe4db83bb06da0a5c31e922512ee21fc4bc89751bde3c0a43fcbf30b9630345d09133176e0bb45f3922721ca0054006816b16d201940c18a7302ca4dfc0a8887f090a2ffa6f7cdef25e925de2e589b707762fcc9128977181a2e848998bb705da2f9c913816b03064dfc5ff848711cd25de4bc85cb090e303481e8bff0bb61414244897696cb121c7ea8d5896c72d8c5b285e116c137f626c8db589ae161a646c30317e34e64178818897cb171c9cc4bdd95061dba5dcc2970ff5271e2bb89c6975332346a24825857a2ee45d48825001a0aba5dcc2bd240e31dc29a921305992e7e32d814b1eb12d764db82c311b12d6e0b48dfc85870af416182cd1b6a0b22161ce61057b0af415b8b5b05860b1c5cf930717c90af65ee8bb905760af45ae930717e12d6e5ee82c516b5369e27e84f720e12ea641291d705912e8629e8da6859b2ea416682c717412ea65f882c3175139b628c92ca9cc339644128d97001a26ca72cc03f240e14d40e64dfd8cbe39120bbc0ad02d237f40bb4e559b4a23aa6fdd077266a062265ec0e117d926de9018cbd075e37ec70291269047208c4db89bd090e172c8318bfe997b387465e4e1f87160e0c4de4cbd997a) (ReplayFast.packedGroup 6 0x259432f82c5124244ec4f0863d121e406c7128994858b4cec4b28339072e263409e890f07162e441628d128fe7037c4b1895f0056252c28288cd1dbe37743968965113a22b206fc95f10be1e2c015894b13461fcc49090ab01be1cb476889648fe7268c3c593210fe625944af802b1296269676790aa8fe70e5c73292b109fa1fca4d1c95f10be00ac4a585050f1623346ee8b4b12ca248480c90e0932b11f4405498d872e3f1245bc4f3116713e433d48b18e963fec5e0478b92be1e2c015894b12c642ac396889d1bda22b47658964915b4cec78388cd113f3e3c490478b92be217c4b093210056252c28685a521561cb439887331bda1c943a2878b221e24823c5c02b129611ec6fb8ecb119a25943c592b104e24b1a44ad04317811a360b4865f071a1a32438cf450b9e02c452847f3867e31e418147b39c563a547ae47b1872e0cc41db478b872e1e2a1ebc5770b923a6c3cd402b87ae134c1eb885f09a2133c4b0893f00562484456863b26b225943a99171113a3e3c466402b87ae1ec442f802b11f613441b3836312c6243c7838e7113fe25923d8c02b11f6217c3d887b307ae067c0cb880b09a225845008965099e24fc2bb8fed090a248444a92b10916294c85e8d3f0ab246ea383c6990d211b0619f8e04805700ac26983d68d4715dc1f28285224502ae4b282850d4500ae01580ab134e0f5c8b884cf0d820d1c383905d1bca1fcc53947078b0e0d1c0cf83b11bca1fcc5548ab90b1247ec1c28a108d83217c1eb84cf134e02ac360905d078201a43f9870704d221c455246c180560f5c26791710156067c360880a8e0f26d42c391fb1a351b064668921127e05a41c2817a815700ac05581ad866232f2055c02b01560e641eb9171237a133c0cf87f30b0e01a455c8aa907121622055c399067235dc26890928057107c01581ad134e02ac45b8a13146e28e431d89d124ea1d743608707099e385451689d514611c1e4c6874b10150bd61c2826d9f1e2a0c36440ab934e06b417a841f00561c1c13684cf01560c1c458865f1166227c8bd930c9163161c8568a111456273c0a38e2700b23d5a456c961124224fc2bb91548157107c01581ad134e1c1c267865f015622cc44f88ad070e15dc4da8ed48157107c01582f5035a269c383826d17e60f0405589b510e30c5c508426d931a065c438826d0762133c6f287f30b0e2ae4554838d0b1121c64388f1d113d09b61368f1d028a3a04508426d932a09b44d2838717b91c1e4588a35141e45542bc89cc835b259417a8331035a0a5c20f802b134e26341db839720ba22c43838a34931b067c0c988b1146a28dc383d1cb13451a8e4b0893f090a0e2c82441ad93fa28a4267880b134e0bd41988a6b116e28e470a8a2d1462121402a85771d6626343838703072e1a8c3ad83b71d7a06b2535c9fd1452133c4d38a6b072e2802655c48523fd29ae03487f3071629aa514c96513fa065c4d38a0190be27fe46691cb12c127f64d3841f005622c451a8a37139a27d62bc89eb865e04da4d3c4d107ad263645b8a2d146235544d3489590be233449f8d5512a90f5e20f802b12bd0bd61eb8895083e00ac17a898c93c3217c35d892085eb144409e84cf05ea16ec33c867d262213e45ba86b92452111a4c6c8b1146e1aec5074895883e00ac4fe89e114022254713863d0ede1c9426784d113d64d644ff43d7883e00ac1eb8297131a28a44fa83bd20ba27341cb8a35146e15e43aa89a297bf25948df896094530ce41e089f5833e257a4c6c41f005627f450088951f2213444c691cb13fd0f5e09e841f0056243c1eb89f512be144426782f50b7619e433e866300d21fcc3198a5f0ad20b2c53f49f586720b0a1ebc90f083e00ac1eb81710346144440582f50b7619f432c8965109705a472243d792be065c46642f586ca258a136d079132900ae4a5802b124209b417a893109b2258431d83152002421c32542f584da00ac49082f5109625841eb89630a32423c47d820b06c6243c19e8d95219e32aa1ebc26d005624841eb884b89b209b21ebc9610a0e18ec26b893f090215dc867902e84db217c1eb802b1242051c466838502d205d444e872d05ea2d2c95182a512c624fc238908f12aa23ec6bd92b904f2082c05485c704d90f5e015892107ae24c41b7884b0e721bd474288e49097356495182a51ff2202a1ebc02b12420bd43d887b32676258c28380df12c20c6c31d884b10162cf4843902f090211c449f895507ae2f7a425c507090e3f0447240dfa676258c28384d5127e1204425402b805624c477c88cd01be258492088e481bf1364015893110be28a477c88cd06c201ac06f835d12c622744b0872d06be0a944fa88fa9df300ac4988ef905e93fe62388ff9127d3be61ce8e5721d128a6015893110be0bd4291880b0352121c14a8d590e5a1ce4399889d0d621d1403588cd073a4e647c48ef90312171c27d80a90bf2038c95b859f010a24fc22283fb088d00ae17a8f0712c628a4405802b03320d9c1b288fb121e0a5c931402b805623340b482f51e0e258c95e885ea0330e6419c9092945300ac46682f51e0e2e1c4b1402b85ea3c1c4b187b10f66439459e802b22124dbc1eb80a912aa28a449f85cd07ca406484b50e585ea0e6440590e510be063c5f89396a1cb0bd478389631ab21cc436b8d7712c2)) (q (ReplayFast.packedGroup 6 0x1cd676084428a5315ec39a8528a40f0d943ff509392e23d5e8e588d2973b25bc1c688d09417197c7ab499b94ce2f540ff8b9c9327264c4cd8a0a93270e344c9471792de253c4a1895921261c5a901c38724093ebe7d7927493270e1c4c94ef78c763bda8ffc5c910b946ce8d9873ea2b3172423a9158a3f71d0c2fe51f5871636f2457c50d129521f637b887c9087424c4b747f58fea014c02b88ae8feb210c02c87f4a3c7250c02c886291074b9c44151d5848e0a6a6dfc58d1b7d464e26c91928483164c12085651c6105be4e4816ea35f1a3c8d74e65878e3992809c01320252eee00682aa880b101401b9374916714644598c488c3318645dd51d38ac2478a084c40902112fd65fa92b10e6d47162b8937295d3002457451c18432084a837c0fb20dd46e603c823f200d46be27f807f0bb946961f384a4a33b3dd433e519b8996135435c469d89ea1a727bac4f51ee9466603082169f4b13dc7d2519389aa01a28c6d119256244b2212c3ed0849462e2428424a23f0ecc5d348ab87ba0f6c004911e86470c8418e8323115545fe0ed81d90a6200240e5515183b2076c0099150a2f723ac0e98926a2c3219c02a8946a2bb004c00580668c4f403c49b408da292071c0e5833f0c4e195a045c219042100060458001011944f602a8a2e87bf0f9c1ef513b872e0ee2891c23905351ad69858216825f1ad4097511f8a620772887c565048e44fa87ac10d05351afe2b786be9eff158c7bf4f158ff6213c02a88de811301bc06a80889387014c4e14bef97de3c52874d245127143961b883831231406e1b8901aa1c33b2c4b850cf850a0a0c4014a338b96422a352c59b00f902e635280b890df172c2e68a3285db0bb4437805710d10bb602982eca15b23a477e88ea938701544e150a9815a02dc4045099a2f6218a40dc81b0aee207a849c5c912b1422e2e6895ca10f32ac42c507992a60f2c4a350719e3a249282dd1cb10c1410e2c98081014e085a091c12309fd406e1c58938a033200c057892ea01f24d430589309f97172c4094ad78b96219a569cad307d216a44a84ad38b4e3f2a3a8c0810ea12b165628ad309562b5a2a1c5350a8616fa719c0551db238847195001843219fc6c28c289ff7086414e4ff980664eb20f5c1eb18393f068bb81c7007e05927a7c3971e9d3ed61eb89fa916b184445a88ba8b5716ac5904b3783320f02257cb37095d36a66d492869f570e5c8074f9d8af204da7c8c3d31bc53d86209937c9e9b1bac5e047598ede1b9c3ac4e339e9a38ca7abc38b105d3d160cb83bc9e7f4cf48be4f3d8c760c543254f399f6a05d277cc32b1da93b8e06880c30a813af60058ebc9dbf0c5412b43d788da0f5a4cec63b062a267275ec4171f391a8e23a86a29d4315dc67e47af850633f2233c4670f5d396675081c6863b0e9418e4c8d873a32326f1c0991bc5228e1d288a281bf0e6406f405b867a016a16ac2d51cb124c60158930977b2ef41564cb386da32ca73fc3e7243935562428f3898e70ad46394bbb977619e21fbc29507ed2b460948e7e949311bc6aa40d794922b4406d80d6934302b405889a09d673b8c97f4ea98c5619e23e5c4730b9e1f2a74ac4111d293a6e1e3905a9d2f0dc41d64e9588ca3cfa747d32f1ad137c66f888889d03119c740906c9ba30c4c7138dd11ec120be2e7882f222138262e787c91c113a067c985269ca319847284e7188d24ce2732c45b01a139162d990f4965b18245964e2b88ee3aa2708c3291d1d369628c8faa9b1b14647084d7784c62f2a63cc18d030613dc33d4c6581c23b0a5f8c333073a28fc0c68bf097bf171c84c4bdd8af60fe25d8c3771d092dde0ca902694d711b48384a5389024e42528c0c32116384a51fc39d060528e62b790a11b4128de2ee907d176128d61278f3d04a128c628991cc945b074c5bb4a138a7a284a515c1d318e928a67de80cc92fb36944be4a138a861762508c0c3259d283e0619278940315ec2fd452988da14a24ffc5cd089d27f6141847b0bf5031e7dc80c7004927861bd8676913f02fc02744e58a3a18ec18d857708da391c1f287530d361c3427241778af23a94261919e815714b4813402b93c225840558177119a00ac4a5889f12c6134c99d895f12ca141423d85de913f02ac0bb88cd0056252c286865d113e248431d89fd12be4c7423d89652276406a44fc02b1296169428680ab02ee23340c784d309ae257c49f929706ca09c43d8890e82ef2784055817709a6257c015894b08f61414293872d113a37b45ef8f07113d278626c80aa82ef27840bb880a93fb134c05541778056252c23f80ab071205dc269895e93c302ac4b1836706ca23ec4e6890e93ab081476349d18af23a5a4e7d0a9049d016e09a805a939b066494649b58e8a28fa4d1c3970775255697e9300915b09fc67e42bf866e46f206fc33705fd02ae06f82bf22e22594015894b09a2133c4b0893f232625542ce80ab10150afe4d180df115a144c42f88cd028a133c0d8893f057e25524d3c65b072a0cbc90248ad915a268e40580df1346133c49f49a3919a217c4cac16918c922b606f88cd099e258c015894b0b4a037c42f8145127e11e415f8955092613444b085771b19027e004809e8fe7067c8b1478b9642089457d42c5821a040458b40df92be00ac4a585050f16037c4b187f32676) (ReplayFast.packedGroup 6 0x42240fc827f19f60c1c50a833f19ca0ab439b913314c50ab613f8d0718ea45ec3378d030b6647841568a168b6716cc7538591087607848cc824c9d4f132c015813d040528565e8905f13de141c50a4cfb867a0d0c67d8d2fa64625b267dcd07188231d48bd860d0fb5310639b91332262327c6828267167d07e60fc83b114c130ee4b483651221298613f8bda942f0d3466841f98d8229840fc84c90b0e285c4b3827f0af24a3250bc6c103f2132450b8a8117a325b42838bd0942f1b04264858704fe4a320fcc6c1005607e413f8d0719ca285c3058966942f0e0c50b41f980561b04183850303f22f46753886283f300ac28181f90c1633ec2ba92c2979b2f441a68bcc94c30cf470244f789f613dc220824b087d266e0cf83bc840b218c4338c1715ae34ba0fbc99b03ee29841028ba4945b09fc51641eb917a23a44278f1111d907860f08c3b188207aa963c7fb11b623b47ea88e6a56f19e46218254a467219c4ae908b0009476613483bc9f0f1fd45394b2980a62ca2764c8ed0ff622f44758ec911d107060a28f8712e207044b64f87860e3e1c829c4c700552ca613e80ad14ce22045944f87828a414c7c38395122d42b63ff880f10261fe48ec8810955b214c4318865109a47644334a5f957e2ab42558a5e83c330ec53f81e1151130ee54f8c411875402e219900aa02f2044400880f2466204a7c3c91512263bf448b4f25a15a23b2639c9530b4a25c2609cc731825220603088809d4f24948ab880e9c6f18e47c347658c72196c3058765202d1d661b2891685df4adc17788d5109a38dc46942ef85de249c4b8839310c90bbe1778759072a21546b68a798ee629e2177c92910ce245c0e9838f1d4e35b415d86e905dd38de46186eb97820e443758f248eb3052c3ac8e36a4672f041c886e70ede3c9a6d4c96d12e248cc469430b9b520c2a95bc8ed109e22f41c988da93df249c408897111622192361c6c312ce0c1c4b6880f11a24adc43146c3860e1b0c48888cf12d247644b546c3860e1b0c46a884d1182234c31c89ee8d871b0c4b89233a6b62192361c50724aa1cb46f6923310ce1b0c409521d88f6253a815c80f11a240ac4ac4a6f8056140c492880f138223420fcd21d10c907de4cd81f903ee29ba962c92310c247f440652c38056357439887251d8e19343058926a583248c90f88cea57b11c4243880899f715e413f8cfaa56f141c361c0530d854a3660383b519f949ae28390c6973f21345cf886493df49ac7c349b1819215024d7c9af136215ec4f746c3828a1b0c7775289887e085422042e586620b92943c31903a61b5463e42c78eae0b1c5c751d58c4a45b419f82e923aa277a879d0f31ddd4a0e149910d1be93fd61498df49f07015c7c14d0d85263fd2072cd0d01c921ae13f8b828b0702a4435416f8b0e44ac2b885831b8a35ec009809f0a6605ba524c57914912ef62bc88ac8c3318645de500d9baa403494b52818a7e15142eb8c3697bb015c5ee4159831a05623e5c0b10f953ece6e78fb30311446635c84b905c53aae0dc8eaa939f273c12a489f913e00926face41090215ec87949838312260c69644e78186139a3efc31917e50b7e0ec81db266614c429e84cd0c6620b2103d039245219e209ac2df0fbd03ce2f08cf280cb291458682071639012e0c783971b9e06246fa87b1026a13ec19b816509ae0c0c02580492232032c032829b01e600dc6ef4bc5831e0e5c19b8bc51bf549e60e88ef69cc7318c73190ee96cb014c1498b649c67120c7195277890215dc81752738aba4dda936c3b521dd021e23e8086a4d32c74586864316493b1613e8cda93ab3d0476289d503e631d24eac9d51e81498e0c983ba987b0ee40c9829a90770e6c51f8c3d027105be10b883a80ef01dc0b7518b882e4b12046c03b011922d625488b49eff1b041dd4bc583262f12284c4650a113bde18d8ef68113034c8c54027804e0222513ca2715d13a0621d8f7e8f1b0bac3c64b6986722da2412c2b5104939fe0a68e7e982314147404be797ce3042161c2b50585419e2dd906720e5494632f9204a49b172c9a542118a3236643948211041e452c03f84470a66002c9c483e0a12b25bc4b0909512494916765896e8583171c6d5415582aa3d046ae82c0a473472c46749c39386297a7cdc2731f3548be19e83be8197032c02683029d07173c74191109eaf3d5c4324fb183263ec25e2c3970666016c5e25227a6de2562912cecf24a93a461978e909a0315e48aa42098af601641044c899c52230a60bcccd10b52dfe5bf8ceb09563402576cc17191208d45764a2b84fe28aa90ec92711d6455c408509383a6082c633504d9c7e24ba3afc05912551b6e36d875e9e5f132442c4be987062fa2043c505010e3cba362c9330d8a233a0b9c17102e53dce3058bac9aab063c6464bad899a00aa524c3191a35053e24280550e4a3b64710814f1aa926e6298904c8e130d944b6450987961424384442399ea33b42118b06862326e4188831511d127ee14f8cec9333134c42d4309863e214c18488548b57021c2d5499383ce2a2218fc313063e2412384c3e50e111d9e84988648c8327c405789fa89d326644c940af87ca11bc28e8145015e2eb452487670c8213a2438c63910e13d567b98f54a42715e43aa48af8a1622ba8d9c4cf121145668ac85c92365))) (q (q (ReplayFast.packedGroup 6 0x133c540426b909e09ac45e4a679de623b20e0c1c111b5298e35d896a8817102c0848a630ff6239c46d8f071f9a23b2531c40b02121fec4738d591bf21cb445e8ded2676389c4764a5d899200aa205c10905de0c1c2058331067e1fec47588e711b623a428384870c763a64817802b09e31324540440b82120b721e7c365124d0bbe16e833d109d0b7647581f986ca23620e0c337109d04260e081f902120cfc198833d060e0b741778a0300a60f3c49283870526102c46881971e3e133c32a8de5128615ec55383af1535102e18384f0879f0c1c7ce42ef879e1f9a16ec1c1021207e416e833f06620cf4409896f10ce0bbc0298a630af223540cb8f1f099e19546f28a9b075e36dc55342dd867e0cc419e8e570daa4c0c1d784cf05ba40b20fcc10903820cfc198833d060e07e43028a03079e22c4492840b1245280e32f886324062152302c96b102625bc205d05f16510f3e4078d011001042608484d1038204241a189cb067231b41e7840b075e0ed41c5865f0c0a2974254813d02522d7a205c1c118da042419c8343079e272c254813d1406102c52ec7ff11622412205c12908160a4c5c14a0390c21f9c42a85031fa90f3e4b588131252219c1e7915712a6140c2dd92fb0055181630287e69397132c015460590c22154243903a8817272c40044098e960d367118d58821331b40e0830702120ebc1da834d09a63c7c26384cf0caa00ac09e806908121fd44b78943071615ec553440980d22a0409b8813122e219c8b0812914b90d36636834d12ce25bc7e6880e869b04241da8c6d060e0d347ce896b1026219c0298e7f0af2121c5398947180e10245ff434d98da04241da83af066e36dc5fb41618c722ca2084cc6d060e05841a38109060a0d344b7880f11a2218c0a28f8100a635ca1a6c161038204246368347060a0d3420583b117a6280c02991cb0c0a299a501c84d14060e346724bd390ce0bbc0298a67953e22b6267806888173c7c2678655150222b21a6c7ff1026484c3fc410982c20d1c0e08a67072e0424407886312ce2d9414980a919ca35a40c5834d105a365c668410982c2299c1a38109101a21840298579052633f454f840b0b0d04261cb83bd18da0c1c5e9810904fe3a9a084c86705de014c2bc8487153e33f40848cf497a73e744094b298af23b4c6ac4a6782c2068c533880f11a22ca44314a6798da05840d18a67119e20344308bf512d5299e6208c99220a2134302805314ce121c2bc806917a610249464c998fce472c3fc4c419026219c1778c9882c305846204efda0e225ba620c33718da0c1c1de836d04fe310463a8efd03a649444924c6d838207e62ff8e57075e29820e0c1f909a207021a7c8d511821aec46141c183f207041d783b5069e31b44b6896f07160d9448984cf067a37943fa8aa89dfb074c4944c6d899e4a4a1a7d171069e4154468434fa2e2131c015830709a62ab4198834f0c163f643a986e518da3bf4461884d03a60e0c77b4efd9c3641847ee4e1ba43e2152636c801243e1fe25facf81028a474250bc81110ca249c50b88d2955b32f41a34a63902624a44338a1782963f1a1a7c81110ca296c469426b9fde182c82941c183820cc40fc830704fe0d3c135836d098e31040158c7503a624944948efd22f509ae672838b04d50d3e13f81c1069e4224672434f83f20cf41a7834d193e33445fa82d1099e40b2501c2930fcd1b0e1c68387118509ae1358928838307040fc460585261fe2177c293102507061778337197a0704182c3971e8907061838aad215a070446988c111a24e0446a42ef89a60d1a135c38318d907e60fc83af04d60bbc19c834314050bbe40689670af230ec19e833110c218bc0298aa9268634aa135c1f9076a0ebc138830704d60cfc19c83430d820bbc83b82ab060a1b0419c833f1e2109ae302833d066209ac3618a1684d72f44135886523fa249a135cbd10a0e405c42a84870af22d945fb826b21e51b0e4008e1b179918161838a630c0a1b0c4b8896d0716121c4e846c3860e298c6838605997a18143618305924e0c1448a46c38d860ab2819cd591c4640a280bd26b17a13fa64b88927122a1aec4324f118a0e0d94775c9052166245a50ad15710cd272e35d87e68d87141c1b289130c7615e44e541f983f21b0c19c8331060e25a44888967197a4e044b546c386720cdc1988a15072e0e643614a1586720cc418381ad142a09f468389711d4f0e2c6724d078a0e0d944898e7d122d2856409838b142932662bc848700a64a345e9920d14cd31b60e98266967309f439bcc4118e9099e6368737226644c464c8ce304ce2ce267dc81110261bac3f342ad855a249a5e6c8110ff22d2c3f34a63a40e204250bd0170fcd28564088813101e40cc3ff46db924e24a477589248c5f0e0c49142ad86ca24120fcc1f9055a09fc31790890db6280e36085b28db71824183880d1246259c43081d31fb21b6c7f4462f855a09fc0fc833d06864c443178dc319a233f42bc8a02855b07e413f82ad142e4224183827f142a0cfc9888cd1069a339250bc33d068618bc0ed8c7522f60d943ed42ad84fe07e418382ad142e0e6c36086e3068e2f4416982dd205a2f349758c7503ce13249614a1784fe068c5ed42ad867a0d0c266863083f307e4156827f19f616ce4b5896912461bac43042ad84fe) (ReplayFast.packedGroup 6 0x2032271c6390c1649bc79342ed85da2ae20bac1451d4a35c40ba44c583a62ce21e7c6f9243d0d366ac8b290e62130c8e74305869a3a920dfc1bf1f1d0bbe38483cf06ca327212ec25d04d7249443186bb12dd097682f825d04d624744948505262509ae35d8953215636dc39686e5206d097682f84c7182e216c43385050a490706330867b0c12070448e920f11850706832863b21ae23220abc86310b6215442690ab1d1a3582084c15709a2070447481c10212055c263802b099e237c12e80ed2432161c5408eb511c1097626788df098e00ac47580ed137623820e0c1c1066204240ab829704ba2494263802b033e133c82e85871286253c2bd83cb05de09fc4558ce884bb042412e815684cf051c1338059098a34044ae42679a02251a12ec29703f3133c2c38bbc838304240ab829703820d1c0d681f910c6244c263802b02521c2428980ed099e06c438b41f9868e06b4263813d060e07e4263802b035a067c18382670a26266c78f84cf03620c1417c86551502176c12e812904d509765be8b7904ba2e4a133c1ad098e00ac1838631099e161c5408267122a183c0948b9484cf099c9b7836504d5099e3058fdb0ea60d946f689170f3624320fccf9d10cd07062698157821207043368297060e07e413383370672138c0ab896b1f3a259a271c7970f2a23b4474865f0c72102c0c9910926de3ec40548cb311c620ac8c388df166a2382205c84f239622f20abc10903f2099c19c8297060e055c9b785db08164dbc1cb8f9d10860e2c13f8ce28817176c4b7895d211615e413f847119e6195467c4157838207e4133833706720cc42058307021213c4309891311a22e740b4814509c6165c0ab802b0992478a309c6390af2192c90b87530eba37b4706879b2156232c43c88c889e32134429921310c5102e183891712de219c38d82dd8056145c35984c9128d099e0fc8267067a0cfc16e88e7124625ac4308d0112cd0b760fc8267067e0c1c16e88db12523e7449242dd821207040fc8267067e0cf416e88ed109e23a4713915520421dcc54086091c1a42ac47085bb0132125c34e8e6c85bb07040fc8267067e0cf418382dd112a042419f829712de49d43ae8e0d2156254c2dd809920c64ada16fc2df0726340446842df91aa25bc0b483851f5e3b9a133c1f9060e099c47688db11b2197c1c386bb109e0d0c26b82df11d1099e0fc8109052e099c482840b068e21544e584cb025204f4435440b9252197c183834309ae24941c582df95023b52133c109052e07040fc82670326074c16f8347145644c40c1865310590b7e08481c1052e0d0c26b858705be324c54082ee869f074c13f873684cf0e8c13341f98212070414b8f070daa07e4473892304fe074c1a7833f12ce2b3c86f434f92462444151840a83f3070478386d50bfe423c99d8109052e13c40fc833f159e0d3c0e9827f175d13c618388bd11b62384282847b1bee213c1a184d711d2237c31d927683f3070472b836d1e0e1b54847933b02120a5c18381f9068e272c26584f1120a215470c88c289e304f428184f1145a04a448585b3a13a2302278c1d310a60a8c13f840b982631a45dd8dc883f3042414b81c11e0e1b541a184d7159e07e41a7cbbd124907e60fc82ef9286074c2bd898683f32a044c441c183f20cf4198833f038236dc177886511d6249c4b8896d1e9a3d22185c5b311cd0bbe0fc8331038236dc19f830706163c9417788e911da236c01584f122a90c2e32e81f9066207046db833f060e0c2c492920512510c2e0fc81c1067e0cf418588630dd625ba185c1c103f20cc419f833d060e36dc0e9830b05bb280c43341c182120a5c0fc82dd03821e5c3ca8b3d0016070c04a93291ea50706084829703f20b74198834f0f461e840e0434f82120a5c1cd833104cf0e0c0e9827f04cd0b760fc83311caa0cfc19e8109052e0b744328969124e25b44698f8f070a1b2427187250dce49e44ea42dd867e0cc416e82ab92ce248c15592c085bb0cfc198833d05ba0d3c7e788c2869f0cfc5a588d10706074c185c2ab1ded0b76426886310aa386c155c6e50ea649d20fcc1f905560ab41a183391fd20b7446c8853120a1bac48b42dd86720d0c15683651fd10ab61cd86c0855707e41a1833905563fa45c082ad1222298c49142ad97020d3c2838ddd0eb10aae0fc83391caa038434891330d820ec419c9265055907e6084830703f20d1c1558193072e4dbc65e82dd12de210c1c5898285bb0b744758f9d12e10b761b288d91f3a245a155c1f9055625b44b388d10a0e2ab46ee896e855707e415582dd12d224444b58861119e38dc8b3875285bb1d9c2838365122e377446042ab955a07e626b81f9066e36dc16e83071a5e0aac4b8927d12890aae32e8365122e376c484426b922e230490d890883f30cdc16e8109033207e4309839b031205ac3719317055618541e741f9866e0ab461d82dd1a5e135c31d81f9122a251418588d283f318ec183850706ca49dc48441c183260e6c778800b038602549954109881604240fc81c111b60ce447481ad11da18e4135819704d20c12135d1b1117907e608487fb081607e4135833f11d2134c4278b5f2676395c45e836d099e05a40bd88de84d7102c26982eb09a20d1a0fcc1090816134c42788eb03f20cfc474826b22e22d7e4769155154f)) (q (ReplayFast.packedGroup 6 0x30721dfca891572078c6358a7e8617261445041bf82120ee20bdc8d514b625ba0b7c8131932203a002c0e5000a05bc08484d1033a065c1df817b02ea25bc4688395028a02b40bc86cd14f225b20bdc867109a4044431417580a6067419788ad154905868e48cda800b05ec0728175000a0c2c0d18397037e058415f8860861706fc0b084cb201200aa15fc0530716464c5544161857e21944b4896d065e058215fcfcd10c2172c4b3832f0af23d7431c9044837f2044912880c82f70014072817503460e5c0b7881312e225ac28392550e623884433923316ca40a4054896f031613ec94184d5128d05d608480e502de063c0ba873702f60ecc26c81bf119e234424386b2837f0afc0df896d0b96459c243873f1d590afe2e58967072a15e469682aba6ae34aa0dfc4ef0e5a121c84b417b831e1cdc26c83b906da0afc32f8f470ee638343668fe3119e4954469417581ca05bc409818f11aa25ac5c38970800b05bc00280e5032e06740ba892702f621520baccfb02ea18f45cf86eb0df6234a0bac86711aa3f9c3648e210e9500160df816f061627bc283827f055624a440088550b9600146ac8b651fea247c39980a912361d146bd817485570aac36d8cfa8557204c4b88507142905d6791891c82df0394084817502de0aa65f6866909f24ac45cd82f10ae61764296845a838b0e24689416f82ea0394084816f1076068a0b7c17509b225dc06f80e5031e04241cc82fd05560afc65e92b117da463415482f1222e15cc33480190bb2152c26b816f038a2a04182cc5b1a3607ec55c42bf92ce23445c3896c855713643fc8811101a203c0b4838924aa15e4266872d0e6200ac44e87250c163ce20bac0e5021205d40ce917109a209fc18283b319b60aac15f8319065e2152182c2ab0dc60c14461892514b62152182d04710c6234418b8fe082eb03940df81a3073605d4408892710ca10244b44175821205d434a85c7099609fc015850b060a248c317901510c10c166ae87311c420c14262874b09aa37d448d44c589aa37d442c430590021f9c26a8673100905d637092c502ea4954283926b0e621c2442a41bf81ca063c0df892711a625a41c281690c362eb215fc4c512490aae3fc88012516203a0dfc0e5031e13641558175057e24940df88d0857f185492a87330e8a1cc476c87250e5a22742838293090e15e486385fd0bf616942e38169123a3dcc3228e750986246c7e892b9123d05d6400880d24d6203a072c1090caa0c140ba82bf021203944d1865c8f1b204c3f389f5101d19763d0865d12e22d6c469465d8f421ecc268878d0cba1e5442588d08f67219c1c584d1099e421c43147a189a20efa3cac053065e22b4534478d80a623544b7832f015a29a44408b2a877f1fe440888130fce269c40740e5877e0c140ba810913460392278c27f1f9613546fa880481cb1cdc3c680e509e11e364678b5b12d50396029850724aa1cb46f6827f01ca1d9e76588d48e6f1fe4408880d224a204a1dfc30502ea0afc084886710c221942838ddd13462132182c175021246f20bac1090caa05d418282bf077e1cdc49484d1099e249454089ea8e6f0afc1828175077e042439b43bf90aa219c713876f0e4a49d41df417b9252196c4009061118635ac700417582120c1415f83bb06da45c43b3878d1002230c0b4817502f6249426a891a8f1b1cdc3b3d1710fce215442683cf077f13444314305860a239c1df830511d6299c46d43bf860a09a40848e5507360efa182c767060a248c493922512511d9e3b38305057e0c2a3b3c305057e042439b87e710ca219c36dc4870a0e40f2182c3051efe0e6c36d8923057e215449388011186141c2438df68db70afc08486db10c2203438bc1d30f191b6e15f83051efe0e6c0848bf3179a0c5c43281bf10990c1618286db057e0c1408487df10c6203c458896e8db71b6c4914305860a0e6c15f87168e6f0c5c5f947178dc24b1438b885510020d36197834c8e2f042418c8be8860b0afc37092c5142e141c863830510011c2671090288dc32f444b3430590aa2494491906106091b0613486c08ca723ac28392c68bbf45f4370927081cb02b424380e489e3234c88289708907121468642bf89b20afc47482bf04d2120c08483b706da0e6432988e711d6392c47642bf89a60afa271c96712da2344892896e857f138c084848312ce25b428382bf12de37744d188d089c7120c08489a3090613c41cc85df06da0e64384896b099a00ac271857d09ae2502384c3990a0e1c5c5c3870911a91c5e1cc836d1026133401584e30afa185e26b88048bbf234c408901112e113c608483ba8907134c278861712fa09a447488e711d61fec1b2850711b248bc1cd88ed0bbe120c37cc4d711bd185e27886171246230c49389250df22002384c4870bbd1be628384d71236120c2ef931d1251185e27886f911a2259c30b839b099a425230bc61709ae161c63f89428df3042418c8db51a36135c54044f18212195426984f1101e24944b681bf12cd13c60b884f11246203437c92c089e325cc27846c182120f02278c8110a0e13c2359c8d30ff223542bc85cb0f65195613483c08ca71fec4768cab0c63133c46f461591a6233c28387f91186233c2bc848713ad165e47688eb11c222bc30585a523cd14965db8bab03c62fca278c801218e) (q (ReplayFast.packedGroup 6 0x13bc243894f20561ab4396873f0a32038c97a8085257e250a04fc0050ff2459c3968d5d054a42ac77792a30056118c95e88070a0220141e985bb1af1012e063809f009600d40cb88c28097027c0258801000a4cec4948fcd1245012e02580c881b738ec873409f813e031c02580350212036c0cb80dd10ea207c4d48161062e25ea06ec035032e042409a831b01ba09a41c883a31a2505861c8828502c109a67f684cf133d037641083911c4e1dbc39280dc826b00d40cb8877130a21a206ece2115064d1c167881681b7027c06d880f12ce3fcc4b740db81b6027c06e8135006a09a418d810905fa0ecc9ae42fd82123faa134d1fd13a504d606e8ff301b6027c18d860511d9037606d809f101a001440983910da2357c30486790b760b8c282880681b7012c3f3809f10c235643968ed110cd027e063804b006a0014084933b1cae423c1d981352606182442687f911a20c6c7a88cdb01ba036c5868b47013e482a09ac035000a4cec02581a2818f031c025813510aa24940a2892920be15b209ac0c7009600d4002908f1fa6144c8e688010b3e3f8c48e86cb1b5e0a1423f8bde818f05c40258109018e04d41d18a1b1a26218c18b88e8826b00d40028e57211e0ecc4078171129e02b4142847f1b5e2cfc7348cf4818f05c40258109018e0e8c09a8b671e3a0f3c443413582e20e8c41a8b850fcd03260d18034818f05c40258035000a031c7e993030c123fbc262884e818f00d40028e5706da423c0a581710346144c9818787239a18242db816920ca3fbc3f687770fde187c9168daf1f7a1fc2025c04b09a6259c01a84d3031e248c467880d1fce1b2437392c111cd012e064804b006a063c06340c9806a0014025818f0212234446192871179012e01a818f09a60324025913881930014847897310023b7440340c791a2230c30b88d4809737e42124035821200d402583bb0192031c1cb84d1119d031e084804b09a2032406386c1006a09a409a880d104a278c38b889684d320744398409132d032602580c904d204d600281091b720f04312916d23aa398409a85b705db439c29e938284d3012c00280c9267636e413489cb0a063baa134c10910490326002803501923c1c46a8fcd0ff103260638109000a012c360803517e62094461831703a621b45db91451cc1031e26c804b8096031c4b380c90096194a064c04b018e134c4b3404b85da04244d18005021203241d580c70096032436089f506150326025800505da4cec06380c9021209a426786c100d2161c2bc8a491572014c4524269821222e41348a1880970014176933b018e042426986e1072e0bf48ec85791bf6012c29f85450fca45ac2eb8d268dc30bb400280c9018e134c37086c1130a0e2c65584d714191b86269933b12d5194e26786c100d23e1a176c0c9006a194c37084cf00d2161c2c482ec8dc300d406388ce8ca7031c01a84d3119d0b0e31c902f09c23b52025c3971b9e062483b804a818f031c7e680c8819712247b040c78586001499d8523019204243e287c30ca60e5c83b91d90312373c0548dfb16ca219c025c0cb0096031a329c2c3000a4cec29188ed125225bc18c86048a4b49d447642c38586032401a88d10c72121c2e582a50e5a1ccc6f687451e063ab42924617930a22f2161c035000a0b0c78388d4858700d40028617135229bc3308e530586244a30bc035000a23543608579159e301a1d5c6e106da0eea064c0c9006a042436083bb0ff20e5c4078985100103264098035000a042499d8f07103e1b049438818806b0eac0028171019200d426586c109a2185c32980ad09b22cbc1618bc7235247b409d8a7323aa014c44b46178212132c268896b00562fcc6ae8c150e66121c4da8916875700d4268880d019200d440984d91ffa1f9a01ac617075600d400280c912ce25bc78f84d3099e118c36091e30f311b8e882896e806b185c1d580c9202225ac26980ad10ce00d436046178756032430b46e19e3e118c4e886c08c2f2034269878d0d810eae30b80c902e20eac6ac46178192204c0b891670e5a4a8c30b816e8a4b0db48ec44259246441449440c98212001478383c10d821b5421285130191109600281090d82423c21240c9a39a091c2924017802e032451444259e0e1b8426584d509b24cc490c806917fe2fe42128a728dc31b545678c0717e607c45db46db8af628ba359c2cb189519ce18b805320610b0e08482c284d347f418d828504d22f3a32ec02b11a644844b8465592e225b431c88110e8e234a329c427005518c63a882168c5f2dcc7058b6e856f0adc6858b8e8c2b1ffc48b891319562422171c8012166204a090c2e902420b8a1d5c72d1bda497c3b340e5a02225aa002c00501ca23aa154c7eb1052209c8e5881481cb185426880e50c2a065c002819d109e0eac76481090551185600281090756185441d88ed11ce3f343fd4615800a239c45e8b870ff50eae00288eb01ca18bc0cb8615000a236c45e87fb015a3f9c36586af075618c2317c615029a03940d1800511b6239c31788e90ca60e6c26a80691e2a0e0c554462f8ff6121c84b87311c42053474c8f410056132478a4615800a039430a819d109d185600280e5109e1fec46d88e7031e141c4e088bc898b218c42a83cf109910260298317154a44b485d43bf877e07bc0fd8c9318d6) (ReplayFast.packedGroup 6 0x140c77782c70e5a04a444e81eb01c73c1c071885482af0aac00282970212055c0b78f4f038209764318ffd11a107060ab8639000a0a5c084816f1e9e0aac0e0825d064e38bc8e588c684bb213484c87548383055c0028089052e04240b78f4f05560704193935b0c2622f20e0c005052e04247a7884d22ce1cb4855885b013214642dd825101021d3a0b7c1570d060aac13581570d060aac15a8089000a0a5c084826303264e2c1b681c10b7621e40b785db0c72172c781876f0e4a0b0c193864b19b217bc68e41c182ae18e434182ab04ba0702131c1570556098c361826484c70aac0ab863904c62972132c2c3064e468c2c48265118d0b0e42a909910b20c3c13242b7a5422132131cdd70e360c3c42a42058c721a0c291885b182e2b5c282903e8383148c01593250c1e2b4442a830f0409055e155808902ae3c1c433896f0e360c9c16e415785560224002810902ae4cec9c58867125225bc1b690370dca1d4c292415785560224131908f02ae0adc193871b0056145c0e042b791a2253c90e92b484c70aac044800510ce25bc131871b14b90aae002810926110aa6281927684db120476585cb0ee21d1406e426989022742132c4810585098e49488d512de251c0a5905f061e49dc72384dd0a0a1d4c4a9871f10f22572104c6c312520e1446a42078ae60bc4897810e8113001414b8109271a02220bac00503260a5c76b8005052e0424433892902ea23b20bdd101120905be04c8497166a04548fc80bb1a2a413a06ec27f14010226002816f033e066404480dd10c225a4467817b1fbe25aa0bdc861000a0a5c08483b91afa0e6436489230dae239c13f81d3062e082426a894081bb00140b7819902f6001414b810907720e641b6816f0332067c10380dd124d081e1a78e5482f707e4283817a83f307ac777872d1bda39ac3b341eb909a3774433417b82f621920e6ce4504a905ee4698ffd12e105d60e9827f16d9039613f92f081130394044813709c5022600281090fe605d40728089000a25ac4678969139a1d84430417581ca0224002829702120ee41b68005139a36a472588671c522352072c13701c905be002810922c504de00281090fe503960448005052e04244e683b9073203944b3816f10c50396002829702120ee41cc836d0112273407288cf10c209b449140e5800a0a5c08483b907320db404489cd01ca2194493813711a5039607280dc82df25b44688b4b12490586209871c826f04241c7813595061b2439892571e19039628390c71ca9038e7c7884c81bb322442a4089800a0a5c08483b906da0f040cf819901ba022448988c112222e8448b408981ba001414b81090782067c65e808918750376002829702120f040cf80e301ba138a071c0dd000a0a5c08483b906da0f040cf819901c625c4469896923462192071c005052e04241dc836d0782067c0cc860d01c6039482d896a81cb392c3ac40e391aa2cec46740dd997a0bba04fc4810be9022648a891311822414283863b1696214c26b890924ee0c6472a40538a3216ec8e180e4809716dc43f40358a2e1872002c04b09a2027c002804b006a042402984cb0056038c13883b31f8a13640d1813d06060bfc8c984d501ba195c30486211b2e005400d800d1d1e35a40ee9117039a3e8c054853b042e04d409b8161094a02246928d4504ca32fa0b0cf211bbe118c72141378d5e1ccc6ae8910826b04d43ab8c150d6504d64308129138503768018e3c80a70014025810901c6014c312916d1cc216dc12382ec80a700d407183b301ba027c002804b0212014c0c784cb027a04dc3108134826f195c33c8a4b228a08f4123862f122e0e2c6418d2d04c632c209ac4d5262201a409a82b70716344c5c88be3155104d64338929122e19cc70f8e8681c7012c04f80e326621354044828519e9038e002804b0b761e0483984cb0cca41a426a86b9040e377a06ec005009600d499d84d90345027e04f84d10095027e002804b013e132c783880b101a140c27887fa813f012c265800500a64cec405880d0a060b8a029c03503461364025c035013e065c02988d1013e012c029813501ba038c0a28e010d9e1dd476540e3800a3c1c4b740dd89a6218a029c0050212012c04f8035032e134c78380dd076604dc071816100a605bc689832f1956133c4ba416f832e05d4893405392fe22b40294161800a00d40258f07013e134c0cb810901ba0ecc09b80e32396001401a804b1e0e027c2698197021203741d9813701c605ec476413789a60aa40b0832f1a260e2409b41618fd21fdc1c4904b0af20aaa09bc821026e133c40d405380a644d206ec1350212001401a804b1e0e027c269819701ba05840f58169117905861978ec4826b001401a804b1e0e027c269819702dd037606e80e3909a404443340dd83f21faa04fc09f101e012c00289671e0e3f344b7409f813e012c06e80051e0e239c19780e281cb3b8484840e392d63e74473409f813e037401a818f10c10376025809f000a00d40c78f0701ba038c6ac872d1bda3b2c783834d11d9038e7e6886681bb001478388131cfa3b2c28285030ee6201c0158e0d0b760a949518463257a3d8440240c78ff23774409409f800a012c78380c7013e233c072880c813f03247e6809e8193204c4b988d4818f23444b3896f101e255414285cb015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ab44d6879b0b8e232446592b908263e0c46340c7818e140c5d642b786c6245a134c269101d0a8626c826d800a148c0d1829b078109a637188d0838b05d41358f0709b2135c0e288ed11d2237c8938a8114e907160ba84d70b0e3c1c0e2896f04da250a0e2c4d702ea3c1c0e288d5118e0e2c13441c582ea135c540826b1e0e00141508947050e082c7b3848112ba07144a985050b524a5a0e2c48d038a32e2150c16909ae2a04135838b0eaa4d9c8df86090eda1dc43b986ed0e8a383432f84d702ea0a1c85582b7121224ec266820b13a2172c28c835b08e217dc150893d0b3e0b9488c8d74856f172c772426b800a22fc0ba8f071206377428188fb099623fc8e584cd10a1099611882231855071634c821083831f3c10d8bb882eb071441d80df02ea00ac0e088650a0639ac46941c581be05d4015850312e2071473e896c838b07040ba80df0cba0e5c4b8802b038a4dbc884858312b507164758865057e20420e0c0df000a240473988d303820e6426c896d09ae161c54082650712082c65641c181be25c426c896d0c7205d4015850311a6420426b8481128905d626684cb02ea07040e281931919071606f84cd099605d40e0839911d621944b6832f038a234a0e0c0df12da25c47ab839724c505d6266852302ea20ec0d191bc82eb037c266886511d6132c4b6832f12e23eac32a416f92020d8c48a40e3846e340a06fc36702ea05bc002836511de038c15588bf0382001415588bf07320cc4015866d0332135c26c80df12ee161c47f826b1356182c1c48d2881c70d9c002816f02ea00ac48180e326de44242c188f881c70d9c07142ab83263872135c9b705b242920bac16f000a0e94135836702ea0d9448188ef06620aac0ea901e85570cc46aa417586ce05bc00287fd0056121c0ba426b82de00ac00283670ffa3de445f40e3800a038a102d0bf1b8e30a20b7c4cb040a09ac19883670a0e001446b89a3000a064c0c7816e852f08dc6a1426b899632f46834265a17a1a6434b42639f7630a211acae72296309a067c55f019d0816266800506ce22fc0e0cfcf10a105be47f87fd206621420abd3a7159904de62d8231163904d62d3828d252d04265d58c0b046a2b62071c903224a22fa044c16f122d012e1c589bc800b022409b804b000a0a5c08480e3026a1e047308e2509964c241dc894d0aea233c015886106da450436386c91afe3b6471084d5128237bc23c8e3500b2239a09ac089026e012c4b38005052e042409a89231e0e3d3c4b588cf0c72055c8d8886082af012c0448137026a248c783896b12ce001414b81091e9e233c8df87710e221dbc76c876d1afe066426684d7005625042578a6b129a21e44ab4135826e012c4b382ab10c204d44b58d0111cd04d60258089026e038c084933b05ea233a071c089026e012c00282970212038c98491630772272c2658193122221841b68129027a233c5c79141061a1b3c49187751e0e3b2c4b540e3855604dc0258005052e0424488896710c2038c4b586bb12463d3c91c40e3811204dc025933b1e0e233c83289228097001414b810901c63d3c09a8157009623420abc157000a022414b810901c63d3c78384cb0f024c2499281f88097070402581351ffa218a0e0c04b026a135c2668943005612040bacecf1f85055e00282970212038c7a78157118205d402541bf899607ac015417582ae0aac0b740e38096038c0448005037e05d43c08e251192230c28290b282eb012c0718175026a218c4928e270ede1b9c5e088e8837f012c0718683026a022477e87811bba3c74282891c82eb04d400282970212066426683b713be00ac1b684d7124a140c32f91011285038e002810901c6064c8b140e38556012c0ab81c0809704d40ab8089000a038c0ba804b11aa38944b7404b826a022499d88d122da39840258dae82eb245c99d88c081c704d404481750556038c43381bf06da450444e872d215625bc3c08952837f001414b81be81c705c40448e570cc20db4729802b1aba1cb444e914101c505d60ab8089055605d41b688532282227439690ab122e423c48541759cae245a09ac20502ea18e41558005052e042409a8f4f04c621347a4876f0e4a3a442054263840a05d415580050112468c8df91670ee21cb438890ab10b621e442e84710b9213ac7e1844f1e5e00aa102c38b02e907ae28181f882eb0aac09a8175000a022414b81091e9e3c1c43388d52282227439690ab254635744a989471f2200aa0bac00501120a5c08481351e9e3c1c4de413582ea0014084808903d60aac131813527160db482f8f030ede1dc43b987250e223834855820508e23f0c27589d1005627fc26488de840b081474888e1041321e44714205840a21e442e4175821207ac1558263026a24a40ba895321561cc4392852482eb001404c8174826b04d4104838d23460ada104c1350c7e230c42682df081504d643388d51252082409a4263855607ac04481090cc2394c0158e5706da4cec6ae872d0e6222740718a832282230a0f5c15703d60aac48b890510a6340446c41eb855602240f5851702ae4cec330867b0c1224144608fef10a507ae15581eb02ae00ac726890483d7055c044933b211e242c99285b310a5070648288c10726214a0b7cffd10a5055e15a80890556055c4e584cb027a001408491630326) (ReplayFast.packedGroup 6 0x7c109809d21ba0072134c00504d109de002801d0032008c00f8011229e000c2a285370b7e302a136c00506ce0072135c5bf25d109a62a2801f0426063a12ecaf104a3094400e415381a20f141e3815284a7097464f82251a0507569928526831f094c56d801c819b197c31e814b02d21c8c346401d803a063c479401d819a00741c58902803b00740ea88bf22e223f4063898b11e107560668fc9019a0db400e80c711fa067c0ea8903035a0eea0eac3950199063e0c7890306ea03320c7c18f117e0e24066418f819a00741b882ab11e5033613484d904d2063c066826b11fa0754428826d120238a415688be84db09a40c780cd04d623f406388f1267622fc0b4861b099623ea066c18f04d623f406388f1120618f413480cd117e0e4c161426b89a209a60ea801d11fe09a447e83e91ab60a844dd905d11ed09a647f8269117e063c06388f12516235a134c18f018e23c44c5801c819b09ac48180cd111d07560c7801d033e06640c988fd10a2031c45f8d6d11e21d740ea826911fd075600e818f03320e9426581d4831f063c13688fc831f23cc0c7827704d622fc23d848111ee23d46bd80a924962274264872d253509de23888f884d70074238847b090223e447b8e3f11e9063e479826b054a1ce437a872d113a063c481827711e201ac16088be84ef23cc5d888d684d7063c48188f31302214413582dd10a109ae13588bf054a1cb444e801d0e32130492580a90e661d1439c86f50e623b643978d7f099a23ec13d83ad016e23e426b88f5247a3b9447b85c7259d09ae00e84d917e2135c47f88f111ea18ec18a84cd11f6140c87c902e831f0a943968ded2499033628391b6803b0afc478801d019a240a00ec01d11fa09dc47a87fd057e23c46fc88bf07060a1413588ff031e19dc161c4d910a1063e13588ff003a23cc0c782ad855a407a15fc27711ea1ff400e88fd25ea1cb46f68f77057e22fc00e88fd018e23cc160cef518090afe13b88f50ffa007447e8e5d25e909de13584d511fd033684f801d11fa1ff424380cc84d7007447e82bf11e2031c4798c05003a23f415f88f1018e09dc0d3826b25c10afe3fe82bf117e3f9c36486e7243e235a15fc01d11fa09dc15f88fb1aba1ce437a87fd031e0a7618a930e84ef09ac48182c3117e0b0447887fd1c920e6c13b829d17b50b0e3fe801d11fa0b046fc88f0858309ac481801d11fa1ff48138973117d09ae00e88fd0ffa09ac47880c711e6121c8c4426b9c4e1dbc3928269a4ea235a00ec9dd003a09ac1f484c7054209a46ad89bb1c2a23da134cd0911e5063e479818f058103367e192f51119007647c87fd05b2240c1348851019a23f416183a503520b1c00e88be858f0e941638307062623c41ce829d074d0b0e3fe88fd08e60a94396889d11e6031c4788fe7117e0e6c72482c183aa0afc16f40cd84d20b6448188f90ffa02c416080cd05862cbc26381d485bf132c47f42c3874a068459742c1a2e209b2134c2d9120609a41f482c122e20b0a160c26911f21ff405880cd04d623cc0ce8b2e84d323e43fe88fd04d222fc1c491aa84d323f447c87fd08e602c416c890309b223fc13482a505020b1c3968307062a1b744788a3f03a20dc4160826e85b323e416c87fc85bb136447f42d98162173c16e88fd05b211bc6ad42d98162173c16e88fd05b20b7c3428d5a85bf0b6425f91f485bb11cc2298de085b3138432d83e90f9623f2167c47306fe1f2c27084df1b7a12fc7af42698ffa23e4479818f059e23f423980c711e218ec1c182d912064cec1cd89011f660d9484b88ef0e5e133419e8d7f04d239bc0b242d988e6197c2758f5e859f356c8b8887112050b1e1d287fd04ee11cc9558e96857f23f43fe82bf099a06a2161c36111e50afe0c780c710a223c4853888a8543131c47d426d84d623ca0a7c50f029d09ae1b083e884d300ac47940df84e2037c0b7425d843608b466341f983f231741128c2a83f3087c1198cc683d7001414d41c591aa49044b741bf9572079464941bd8122105c6504187a62a34146a585f31a8905d6785821681e703cc6778cf70bc633e2079c0f30bda179c67f40f381e633c20b7d1690bd617c46a340df8bd217cc6a040c9948a2bac0ff8b1c818f037c00280c7066205bc06f8f070192001444740c9818e0cc4064836311b1032678380c706720cc41838363122e3e744894089818e0cc419b8f0701920d8c04440c986c62302063c0c702ea3c1c0df88ed0192064c0c7881310ce356439887251c42061c4b78ea509863a420c3c0051e0e240c1cb898d16d206f448b40c982ea3c1c0df80c711da001448183971b7225bc2bc80c9030e37ec10588670f620cbc14d8ca526de28e48458ca8837f06fc0638397000a30f406481c5072e00146dc81891bf623a405487b1050e197c105838b1d06489c14d41c5800a0e9447f84cb03aa36e20dfc1751e0e031c064863f1346064c7678d590f1a1fea064c397000a2f140c7829b245e37ea063c1751e0e031c0e281bf019209742058639071607e47a486d10a061dcc748802b1c1a4a8c79740c982ea031c0e281bf1e0e03244b741bf9e0e06fa064c1751e0e031c0e2886711da0cbc0f582dc818f09ac0ba8f0704da0a8413480c9018e197c266802b0a0635746ee872d0e621ce43998487117a37b476c86b10e8a)) (q (ReplayFast.packedGroup 6 0x8dc1188d49216a316a03fc031000a007407e805f013a0cf41a1917700fe161c09b409d806203f40cc8005003a02740848227025b00148a6409d8062443c0cc83bb01fa0014394809c822f37f4073c30501ce07f40ff8aa481cf3a8c62540479eea4652018cb37068636d40188b37067a00143f08b370686001400e80e7008e045c02f80730237046c114823319ed046e62a822d1869045e0cc81f681cf00c459b83430332001400e8ae700fe14ac395810e80ff017c039ca810af6250a023c21500632cdc002801d00620cdc0cc81168063001400e8b37067a04d41a18db5184e2f9c0f68b37067a001409a801d17ce06bc0de8add06860cdc0a68c270a56079c02f815d00fe039c60f8e8116d630e45988c31057600c42b0804700e60f0c61682af0c06046c31984a902590b0e0028ffe858333dc11b8b00857f004439a4117a25a045a15bc00521de0072156c00504c60072155c233046e2b7a13bc5c5031d09ae1f3858484d30c8418e89be843b20dc5c688388407080c127821d164a1f4c589424f99962dec2558cb6846b0014109801c813b001404e801c841f083c575823718b9083e119820e84272eac10f8bca841f08c459041fba55a00720aac15506ba1e720eccda7003905560aa87a4838f06dc0d9920115ba00720dec24f185200720bdc1b70366318a0aac005003a0d8c3ce41418a62428209fc4f520fd04d685a81c70076097208bc1d91dae45fc0268af9185210dc08b407f80be45dc4d78587184d0066266807f0142031c002801d0332241410588d90032276409f8913228a45fc2bc8c268033001400e820b018e1f6c487850318ce076489691330282135c0b28019075e1a5448b407f8142031c002801d1b321f848a8813500fe017c07e810b01e2083c85e8729037a117451287db15d901fe002820f0022066400280a1018e04d434c81b722a23664005801b00fe05649c489c5120a23040b2838f0fb60ebc6414153800a1ca209ac0050fc200740cc813502a642fc6e6810e82a700148a541358332001400e89d90fc2017c2c389af046903465438c7b03f6306a050c4d3122102761d981568113051c18d81548047001415b801c803f00141b1801c80332414484865f070e05ea008c0190022145c00f80890f0e1edc3e280c70f46008c3c98ee31fe61dea011c01f002202243db80c70f46006428b87870f8a408c011401f813a1e9c00c80110a2e007c011409d899a006200fc4c9098e1dfc3d592d70f6d00463e083610f4e004417d80188023031c01180050f46004400f87ad089a42aa00fc0190a8a14dc0504011803203441e280110a8a007c29b90d3013a14542df8d74814314541354089898e00662a482690a6e0224316853f00321efc050858121f63532050c4cf01421e9c04490ca804709a43df4019811209a40088023003e00643e087bf0c16463a050c7b7000a00740a985a7014200142a28537011216fc002801d01a20f1c2a2801f04ee436c1098252814300142a28537011216fc0a9801d0022007c050809d0a0e09a406883c5088612243df877b026a1eaa050c0050a8a14dc04485bf003e004405081530fa209de002801d0a8a007c59082230426331a0a9c7c101130aac13b815304d20044011801f00321f143df918f0f261edc1568005003a022481187a2855b109c3bd82690f7e1e9c4498de90b8e30dc07b8e9a8557054c550827713610a8610b818e84ef054c13b802b05421f1477180050022007c04e87b7018e1e8c3bd82ab213e3f0a155c3c5078e118c23e8c490f590a8613b8005003a034400885450046007c29b80190a26065c297914f09161704956427782a6034413b87b70b3a1dec15087c50f4e1eac1ba82ab09a61dfa155c26907ee1efa150c0d1091e4a0213bc1530022008c00f80190f8a463c28182690f7e4d243d341538022008c00f801904ee054c8c787b70542357439c87330dea1ac43a287a70f6e09a43df80d1055a171c15587ad050614645078ee50ef61eac24392ee855b1e9c13487bf1b564d443d142ab84d21efc2e38371050627f41d690fb065a0d62150c1530f6e09dc01180190022007c8c78d5d0e661d14396889d0f261e9c13487bf01a20f1c925806b01521dfc23084d70b8e1eac1418ee484f70db434941538a6e14fc0688269099e1604981860904ee19840088023003e00643df918f0f4e1eac87d92470f5a054c6c5907300ea1eba13bc7911cae0db499d8f070022008c00f8019231e1e8c3c993ab0f6d09a6150800504ee434c2a285370b8200440e5826884ef0a84002827b01a20f142a2853f0a6e12347328c370bae0aac2df844301d209da155c5190f0d0a8626887a70f6e09ec06882a1091a39945078283055603d45ff84d509021eaa155c7b719ea2f6c240934f03490a8613d80d1078a13443db82a10f4e1eb49d7847b050633b467a83cb09221eaa150c2a109a21edc3d383c704f6034486d8271078a1eb49d7847b1f861ccc3a282ab1b5e171c4fe85f90b3e108424887970af61eaa155d28104f603e42a042a189a21edc9d8827b01a20f142a285370b7a1e9c15087ad0f8209c42d28f051a6a124408587ab25ca2aea150c5370a8a16f43d687c105061694681427b89b21dfc13d84d9002200643bd84d109aa06a403192210f5509ee00280110a6e072c0088545000a) (ReplayFast.packedGroup 6 0x16447ba402d8b0624e432f802d023b0b9404c8409023a19e2016c583005a24d428c824311ba04bc6c68a851ae904be49c90e9125e3d6c23887710e8a1f52016c02d0b06189426c867910ae159446e8a85070a13543af82c8823b13e428c86750c56111c3a786b8805b1464069841f0b2e0b9404c83ab0cf2176c20480810cc63dd4332874f0972085c35c801b095218ac1588a33164634445cb8001023a00b415d812e8b2f14641e34583941e176c0c98a3318191606484857b11b115b61d4895708da25021d4c48108e224f20b7d2a90bf903ce4988933127224bc28183a881bf03cc06f85ef02dd06be29d8415035d020e048816d0105152e337917a8a930d7c1b389368a8b40e413042db85b60b440924543826e01cc33f4219843225e22a0c2191ffd011e10c804684ef086413b453f843237ca29bc2191b59149610c90c284c70864131401d84321b4a008c01100390826104801c8a1f44a400e405380a600720e6c1cd0039081610c820489ef13dc00e450ba09e007227ad063003913c64e7801c89df402c00e4005800a0072275c21926f1138e10c8e6289c3419c00e42118432084226ec2191ff1131610c90348987086474e44bb84322ba223ec2190e0d11ce10c914680ef086403b446f843245fa22ed08f0039114e10c918a889f08646e0444d8432150a213c2190c6d023610c808c884b086439044218f02007220bc2191c61102e51a801c881341cc00e43e9843235ba1e7c219144d0f1e10c8d94878b086465743c384324da21dfc2191ec50ede10c9006875721e400e43a79bc600721d1c21913910e6e10c8e0e872b08648a54393843230621c8c2191b390e3e10c8a4e871b08646c94075843201d21c3c2191f150e1610c913e8707086473b41bb837600721adc2191e690d6610c8698869f4c6400e434d84321ca21a1c21920ad0cf610c91e486730864582433784324522193c2191f590c8610c9176863b08648ba41cf8432073a18dc2191b310c5e10c873a861f08646c2407380e60072185c5b10039092e125801c848f091c00e41c38386007211fc23f00390916122801c8493092400e409b8136007211cc239003908f611e801c847708ec00e430584323592106c20d0039024e049801c839308640e441cb8432072a14cc21905310a6e10c829a85fb08642e140a58432029212ac25500390bee2dc801c85eb16dc00e424d849a0072178c2190b7d023e047801c812b025400e42ef9cda0072176c081031d0b962dd801c8133026400e42e38656468216fd36b00490b76289867e85b308b458c42bd86ce22ea032c12d057a00140328569218a451c3158625108a007416c82231796328c1d990cc85b32bec1a88b0885932a441118a44857b001403285690396002c8a3801d057a367413042bd800a01942b491470591019603280051b3619e42b281cb007e12ec0058a85003a00ac6ce820284431fd44414065800a19e42b28065036604dc00e8d9b150a072c01f800b1b3a12ec01582c7195e43d44594065857a088433c8565000a379c00e8d9b150a072c01f800b1b3a12ec01582c705ba0ecc72b8e070cf6146416c8065018e36dc5874065800a159489f8a8511ce2c1403242dd876600147e2861885b312ec0158005003a088c127427385b209cc67b42d9843608b466042cd855e00aa164d14d04b908860028220855f0abc115822d16222c7c2558ac8857b00145278d9b12f212ec00e82bd001600ec33c8d9d0056080c1da82c7958a088c5df8b5909562f2215ec0051cb10abe5bf8237158d09ce1128c9a808f366c85a90c3008d07ee00281fa80b7025c0cc40358b32016a008c0110069014e008805282b300440ac40c580220312133c011113d07f60088ec083ef004479641ed802236920f3c011247d06ee0089386835f00447b5419980223bc20aec0111f7904de0088ee0826700446ec4117802204ca04ec0111c2d01fe00885ae80e700446b1405b8022152a012c0110049008e0cf8005099e016c07680230926134478f858700e62b4c2e18d488047016c26780230bb613442c380730b96352a02dc19f20ba008c2e584cf11be131c015819f000a007447085a90a12238c249859d09a23c7c45e839500b5008e26784c700560064433802311da09c4002801d128e01642bd80ed12a641e423c85a90e020fe2011c019000a007400f830700fe219c47684d112de008c1988929013a133c4a380590afa19243ad86d91f35027603f801f00460cc449484d112de417c263802b0032219c47684a7033e182c4b88f1f099e118c2498a8104cd008e011807f89a2131c00f807f060e23a426788df0c7200ac0cf8005003a391c392870f11c6124c78f809d11d501fe267807e813b142c2d3876480ff01cc0cf858717aa0014139801c806315e436d401f833e0f0200cc019067a007c03f40198062006426988e68033133401880c711b601fc04e801909b223a431d802b0a0606647278271201a1be204ec00503320ad47e080c7057a0b3463b82c8803f007c00c407f8062001400e836711d5016e2cb88e88063136404e833d00b601fc0188005003a045c0e585310aca157c09b8d491a3608941df8449198502766da809d026f135c039409d8062001400e809d026e430c62d4137837608cc86a8d490b261c9a09ac215151d0276002801d163a))) (q (q (ReplayFast.packedGroup 6 0x37c415241d188f6121c2408471121609bc3ff418583a20c0c0c287fe86071674486846d236507460e8890d0b3a1ffc0cc80f3052a214c4828303091e24244f08677122e0db47024303874a04bc1a28d1883a317340cc885301e6241426884cf122613944844199814207443ff819908f61204238890b04df242471f890c833307443ff818d05060c0c48681990186139c39981830e8a13ec886826e86070a0c26b85cd121209bc39f87490e1a38344ff84df1c8109be2c085fa83a3134c488848705062444079890506ee4e4c26c8912833306342ce84e71222179c4844185890a46ca079cc65030a1ffc0798911122e121c8c489131d961dcc70684d525462422079c91706ea03cc0c287ff052a173a079c0f3122e3bd492440f386e203cc0c480a9030a1ffc14a8ecb0b961dc43ba86df0dea09bc0e892f7060506160798155074a319448b83750cbe119c0cc8e67030a062427d80a901860a0c2e5835f121a176c04a8f3f19c6242c07c8f5905ca1112233cc65122e06544888ecb0ee638341ebd2a31aba4a7448440f3873a0f5c48484cf1222245c32f8ecb0b961dcc70684670bda24342ed80f28bdb0e741eb8909099e244448b8ecb0ee638343b887450d5e42ac4858a0f0ffe121c842901c88cf119c486849109121ffc980890a88cf119c4858497059e1ffa2e7c5cb0cbe06445eb8853065a17a21ebc39d06da0f9c2e783d7121a1674268861487af245c14183d70bd3134448945e79f72055497a91970ffe242c061848d0826060c99b907b1b0200922e7c91125460e7476789168b8b11ac9699110835f14cc0d745c3890a2f72018c031138d1706236863488a7114c002408d811a001200cc01923bd00d60db80348117022c00245bfa38200122deceab02a916ee8da8154869f40041a7452988da14a22dcc37f1b790936130824c862f0f2c18b4255a17e09522dbc9a1108e02dc40f45b3874a15222d8ca1d00aa22a215fc87d057d16be09d82e6865f215c19789348b5309741db81bc8093104c28880488b2f0d84408458b86c225122c1cd57076d15465b784c70279152e2a58c210466329a2a5c21f044a3112287c60b16e112b655f866f157512ae051820e89530cac194886288cb19bc256440586c225b2200ca59148e12ac52a426984d2279a1d3c3a7045a08cc53b43a7953a08a453d436585ca110a191c0f1053d08be56c8c0b045e2f6a01ac56f00690c5e2328d3084d30ad41918268861b0c6c22240638aba1012024c0491eaa018a024c0491b150c2644e872d23b50c1605b8c1085ab0b542f585f11a9d0b566a185e51a89019e1f3806684cf33b41f58cf484a311e450f420188f611c44a441c383a649c20acc57b19250336066876c81cb357448740838aca0bc202dc05b005a03942b2858d008e14643308a0f0bb2300c2b9867b0106073c18b8125070a06cc133803b05320982098c36306be241a072c02d2182152402dc02d08ba03941238239005a04c41ce805b027104c607281b3013208e4123815903860804041913304a202fc07c80f5004a110c09882db05aa0b5c0b283050575094607291330132091c0ac82010262094416b82d1031a043415d8443060b0c1468f8c7d0a963482041c0bb01050806085810701e23e940c1413181ca44cc0ac81c3048e02640d98201017e02ec07c802508860b6c092811702621ae415d8401060a3bfa100c0e5226608e40ac81c3048e02640d9808304a2063408682bb08860c1410082db04cd0c1637b919b057f228c49a4251836605640e180e50472020c8998207a66e099a0acc1591eb249241b2893682db0a0c497415988ba00b2097c30910ae241c186891881cb00b422e8099025e171c072825120fa0aec0ac89370a0e09fc6fa892b092e110c201811282b306cc097809901ca09442cc821702da002c00d8159057602041b0886505220dc419483ad0de638349518eef128a14043a740e5825e0264016859f057e0634864850f040e1afc15d8305126e141c072430586c225148bd82910af631ba15fc2bb0b3e04bc2e382be81cb039449542bf857e24dc432829106e20ca41d686f31c1a4a8c6ae8945059313244b142bf8a0e495439983610e8a09fc2fc8df508e2413449542bb910a2372097c02d025e1e1422e82b1860a24ca097c7850239016e02d80e901ea097202dc0bf0366016c0cc90770086097407c82be823b04bc4b4402d805a171c5088a32808f159429b402d805a1e142c1804712d624e41418507023a104c70989471bea23b208ec2830bb6257468284711a8a04346064047805a1e142c182b11266011c08e892e808f1234061804725990476283865b08e2047429342b186c200b2097c361126504763968ded20361a22079c4711a8900b63c28583005a25a44b8893701e614544b185cb06fe35743968ded269503ce0168583126e03cc1af809881e71e14016858312e2172c4b48047164603cc11b82231a9e2b2c66440f392e224dc1bf85cb16460a0c68280d3083e091c11c800124c2353c66486a911d6256c34f847101e635144e88d37092e25b426586b8808f283c2ed402d8f0a00b408e804681e715442c5402d86be00b2023c2e5013204bc204402d8b0624cc0168519008e00b42c189390a320b9404c83ab125e11c42c883a7088e24ac20783e501e646042658934825f) (ReplayFast.packedGroup 6 0x7e00f801701c2022a09dc5410381038600284992372094a045c533002e2e2c002401f8a22005c00180050a5e0ed41d8869309fa04fc34e856b067a06f200bc003000a134411a84d30a22007c981844d0116067c1da83b1002e06b42b18565098e0d1c067869309f211041d182b324fe0b9a067c005046a027621b90ee811708d4002801f26061444001852f086e06c42b2808b0d2a300c0ab408b800a0ebc053824c803f08d42888003000a13442b08017098e14bc21b835b0a22000c82e80051cae0f1c6d885f6802f00142ff83b10a6e1a52001c003002e067c82e8235003d005e002829b002d00c625680310b01007e299808b03f5005e00f80030a66022c29a800509a20ee41e081bd04ba0e640ce8569076e0e8c15980a32606131c00b851101c2355a00fc005069a000c2b08235098e134c2ac85650ac60014268801f049a309c25d83a3086e173a00fc0030aca08d426385110b6a134c8b884d1003e08d400283a3085e01dc93f84ff246a038200fc2350a22000c2da85650a6614c4002858d07661a542ec848b0725000e001800f004216ec26984c70275000e00280030a26473472b8235069a007c1d98f1f086e2b649d28004803f000c28991cd046a03b4002834d0cc245c400f809d076e098204ec43d0039007e002806507860932001c0050362000c00f83b907820e640ce809d18061a3c12e85a9014614446ab409d89a21a4423e866701c209742d483a30566131c00bd0d905c1000e00281b10006027400b8fb704c9005e002809d070a133c26982ab036245c426880cf0a7e199c347842502ba0eec0cf8017076e131c00286b90c5a00ac86c824f0b6e100415e8583164e05445a14583857a08945da424f8b0608941274583a59235443218d488a7f000c04e80050a220aac0d886930766417400285830a9d1096001809d000a06c4132868f0d3a14b41dd4265899e1a447ba84c70d7102761558005036202740c741b185e214dc3348690813b000c28882ab000a02741d9852f086e07e204ec0050776067c14d40038556001411a84d3098e02740c7800304ca0eea001c235036214fc155818f000a13441d9863d0a5e028c21284f321b603f479b80031426226431985508c7b041414d453f8556001488f8694813b0aac0e7809c855713ac00241cf88e6001204ec4c7000a134404e86912562199c316853f01c1027626884cf019e08d4002809d06b245c40e793a30c7a0ecc29686930cce057400b883d0b6e2b0a0e7c005033e089a04ec005070a131c26984cf046a13444db81cf013a1a4c1d98003055518f60028c03046a089a31bc1050145165e2cb88028c6b104405b84691edd0d9e1b08367000a200a044c32d06ee0222317c1011ff5185e3178c230462185a317c2230c2d187623d8487100d08d60a98235000a0bf403290ec8c372d743ff46198b96245a30bcaf3043e2b8215bc2b7076a18569348231189631843218c5a8c2749b48e9460d846230ca302c22915c517de032824c8beb4e9456c4235950a08d22f6d1ff10cd08d610a800518c600140518101046917a65428c62887b01dc21e45e7814600122e7c5cf24fe3bec174840d135d173e15a8b731b662dba2c6c15700090e4e262858d1606104c1c945819566089454744bd897a4af423a89568007000c538454f844e0012155d0990555152e2a5846d090227da2a5c9ed08e227a225ed2bd10190f5e5d1823317f50f161e28225046630921e2ccbb043e31421c6c565007e072a155c2ab15ee08dc66042ab844a088c58c41b1800a0aac0d88265833e028a0d8c2ab03620994002838d07ae00142d683c50a950e3615581b1000a0ebc1c6829b020a119e79d852e871b06c41408004855706c41328005071a0aac1da8108878b0f14002438d800a054c87641b1800a43bc00280a3000a008c15682fd0a2636bc0d8838c87af008c0514265800a0c1c13283d7003e028a1ebc2b704cb0014132802306f60f1617e83d71b5d0dee107839503f1099631f800506f60f1413284cf246d0996002837b01460c0c908826486070c0c0024265800a0dec18380a324d200141a6826487af0bf41c38561260621021bdc4ab00090d663c582370446331210cc21900090d161a6826085570aac585823118890c0e13290eb15f509961328004814f0c6c1ac80a717110a06011829a84df087c65840e381c62c1a0ccc0a1120d02260a383ad133a1bbc37886f30dca1c947108e0d05e6192c92a854f011106161bd83ad0dde1bcc6f68e0d208237aa079c89b106626443208a0481cb0c4c72f40a181421ffc07988c10502039407083a51fc60d84365889d122a1d1439681851226374c42984cd121e357448885130a4219f434884631e9506167f1889d0e5a39444878d5d0331028607280f3118206144888361122a4c0c05084cf0c12214c48485e9065a15dc929927a830b0e947ac80f3118209bc48983a50a4605cc0c285c7099a243c6ae87330e8a0d7c181890b08f64a4446c430388ba0392137c0f307ae1cb444e88c100d62d020c2d08301cb03cc4608917030a039448484810b961f1a072c0f3030a245c46080e5220a1ffa072c18504de1cb426480e484df03cc48b88c1097a4be434580a91f3224320ccc4d11221061648889170142214c26891ad122503ce07989050332214c0c2891103a2)) (q (ReplayFast.packedGroup 6 0xd9c1da918501b619d41df404f809e0d1a01cc3470072013e0808c6280730d1c04b838f00ea0cc402780390879013e0c9829b227500e603a8607012e0cc41a3838f00ee16d427e8675024216f417481ed0072056c027832703460e5c0c5404f83fa03a407d81d7009d01de217851909a603b42638197074601dc27f927f0cea04c419882e8819b0ed4109409780ea025c31280cd068e146433d882d0cc20d8c2658c6301c2048417484d924fd038619a82d526e20382044c63b0111025e1a38c6303a203341a38097040e43b421b843b01fa0404206905d0f6a087c24087a8840f14e404bc1d1019a0d1c04b835920b9025e158833d21da10dc21d8097012203f40758101043e224c1b590d51b76081c1af88c486d715d42068589266e0ea41e781fc86c743b41a341d1868e3fec63141318cc619d487b40cd837a063c1a3862f070501d6098838f00ea19d41b1836b00660d1c28c90ed18c610dc10f80cd1aae24440e8839280eb0d1c87688b706c60e3c1b58347086e0d9c10f843700661464066883f099200e42a5807508b50336019802b094e245c488851f018e07442818471120a230448680cd1c4d0d8e1b18346872710bc21b84c90ada0f3c86d92de871f07e41a34383974e0d1a1b5c1311cae0d9c1a383b304250d9e631834686b30404876413182620d1a197c4a9065d0d5e5198d2c868f0b940c78099037a001414f433f8ca219e2190ccc304462c7218dc2ff06360fb4548821b153d0c6e676821b196d0bfe67a821b197d0bde7b692da85c30f9c25c428786ce2044330880d0fce0d740508e5310160a1c8ee87f8850f19841d281a9101a0d7c20488070fce409c3e6880084530d740cc41ad835a08a41158ae4843f314c10f8cbe8443134c11084cf1e2908860028287099e134411085870af20a6c67e422189a6133c11042d5867e3fea030c06109850ace55b82b318b10b367c9919685730a046a58d490bca33f2016c1a5005a06a215bc15d1e110a069968d030bc217bc682420584fe23720e4c53d0a6a04dc17741b18532091a0d5c42b0ed20eb209ecb4f16922ff2094c6a70355046e2b080f2819f0d34876409d8a2214ba019c4c7019e00140e48033000a000c14040338006008c002809d040a095405184d1006502760028235013a08d42678511000a318c11a8005042a3af41c840f38b260bc2067c005019e109c00180cf0ad21594002802301e6046c05182cd2246089a08dc0f30006134406785690aca19e42af80050706131c299853100463ba426784d30baa36444248005051a00ac08d89130c1627c47da8a08823722d40948b6281e7000c26880cf0ad2159433c855f000a0e0c26385330a62008c0cb819d0056046c0518ee9099e175426e80f28237001406784c7005606740cb800309a215a42b286790abe0e0c299853100460abc19083b502363ba426785d501e736444248a5f01e622d4308860f227903ce28780f2823719e408d813d140a20c42d589f2827b186c934411b8cf2046c30783591b96364208dc36b12d9033e268811b0ac208d426385310b6a134c0d8813d019e30bc0158197099e000c2998023000a175c92c80f305c2182c30c8d52819f06c408d82350ac6144400283b5019e318c18d928883630adc08d856109a6000c011800509a206c42a8834705ee0a6c1de42b78236158415b90250363000c08d82350a2215642da852f000a06c426884cf004626bc14d8ae6856f046c11a85610ab2131c2da84d3099e000c0118005032e04f415c82d50362122c15b861305c30b8407942b7856e0012170ca07106227e48ac898e85ab046c2b08235098e14d42ac85630b6a134c09e82b9032e14cc0018023000a134417083b3076a0bfc16a866b087a18544f2861685ab08d4288800505aa4702170c11b046a144400282e118c5046e29980050236083c002433d86be24d2071c21901c5007e00f88dc863333841f58cdc85c3029c00242cd898e0b84166800485fb08ac52142e7845a08dc52042e1899e1ae216ac0791e850af610b85dd20a10ace0f28c9084a311ec12842ad8bb63512155c48b00922ac2150c6f526a1093e12788dc84df07945514265919e11ec464424f83a6246210cc22b045a2c820fdc3ef1a7d073e16a8d031a0a178c67a41c188120b947ba41578b0a380c0ab41b1886e0bf20d6c60d15fd067e23a84851439055e29982a082a31804266863281b32cbc06c8ad88277314c1188b16823715040fc40e1842a0e7c274826f189902960f98b98803f0c6448c401798b630740f98a7e8007001400f80e10c7a000c002801f076a0ebc34a8017023602942cc82268237001414d801e814b000c052800501c2007c1d786950926050420b80170006007c1da854e81c3000c00f83b5075e119a00fc003000a0294263838f003e3e5410c8017059a029400f8017039e14cc2f3819f02760012052c017055a005c05282ab031d029608d8002811701e4052401f802e1344045801f039e054401980e082a3000c045801f039e046e00b8005076a16b45d340e181da022c00f81cf002e08140024033899e134c002809700660e9c2c382211502046a045c4cf0a22005c045825504ba131c35c8453088d022e00b8003000a0ebc34a8c03031e1a4c1218f74803f005c0018005003e0ebc1da85ad174e001429282d106ad) (q (ReplayFast.packedGroup 6 0x253c4ac85c70a122582084d3030c12042435e835f199e35fc22e862b129e37bc4b0406189a225a42688ef51246132c4af866100720184312867b019a1b5428c81d3129a48641e58c8482e7173423580dd1bea1cfc26f870d13fd04be097896d00723bd41b8848105060c449c8412f807204bc26c817310ca0dc49338481037304b49c84173800600e42658ef51b5e248442a90e50b8e140c240828321e64e442ba8307200a0c7a097c4d900060dbc175803902e6068c183812f0c4a45b424082830cae167c2ba816e8347000c330836f06ba0664312867b0a023bbc39c86f51bfd064e13f80cc82e7499c432831314a5039607282a482a7182416e4039807220140d1894102e6054c48d83771dbe250c0c9858a833b0dc412b41538372231c0a989471dea06720dcc1a3007220144b989408347000c0dc817102e6054c4a38039100a0a5405681a3128a198428991cd0a421a442cf84630b8e434492541b9918e05cc0a9894709a2250c01c8805052a0dc40d1894526063bd4304899d123500e60ce80391286064e0b98153128e064c4638ef5123613444a08e51127e357439c86f509b2222442c419382a605cc4a384d11282394449f8d5d0e5a227403584d910b100e60b98039118e056e92080cc807305cc0ce928502e6056c4a08193031a21641968039054a1ce437a81ca8073000c4a08153128e19842b6806507562844108805b0071064e0ad8941032615b450780648327056c4a0815302e6251c33081930b3e39ec49f8fc30e721bd40dc8859065a072e0b982831d2d06e60ad894102a6251c33081930b3e39ec49f8fc30e621c945f8891b035349d4066419382b625040b98153128e064c42c84cd17e224fc48d8503062a18ec540902e832705cc1418153128e02248788be51235056e0b98153128e4c0c28991cd032a167477a86090a5e134c2cf893d123621ec231811b0c763abc323415382a605cc32f8375019a2a0477c415382a6064c4a041539d9e056c6ae815282b705cc291815b1285068e1b08172833b162c0b94197875a396c5eb419389a2250a0b9c0031255056e0ad894106ea3bb428184cd127d056e42c894122de46243b787250c724e6c2f9919e82a7132c49f4131800606a2096c329019904862bd84852575033606688ed0242239c09688e91d96054c3b9412d825a04c442780cd235a23b2098c4d911d20334476812111ce39f428184cd11c903360988d9f019a236c098812d05060484473879f0de6054e70684cb1aba2392066c1531dea03320a9c8bd024204c409688e706be0d844758e5108ba2384992847b1bee367a098c003025a048447388e9026222f40a987fb02e605a41af836111d6133447285031aba1554396872f0e6249ec44e8d7f1db21c643c184c10412135c470929911bd054e09888bd024225cc4734131825a23a4098884f02a6236c188863b0242239c26684d711ca0aa446f41538262213c4748dab0b8e04b409088e7050613344728d5d0e661d1477286f882630484473812d11d20a0c196837106c20eb412b88eb0de61fec70682a5215611c41af820911c104b600188dc8243000c46e80cd0242238426888e9025a23b422e8acf099e09d4540829919f904b63ee800309a223a48d688dc8243000c06688dd024223b498184d10c1223a456784d3099e213c46f8a81065a491c68d88e50c560d2a090c003019a133c46f812101a6107c46e8295098e239490c83cb13f5048609084cf11be1fec249847909a223a42c38a811a7d048600188dd11c6133c2e488df1f421c443b8939482370a0c3b54109828e1e22066c0030575031e00189368103020412e408d800601542d88509114d01fe001829880f7000c496406588f6120449d4061800608a201fc003074100ce6708a9507de3372010c261069a038a007c6610372003c01081b302aa1eec26c86251ca616ba011c5d10ba6079a002cd87031d000e06380050006008a015cfd704c500160198061076a00ac00290ef006601841da802b000a098c10a803e80c300fc0158005069a0e54084403f805600cc00280cd18c500ce019802b000a07e40028395007e00ce015800500ca031c01984d300f601842c9811b23820ba426390d880f708d4015807f0009019606382350056085402780050066134c26884c7246a0e8c93f406180560c0a01fc0050056083a018c33701c500ae06384d1011a00141218065018e06740158a8508e60cdc8dc83b7014601842b4807b0a2210fc24a8221006100ae0638005098e00ac032803f03d6090c12e838d06b6080a01fc08d018e067400284c700ca2b2c14d802b000a090c09682af007e43640e58533024104b603280050ad247ac0e5800b024316fc12e408d825a0234002824300ca089c1c680c7000a089c26384d100560d6c163408d800a11cc29982c3011a134c063408d800a11cc2b48337011a2a1403280c70442133c034803081d3086458340838b1e020a06dc2e71539031e002820b01b603a4136800500ca25a4063846f22f6319a074c12d01b7036c1bd800481b7036c0a9826d12d2031c07440ed997e088c58b40e9924e001447584c503b6424a070ca8504c1036e0328005046a01fe1a6804e80ef146409b80770c3e19ea03bc13700fe3a2a027c03904260d1a01cc34721da0d1c03a8097071e146401c804f0746) (ReplayFast.packedGroup 6 0x2ffc263922112c20ffc82c40b3800e133c0ab828301622564003859d11a203340ab802910c605141be832923c610aa014c4d3000f259c058895902ae1ef43dc83710396032c468835f199e0d7408489611aba1cb4398889d1db23f8c7f291410e32203c05980b510c613040a483ab09ae253c01c806507963e7c1fa8029000d04260ab81091bba25bc330835f06e21334315886305de48748c8410982ae0d7c1b880b112b2140c2828961129e13341d58863101e121c8c840cb8006259c0588959067a04244b78ecb0ee6383485592a31aba253c01c896105ca032a084c00302ae259c667833d06e20a0c05889590f76003c33081090e721ccc37a8745075a008c08d8dab0621046e4b3894f08f602c44ac815705061eec2e385d30ba217e40f38f128047198495c802305dd04268558409129d02c60ab80b10212259c05bc37d016e11c42e692af02f21e0c95984c109da1142084c1570162134c431814502120562058c5cd11a202c40e8813d12ce046c24b81da8237055c0e5846312ce112c40784a10a320b3c954811b12dd0746058896702ae23442258471055a10144b3813d03a2076e4a7800302ae0dc414184d721561ce437a83ad065e03320e8c1570a3211c4954811b8236167c8e641cb92da0d840ab413d92ce055c01c80e108d625bc1bf85c522060a92058c8d1039602c42368158816302c40ca844b2162133c00740b18896055c40780b108ea133c07081570506176c4b78cf306fe04f469141cb88c607440e5880f016211548358039092a253a0e8c7110ee21c3439f846302ae23440e5880f03a2125401c80e107ca25bc2dc811b0fae19642cf8e8b12d90746407894f02ae02c4738896d0e221dc4386873f0236167c51892448397055c468849b093200e4070894f141625ba0cfc0b706123f920bfc48917fd012624580d3007201249794159899e00e20abc0031269053e0a782c52135053e5ed8bff020a2b62099ca3d019904be75b80cc82130bdc53540af8006224a00cc00309a224d401c8577001e231400c8803015e24dc2898a311ace072c084848b08ba10dc80c828d06422d5c8898cfc8213000c01c80af126e134449a93030c1224b492380aa815f000c00784d1003202bc2698856815b02b42fe8c810e7d02be0018039100612144628935029a015405781a1125e0424245804914d904260018935007224b44dd80ab898e24c200cc003001e231426889350032215c01c8d7d0d922f64066400f800600e4007805b09a2038449b89350aee042442b812f125e11b435185cd100613940ca89192732131c05590a314260504807862d1a7904be00180e10212215c02d80390b3a200c2428055025e0aac496412f8006038401c8803090a433c0848857001e24dc02d84d1126a15dc2d289bb0bfa24c40a787428213134c02d40e186c20384084805b001e00e449384d310ca04bc5bb8810825f0dc41fb40e1801e0d84070810906de00e402d812f10220fdc92e412f807215dc4b184a70b3a256c28e83e50d364972070c4c700b502362be80cc80c30dc474480cc80b7000c007803900c204241b0811d090215dc02d89271b56171c95187330e8a499c2fd40618006018400780c7007204740018481212e1ccc3a28507019a081497880dd02e616942e381d71f2e01ea030c003001e031c01c80a900c2030c40180cd023a1cf439c86b10905018600180a9001e031c01c856d03ae1704386872d212e047202dc63b03b5003e001866100723b0c00784cb0a2e394c02d819920ea0d740018919126a0a8c2bb8d0e801f000c04686610cda0384030800f10060a14097807b08ba08447fd91c6825f000c10e8039083e486425280971a6103863308ec3011a0384540863f00b600e41af845d243234cc9528f3d0eba3834097894d264a3902097c3cb232e257a070c63f00b6198401c857701c23a2c17282110416330a070c039243201ec6998097879624c202dc661200638b2007c0030cc202343368061126a003c34885c700b6038406185d10ba607dc04b812f048e000c3308ec3019a1b54127827f18e904be00186610cda018404689350d22171c02d80e10ba2003c2e981f70186025c099882d00f60944761812f0bba45cc5f78c79019a45740f0412f818604bc0ab808503064dc4081909b16a2096465f4157800619847618039019a1b54127815702b1025e33086910ba2174c09988b703ee13ac61f82790416116c2b28c9f0c6e43b202dc0030cc2117402d8211012d038600181d70072486403d849d03be0c5c511408d800613440f68935000613442898d6709a63bd401c808d032a0d2415f857717d5023600181ed098e24c451886610072200c0fe81f9011a117410881d11ff60382046c003033e28c42cf851309a6198401c849f0a5e395c6d7817f0b8e13fc046841d20262ac20fec0030f4907e60018803260628c42b084d303f23fec1a681fd02ba36ba0fec0030c3e0d0c2a281d083f324c49818a310ac211746d7815d0c3e000c42b892d0dfe241a0f6c00304524c0c518866109a204242898d6709a63bd401c887b0aee346c82182d319860d4468741eb965a19e20edc3151c5d075e001892e839712148f7412f8186023c20d871282130d84030c039025e01844b689671dea28c426989250b3e218c084880f032a41742ce8daf098e))))) (q (q (q (ReplayFast.packedGroup 6 0xf5a043c0a3020a3e5401e808b078901ae05b806b0162144c28b85190a0213cc49882051f861cbc399870b0e8a081403d802304e2224409585c70822075c043846080d701ac05bc0b701d1031e57e822d162102de28c8261181243ba058c5190162008c0518289160e0a6c058c28b029d01ae138814e80b7016c035895b01623c644b840b180b602dc4699027124e051c00380c7016e234c070806b12b602c4011847526a24aac2584147818e02dc469806b12b602c4011847500b613444b490270416249a05bc06b12b6031c0a384d1016e25a20a3c06b12b602c40118475028e25a41528f8d0e59051e003806b12b6031c0588023052a11d41be80c71e361bbc1d6832d24b902c60a380b112d2031c035895b09b206e4432414780d6256c058896908e2031c28e805b000e4b541528a3b17fe234c39680e1204e125c4938951062a0dbc26b850508220d4c0a340b1818e016c268800725aa0a62035c169004602c403589688163016c063859d09a2066a035c2a102d2008c15488d3016200e4951872d113a031c155806b10c90aae063805b25aa0a8a058c05b092202c4209929512a10aa602d80c709ce0382058c0c70162234c70980e08163031c02d837d016202a415484cd0992219401c92a725b90aa606389631aba1cb444e924a8163460c05842a182d2008c02d80c712e20a844b489a512a212342098bff090200e470988d31ffa4b5443282a389b2001a150c971018e05a4011805b0b3a234c1c092d5000e033419484d910c9066e46992d5000d05a60cd897102d225a4063837f053f13440038cab02b1066e0b48969018e066c14cc8d3099e03820cdc4d1000e031c6e9925c82ff123c01c416982d200e497a872d113a05fc0078fe311a505fe0b4803925ea1cb46f690e082d3121c02d817f018e254426b8865025a42ac39c86f5018e0a541d68371018d04860cd802280b7016c0908023033625a40b480390902016c0908023033625a414c8971031a45944694121819a05a401c8121090a031c14c897100b606444698057168904860b48039053225c4063896925ea1cb43988ded1db2033432f83750d0e12fc090429980b60a6446980c709ae0382030c7390dea018214cc299000e056c063429989b2016a105d2ab176203320b4c4d700b7031c432805b124e0ddc0b48969034a04c410580e105061f34072895108e238fc4ad420b90ca031c493897124ce3efa02dc16900b6031c4b8837510ca25a414c82710416033214cc8650532031c4b8926724750a66063897106ea171c9a587750dea3844066405b82d20694098896910ca031c02d839d14a2256c0dcc37108e20a0c0dc4169818e13440038865065a0dc40b4828311a60eb40ca86f100461c947108177019905a643280c7025a05a4927428d845608c461840878152021a143c4d7007109e65608a7284eb15bc22f40af815e0992112c3f107d62aac1128a8a84db135401c426999ce0fbc677420184022534234895684a308540274243826e3a4a106c02b21fa094a087c2551b1e093206bc10f01ae008a0b0d33705bd0066104807f019a09c410680190b8e17340b081d6841b08342e385cd2572075a106c4cf00fe117403f8209013208141068271018e09440eb8243099224c2128c2091af603d406181ed015e1354003424388e23f0c39787331afe1d142fc859f08860f24232420d8a0e117406340198072006410281731bea075c28383ab018d082e194824283f309548fb824c82bb091c22140a1828a0ca428d407d863a0af4106807c804707e401184d1000e028419580cc8143008c26880070142204c31c837504a102863bc802309a2001c1b0835f06ba204422e80a11cae4c0c51888070c52187c1b686090b3e36bc0ae820b1012299485487f9133a3bd4400425989a2001a0a9c6450b3e054a128c1f91026082c7594023804607e440682511016204c32f83751aba1cb46f6868900463f2a128c02303f2204c32f8375099200e4128872d1bda3d1c265800684a34a8c406402384a207e401187f9027b033426c9241000d008e09e86611d8607e4128813d101a1de402d84d904b212f430e835d01420d7c011425983f2200400382a505421ce2128c28703f1093e9818609075a1bc43928aa70c99090e2e58196809b01340c54147800e0d8449388650c76051c17986e91c1a357416442358b3e39ea0a4c1490a1a01ea114c1bd01fa063a034c3e701a601a2001c003065d00b6001802c8363000c0d8401f8006007a113c0030645066600181988447000c134416d800605b2110c0030c4d0476001811c843b000c3624219800643a2108c003201d083e00190e48417000c86741a78006069a104c003053d069600181a48343000c0d0420780062882102c0031265080e001891883f3000c40141f780060d2a0f6c0031189076e0018348814f029c11f41d18006406a0dac1b50366072e29580cc82af000c42b41498cb6457c7b440a5976607fc052413d8006165a08dd29f0199042600185488197135463840b58682001a059c0031271017e02f803881632ffc24080388093103401c402989e613e433e40078166203c0148863000e02c44ac80b5099e00e42428048816b001c26780070052218c059880f129e11fc01c8055016a032c2968ab0819702cc0148068816b253c0148863000e) (ReplayFast.packedGroup 6 0x1ea039c00700e6094c78f802b17fe098c0dc820104d230342f58bdb1b76091c066845f044e4a7a134c25320063682131c2532006098a129c00700b601cc119825304c736843ec425380b6001c0398233048636ec5db92151b42078c606823d1aed01ce0398c06846715642ad823284a306f421d824c84872984066423780f24452119cc0b0cde303a118c39d2732115c0c441858b3e169c0c241778e4a38840bb422f837219e2116c11308bd07be1118f00810306e404081ee845700ac04c81ee8347159c0a741858132110a044c22906de0c4c1418185075a1bcc7068d5d0112001c26581a312c90396243829506de0392114c36100b5034e0698680844b034c8d2417b81a605ea104c0d30941069e06981a68343034c104413181a604c208cc0d30341008e08c8022822304440114115822a008a095c12b0045044e089802280bb0174011405f80be008a04cc0990045088e24c8022843f123401141958926008a07bc0f70045040e0818022821b043401141018202008a07cc0f900450416082802281eb03d40114107820e008a085c10b004503f607e802281ff03fc011418d832a008a05fc0bf0045030606080228187030c01140bb8176008a047c08f0045025604a802281e3063401140bd817a008a077c0ef004502be078802280cb02bc03240838056020a052c051014905ce13f8172837700ac0dd421b8372090a10ac1b7056d084e28c919c835f151c0d7420d84f6012a0e4c02b039103ce01580f2838300ac0e0420b80560d920fdc02b0841011e015804683ef00ac29b41ef837232820f1c02b0735076601582f0839b00ac0ec41c583723a2a084c02b021106fe015830a837300ac172419b80560bd20bdc3e7094505a61f384da82a70f9c1ed414f87ce0f820a3c3e707b904ee1f385868073122401c413587a600e2095c4970071044e248803880bb017401c40fb87aa00e2076c407007103ae1fd803881d3100c01c40e1899200e206dc1c50165035601584e080a700ac029401d803a073200bc017037e07fc4c940738af20332007c39d0d2a174c2e8800f14a200ac30381e700e63b6c06a8f8881b3003c1ce902714a2035626b813081a318e41f285770e1e3df479487250cb2054a067c0d1019e29f40f78c46819f078c13740c788da34ea05bc9bb248e4d4c02d40b180521182002cb030009028e304860b271e016a048c02b08b9022e24a8038810f00ac2a140118056004203bc5f10bc6336201dc113004500c601880370076159c2668da2807700c433c84cd07a100c601b928f00ee00ec01890ff005603340438229011603ec11d86790c4607dc982408b806200ec043807721fe09540838679019a188c0fb800704464822043c03b006200dc015820909e101de01b928f1d5200ee1e884c9275100c66c18f94805700ac03f803109c500ae015803b237201fc010403b80fe0984542808a8057028c043802b1d0200e401d80fb020601fc10a831a8057021c048802b0afe2a1412883388057021c0488559005602140588077207102c60158251010d00ae05b807f005602c205bc0870122156403f817b026d02c601883e88123021c0518a4d0076028c07d807f0206024410d840d0072021c05880b7018e0fb410a8cb8818f085465a40b781f6086c09a40b181f6086c081840d007202c41f583f1042a2a2a058c0fb020608545464091881a00e404880b104d22a62058c3eb07e22a5a048c40d012200e2053c28d0c0a2bf2051c0a3010d02466778a9b07da33a2043c07f01c6021c045c07f04a5021e018808b0122021a045c07f041900ee045807f04c602c401880a701164ab2015c03b0055022e058808b01622a1410940b180fe08bc03f834d273d028e03f8344811701e41c84087861e19f2042c1b3036e013a035c1d708e20812032c02308fe18744a6403180fe021428b851900ca3e5403580310116021c01c80b107d6028a058c2c104560b62043c51900d6019428b8f95010a00c4058808709e6144c045822f01de460c10040b188c6103401c80b121fa089413940b181460fb406d82e705f9028e063822b046e33aa018c065010a00c2043c0850a32028c14d80e2810b144c28c806509e601ac2b28463070e1164100406580d6144c28c84f3010e0214058806502023f5a032d0ed21de444c100918300c902c605180ce810b01ac289851909e602141314087805601ac23185130a3213cc04380b10402019422c9183070e113c07890b9081902c601180a321da444c06c408780d6144c28c84f3010b12ac231820100ca11648c1915b01d609da032c03900ca11e44a6406b810e0214035810d053501ae03582370162302a042c06b0162021407140b1810e01ac04280b1016e15941c240b7a1de042c14d40b180d608c40438085016243bc8768a7f22262ccc06a8023021a438a058c06b010a14640588c0904c102c62b2806b010e021428c87e3053604342fa408780d6021428c8087045604ec0768cf50aca112488983871751021e14b806b8a3201ac28b808700723e9c0588637041a14642f490fd005502c669880b1016e087c17f8a93221e07ec55840b7842a02c66a191bb046643f4629408780d6021c045c519005643f45428252810f14640518517020a03f404383e3081a2a4c2ac87e3043d021e05180fd020a0404043840d1526)) (q (ReplayFast.packedGroup 6 0xf2430481231f52016c39890968193001c2bb810b01f2033409d8b5701fe01bc0644075819e001c2bb807908c60f2403a8433020a18247d48731054a0334102857708c63fdc3ad87030b860fcc10f83e512ad047e10291cd22de25aa082c0070aee19e402d813b23e101d606781050276047c33c8074823f159c2598152820b00f411e811e807b033c003806d0082118c06983c9020a00f40c7824d0b3e09c409285770c1217f409d87490e86276c382872503320fcc17484bf060e391a067c06d01a6033c0a38105822e06f40c78105086a44520a3c0cf01a600f40c785630866132c0a9413582fa0332067c0cf006e002403680d3019a085c299853b04d605f208fc03d00da034c8f98254819f01b410b8533023d01b602080d3001601b408b80cf011e03342bd80ff0aba04ec08fc4cb029d03fe56a8ba518022d841658552819f002c062c117034203fa020c041022e0b84093807908c60f24062867900b604741b0873d1e561cc44988e33099a055a062c175018a034c0208117028e13bc00982e100f2087c08580cd026a1574895813b04d615bc067811f00b5033e9c7833f1466033a09ac2710082045c21a818f00260b8409a853102a904d6066857b1b0e077455a82b314664e3c09a805a828f010425a814682fb077400b4175808210c425b8146823f03342bd82e123e215741358571253d03160698041022e01e40ba8225086a063c0db82170bba166c0bd8e79023e4c9c0628f9681ff034c27780fe82eb010408b80d302ea10d408283df223606f20bac041022e034c0c782170a66055625a814e826b0474337867125e1045e2b18268802300442e98dae80f3034c03c811709de00c40aa80ff04aa06f40ca809503de040c09a415581a6045c277856302a9045e03c81170ac606e40aac4c702a5048e2b381a307be18ac0064117822e01e4518827108c60f240918155001a122c0fd8a33000e33542bb87431f521824117415580f242e41ef41398b9602ca091c11700f228c40698223032a041408581ef07be176c51980cd031e2ad429885330d69045e03c8a3104e2034c01e80410342088c0ca80f9019a176c51984d10af604ec0918d4716aa2c6c62b8b930b460b2c89b40ff84aa06f401e823680f301e407f81a1044503fe03c827100b6118c06983c901fe00f409c819501f203342bd81230b4a14342fe87410e1610a420881d7098e0da40a983fd0a9a158c08b4139834201e2092c577220e47ea08bcb1918aa44dc5a940ff898e051a03cc0d309de04942b1855d04aa06f401e8079222a065408b80ff026b072c78486aa824b0f7c01e81f8824725242e685291331045e081810d04aa158c0fc40d38b22010c2b580031f2a0f7c07040a381ea2ffa016c1a514c1000e021856b002a034c021856b036604dc0ba80cd034a028c0a7800301de03d40be80bf0176045c01282db054e44c40aa81e88007028c0698175034a00b4066919b000e000c2be81551a3604e40ed40a3826e04ac09a80d302ea069401680cd008606cc1e4919b000e000c051818b017e02ec0128125271e048a0c5c12b013203a6074803a8147033404c8271048e03d400c8fa50af2062c1b6839d075a1bc43928ec71fb2028c49041af86c200620bac0d3048608e48cd80cd000e000c2bc815517862fac1a882d117c10556021927282a3097451b863108621454011910b01bd049698382d7024904de0d082430262034e021856b01a5007e195801e8247016c08e83611e6224c2076c13114c1032e07a8072810f06940394075819a016c003857923e1013e14381590349006e2b181d8802b0564263814e801b00340dc80cb01da037c117801b002a013c0488dca8037003406580ed0036001c03a828526f603844dc40158372003406580ed01be055400a851903924e3c4208086802b05542b4801481db068403a40cb80ea006c0dc802b0342102c90a80cb0126085a065c00d0372082c2c88254813700ac122407799ae01dc68b8cd280eb00341314055826201ca00dc00d037200ac0e286790d3a04fc310809b019500360158075001a08fc00d400d801a048c09b80cd0332001c192822f0c1201d423181b900563f643ad87451d5a171c0a8848b007203b409d805482a302440cc835d043104de006822f00ea146431189c5039a18c2091c00d045e00ac095809905c20702006c00d16ea0662076c519037205ec1708ff081a70a1c266814e80eb06e433c804f2452006e2c881c0802b04dc0e2400d845e00546cb800d01c2006c8eb807480ab08ec15c401b839a00ac0dc85190122005401c812b045e048c143826d01da03ac09889b90426301c2ca823b05010056117812304ee180c0e681af1b2e005400d800d00aa15a40ba4055833207140dc802b0c66054425982130132034c098805514e509de0dc802b0c9e188c31084d91b2e0054006814f04260264069813104f105d610b8074824706e433c84c70245015602a835d02ad048e04581230ace053c0068d96824706e409192290425048e28c8175082a199409141758c0605d403a424584760914027427389e63e12137c1a11a0909a621983de846715bc135407380e608cc13641d383a6248a131c22b09f20712119c07309a22ffc242848108da11e44ab894d082608ac02d80cd0af6301c119825384d615bc790422786c2) (q (ReplayFast.packedGroup 6 0x1c54003400d859a3a52005ce0910cd001600082268007005c0739133222e0be4026400180020a140d08003000a000467a8487090a056408e4003800a14640dc8003013600a4222400380060034002802b037213d400580130ade15c4312800701aa310c4d980cd00ee0c0400f4003805600140dc80c501261464006834f0cfe000c09f4013801600ac00281b9018a024c28c808500260d3c2af821a8027003430f801500a5002e0028001050a002c268800726f60562005c1b9000a037c0058005037214640008413087e04dc06a400b8122176a004c27d01990016004800100160004066801304fa006401c811709b20012005c00b003300040d08001003601a4066801901d9006e06680010116068407640198002022c02b8293153d0056314800c80270684000400b82f60a1a004c001019a0a4c04580570012068454f400989a6022c0348000800b3a8400340018002001401581b90a320264004919c800b016c0008223043e04ac066836103ae05cc1024001800a004c000848108da006c4ab4001801600040dc805b002a15640d885750b3e004c138800501d617f439f87490e1a383484b801901c608f413585710036255c2e68c8b0b81006e00a800509a204ea00cc0f315e90056009800b000a006400081b9045100060758443016a00140058013002a03ac00c80cd0af601fc07d8271083e016c000848108da255c269803510ba232c194805906fa051421540019a722c5462785a100020da40178128803303342bd801900da075c2ed80c6802b03ac221855d00c6002c00280eb00fe03ec11980cb0027004c00280eb002a110c2ae8252802b004c002855904a5004e209822b00b6002c138800501d6004c00a81850882140406692f102390056209800b002a02bc22d4015802a007420980c91e42033488b803c802b002c07a8d888027104c005809d01ea116a005c0eb0016004c00d85110a5e01cc2b180150bb607dc6df8a4b1b12034c07781ca803b04240694015802603ac00d851100e6158c01a84c724b2061c00a910b00d5006e009800b01d6001401081cf00ea006c06792cd017a034c00e40218016004c0758047018a034c6df8a4b004604cc0e58163010d004e00580eb000a110c0098a4b01b1004e00580330026008402580788067004c00580eb0a2200d4220804b0826176c1ab401381d642dc2218013049a00cc28890428067002c01f8023801600842ed80c31b11008600580050036030c966401b9466341406d8d44802703ac2218013001600140828a4b032634147908a32802703ac22180a70009002e0758033038e006c0058115004602fc05d8037004a05ac0a8810f0872020c069400b806603c4075801b000a002c01080d30a16007401d801300cd002e075801b0016010c00e4035831a027200dc0eb216e1a4c0758005088600d4126801b0066040c285801d022a004c00580f100cd00d6075844304820424086403381d6001407f811f006a00ec06282fb0102142c06990b70d2e034c02d836103da064c1198389006500d6075811f018a0bec07f808100b6001401a824d01a642dc34b823306c207b41c481930632337a01ac0eb023e031412082fb01fe001434a869300fa007485b8667022a002c01a8215029e04cc26380e8823f03ac01040a784c2006e2c9824103c6006c05340ff800a03fc08f8193025d047e0438005022f136409d410d81d6031417d8005049a034c85b86910466041606980d98326036207fc0eb0042001426880070aee03fc12680d309ee42dc7b281050d2103fe00284d1000e15dc07585110042031407f91af085a104c082c0e301b234fc236816c81ff1344002813b030d03a60af81a480e7097418680c480d7454c01d4005800a042403580d304a203ac03986a501d101ce07f80730d2103fe0c980fe80d701cc79080eb216e05643488a3301fe0ab4141806a820700ec0c0802281ff01cc790800514663412039c159000a01cc6c480c3050e00b4066407381d604240718005032603341368eb9000d0016002810700e503ee069815c800b00147908109019a03ec02480d304c6016c0d78a3318be2af40ff8d4a81f70014790810901d603fc06980fb01970334131805b035e28cc8e280ca81ff3c840668443216e091c081857101fd040e1368dc481ff1a4451980cb98be32540f28abc800b042406680eb0196038c02480d3000a15cc00b40e38282284c2b780351606038c22140cb8196362207cc02b0b6503ae0848098818b031422140e381a6063a06dc46d09020a0c10340d984ce33f2023c0e3008e43ba053c1ad014e0fac57340cf81e60982064c0c108b503160698254816b00ac11581b901a60bb2052c0070656468406d40799a5a33942f58d2480eb158c2ae80de80db17340eb4009801203aa020c0b5033100f65d980a510450026069803d0012040c0868255022e002c8f9824c801300f403c813100da01d4004814f0aba0104151400981a600240d084ee8013002403a806d01a60ff40a98531026901d603c80c507b20892036c0370189010691180cc807b00f40368075223a01d408b80cf000e15dc020807908c6034c1e48435086213bc13880c902f603e406c85c30199036610280070dfa3b643818ded0e861d6c08f85fb1e7a016c491821d01b2172c4b540f9822e001c2bb8463020a) (ReplayFast.packedGroup 6 0x55c2cf81ed02b22654284802a801f00142688007098e00ba006c005004202cc26880071b5e016c00681d71ef60562006c4c7000a008405980091b5e016c28685a500024e640f684d1000e24c411084a7016e1d8c20780388013001401080b3001208142688007003e003a004c0050012003c23c8001004202cc29185050a4e069409887330e8a00340118142801b001405480c3001a075a004c2a3000a00440048121040a42ac39987450e5a227428280f103da003c94b809f04be3f92008c00500120484102800f0b3e169402d84cd03d624c2004c005001e11e4000802101660024008859f0b4a016c33084cd146224c410281a709b23f0c7b880070e66171c3a28ee480230014004800f002208142829297054500462688007000a003c0468479079a0024056400f82b2001401b80050002008405981fd02b2081423d90ab0e621c941368287009e03840038dab02ae24c42e38f170332003c0eb87c91d220332000c005004202cc00084d1000e004400fc0b7015500460ac8001800a00040eb82050022001c03681df04d90046002820508f6141400f820280030014102847b0a0a080c000801f000d000600082050b8e09b4002847b215e1ccc3a280628003001400080210166081423d850508c2103c0088daf00b6169484b872f0e1610a413684cb012d00460028021016601c46d7805a800308140088001007b030c2e3845700aa0a1c00285051fea0332000c011018600241028203007a000402a845909b20014282800700e218ec94b805b1baa167c3048272807b00840598daf0079007e293801f0e6100f6002803780b609b40384035800a0814386872d215500ce6d780238b8e018a008c023098e0014011801100b61344003802f926226ec0ac4011800a134c0ab81fd004202cc518819b037e1984348930309a2001c10181ed029618d40eb85d30022079c4988ebf0331008e10281ed04063b740024021800a008c01084d302ad00ae0ca81d680430014011802f0d06008410c81d709a2001c0028411006603440ac4021804200bc34181391a8a0654004826e8043008429685c7005e008434184d1000e18e476587710ee61d143668035031a07b4025814525ba00ac22d84190bae15bc0ac808d2092096c2b98c86806b0014004923102b100ce00286390c7e016c2d28053098e0842017c02f000900ae0f686830152012c7878178804300140158021005f11e40ac40218d0600ac010804b00ce0962015c02103da3ff41024021800a0084011c9a5040900860108023003b030c00e402387160a7a00ec01d09f6065422d4021800a197c34181d703a220bc0ac401d8186060a009c06517fd00160108005003a01ac01584cd007a00cc061802300ea011c009820f0152015c01b802f1f861cb436e81c3019900ce01e801300ae01ac01580f100ea060c27d8033006a1cc439281a9054500ce03584cd0055004e01e806b005603c403a8037000a016c1b88ef500663b2c3b98e0d0026060c27d84cd006b00dc0178fc308c600d2009c0a90186004c011406b80f200cc03a8037000a016c01e8ef500d501e603a8037025a01e203ac00500ea0964269805b00560cb40ac808d00ee00cc31c8e470ea637b497f4075807a001400e818c807b01d401e407794624c0c78f8daf0b3e182423185c7245501d603a803709a600ac03a803709a2496c003407580ee00f41b98075019901e614185cb06fe065a03bc03d027a00aa03ac291014101ce0968bf280e30d8410280070b4a11ec28685270e661d14066827f0af217f2035c08900ad01a62ab80712285018e06e80cc807305fc22c403588b6011a00dc229003600d403181910071018e03180cd06e2006c0038295051e1bc43928ff70c124c0c052406389a2006a01ac03501990186127836d1cad00d600d84d1000e0a54171800706e2006c14786f10e4a05dc7fb88670c120d84981805a8037006c01c8131019a0cac151401b807204c426c8007050e023400d8487052a095c1b682a50e661d14398872502de17ec325864d0b3e171c31c86090d2a19e401a401b803600e426c8130807303340d08a608037006c01c892280370184035801b06e201a46928063000208c4143813080d30dc4003801b00d101ae03080070072248c1b6801b073a01a64b5806793a20332030c00702b6233a01cc007053a1bc400fc7250351007600e801f00720ddc76f80068073007c00e80e509b200aa00fc037003a0a5400f84d100b6001c72b831506da093a00fc033003a134c6e8802a803b007400f803709a600aa00fc01d00561364003801b099a018401c401d803a007c033800104d9019e268801e80030004112406580020d52031c001041100c6000803080af000448e405380020522026c00100c9011e000820080870004132403f800241ba01ec001119100e600081d4806f00044a64035800231ca019c00112a500be000894a8057000442d402380022522010c00100f5007e0038001003e016c48e80211dea46b44a9402180020cb414a939b12a61984106824e803f0004003832d033a253200ec001003a254c48e801b17fe053402d8ef50231007600e91ad000d00760a684d100a9006e000848508fe121c0ac894c8033014402f919708ee0334398832b0afa3b6471c902e802f058400ac18309f60322009c4d9050e)))) (q (q (ReplayFast.packedGroup 5 0x219c2f6885d005e034412c406782b2008426984d1000e4c0c304803d098e217a030c1950005000603980008017018400040058002002c0024019800a006400040658356000202dd39100010086010805a80c7067c002405d82ce000202bce2b000901562ef800480a73334002404f97ae0002026c7c70001012e3c78004809300143508000808f47a400040459d0a0002021ce89000100fe9208000807b491c002403b94ae001201cd19f000100de8d38000806b3e7c002403187960012017c411000900b6282800480570ca4000402986560002013c32d0001008e1bc8000803711e4002401788f6001200ac35d000100361be800080130dd400040038002006c0048003005d0026004800302b2005c08a800d0029005e000802100b6002422d802901f2000c00b80230496106c01f822d019a07840fa874d2119008e010800100b600ec01880cd052200da00bc15900020a0c0118043000633d2004c0010006008c06182830012010c67a4009806a000e00180c301ea005c011804317fd000e010800101f2033402d8009020e009c136822d08b613ec015804901a6000c027402b84ea45e46e18272804f008400080050012040408380f9019a016c011844b08f215ec22f8027200608ca013cb15155e2d34022802700de02e2004c005002e4a54004401780423c7c02d4009800a00ac0888023119e1ed400b800900b900ae066827101fa00ac2698015050e00142828ebb1be900560118015119d00ae0668023001a0054467884d09a2056409d802a802b000407c8095011e007499b87b5002a0092015c00508f215ec0154023800a033401684790af6008c69f402b80b22aba011c021005a016c0159003004500ae002802d002200ac23c80a2805b09b40ac8171000e013c0268bfe805700e40158159007200ac0668171050e00b201cc0cd02e2134426c802c806f108c002403589a20564015c0cd027600aa017c00508f2064c67a402b800a000423c82910af633ba011c27504d500861b08000803f0304230401180360002007d0ab0009003694a8004801311e45ff4001800a0034102800f03da00040eb806d0609000600f8005001e07b4006820508f614140048001000e149c397873117fe35fc76c8011099a24c4010819906663ccc25781128043001400684cd1262081423d8505000e149c39887250c1e490c0664011800a0034102847b001e07b42828010803f001400781ed001a081423d850509b200466fb8156801f001400682050012000401080b3073a4e640c480350b8e02a4836803d03ad0036002800d0b8e002400080210166131c498800f00b6134c5188ef51e3e) (ReplayFast.packedGroup 4 0x1a00cc01304d900560c9802d0a4e1ce437a805c8027000c017886125461cb40098ecd10cd004e0108003005e218495187330e8a014c0194003801a134c1438003002600544ab84d90092001a00ac2a30042004407880130186060c12180cd0af609c400d8047005225ac77a89230c763ac42cf8edb099a182401e895e80270044078801301863ee40c1933709f6005426c8109005a0044003801901ae02540168011019a04ec13f8df5036a171c00f8024802b00840168271019a4bc42cf8c8e8027006c00880f10025000e0018287119e005426688cc802b4a8c3988ed9005a006c0188035024e03342bd805707f212fc0288165060e49dc00a804080070a1c4678011099a233402588cb000603dc0668021005a09fc6fa92f10b8e167c0584023802a0662007c11300050036011802f001a2184031885c801b033400681710076003c39c86f500860a8a01dc19300223a7c4ab80550b9a00ec0e981f103e615ec2bc805f000e0cec552402380461364003803f0199008e0178861005a004400181131c821ce437a804d10aa008c02280cc809b00840268661005e2184008800302261df40c980150332181c0338daf0ba606ea033c021005a001c0b48235252d013601788610006118c4338ad7009900be00884d300c200840ac801b00ce)) (q (ReplayFast.packedGroup 3 0x3340e88004800f00044b580cd0012197c001802b04fe00044b58011009e01944378059001d0016001801704fe00ac02d40018022000c01080050002001c0138661019a2b3c2bc8d1b03b63b0c0d28c06800300846d78e5706da008c0008ef5001a008400180cd03261b54015801318e900360848021000636bc72b802300023bd48b68625056a0db41388249048e08f406686d500560034009c1d3002e016a006c10918ce2bbc64b8069183900060108005000604248b681a5010e0004121874d048e042c08d4005829a000e0108003001a0044426802f10c2004c007885d000a3bd4001802f10c2014c42a8019002a) (q (ReplayFast.packedGroup 2 0x5640004003800e001400180090016023431c80390ea61c9438786b71195002e12c80008013000412c80030002008401380090326002a004c005000623540a28193006d001e00880610001001600080210022000c0ac818d04b20074013808d00ee0014024895c800b000412c81590036011a000c0070002) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30416 : (runProg 6 (evenMask 217) (s30416,get4 s30416 0) p30416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h56 h64 h78 h84 h87 h93 h108 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30416 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4756 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,Z5642,Z1006,Z1006⟩,⟨(R u108 Z1877 108),(R Z7388 u16 16),(R u108 Z1877 108),(R u108 Z1877 108)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z239 65),(R Z4946 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1209 23),Z6794,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u56 Z2066 56),Z7543,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z393,(R (R Z5100 u14 14) u78 78),Z393,Z393⟩,⟨(R (R Z1410 u75 75) u123 123),Z6977,(R (R Z1410 u75 75) u123 123),(R (R Z1410 u75 75) u123 123)⟩,⟨Z2329,Z7683,Z2329,Z2329⟩,Z3654⟩,⟨⟨Z758,Z5210,Z758,Z758⟩,⟨Z1582,Z7236,Z1582,Z1582⟩,(R Z2675 u120 120),Z4056⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,Z5769,Z1102,Z1102⟩,⟨Z1955,Z7413,Z1955,Z1955⟩,Z2983⟩,⟨⟨Z296,Z4997,Z296,Z296⟩,⟨Z1254,Z6843,Z1254,Z1254⟩,⟨(R Z2099 u120 120),Z7585,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3337⟩,⟨⟨(R u65 Z440 65),(R (R Z5132 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,(R (R Z7033 u64 64) u128 128),Z1426,Z1426⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7768 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3719⟩,⟨⟨(R Z824 u78 78),Z5295,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z7297 u16 16),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u56 Z2745 56),(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4871,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z6719,Z1128,Z1128⟩,⟨Z1991,(R (R Z7443 u64 64) u128 128),Z1991,Z1991⟩,Z3061⟩,⟨⟨Z333,(R (R Z5060 u14 14) u78 78),Z333,Z333⟩,⟨Z1317,(R Z6885 u16 16),Z1317,Z1317⟩,⟨(R u43 Z2223 43),Z7623,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3437⟩,⟨⟨(R Z510 u78 78),(R (R Z5160 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1455,Z7125,Z1455,Z1455⟩,⟨(R u113 Z2514 113),Z7837,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3827⟩,⟨⟨Z908,(R Z5384 u84 84),Z908,Z908⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z7326 u16 16),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,(R Z2783 u120 120),(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4916 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u23 Z1160 23),(R Z6764 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R Z2048 u99 99) u111 111),(R (R Z7488 u64 64) u128 128),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5080 u14 14) u78 78) u84 84),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1354 u94 94),Z6938,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2300 45),Z7662,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3543⟩,⟨⟨(R u108 Z610 108),(R (R Z5180 u14 14) u78 78),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 (R u29 Z1523 29) 30),(R Z7183 u16 16),(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,(R u113 Z2553 113),Z3866⟩,⟨⟨Z990,Z5592,Z990,Z990⟩,⟨Z1781,(R Z7348 u16 16),Z1781,Z1781⟩,(R u56 Z2841 56),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4761 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1014,Z5652,Z1014,Z1014⟩,⟨Z1882,(R Z7392 u16 16),Z1882,Z1882⟩,Z2946⟩,⟨⟨(R Z268 u14 14),Z4954,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1215,(R (R Z6805 u64 64) u128 128),Z1215,Z1215⟩,⟨Z2076,Z7553,Z2076,Z2076⟩,(R Z3235 u64 64)⟩,⟨⟨Z397,(R (R Z5118 u14 14) u78 78),Z397,Z397⟩,⟨Z1414,(R (R Z6991 u64 64) u128 128),Z1414,Z1414⟩,⟨(R u45 Z2334 45),Z7695,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3671⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z5219,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z7246,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,(R (R Z2680 u84 84) u120 120),Z4076⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4798 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1106 30),Z5796,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1964,Z7419,Z1964,Z1964⟩,Z2990⟩,⟨⟨Z300,Z5014,Z300,Z300⟩,⟨Z1284,(R (R Z6862 u64 64) u128 128),Z1284,Z1284⟩,⟨Z2155,Z7594,Z2155,Z2155⟩,Z3380⟩,⟨⟨Z475,(R (R Z5137 u14 14) u78 78),Z475,Z475⟩,⟨Z1430,(R Z7056 u16 16),Z1430,Z1430⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7810,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3735⟩,⟨⟨(R Z829 u78 78),Z5311,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1627 30),(R Z7305 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u56 Z2750 56),(R (R Z4154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4891,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,(R Z6732 u16 16),Z1137,Z1137⟩,⟨Z1995,Z7451,Z1995,Z1995⟩,(R Z3076 u44 44)⟩,⟨⟨(R Z347 u87 87),(R (R Z5065 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1321,Z6913,Z1321,Z1321⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z7631 u64 64) u128 128),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3463⟩,⟨⟨(R u43 Z525 43),(R (R Z5165 u14 14) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1464 u84 84),Z7149,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u113 Z2518 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3831⟩,⟨⟨(R Z931 u84 84),(R Z5389 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1731,(R Z7330 u16 16),Z1731,Z1731⟩,(R u56 Z2795 56),Z4220⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4921 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u23 Z1167 23),(R Z6769 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u56 Z2052 56),Z7501,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u109 Z3145 109)⟩,⟨⟨Z381,(R (R (R Z5085 u14 14) u78 78) u84 84),Z381,Z381⟩,⟨(R Z1359 u94 94),Z6942,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2308 45),Z7668,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3578⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5185 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u30 Z1532 30),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u113 Z2557 113),Z3880⟩,⟨⟨Z994,Z5618,Z994,Z994⟩,⟨Z1844,(R Z7354 u16 16),Z1844,Z1844⟩,(R u56 Z2847 56),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4766 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5695,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u45 Z1892 45),Z7398,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2965⟩,⟨⟨Z277,Z4981,Z277,Z277⟩,⟨(R u56 Z1219 56),(R (R Z6817 u64 64) u128 128),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2082,Z7559,Z2082,Z2082⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z401,(R (R Z5122 u14 14) u78 78),Z401,Z401⟩,⟨Z1418,Z7018,Z1418,Z1418⟩,⟨(R u109 Z2357 109),(R (R Z7731 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3684⟩,⟨⟨Z810,Z5245,Z810,Z810⟩,⟨(R u23 Z1590 23),(R (R Z7271 u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2713 113),Z4104⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1112 30),Z5842,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1980,Z7427,Z1980,Z1980⟩,Z2995⟩,⟨⟨(R u23 Z310 23),Z5042,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1305 u93 93),(R (R Z6873 u64 64) u128 128),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2178 u44 44),(R (R Z7611 u64 64) u128 128),(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z3399⟩,⟨⟨Z488,(R (R Z5151 u14 14) u78 78),Z488,Z488⟩,⟨Z1440,Z7070,Z1440,Z1440⟩,⟨(R u113 Z2506 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5349 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1657,(R Z7310 u16 16),Z1657,Z1657⟩,Z2769,(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4906 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1145 u94 94),Z6737,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2018,Z7475,Z2018,Z2018⟩,Z3093⟩,⟨⟨(R Z352 u87 87),(R (R Z5070 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1335,(R Z6920 u16 16),Z1335,Z1335⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z7642 u64 64) u128 128),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3488⟩,⟨⟨Z579,(R (R Z5170 u14 14) u78 78),Z579,Z579⟩,⟨(R u30 (R u29 Z1471 29) 30),(R (R Z7162 u64 64) u128 128),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u49 Z2528 49),(R (R Z7851 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3854⟩,⟨⟨Z936,(R Z5407 u84 84),Z936,Z936⟩,⟨Z1756,(R Z7335 u16 16),Z1756,Z1756⟩,Z2827,Z4340⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4931,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,(R Z6775 u16 16),Z1201,Z1201⟩,⟨(R u56 Z2057 56),Z7509,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u30 Z3177 30)⟩,⟨⟨Z385,(R (R Z5090 u14 14) u78 78),Z385,Z385⟩,⟨Z1382,Z6959,Z1382,Z1382⟩,⟨(R u45 Z2312 45),Z7674,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3616⟩,⟨⟨Z724,(R (R Z5192 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 (R u23 Z1574 23) 29),Z7197,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,(R u113 Z2605 113),Z3884⟩,⟨⟨Z998,Z5623,Z998,Z998⟩,⟨Z1856,(R Z7360 u16 16),Z1856,Z1856⟩,(R u56 Z2856 56),Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4772,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5701,Z1095,Z1095⟩,⟨(R u109 Z1930 109),Z7406,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2973⟩,⟨⟨Z289,Z4988,Z289,Z289⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z6823,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2090,Z7570,Z2090,Z2090⟩,Z3317⟩,⟨⟨Z405,(R (R Z5128 u14 14) u78 78),Z405,Z405⟩,⟨Z1422,Z7027,Z1422,Z1422⟩,⟨(R u109 Z2363 109),(R (R Z7758 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3708⟩,⟨⟨Z820,Z5257,Z820,Z820⟩,⟨Z1605,(R Z7293 u16 16),Z1605,Z1605⟩,(R u113 Z2720 113),(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1122,Z5861,Z1122,Z1122⟩,⟨Z1986,Z7432,Z1986,Z1986⟩,(R u43 Z3005 43)⟩,⟨⟨Z322,Z5050,Z322,Z322⟩,⟨(R u30 Z1312 30),(R (R Z6877 u64 64) u128 128),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2201,Z7618,Z2201,Z2201⟩,Z3418⟩,⟨⟨(R Z506 u78 78),(R (R Z5156 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1446,Z7110,Z1446,Z1446⟩,⟨(R u113 Z2510 113),Z7833,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5360 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z7320 u16 16),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,Z2779,(R (R Z4177 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z4912 u14 14) u78 78),Z161,Z161⟩,⟨(R u23 Z1151 23),Z6746,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R (R Z2043 u99 99) u111 111),Z7481,(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,Z3105⟩,⟨⟨Z357,(R (R (R Z5075 u14 14) u78 78) u84 84),Z357,Z357⟩,⟨Z1343,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1343,Z1343⟩,⟨(R u108 (R u107 Z2278 107) 108),Z7649,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3512⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5175 u14 14) u78 78),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1484 29),(R Z7175 u16 16),(R u29 Z1484 29),(R u29 Z1484 29)⟩,(R u113 Z2549 113),Z3861⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5453,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1775,(R Z7340 u16 16),Z1775,Z1775⟩,(R (R Z2836 u87 87) u120 120),Z4600⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4939 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z6788,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u56 Z2061 56),Z7526,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z389,(R (R Z5095 u14 14) u78 78),Z389,Z389⟩,⟨Z1391,Z6967,Z1391,Z1391⟩,⟨(R u109 Z2325 109),Z7679,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3637⟩,⟨⟨(R Z749 u16 16),(R Z5203 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,Z7210,Z1578,Z1578⟩,(R u56 Z2646 56),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z1002,Z5635,Z1002,Z1002⟩,⟨(R Z1863 u44 44),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z1863 u44 44),(R Z1863 u44 44)⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4751 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4758 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1007,Z5644,Z1007,Z1007⟩,⟨(R u108 Z1878 108),(R Z7389 u16 16),(R u108 Z1878 108),(R u108 Z1878 108)⟩,(R u113 Z2928 113)⟩,⟨⟨Z244,(R Z4949 u84 84),Z244,Z244⟩,⟨(R u56 (R u23 Z1210 23) 56),Z6796,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2067,(R (R Z7545 u64 64) u128 128),Z2067,Z2067⟩,Z3211⟩,⟨⟨Z394,(R (R Z5101 u14 14) u78 78),Z394,Z394⟩,⟨(R (R Z1411 u75 75) u123 123),Z6978,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u45 Z2330 45),(R (R Z7684 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3656⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5213,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z7237 u64 64) u128 128),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,(R (R Z2676 u84 84) u120 120),(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4787 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1103 30),Z5774,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1956,Z7415,Z1956,Z1956⟩,Z2984⟩,⟨⟨(R Z297 u78 78),Z4999,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1255 29),Z6845,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2100 u120 120),(R (R Z7587 u64 64) u128 128),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3339⟩,⟨⟨(R u65 Z449 65),(R (R Z5133 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R (R Z7035 u64 64) u128 128),Z1427,Z1427⟩,⟨Z2435,Z7805,Z2435,Z2435⟩,Z3721⟩,⟨⟨(R Z825 u78 78),Z5298,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z7301 u16 16),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R u56 Z2746 56),(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,Z6727,Z1131,Z1131⟩,⟨Z1992,Z7448,Z1992,Z1992⟩,Z3067⟩,⟨⟨Z335,(R (R Z5061 u14 14) u78 78),Z335,Z335⟩,⟨(R u30 Z1318 30),Z6895,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2224 43),(R (R Z7626 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3439⟩,⟨⟨(R Z511 u78 78),(R (R Z5162 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1458,Z7133,Z1458,Z1458⟩,⟨(R u113 Z2515 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3828⟩,⟨⟨Z926,(R Z5385 u84 84),Z926,Z926⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7327 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2784 u120 120),(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨Z189,(R (R Z4918 u14 14) u78 78),Z189,Z189⟩,⟨(R u23 Z1161 23),(R Z6765 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2049,Z7489,Z2049,Z2049⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5081 u14 14) u78 78) u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1355 u94 94),Z6939,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2301 45),Z7664,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3553⟩,⟨⟨(R u108 Z611 108),(R (R Z5181 u14 14) u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u30 (R u29 Z1524 29) 30),(R Z7184 u16 16),(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,(R u113 Z2554 113),Z3873⟩,⟨⟨Z991,Z5593,Z991,Z991⟩,⟨Z1782,(R Z7350 u16 16),Z1782,Z1782⟩,(R u56 Z2843 56),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4762 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z5671,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u108 Z1883 108),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u108 Z1883 108),(R u108 Z1883 108)⟩,Z2958⟩,⟨⟨(R Z271 u14 14),Z4958,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u56 Z1216 56),Z6811,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2077,Z7554,Z2077,Z2077⟩,(R Z3236 u64 64)⟩,⟨⟨Z398,(R (R Z5119 u14 14) u78 78),Z398,Z398⟩,⟨Z1415,Z6997,Z1415,Z1415⟩,⟨(R u45 Z2335 45),(R (R Z7696 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3672⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z5221,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z7247 u64 64) u128 128),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,(R u49 Z2688 49),Z4084⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1109 30),Z5804,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1967,(R (R Z7422 u64 64) u128 128),Z1967,Z1967⟩,Z2991⟩,⟨⟨(R u23 Z306 23),Z5018,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1301 u93 93),Z6865,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2175,(R (R Z7596 u64 64) u128 128),Z2175,Z2175⟩,Z3382⟩,⟨⟨(R Z480 u14 14),(R (R Z5148 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1431,(R Z7058 u16 16),Z1431,Z1431⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7811 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5324 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1636 30),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u30 Z1636 30),(R u30 Z1636 30)⟩,Z2754,(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4901,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z6733,Z1140,Z1140⟩,⟨Z1996,(R (R Z7452 u64 64) u128 128),Z1996,Z1996⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R Z349 u87 87),(R (R Z5066 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1324 30),(R (R Z6916 u64 64) u128 128),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z7632 u64 64) u128 128),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3464⟩,⟨⟨(R u43 Z531 43),(R (R Z5166 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1465 u84 84),Z7150,(R Z1465 u84 84),(R Z1465 u84 84)⟩,⟨(R u113 Z2521 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3842⟩,⟨⟨(R Z932 u84 84),(R Z5396 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1742,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1742,Z1742⟩,(R u56 (R u23 Z2796 23) 56),(R Z4264 u84 84)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z4922,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u23 Z1168 23),(R Z6771 u16 16),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2054,Z7502,Z2054,Z2054⟩,(R Z3153 u93 93)⟩,⟨⟨Z382,(R (R (R Z5086 u14 14) u78 78) u84 84),Z382,Z382⟩,⟨Z1360,(R (R Z6945 u64 64) u128 128),Z1360,Z1360⟩,⟨(R u45 Z2309 45),Z7669,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3579⟩,⟨⟨(R u109 Z657 109),(R (R Z5186 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1537 30),Z7190,(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u113 Z2558 113),Z3881⟩,⟨⟨Z995,Z5619,Z995,Z995⟩,⟨Z1849,(R Z7357 u16 16),Z1849,Z1849⟩,(R u56 Z2850 56),(R Z4735 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4767 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1091 u87 87),Z5697,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1918 109),Z7399,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2968⟩,⟨⟨Z283,Z4982,Z283,Z283⟩,⟨(R u56 Z1220 56),Z6819,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2084,(R (R Z7560 u64 64) u128 128),Z2084,Z2084⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z402,(R (R Z5124 u14 14) u78 78),Z402,Z402⟩,⟨Z1419,(R (R Z7021 u64 64) u128 128),Z1419,Z1419⟩,⟨(R u109 Z2358 109),(R (R Z7747 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3686⟩,⟨⟨Z811,Z5248,Z811,Z811⟩,⟨Z1591,Z7284,Z1591,Z1591⟩,(R u113 Z2714 113),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4836,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1113 30),Z5846,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1981,Z7428,Z1981,Z1981⟩,Z2996⟩,⟨⟨(R u23 Z314 23),Z5044,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1306 u93 93),Z6874,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u108 Z2195 108),Z7612,(R u108 Z2195 108),(R u108 Z2195 108)⟩,Z3412⟩,⟨⟨Z495,(R (R Z5152 u14 14) u78 78),Z495,Z495⟩,⟨Z1442,(R (R Z7081 u64 64) u128 128),Z1442,Z1442⟩,⟨(R u113 Z2507 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,(R Z7315 u16 16),Z1659,Z1659⟩,Z2770,(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z4908 u14 14) u78 78),Z158,Z158⟩,⟨(R Z1146 u94 94),Z6738,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2020,(R (R Z7478 u64 64) u128 128),Z2020,Z2020⟩,(R u108 Z3094 108)⟩,⟨⟨Z353,(R (R Z5071 u14 14) u78 78),Z353,Z353⟩,⟨Z1337,(R Z6925 u16 16),Z1337,Z1337⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7646,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3491⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5171 u14 14) u78 78),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u30 (R u29 Z1472 29) 30),Z7163,(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u49 Z2529 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3858⟩,⟨⟨(R u23 Z941 23),(R Z5411 u84 84),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1768,(R Z7337 u16 16),Z1768,Z1768⟩,Z2830,Z4448⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4932,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1202 23),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2058,Z7510,Z2058,Z2058⟩,(R Z3179 u64 64)⟩,⟨⟨Z386,(R (R Z5092 u14 14) u78 78),Z386,Z386⟩,⟨Z1383,Z6963,Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z7675,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3618⟩,⟨⟨(R Z746 u16 16),(R Z5196 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1575 29),Z7200,(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u113 Z2614 113),Z3885⟩,⟨⟨Z999,Z5629,Z999,Z999⟩,⟨(R Z1858 u44 44),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z1858 u44 44),(R Z1858 u44 44)⟩,(R u56 Z2859 56),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1097 30),Z5706,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u109 Z1931 109),Z7408,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2976⟩,⟨⟨Z292,Z4989,Z292,Z292⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z6824,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2093,Z7573,Z2093,Z2093⟩,Z3323⟩,⟨⟨Z406,(R (R Z5129 u14 14) u78 78),Z406,Z406⟩,⟨Z1423,Z7028,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7762 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3712⟩,⟨⟨Z821,Z5276,Z821,Z821⟩,⟨Z1608,(R Z7294 u16 16),Z1608,Z1608⟩,(R u113 Z2725 113),(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1124,Z1124⟩,⟨Z1988,(R (R Z7433 u64 64) u128 128),Z1988,Z1988⟩,(R u43 Z3009 43)⟩,⟨⟨Z328,Z5054,Z328,Z328⟩,⟨(R u30 Z1313 30),(R (R Z6880 u64 64) u128 128),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2206 u105 105),Z7619,(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3432⟩,⟨⟨(R Z507 u78 78),(R (R Z5157 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1449,Z7113,Z1449,Z1449⟩,⟨(R u113 Z2511 113),Z7834,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3817⟩,⟨⟨Z883,(R Z5361 u84 84),Z883,Z883⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z7321 u16 16),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,Z2780,(R (R Z4178 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z4913 u14 14) u78 78),Z178,Z178⟩,⟨(R u23 Z1154 23),Z6754,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R (R Z2044 u99 99) u111 111),(R (R Z7482 u64 64) u128 128),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,(R u45 Z3108 45)⟩,⟨⟨Z359,(R (R (R Z5076 u14 14) u78 78) u84 84),Z359,Z359⟩,⟨Z1347,Z6933,Z1347,Z1347⟩,⟨(R u108 Z2294 108),(R (R Z7651 u64 64) u128 128),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3515⟩,⟨⟨(R u108 Z604 108),(R (R Z5176 u14 14) u78 78),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u29 Z1492 29),(R Z7177 u16 16),(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u113 Z2550 113),Z3862⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z5478,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1778,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1778,Z1778⟩,(R (R Z2837 u87 87) u120 120),Z4604⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4940 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1206 23),Z6789,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u56 Z2063 56),Z7528,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z390,(R (R Z5096 u14 14) u78 78),Z390,Z390⟩,⟨Z1397,(R (R Z6970 u64 64) u128 128),Z1397,Z1397⟩,⟨(R u109 Z2326 109),Z7680,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3639⟩,⟨⟨Z750,(R Z5205 u84 84),Z750,Z750⟩,⟨Z1579,(R (R Z7226 u64 64) u128 128),Z1579,Z1579⟩,(R u56 Z2647 56),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z1003,Z5636,Z1003,Z1003⟩,⟨(R u108 Z1874 108),(R Z7384 u16 16),(R u108 Z1874 108),(R u108 Z1874 108)⟩,(R (R u56 Z2865 56) u64 64),(R (R (R Z4752 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4759 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1008,Z5650,Z1008,Z1008⟩,⟨Z1879,(R Z7390 u16 16),Z1879,Z1879⟩,(R u113 Z2937 113)⟩,⟨⟨Z247,(R Z4950 u84 84),Z247,Z247⟩,⟨(R u56 (R u23 Z1211 23) 56),Z6801,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u56 Z2068 56),(R (R Z7551 u64 64) u128 128),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z3232 u64 64)⟩,⟨⟨Z395,(R (R Z5115 u14 14) u78 78),Z395,Z395⟩,⟨(R (R Z1412 u75 75) u123 123),Z6980,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨(R u45 Z2331 45),(R (R Z7686 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3658⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5214,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u29 Z1584 29),Z7238,(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R (R Z2677 u84 84) u120 120),Z4064⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4793 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1104 30),Z5789,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1959,Z7417,Z1959,Z1959⟩,Z2985⟩,⟨⟨(R Z298 u78 78),Z5001,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1278,(R (R Z6847 u64 64) u128 128),Z1278,Z1278⟩,⟨(R Z2101 u120 120),Z7592,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3372⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R (R Z5135 u14 14) u78 78),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨Z1428,(R (R Z7036 u64 64) u128 128),Z1428,Z1428⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7807 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3722⟩,⟨⟨(R Z826 u78 78),Z5300,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1625,(R Z7302 u16 16),Z1625,Z1625⟩,(R u56 Z2748 56),(R (R Z4150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1133,(R (R Z6730 u64 64) u128 128),Z1133,Z1133⟩,⟨Z1993,Z7449,Z1993,Z1993⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z341,(R (R Z5063 u14 14) u78 78),Z341,Z341⟩,⟨(R u30 Z1319 30),(R Z6901 u16 16),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R (R u43 Z2225 43) u44 44),Z7628,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,Z3460⟩,⟨⟨(R u43 Z519 43),(R (R Z5163 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1460 u84 84),Z7134,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2516 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3829⟩,⟨⟨Z927,(R Z5387 u84 84),Z927,Z927⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7328 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2786 u120 120),(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4919 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u23 Z1163 23),(R Z6766 u16 16),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2050,Z7498,Z2050,Z2050⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5082 u14 14) u78 78) u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1356 u94 94),Z6940,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z7666 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3572⟩,⟨⟨(R Z612 u75 75),(R (R Z5182 u14 14) u78 78),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u30 (R u29 Z1526 29) 30),(R Z7185 u16 16),(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,(R u113 Z2555 113),Z3874⟩,⟨⟨Z992,Z5595,Z992,Z992⟩,⟨(R u43 Z1789 43),(R Z7351 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2844 56),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4763 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1078,Z5675,Z1078,Z1078⟩,⟨(R Z1886 u99 99),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z1886 u99 99),(R Z1886 u99 99)⟩,Z2959⟩,⟨⟨(R Z273 u14 14),Z4959,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u56 Z1217 56),Z6812,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2079,(R (R Z7556 u64 64) u128 128),Z2079,Z2079⟩,Z3237⟩,⟨⟨Z399,(R (R Z5120 u14 14) u78 78),Z399,Z399⟩,⟨Z1416,(R (R Z7000 u64 64) u128 128),Z1416,Z1416⟩,⟨(R u45 Z2337 45),(R (R Z7711 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3680⟩,⟨⟨Z808,Z5241,Z808,Z808⟩,⟨(R u29 Z1588 29),Z7255,(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2708 113),Z4088⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1110 30),Z5806,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1975,Z7423,Z1975,Z1975⟩,Z2993⟩,⟨⟨(R u23 Z308 23),Z5023,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1302 u93 93),(R (R Z6868 u64 64) u128 128),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R Z2176 u44 44),Z7607,(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z3392⟩,⟨⟨(R Z481 u14 14),(R (R Z5149 u14 14) u78 78),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1432,(R Z7065 u16 16),Z1432,Z1432⟩,⟨(R u108 Z2479 108),(R (R Z7816 u64 64) u128 128),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5342 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7307 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2759,(R (R Z4160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4904 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u94 94),Z6734,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2012,(R (R Z7467 u64 64) u128 128),Z2012,Z2012⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R Z350 u87 87),(R (R Z5067 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1325 30),(R Z6917 u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7638,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3465⟩,⟨⟨Z565,(R (R Z5167 u14 14) u78 78),Z565,Z565⟩,⟨(R u30 (R u29 Z1467 29) 30),Z7158,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨Z2522,(R (R Z7848 u64 64) u128 128),Z2522,Z2522⟩,Z3847⟩,⟨⟨(R Z933 u84 84),(R Z5403 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1754,(R Z7332 u16 16),Z1754,Z1754⟩,(R u56 (R u23 Z2797 23) 56),(R Z4268 u84 84)⟩⟩,⟨⟨⟨Z194,Z4924,Z194,Z194⟩,⟨(R u23 Z1172 23),(R Z6773 u16 16),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u56 Z2055 56),Z7504,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3158⟩,⟨⟨Z383,(R (R (R Z5087 u14 14) u78 78) u84 84),Z383,Z383⟩,⟨Z1362,Z6953,Z1362,Z1362⟩,⟨(R u45 Z2310 45),(R (R Z7672 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3591⟩,⟨⟨(R u109 Z659 109),(R (R Z5190 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,Z7191,Z1572,Z1572⟩,(R u49 Z2579 49),Z3882⟩,⟨⟨Z996,Z5620,Z996,Z996⟩,⟨Z1850,(R Z7358 u16 16),Z1850,Z1850⟩,(R u56 Z2852 56),Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4768 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1093 u93 93),Z5699,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1924 109),Z7401,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2971⟩,⟨⟨Z285,Z4985,Z285,Z285⟩,⟨(R u56 Z1221 56),Z6821,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2086,(R (R Z7565 u64 64) u128 128),Z2086,Z2086⟩,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z403,(R (R Z5125 u14 14) u78 78),Z403,Z403⟩,⟨Z1420,Z7022,Z1420,Z1420⟩,⟨(R u109 Z2360 109),Z7755,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3688⟩,⟨⟨Z812,Z5252,Z812,Z812⟩,⟨(R u23 Z1592 23),Z7285,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2718 113),(R (R (R Z4126 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5854,Z1114,Z1114⟩,⟨Z1982,Z7429,Z1982,Z1982⟩,Z2998⟩,⟨⟨(R u23 Z317 23),Z5045,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1307,Z6875,Z1307,Z1307⟩,⟨(R u108 Z2196 108),Z7613,(R u108 Z2196 108),(R u108 Z2196 108)⟩,Z3415⟩,⟨⟨Z499,(R (R Z5154 u14 14) u78 78),Z499,Z499⟩,⟨Z1443,Z7092,Z1443,Z1443⟩,⟨(R u113 Z2508 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5357 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1668,(R Z7317 u16 16),Z1668,Z1668⟩,Z2777,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z4909 u14 14) u78 78),Z159,Z159⟩,⟨(R Z1147 u94 94),Z6741,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2021,Z7479,Z2021,Z2021⟩,(R u108 Z3098 108)⟩,⟨⟨Z354,(R (R Z5072 u14 14) u78 78),Z354,Z354⟩,⟨Z1341,(R Z6927 u16 16),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7647,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3498⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5172 u14 14) u78 78),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z7164,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,(R u49 Z2530 49),Z3859⟩,⟨⟨Z960,(R Z5415 u84 84),Z960,Z960⟩,⟨Z1769,(R Z7338 u16 16),Z1769,Z1769⟩,(R Z2834 u120 120),Z4584⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4934,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1203 23),Z6779,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u56 Z2059 56),(R (R Z7511 u64 64) u128 128),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3189⟩,⟨⟨Z387,(R (R Z5093 u14 14) u78 78),Z387,Z387⟩,⟨Z1385,Z6965,Z1385,Z1385⟩,⟨(R u109 Z2316 109),(R (R Z7677 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3619⟩,⟨⟨(R Z747 u16 16),(R Z5199 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1576 29),(R (R Z7201 u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,Z2628,Z3886⟩,⟨⟨Z1000,Z5632,Z1000,Z1000⟩,⟨(R Z1859 u44 44),(R Z7374 u16 16),(R Z1859 u44 44),(R Z1859 u44 44)⟩,(R (R u56 Z2861 56) u64 64),Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4779,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,Z5754,Z1098,Z1098⟩,⟨Z1939,(R (R Z7410 u64 64) u128 128),Z1939,Z1939⟩,Z2978⟩,⟨⟨(R Z294 u78 78),Z4992,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1251 u87 87) u120 120),Z6825,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2096 u120 120),Z7574,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3326⟩,⟨⟨(R u1 Z414 1),(R (R Z5130 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,(R (R Z7030 u64 64) u128 128),Z1424,Z1424⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7763,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3715⟩,⟨⟨Z822,Z5282,Z822,Z822⟩,⟨Z1617,(R Z7295 u16 16),Z1617,Z1617⟩,(R u113 Z2726 113),(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4869,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,(R (R Z6685 u64 64) u128 128),Z1125,Z1125⟩,⟨Z1989,Z7434,Z1989,Z1989⟩,(R u43 Z3018 43)⟩,⟨⟨Z330,(R (R (R Z5057 u14 14) u78 78) u84 84),Z330,Z330⟩,⟨(R u30 Z1314 30),(R (R Z6882 u64 64) u128 128),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2221 43),Z7620,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3433⟩,⟨⟨(R Z508 u78 78),(R (R Z5158 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1451,Z7115,Z1451,Z1451⟩,⟨(R u113 Z2512 113),Z7835,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3823⟩,⟨⟨Z894,(R Z5362 u84 84),Z894,Z894⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z7322 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R Z2781 u120 120),(R (R Z4179 u14 14) u78 78)⟩⟩,⟨⟨⟨Z180,(R (R Z4914 u14 14) u78 78),Z180,Z180⟩,⟨(R u23 Z1155 23),Z6759,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2046 u111 111),(R (R Z7485 u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z365,(R (R (R Z5078 u14 14) u78 78) u84 84),Z365,Z365⟩,⟨Z1348,Z6934,Z1348,Z1348⟩,⟨(R u45 Z2298 45),Z7660,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3536⟩,⟨⟨Z605,(R (R Z5177 u14 14) u78 78),Z605,Z605⟩,⟨(R u30 (R u29 Z1520 29) 30),(R Z7178 u16 16),(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,(R u113 Z2551 113),Z3863⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5491,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1779,(R Z7343 u16 16),Z1779,Z1779⟩,(R (R Z2838 u87 87) u120 120),Z4620⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4942 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1207 23),Z6790,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2064,(R (R Z7530 u64 64) u128 128),Z2064,Z2064⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z391,(R (R Z5097 u14 14) u78 78),Z391,Z391⟩,⟨(R Z1407 u75 75),Z6975,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u109 Z2327 109),(R (R Z7681 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3652⟩,⟨⟨Z752,(R Z5206 u84 84),Z752,Z752⟩,⟨(R u23 Z1580 23),Z7233,(R u23 Z1580 23),(R u23 Z1580 23)⟩,Z2648,(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z1004,Z5638,Z1004,Z1004⟩,⟨Z1875,(R Z7385 u16 16),Z1875,Z1875⟩,(R (R u56 Z2866 56) u64 64),(R (R Z4753 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4760 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,Z5651,Z1009,Z1009⟩,⟨(R u108 Z1880 108),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u108 Z1880 108),(R u108 Z1880 108)⟩,(R (R Z2942 u105 105) u123 123)⟩,⟨⟨Z263,(R Z4951 u84 84),Z263,Z263⟩,⟨(R u56 Z1214 56),Z6803,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2069 56),Z7552,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R Z3234 u64 64)⟩,⟨⟨Z396,(R (R Z5117 u14 14) u78 78),Z396,Z396⟩,⟨Z1413,(R (R Z6981 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u45 Z2332 45),(R (R Z7687 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3660⟩,⟨⟨(R Z774 u111 111),Z5215,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u29 Z1585 29),Z7240,(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R (R Z2679 u84 84) u120 120),Z4072⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4796 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5791,Z1105,Z1105⟩,⟨Z1962,Z7418,Z1962,Z1962⟩,Z2987⟩,⟨⟨(R Z299 u78 78),Z5013,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1283,Z6858,Z1283,Z1283⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7593,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3375⟩,⟨⟨Z459,(R (R Z5136 u14 14) u78 78),Z459,Z459⟩,⟨Z1429,Z7049,Z1429,Z1429⟩,⟨(R (R Z2457 u16 16) u44 44),Z7809,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3733⟩,⟨⟨(R Z827 u78 78),Z5302,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1626 30),(R Z7303 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u56 Z2749 56),(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1134,Z6731,Z1134,Z1134⟩,⟨Z1994,Z7450,Z1994,Z1994⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z344,(R (R Z5064 u14 14) u78 78),Z344,Z344⟩,⟨(R u30 Z1320 30),Z6905,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z7629 u64 64) u128 128),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3462⟩,⟨⟨(R u43 Z522 43),(R (R Z5164 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1463 u84 84),(R (R Z7136 u64 64) u128 128),(R Z1463 u84 84),(R Z1463 u84 84)⟩,⟨(R u113 Z2517 113),Z7843,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3830⟩,⟨⟨(R Z930 u84 84),(R Z5388 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7329 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2787,Z4196⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4920 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u23 Z1164 23),(R Z6767 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2051,(R (R Z7500 u64 64) u128 128),Z2051,Z2051⟩,(R u109 Z3143 109)⟩,⟨⟨Z380,(R (R (R Z5083 u14 14) u78 78) u84 84),Z380,Z380⟩,⟨(R Z1358 u94 94),Z6941,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2307 45),Z7667,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3575⟩,⟨⟨Z618,(R (R Z5184 u14 14) u78 78),Z618,Z618⟩,⟨(R u30 (R u29 Z1528 29) 30),(R Z7186 u16 16),(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,(R u113 Z2556 113),Z3875⟩,⟨⟨Z993,Z5614,Z993,Z993⟩,⟨Z1837,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1837,Z1837⟩,(R u56 Z2846 56),(R (R Z4733 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4765 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5693,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1890,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1890,Z1890⟩,Z2962⟩,⟨⟨Z276,Z4965,Z276,Z276⟩,⟨Z1218,Z6813,Z1218,Z1218⟩,⟨Z2080,Z7558,Z2080,Z2080⟩,Z3252⟩,⟨⟨Z400,(R (R Z5121 u14 14) u78 78),Z400,Z400⟩,⟨Z1417,(R (R Z7015 u64 64) u128 128),Z1417,Z1417⟩,⟨(R u109 Z2356 109),(R (R Z7726 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3683⟩,⟨⟨Z809,Z5244,Z809,Z809⟩,⟨(R u23 Z1589 23),(R (R Z7256 u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2712 113),Z4100⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4812,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,Z5814,Z1111,Z1111⟩,⟨Z1979,Z7424,Z1979,Z1979⟩,Z2994⟩,⟨⟨Z309,Z5026,Z309,Z309⟩,⟨Z1304,Z6869,Z1304,Z1304⟩,⟨(R Z2177 u44 44),Z7609,(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z3395⟩,⟨⟨(R Z484 u14 14),(R (R Z5150 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1433,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1433,Z1433⟩,⟨(R (R Z2485 u111 111) u128 128),(R (R Z7817 u64 64) u128 128),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5343 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1656,(R Z7308 u16 16),Z1656,Z1656⟩,Z2768,(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R (R (R Z4905 u14 14) u78 78) u84 84),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨(R Z1143 u94 94),Z6735,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2017,Z7474,Z2017,Z2017⟩,(R u108 Z3092 108)⟩,⟨⟨(R Z351 u87 87),(R (R Z5068 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1326 30),(R Z6919 u16 16),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7640,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3467⟩,⟨⟨Z573,(R (R Z5169 u14 14) u78 78),Z573,Z573⟩,⟨(R u30 (R u29 Z1468 29) 30),Z7160,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u49 Z2524 49),(R (R Z7850 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3848⟩,⟨⟨Z934,(R Z5405 u84 84),Z934,Z934⟩,⟨Z1755,(R Z7333 u16 16),Z1755,Z1755⟩,(R u23 Z2807 23),(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4928,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1173 23),(R Z6774 u16 16),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2056,Z7507,Z2056,Z2056⟩,(R u30 Z3176 30)⟩,⟨⟨Z384,(R (R Z5089 u14 14) u78 78),Z384,Z384⟩,⟨Z1381,(R (R Z6958 u64 64) u128 128),Z1381,Z1381⟩,⟨(R u45 Z2311 45),Z7673,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3614⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5191 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1573 29),Z7192,(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u113 Z2602 113),Z3883⟩,⟨⟨Z997,Z5622,Z997,Z997⟩,⟨Z1853,(R Z7359 u16 16),Z1853,Z1853⟩,(R u56 Z2853 56),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5700,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1925 109),Z7405,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2972⟩,⟨⟨Z286,Z4986,Z286,Z286⟩,⟨Z1241,Z6822,Z1241,Z1241⟩,⟨Z2088,(R (R Z7566 u64 64) u128 128),Z2088,Z2088⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z404,(R (R Z5126 u14 14) u78 78),Z404,Z404⟩,⟨Z1421,(R (R Z7026 u64 64) u128 128),Z1421,Z1421⟩,⟨(R u109 Z2361 109),Z7756,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3707⟩,⟨⟨Z813,Z5253,Z813,Z813⟩,⟨Z1604,(R (R Z7291 u64 64) u128 128),Z1604,Z1604⟩,(R u113 Z2719 113),(R (R (R Z4128 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1115 30),Z5856,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1985,Z7430,Z1985,Z1985⟩,(R u43 Z3002 43)⟩,⟨⟨(R u23 Z320 23),Z5046,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1308 30),Z6876,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2199,(R (R Z7617 u64 64) u128 128),Z2199,Z2199⟩,Z3417⟩,⟨⟨Z505,(R (R Z5155 u14 14) u78 78),Z505,Z505⟩,⟨Z1445,Z7104,Z1445,Z1445⟩,⟨(R u113 Z2509 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1672 u94 94),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z1672 u94 94),(R Z1672 u94 94)⟩,Z2778,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z4911 u14 14) u78 78),Z160,Z160⟩,⟨(R u23 Z1149 23),Z6742,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2032,Z7480,Z2032,Z2032⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z356,(R (R (R Z5073 u14 14) u78 78) u84 84),Z356,Z356⟩,⟨Z1342,(R Z6930 u16 16),Z1342,Z1342⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7648,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3510⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5173 u14 14) u78 78),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1477 29),(R (R Z7166 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2531 49),Z3860⟩,⟨⟨Z982,Z5447,Z982,Z982⟩,⟨Z1770,(R Z7339 u16 16),Z1770,Z1770⟩,(R (R Z2835 u87 87) u120 120),Z4592⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4936,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1204 23),Z6781,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2060,Z7514,Z2060,Z2060⟩,(R Z3205 u128 128)⟩,⟨⟨Z388,(R (R Z5094 u14 14) u78 78),Z388,Z388⟩,⟨Z1387,Z6966,Z1387,Z1387⟩,⟨(R u109 Z2317 109),Z7678,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3620⟩,⟨⟨(R Z748 u16 16),(R Z5200 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1577 23),Z7203,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u56 Z2645 56),Z3974⟩,⟨⟨Z1001,Z5633,Z1001,Z1001⟩,⟨(R Z1862 u44 44),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z1862 u44 44),(R Z1862 u44 44)⟩,(R (R u56 Z2862 56) u64 64),Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4781,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1100 30),Z5756,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1943,Z7411,Z1943,Z1943⟩,Z2979⟩,⟨⟨(R Z295 u78 78),Z4996,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z6828 u64 64) u128 128),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R Z2098 u120 120),(R (R Z7577 u64 64) u128 128),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3328⟩,⟨⟨(R u65 Z437 65),(R (R Z5131 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1425,Z7032,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7765 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3716⟩,⟨⟨Z823,Z5284,Z823,Z823⟩,⟨(R Z1621 u93 93),(R Z7296 u16 16),(R Z1621 u93 93),(R Z1621 u93 93)⟩,Z2734,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4870,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R Z6715 u16 16),Z1127,Z1127⟩,⟨Z1990,Z7442,Z1990,Z1990⟩,Z3052⟩,⟨⟨Z331,(R (R Z5058 u14 14) u78 78),Z331,Z331⟩,⟨Z1316,(R (R Z6883 u64 64) u128 128),Z1316,Z1316⟩,⟨(R u43 Z2222 43),(R (R Z7622 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3434⟩,⟨⟨Z509,(R (R Z5159 u14 14) u78 78),Z509,Z509⟩,⟨Z1452,(R (R Z7117 u64 64) u128 128),Z1452,Z1452⟩,⟨(R u113 Z2513 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3826⟩,⟨⟨Z904,(R Z5379 u84 84),Z904,Z904⟩,⟨(R Z1676 u128 128),(R Z7325 u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,(R Z2782 u120 120),(R (R Z4180 u14 14) u78 78)⟩⟩,⟨⟨⟨Z185,(R (R Z4915 u14 14) u78 78),Z185,Z185⟩,⟨(R u23 Z1158 23),(R (R Z6763 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R (R Z2047 u99 99) u111 111),(R (R Z7487 u64 64) u128 128),(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z372,(R (R (R Z5079 u14 14) u78 78) u84 84),Z372,Z372⟩,⟨Z1353,Z6936,Z1353,Z1353⟩,⟨(R u45 Z2299 45),Z7661,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3540⟩,⟨⟨Z608,(R (R Z5178 u14 14) u78 78),Z608,Z608⟩,⟨(R u30 (R u29 Z1521 29) 30),(R Z7180 u16 16),(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,(R u113 Z2552 113),Z3864⟩,⟨⟨(R Z988 u87 87),Z5507,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1780,(R Z7345 u16 16),Z1780,Z1780⟩,(R Z2839 u87 87),Z4648⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4943 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z6792 u64 64) u128 128),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2065 56),Z7541,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R Z3209 u94 94)⟩,⟨⟨Z392,(R (R Z5099 u14 14) u78 78),Z392,Z392⟩,⟨(R (R Z1409 u75 75) u123 123),Z6976,(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7682,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3653⟩,⟨⟨Z753,(R Z5207 u84 84),Z753,Z753⟩,⟨(R u23 Z1581 23),Z7234,(R u23 Z1581 23),(R u23 Z1581 23)⟩,Z2662,(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z1005,Z5640,Z1005,Z1005⟩,⟨Z1876,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1876,Z1876⟩,(R u49 Z2902 49),(R (R Z4755 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30416 ok30416)
