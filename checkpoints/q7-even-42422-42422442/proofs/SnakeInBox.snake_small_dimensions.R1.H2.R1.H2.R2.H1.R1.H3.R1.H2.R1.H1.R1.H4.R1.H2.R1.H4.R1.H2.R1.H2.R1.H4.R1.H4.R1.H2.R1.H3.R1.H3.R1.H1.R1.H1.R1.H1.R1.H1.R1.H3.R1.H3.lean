import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s18286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1071934784022183950) (lf 57349) (lf 57349)) (lf 35738356211743) (lf 8523735119) (lf 918844288233209928)) (node (node (lf 81604190059559036492267526) (lf 1153055656032239652) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 127556839309448) (lf 140754200461544) (lf 11678351406)) (node (node (lf 57727112241189) (lf 17181802604) (lf 57727112241189) (lf 57727112241189)) (lf 114912656949392) (lf 3211535) (lf 139651399532616)) (node (lf 33538661834773) (lf 1990891) (lf 3375481) (lf 139646432919606))) (node (node (node (lf 11074183301) (lf 6936777493816350752788) (lf 11074183301) (lf 11074183301)) (lf 12886466734) (lf 7449976937) (lf 92368640737296)) (node (node (lf 79724190736521) (lf 17181261866) (lf 79724190736521) (lf 79724190736521)) (lf 130305886871749) (lf 2072701) (lf 105564793733166)) (node (node (lf 127554691563656) (lf 9002866889763781591090) (lf 127554691563656) (lf 127554691563656)) (lf 12618104422856315781190) (lf 3424567) (lf 17046683744)) (node (lf 93091568025198314593337364) (lf 15369543845) (lf 3383707) (lf 9150539935839179931724))) (node (node (node (lf 1006739467) (lf 91270471270436) (lf 1006739467) (lf 1006739467)) (lf 1663171) (lf 68727597867061) (lf 864770297587548176)) (node (node (lf 1212552) (lf 15570108472) (lf 1212552) (lf 1212552)) (lf 61028197523471) (lf 139104664395965) (lf 139650057355316)) (node (node (lf 1062952877763674276) (lf 7674701321951836094524) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 104576584825608356753915930) (lf 3391821) (lf 1116991671687872542)) (node (lf 31339772813353) (lf 136904835899593) (lf 13087801408) (lf 6936723444023752441864))) (node (node (node (lf 1207006482449645572) (lf 1153019372147982372) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 5302181895) (lf 9298276040563618513108) (lf 786462)) (node (node (lf 99517413499013) (lf 129755123646526) (lf 99517413499013) (lf 99517413499013)) (lf 5436465225) (lf 140754603163886) (lf 16643981370)) (node (node (lf 855780147877691534) (lf 1153055660998295662) (lf 855780147877691534) (lf 855780147877691534)) (lf 16980353237) (lf 3490139) (lf 92365419626536)) (node (lf 68723839311931) (lf 15772246187) (lf 138551552344094) (lf 78074720927756)))) (node (node (node (node (lf 1597579) (lf 7010501419716539875348) (lf 1597579) (lf 1597579)) (lf 69823350956063) (lf 140203773485263) (lf 1144024269602144328)) (node (node (lf 113811198697611) (lf 114360350015526) (lf 113811198697611) (lf 113811198697611)) (lf 5302231115) (lf 17181909224) (lf 12886310976)) (node (node (lf 31338833158153) (lf 855781789896474674) (lf 31338833158153) (lf 31338833158153)) (lf 102762974726248130400632900) (lf 3473695) (lf 136353133035596)) (node (lf 64324987412501) (lf 7315726437) (lf 3473785) (lf 136347495694390))) (node (node (node (lf 2617319431) (lf 846758097833099284) (lf 2617319431) (lf 2617319431)) (lf 1581121) (lf 1657385143260479568) (lf 9664118800)) (node (node (lf 936828446616682632) (lf 103366038880306) (lf 936828446616682632) (lf 936828446616682632)) (lf 130306960662733) (lf 14020088513050675347516) (lf 138550143057966)) (node (node (lf 129204227498123) (lf 1153055656971763762) (lf 129204227498123) (lf 129204227498123)) (lf 6510288969) (lf 3391803) (lf 92365419511838)) (node (lf 134702322573461) (lf 16040911015) (lf 3506559) (lf 140746615840776))) (node (node (node (lf 11476770955) (lf 11006312484) (lf 11476770955) (lf 11476770955)) (lf 97926681115943859833552900) (lf 136905641320661) (lf 7527172381168909221904)) (node (node (lf 10551960982613777399822) (lf 2097208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100949364644900102929432590) (lf 9335178535360133824700) (lf 13690830902)) (node (node (lf 1433647) (lf 8781532987974186729532) (lf 1433647) (lf 1433647)) (lf 2056395) (lf 3457359) (lf 113254932594718)) (node (lf 66524279136297) (lf 1117020816129425608) (lf 14228676692) (lf 104462731952136))) (node (node (node (lf 112711552835723) (lf 1044925280483213348) (lf 112711552835723) (lf 112711552835723)) (lf 57729259970569) (lf 9298262528114529304756) (lf 11544100904)) (node (node (lf 1368103) (lf 114362363281476) (lf 1368103) (lf 1368103)) (lf 5436448841) (lf 141304359002361) (lf 112163071557696)) (node (lf 1071961176664227982) (lf 778319) (lf 3473761) (lf 95661404373038)) (node (lf 139101174472885) (lf 8389501005) (lf 13087637600) (lf 9395699724)))) (node (node (node (node (lf 4630683653) (lf 97866467393556) (lf 4630683653) (lf 4630683653)) (lf 34638576082975) (lf 140203773452463) (lf 1117004870861127756)) (node (node (lf 9346855575561) (lf 846767993437749286) (lf 9346855575561) (lf 9346855575561)) (lf 15772278987) (lf 8523833459) (lf 14228488276)) (node (node (lf 128104447402149) (lf 1071954575231483954) (lf 128104447402149) (lf 128104447402149)) (lf 134155184283844) (lf 3359023) (lf 136353267253326)) (node (lf 31339638464533) (lf 16443580645) (lf 3375485) (lf 7822320312737077985344))) (node (node (node (lf 9740205152083120300036) (lf 1098959680723943444) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1441187619047702584) (lf 7852679219) (lf 112159850332176)) (node (node (lf 114358941221000) (lf 129754318340146) (lf 114358941221000) (lf 114358941221000)) (lf 130305886822541) (lf 141304224768245) (lf 105565196386356)) (node (node (lf 103915460059301) (lf 1098981670956531768) (lf 103915460059301) (lf 103915460059301)) (lf 761931) (lf 3408193) (lf 95661404307486)) (node (lf 846776247694688404) (lf 8121032805) (lf 548894) (lf 76974940848136))) (node (node (node (lf 13624270987) (lf 17181212708) (lf 13624270987) (lf 13624270987)) (lf 117111478853765) (lf 139104933028069) (lf 12080021534)) (node (node (lf 6510092305) (lf 127555966140476) (lf 6510092305) (lf 6510092305)) (lf 1071971074416656526) (lf 14093884496544902398014) (lf 16643981366)) (node (node (lf 96218744414351) (lf 9003083068043453907004) (lf 96218744414351) (lf 96218744414351)) (lf 1810525) (lf 3424597) (lf 105557411708958)) (node (lf 66524816023593) (lf 1117020815994978472) (lf 16644595832) (lf 846751500763332616))) (node (node (node (lf 774698310208405636) (lf 140748494667812) (lf 774698310208405636) (lf 774698310208405636)) (lf 99135754527527676485877768) (lf 8523800631) (lf 105564391079976)) (node (node (lf 127005338443943) (lf 129756331606096) (lf 127005338443943) (lf 127005338443943)) (lf 5436416017) (lf 141304291885304) (lf 136352327729216)) (node (lf 16241819827) (lf 106994141370981130044981282) (lf 3195235) (lf 1116988373153038382)) (node (lf 138551351550124) (lf 139104127590605) (lf 107214061436974) (lf 801717703244398604)))) (node (node (node (node (lf 13221568645) (lf 129752305074196) (lf 13221568645) (lf 13221568645)) (lf 69823216672815) (lf 1144045712696983726) (lf 138551552344160)) (node (node (lf 44531361898505) (lf 11408965674) (lf 44531361898505) (lf 44531361898505)) (lf 100344827939109294114947140) (lf 16980599019) (lf 17047060606)) (node (node (lf 127554691580068) (lf 8781496953679609561138) (lf 127554691580068) (lf 127554691580068)) (lf 729171) (lf 3391797) (lf 138552693194836)) (node (lf 64325524299813) (lf 15906676933) (lf 3473789) (lf 918844281589432392))) (node (node (node (lf 11342585993) (lf 9002857866071852417044) (lf 11342585993) (lf 11342585993)) (lf 17181450430) (lf 137455330025650) (lf 136349106503696)) (node (node (lf 14295670933) (lf 12616958008) (lf 14295670933) (lf 14295670933)) (lf 8707854109071898132620) (lf 141304224719037) (lf 116560312827956)) (node (node (lf 103915460010125) (lf 140753058463800) (lf 103915460010125) (lf 103915460010125)) (lf 1007699) (lf 3227973) (lf 98959939239966)) (node (lf 11437512784544570728498) (lf 66527500509225) (lf 13087653934) (lf 738665109437841416))) (node (node (node (lf 1155085) (lf 7674647265562168016932) (lf 1155085) (lf 1155085)) (lf 8412670170696942895236) (lf 136905641074869) (lf 13422362654)) (node (node (lf 95119098552453) (lf 17181409340) (lf 95119098552453) (lf 95119098552453)) (lf 44535523156041) (lf 141304358985967) (lf 13422362682)) (node (node (lf 131403384971407) (lf 1153049061915164752) (lf 131403384971407) (lf 131403384971407)) (lf 6241820749) (lf 3490135) (lf 113256140750878)) (node (lf 94905178124558541550600218) (lf 15906726059) (lf 107214463729694) (lf 7674692286165279014920))) (node (node (node (lf 25840603766799) (lf 9002866882067200196644) (lf 25840603766799) (lf 25840603766799)) (lf 128106595131529) (lf 13872496543863466033208) (lf 11275075624)) (node (node (lf 15436464295) (lf 130857453863016) (lf 15436464295) (lf 15436464295)) (lf 114912858284177) (lf 3514795) (lf 116561655005256)) (node (lf 31339638579237) (lf 1876163) (lf 3457393) (lf 98962489393204)) (node (lf 35738356244527) (lf 1135037413930598604) (lf 112163272884278) (lf 1153055654421626892))))) (node (node (node (node (node (lf 90117) (lf 6567779561946705330196) (lf 90117) (lf 90117)) (lf 69823350956087) (lf 8523735087) (lf 927851487487967304)) (node (node (lf 96216999387275) (lf 11140530214) (lf 96216999387275) (lf 96216999387275)) (lf 127557309112456) (lf 140754200461544) (lf 12081004596)) (node (node (lf 31338833174537) (lf 17181818990) (lf 31338833174537) (lf 31338833174537)) (lf 696403) (lf 3359007) (lf 113263388508236)) (node (lf 64325524299827) (lf 1925315) (lf 3408249) (lf 105559559241782))) (node (node (node (lf 13221666949) (lf 7010564470111323176980) (lf 13221666949) (lf 13221666949)) (lf 17047224511) (lf 7449976913) (lf 11543904272)) (node (node (lf 114908697059465) (lf 7674692304856976687146) (lf 114908697059465) (lf 114908697059465)) (lf 121510062301381) (lf 68727329366077) (lf 113261375242286)) (node (node (lf 1400875) (lf 1153025970157371442) (lf 1400875) (lf 1400875)) (lf 6510288981) (lf 3506487) (lf 138555109113976)) (node (lf 103915996995749) (lf 7047274535) (lf 3408255) (lf 9150539936938691559502))) (node (node (node (lf 2885787659) (lf 6936723459416915230756) (lf 2885787659) (lf 2885787659)) (lf 1613893) (lf 66528305913909) (lf 7084333429808762830864)) (node (node (lf 3959676955) (lf 15838576696) (lf 3959676955) (lf 3959676955)) (lf 100949364644900102929465414) (lf 9445872513900345131196) (lf 475190)) (node (node (lf 1062944631225090188) (lf 9002866895261339729980) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1810635) (lf 3359055) (lf 3892756510)) (node (lf 66524279136309) (lf 136904835899561) (lf 13423370312) (lf 8560036922513145774088))) (node (node (node (lf 1207006482650996740) (lf 846766893926121508) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1646665) (lf 9298276040563618513076) (lf 16643981342)) (node (node (lf 125906229502117) (lf 130854635290686) (lf 125906229502117) (lf 125906229502117)) (lf 6510223439) (lf 140754603163838) (lf 16912449594)) (node (lf 1071961176664260774) (lf 16980353229) (lf 3375457) (lf 92365419659304)) (node (lf 68723570860085) (lf 1941613) (lf 878297596123529256) (lf 6567707499954620760076)))) (node (node (node (node (lf 13020250244) (lf 7674584206371291693076) (lf 13020250244) (lf 13020250244)) (lf 34638576148527) (lf 140203773485231) (lf 927853686511222860)) (node (node (lf 927837190414786698) (lf 127554489745446) (lf 927837190414786698) (lf 927837190414786698)) (lf 13893214411) (lf 2056315) (lf 13423181896)) (node (node (lf 57728185999397) (lf 936846584397103154) (lf 57728185999397) (lf 57728185999397)) (lf 102762089264516544363790356) (lf 3490079) (lf 139651667968076)) (node (lf 33538930286629) (lf 7047258181) (lf 3506553) (lf 138546787385398))) (node (node (node (lf 1122313) (lf 855765297222058004) (lf 1122313) (lf 1122313)) (lf 4362592317) (lf 202317522370640) (lf 9664151568)) (node (node (lf 936828446616682632) (lf 104465550524466) (lf 936828446616682632) (lf 936828446616682632)) (lf 130306155323533) (lf 14020088513050675216444) (lf 139649654702126)) (node (node (lf 128654538801323) (lf 855787287454646328) (lf 128654538801323) (lf 128654538801323)) (lf 8120967257) (lf 3506491) (lf 1134999473395925022)) (node (lf 134702859460773) (lf 1908841) (lf 3539327) (lf 140748629106726))) (node (node (node (lf 13624254603) (lf 114360215797796) (lf 13624254603) (lf 13624254603)) (lf 117111747322053) (lf 136905641320629) (lf 11274616862)) (node (node (lf 4362330129) (lf 104466221613116) (lf 4362330129) (lf 4362330129)) (lf 131405666967695) (lf 9445872510601273245884) (lf 13825065014)) (node (node (lf 61026049810447) (lf 8560226102284798001212) (lf 61026049810447) (lf 61026049810447)) (lf 1663131) (lf 3490127) (lf 116553870131230)) (node (lf 35737953542185) (lf 1117020816129425576) (lf 786467) (lf 114358336749576))) (node (node (node (lf 95117487743109) (lf 1062939679261130788) (lf 95117487743109) (lf 95117487743109)) (lf 57729796874249) (lf 9298276040562678857908) (lf 98967321215016)) (node (node (lf 30239724216359) (lf 130855037943876) (lf 30239724216359) (lf 30239724216359)) (lf 6510223437) (lf 141304359002305) (lf 113262583201856)) (node (lf 32439284441139) (lf 1040479) (lf 3490145) (lf 864786790262161454)) (node (lf 139101174472877) (lf 139104127639757) (lf 136352529481848) (lf 103363488743436)))) (node (node (node (node (lf 9463472261) (lf 9932570644) (lf 9463472261) (lf 9463472261)) (lf 69823216705583) (lf 131407143362735) (lf 113262784675918)) (node (node (lf 1140973581) (lf 855775192826708006) (lf 1140973581) (lf 1140973581)) (lf 13893197963) (lf 8523833403) (lf 1409120)) (node (node (lf 128104447402121) (lf 1098976173398360114) (lf 128104447402121) (lf 128104447402121)) (lf 120960574849172) (lf 3457327) (lf 139651802185806)) (node (lf 64325255864357) (lf 15638241477) (lf 3391869) (lf 927847082797678656))) (node (node (node (lf 9731907717) (lf 140747420925972) (lf 9731907717) (lf 9731907717)) (lf 141300197744829) (lf 16846332147) (lf 113259361976336)) (node (node (lf 1220629) (lf 130853829984306) (lf 1220629) (lf 1220629)) (lf 8707854109071898132676) (lf 141304224768237) (lf 109963242962996)) (node (node (lf 95119232770189) (lf 1098982770468175928) (lf 95119232770189) (lf 95119232770189)) (lf 1007709) (lf 3440961) (lf 864786790262095902)) (node (lf 1098981675319574692) (lf 8121032777) (lf 1597470) (lf 78074452492296))) (node (node (node (lf 11476885643) (lf 801730897383931940) (lf 11476885643) (lf 11476885643)) (lf 117111747289221) (lf 139104933028053) (lf 442398)) (node (node (lf 319523) (lf 129754989428796) (lf 319523) (lf 319523)) (lf 130855844044942) (lf 14093884496544365527102) (lf 16912449590)) (node (node (lf 131403384971431) (lf 1153052359107919932) (lf 131403384971431) (lf 131403384971431)) (lf 6510321749) (lf 3490133) (lf 139646432919582)) (node (lf 34638710399027) (lf 16040960235) (lf 16913031292) (lf 1044909887320424456))) (node (node (node (lf 918813498284261508) (lf 7010609514903689986084) (lf 918813498284261508) (lf 918813498284261508)) (lf 99135754527527676485861384) (lf 2039929) (lf 109962437656616)) (node (node (lf 11678318759) (lf 130855843250256) (lf 11678318759) (lf 11678318759)) (lf 6510223377) (lf 141304291885248) (lf 138551351017536)) (node (lf 1982643) (lf 1892581) (lf 3375473) (lf 7600923345159537033262)) (node (lf 138551150149804) (lf 139104127590573) (lf 107214463746100) (lf 9002812825677532119052)))) (node (node (node (node (lf 10000375941) (lf 130851816718356) (lf 10000375941) (lf 10000375941)) (lf 69823216672799) (lf 1076488969238724782) (lf 139651063988320)) (node (node (lf 5435957263) (lf 103365502009386) (lf 5435957263) (lf 5435957263)) (lf 100344237589254090412032012) (lf 17114816755) (lf 98967723868206)) (node (node (lf 1044928033423917192) (lf 9002857882564526833714) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 729159) (lf 3522869) (lf 139652204838996)) (node (lf 64325524299797) (lf 15906676901) (lf 3506557) (lf 927851480844189768))) (node (node (node (lf 13490069641) (lf 1153024868632461332) (lf 13490069641) (lf 13490069641)) (lf 17181450428) (lf 2007157) (lf 138548129792016)) (node (node (lf 117110136283269) (lf 12751192120) (lf 117110136283269) (lf 117110136283269)) (lf 8707854107422429315212) (lf 141304224653501) (lf 12080382004)) (node (node (lf 130304812884133) (lf 140753461166136) (lf 130304812884133) (lf 130304812884133)) (lf 1007691) (lf 3408201) (lf 918833285130780702)) (node (lf 11437512784544570728486) (lf 136904835915977) (lf 13087703092) (lf 6936714436824497684488))) (node (node (node (lf 1206973497100812292) (lf 8707664933691781955620) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 8412670172895966150788) (lf 139104664461525) (lf 13690830878)) (node (node (lf 125905692598437) (lf 107764890763326) (lf 125905692598437) (lf 125905692598437)) (lf 53331750412365) (lf 141304358985919) (lf 13690830906)) (node (node (lf 105015105872015) (lf 1153051260938453072) (lf 105015105872015) (lf 105015105872015)) (lf 8389369941) (lf 3359067) (lf 136347495694366)) (node (lf 94905178124557991190806554) (lf 16846282987) (lf 13086670878) (lf 8560136001704948105224))) (node (node (node (lf 43432789811215) (lf 8707800041680603316260) (lf 43432789811215) (lf 43432789811215)) (lf 128107132035209) (lf 13872496543862660726840) (lf 136350717116456)) (node (node (lf 1384489) (lf 134155988795496) (lf 1384489) (lf 1384489)) (lf 114912724066449) (lf 3211529) (lf 13422559304)) (node (lf 31339638579221) (lf 1925351) (lf 3482023) (lf 1116991671688233012)) (node (lf 35738356244511) (lf 1135037413930598572) (lf 116561319460918) (lf 104463134605326))))) (node (node (node (node (node (lf 1138821) (lf 738671706507608084) (lf 1138821) (lf 1138821)) (lf 35738356146207) (lf 7449731119) (lf 109964249792584)) (node (node (lf 113809185431691) (lf 103365233573926) (lf 113809185431691) (lf 113809185431691)) (lf 1044949476249731208) (lf 17181909236) (lf 1409078)) (node (node (lf 57728185999399) (lf 17181868148) (lf 57728185999399) (lf 57728185999399)) (lf 1744981) (lf 3408159) (lf 116561923440716)) (node (lf 29140480991253) (lf 1990851) (lf 3424633) (lf 112156629106742))) (node (node (node (lf 13221798021) (lf 7674647256766074994708) (lf 13221798021) (lf 13221798021)) (lf 139650863194286) (lf 7449944145) (lf 95667175669776)) (node (node (lf 114908697043081) (lf 1153051258388316202) (lf 114908697043081) (lf 114908697043081)) (lf 130306155323589) (lf 68726792364093) (lf 11677728814)) (node (node (lf 96218878664843) (lf 1153049059901898802) (lf 96218878664843) (lf 96218878664843)) (lf 5973385289) (lf 3522871) (lf 139654620758136)) (node (lf 99517816152213) (lf 16040927463) (lf 3441023) (lf 9298276022413756923988))) (node (node (node (lf 9597722763) (lf 8560036937906308562980) (lf 9597722763) (lf 9597722763)) (lf 46734412161093) (lf 68727329169461) (lf 1143993478645465104)) (node (node (lf 1269898) (lf 15972810808) (lf 1269898) (lf 1269898)) (lf 100948774286038799349235726) (lf 9445872513900345000124) (lf 12885426230)) (node (node (lf 1062952877763674252) (lf 7674728343549600366652) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2056413) (lf 3408207) (lf 105557411676190)) (node (lf 35737953558569) (lf 128108474212521) (lf 13691805772) (lf 9127264264))) (node (node (node (lf 95117487743115) (lf 855774093315080228) (lf 95117487743115) (lf 95117487743115)) (lf 57729796874309) (lf 9298276040563618382004) (lf 16912449566)) (node (node (lf 1026919682362613892) (lf 134153170223166) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 5436465169) (lf 140754603065534) (lf 17046683706)) (node (lf 1071952929991475342) (lf 138553297895628) (lf 3408225) (lf 864783493874843688)) (node (lf 68723839311925) (lf 7315742797) (lf 918841537642201128) (lf 666609714423037964)))) (node (node (node (node (lf 872488965) (lf 9002749779680795328532) (lf 872488965) (lf 872488965)) (lf 34638576148511) (lf 131407411798191) (lf 954875284275494988)) (node (node (lf 113261375774858) (lf 17181229094) (lf 113261375774858) (lf 113261375774858)) (lf 15772262603) (lf 8523849851) (lf 13691617356)) (node (node (lf 57727112224777) (lf 1044932977064607794) (lf 57727112224777) (lf 57727112224777)) (lf 102762974726248130400632852) (lf 3522847) (lf 116562057658446)) (node (lf 33538930286613) (lf 7852564549) (lf 3539321) (lf 136347495694394))) (node (node (node (lf 9740061023700435124228) (lf 936830091722686484) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4362592313) (lf 202317522337872) (lf 105562780467216)) (node (node (lf 114358941237388) (lf 114361155321906) (lf 114358941237388) (lf 114358941237388)) (lf 130306960629957) (lf 14020088513050138345532) (lf 12080037940)) (node (node (lf 128654404575370) (lf 1044938474622779448) (lf 128654404575370) (lf 128654404575370)) (lf 8120901705) (lf 3522875) (lf 810743593928343582)) (node (lf 134702859460757) (lf 8121032807) (lf 13087408144) (lf 127550328823864))) (node (node (node (lf 10403045515) (lf 127554355527716) (lf 10403045515) (lf 10403045515)) (lf 125907840344261) (lf 139104664576213) (lf 1409054)) (node (node (lf 6509813777) (lf 107764756545596) (lf 6509813777) (lf 6509813777)) (lf 130855844045002) (lf 2089087) (lf 14227767350)) (node (node (lf 11142328850567594819598) (lf 1153049060572987452) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 2056347) (lf 3539279) (lf 136347495350302)) (node (lf 66524816023605) (lf 1049465172316979368) (lf 786499) (lf 127552476479496))) (node (node (node (lf 112711552868493) (lf 1071946878650089508) (lf 112711552868493) (lf 112711552868493)) (lf 99135754527527676485877828) (lf 8523817079) (lf 11274731560)) (node (node (lf 88859811084653856798556166) (lf 17181474884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436448785) (lf 141304358969537) (lf 116561118134336)) (node (lf 1474739) (lf 778271) (lf 3514795) (lf 1116988373153005614)) (node (lf 139100905971885) (lf 139104127639725) (lf 138551552737404) (lf 104463000387596)))) (node (node (node (node (lf 10000343173) (lf 103364025614356) (lf 10000343173) (lf 10000343173)) (lf 69823216705567) (lf 140203773255855) (lf 116561319559252)) (node (node (lf 44531361898509) (lf 1044926379994841126) (lf 44531361898509) (lf 44531361898509)) (lf 1679437) (lf 17114833147) (lf 16644407416)) (node (node (lf 128104447385737) (lf 140749434191922) (lf 128104447385737) (lf 128104447385737)) (lf 134155184283796) (lf 3506479) (lf 14227865684)) (node (lf 64325255864341) (lf 15638241445) (lf 3416479) (lf 954868680561950784))) (node (node (node (lf 92918464454789) (lf 7010609506107596963860) (lf 92918464454789) (lf 92918464454789)) (lf 12953567420) (lf 16443662515) (lf 116557896908816)) (node (node (lf 12147925125) (lf 134152364916786) (lf 12147925125) (lf 12147925125)) (lf 8117504253868195217548) (lf 139105067245757) (lf 112162266251316)) (node (node (lf 130303739125925) (lf 1044949469739221048) (lf 130303739125925) (lf 130303739125925)) (lf 761883) (lf 3522881) (lf 95663954444318)) (node (lf 1098981675319574676) (lf 8121032745) (lf 13087604776) (lf 1152999579059339272))) (node (node (node (lf 13624500363) (lf 6936777502612443775012) (lf 13624500363) (lf 13624500363)) (lf 7822338331541218279556) (lf 139104933028021) (lf 475166)) (node (node (lf 1351717) (lf 130854501072956) (lf 1351717) (lf 1351717)) (lf 130855776895118) (lf 14093884494345342271550) (lf 17046683702)) (node (node (lf 105015105904783) (lf 1153055657642852412) (lf 105015105904783) (lf 105015105904783)) (lf 6510321741) (lf 3359063) (lf 927847081589604382)) (node (lf 33539064487979) (lf 16846266603) (lf 17047249022) (lf 7010609499510527197192))) (node (node (node (lf 918828891447050372) (lf 8781496945983028166692) (lf 918828891447050372) (lf 918828891447050372)) (lf 128107132035269) (lf 13872496543863466164312) (lf 113260972589096)) (node (node (lf 126455515512999) (lf 17181573200) (lf 126455515512999) (lf 126455515512999)) (lf 114912858317001) (lf 141304291852480) (lf 139650862661696)) (node (lf 1482805) (lf 1925349) (lf 3408241) (lf 864786792409727022)) (node (lf 1564735) (lf 130307497500845) (lf 107214464090164) (lf 1098955282677432332)))) (node (node (node (node (lf 11074117765) (lf 134150351650836) (lf 11074117765) (lf 11074117765)) (lf 69823216607263) (lf 1144045712696787118) (lf 1135043458626453624)) (node (node (lf 1140957193) (lf 114360618450986) (lf 1140957193) (lf 1140957193)) (lf 100344827939109294114947084) (lf 17114816747) (lf 11677384750)) (node (node (lf 1044928033423917192) (lf 1153024870645727282) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 974937) (lf 3359031) (lf 16643981408)) (node (lf 64324987297813) (lf 16443547845) (lf 3539325) (lf 954873078608461896))) (node (node (node (lf 110512261177481) (lf 1153049057888632852) (lf 110512261177481) (lf 110512261177481)) (lf 565315) (lf 66528306159669) (lf 139647641436176)) (node (node (lf 116560313360516) (lf 13153894456) (lf 116560313360516) (lf 116560313360516)) (lf 8707854109071898083468) (lf 141304224522429) (lf 136351522422836)) (node (node (lf 130303739076749) (lf 140753863868472) (lf 130303739076749) (lf 130303739076749)) (lf 614427) (lf 3424585) (lf 927840484519739422)) (node (lf 11437512784544503578662) (lf 136904835915945) (lf 1597494) (lf 8560027915313891016712))) (node (node (node (lf 9887797105876965343236) (lf 8781451909986754379812) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 5302198343) (lf 139104664330421) (lf 13825064990)) (node (node (lf 99517145063557) (lf 114361960628286) (lf 99517145063557) (lf 99517145063557)) (lf 5436465229) (lf 141304358887615) (lf 14227767354)) (node (node (lf 131403384938639) (lf 1153055658985029712) (lf 131403384938639) (lf 131403384938639)) (lf 8389369933) (lf 3391835) (lf 138546787385374)) (node (lf 1548349) (lf 16040943819) (lf 13087014942) (lf 1153052355618258952))) (node (node (node (lf 43433863553039) (lf 9002947946860493013028) (lf 43433863553039) (lf 43433863553039)) (lf 127557309112516) (lf 13872496542763149099064) (lf 138549740404776)) (node (node (lf 31338833174565) (lf 17181769832) (lf 31338833174565) (lf 31338833174565)) (lf 114912791199944) (lf 3195149) (lf 136352864600136)) (node (lf 64325255864371) (lf 1990887) (lf 3506545) (lf 105557411708982)) (node (lf 69823350956091) (lf 1067481769849749676) (lf 13087014966) (lf 114358739402766))))) (node (node (node (node (node (lf 1597573) (lf 6936714443421567451156) (lf 1597573) (lf 1597573)) (lf 69823350956079) (lf 69826438094895) (lf 1117002671837872200)) (node (node (lf 113811198713999) (lf 104464745218086) (lf 113811198713999) (lf 113811198713999)) (lf 1663051) (lf 16712106216) (lf 1409082)) (node (node (lf 57727112241161) (lf 846774590507515954) (lf 57727112241161) (lf 57727112241161)) (lf 64327135043605) (lf 3440927) (lf 13690994764)) (node (lf 64324987412517) (lf 1089999768121016514) (lf 3449251) (lf 116554675683382))) (node (node (node (lf 7231862348606289805445) (lf 1153019371074240532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 17047216302) (lf 7315726417) (lf 98965710602256)) (node (node (lf 79724123619464) (lf 11945836594) (lf 79724123619464) (lf 79724123619464)) (lf 114912724033677) (lf 14020088513050675347548) (lf 136351119769646)) (node (node (lf 129204361732267) (lf 1153051258925187122) (lf 129204361732267) (lf 129204361732267)) (lf 8120901717) (lf 3359035) (lf 139654889193596)) (node (lf 134702322573477) (lf 15638257831) (lf 3473791) (lf 1135043453861691488))) (node (node (node (lf 10403029131) (lf 97867541135396) (lf 10403029131) (lf 10403029131)) (lf 97926681079912863791333380) (lf 139104933028083) (lf 7600923328666862616592)) (node (node (lf 4228112399) (lf 16375513144) (lf 4228112399) (lf 4228112399)) (lf 100949364644900102929465358) (lf 9445872513899808129212) (lf 13422362678)) (node (node (lf 1062952877763625100) (lf 8560172059089269456956) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1810587) (lf 3440975) (lf 112155286749214)) (node (lf 66524816023607) (lf 136904835670185) (lf 13826023502) (lf 103363220307976))) (node (node (node (lf 112709673787531) (lf 936838887815708708) (lf 112709673787531) (lf 112709673787531)) (lf 44535120437257) (lf 9150688575524852891828) (lf 17046683678)) (node (node (lf 1026919682631049348) (lf 17181425726) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 53331750395977) (lf 140204511707326) (lf 109964048269376)) (node (lf 1071961176664260750) (lf 794719) (lf 3440993) (lf 1134999473396383784)) (node (lf 106115557138605) (lf 7315693645) (lf 112163273670732) (lf 9002677717688710758412)))) (node (node (node (node (lf 4630618117) (lf 1153011674492731412) (lf 4630618117) (lf 4630618117)) (lf 69823216705591) (lf 140203773452495) (lf 112163273048140)) (node (node (lf 1187857) (lf 801731996895559718) (lf 1187857) (lf 1187857)) (lf 13758980235) (lf 8389615675) (lf 13825835086)) (node (node (lf 57728185999369) (lf 1062947375842525234) (lf 57728185999369) (lf 57728185999369)) (lf 134704470204565) (lf 3211559) (lf 13825212494)) (node (lf 64325524332597) (lf 15906709733) (lf 3219847) (lf 7600959383852160712768))) (node (node (node (lf 9740205152083120300038) (lf 1044916484390191124) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 4362575929) (lf 202317388120144) (lf 109960827043856)) (node (node (lf 114358941237384) (lf 127555295051826) (lf 114358941237384) (lf 114358941237384)) (lf 121509793800333) (lf 14020088509751603462204) (lf 12080070708)) (node (node (lf 128654538793098) (lf 1071960072789655608) (lf 128654538793098) (lf 128654538793098)) (lf 761939) (lf 3375425) (lf 95661135872030)) (node (lf 134702322458773) (lf 7047274569) (lf 286750) (lf 936853181668393022))) (node (node (node (lf 11476787339) (lf 134151425392676) (lf 11476787339) (lf 11476787339)) (lf 112713432342661) (lf 134706483601589) (lf 11677319198)) (node (node (lf 6510092319) (lf 114361826410556) (lf 6510092319) (lf 6510092319)) (lf 114363102478478) (lf 14093884496544902529118) (lf 786486)) (node (node (lf 105015105904807) (lf 1153051259596275772) (lf 105015105904807) (lf 105015105904807)) (lf 137453719077018) (lf 3391829) (lf 138546787041310)) (node (lf 66524279119913) (lf 1117020816129196200) (lf 1597536) (lf 17180983304))) (node (node (node (lf 112711552835717) (lf 1098968476816965668) (lf 112711552835717) (lf 112711552835717)) (lf 99135754491495030974873608) (lf 8121147447) (lf 11274764328)) (node (node (lf 88859811120682653817520134) (lf 127557308317776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6510223433) (lf 141304224751809) (lf 12885688384)) (node (lf 16241819827) (lf 12986944728738600517712) (lf 3539297) (lf 864786790262194222)) (node (lf 138551351550132) (lf 130307900154029) (lf 878300895061114926) (lf 114358605185036)))) (node (node (node (node (lf 11074084997) (lf 127553281785876) (lf 11074084997) (lf 11074084997)) (lf 34638307647519) (lf 1144045712696983758) (lf 136352529055840)) (node (node (lf 1140973577) (lf 140748628885542) (lf 1140973577) (lf 1140973577)) (lf 44535388872717) (lf 16980599027) (lf 16912842876)) (node (node (lf 92919873962120) (lf 7010609522600271380530) (lf 92919873962120) (lf 92919873962120)) (lf 134154714382484) (lf 3522863) (lf 136353669906516)) (node (lf 33538661720085) (lf 16443613413) (lf 3441021) (lf 7600977402648716738632))) (node (node (node (lf 11342520453) (lf 8781496937186935144468) (lf 11342520453) (lf 11342520453)) (lf 140750441922748) (lf 16846315699) (lf 9664462864)) (node (node (lf 14295408773) (lf 17181327410) (lf 14295408773) (lf 14295408773)) (lf 8707800064226900869260) (lf 141304224719085) (lf 113261777895476)) (node (node (lf 130303739125901) (lf 140751447654456) (lf 130303739125901) (lf 130303739125901)) (lf 680011) (lf 3547567) (lf 98959670804510)) (node (lf 1098981675319459988) (lf 7047028777) (lf 1597612) (lf 90169080578056))) (node (node (node (lf 7453250302387237781643) (lf 7010564478907416199204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8412634141899923931268) (lf 136905641205941) (lf 12885426206)) (node (node (lf 99517413531813) (lf 134153036005436) (lf 99517413531813) (lf 99517413531813)) (lf 1712209) (lf 115457101795695841518534718) (lf 12885426234)) (node (node (lf 131404458746027) (lf 8560226106682844512324) (lf 131404458746027) (lf 131404458746027)) (lf 8389402717) (lf 3424599) (lf 112156629106718)) (node (lf 94905178124558541550665754) (lf 15906726091) (lf 107213658325022) (lf 7231970428395444469768))) (node (node (node (lf 1171471) (lf 9002857874867945439268) (lf 1171471) (lf 1171471)) (lf 114912455598217) (lf 13872496543863466164280) (lf 116559507521576)) (node (node (lf 15436415143) (lf 129757942218856) (lf 15436415143) (lf 15436415143)) (lf 114912858316945) (lf 141304157634752) (lf 112163608428616)) (node (lf 33538930286643) (lf 1990885) (lf 3441009) (lf 9298276001523035996206)) (node (lf 35738356244535) (lf 139104127393965) (lf 109964249595958) (lf 7674692288364302270476)))) (node (node (node (node (lf 13221601413) (lf 801722101290909716) (lf 13221601413) (lf 13221601413)) (lf 140200686117039) (lf 1144045712428351662) (lf 9663922192)) (node (node (lf 44531361882121) (lf 130853293113386) (lf 44531361882121) (lf 44531361882121)) (lf 130306155323595) (lf 1144052860663513322) (lf 11677417518)) (node (node (lf 127554691580040) (lf 8781505960878864318514) (lf 127554691580040) (lf 127554691580040)) (lf 974919) (lf 3408183) (lf 16912449632)) (node (lf 93089501971846011145191444) (lf 16443547813) (lf 3359103) (lf 927853679867445324))) (node (node (node (lf 13490266249) (lf 1153055654958497812) (lf 13490266249) (lf 13490266249)) (lf 1614019) (lf 68727597867093) (lf 756683904920043536)) (node (node (lf 1220745) (lf 13959299128) (lf 1220745) (lf 1220745)) (lf 61028197556239) (lf 139104664527037) (lf 138550545711156)) (node (node (lf 846771849111306380) (lf 7231979464182001549372) (lf 846771849111306380) (lf 846771849111306380)) (lf 1007643) (lf 3457353) (lf 98962489376798)) (node (lf 35737953558581) (lf 128108608430249) (lf 1597498) (lf 91268592222216))) (node (node (node (lf 1207006482650996746) (lf 9002812838871671652388) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 6912860231) (lf 134705544077493) (lf 14227767326)) (node (node (lf 125906229469349) (lf 127556100358206) (lf 125906229469349) (lf 125906229469349)) (lf 53331750412361) (lf 140204578824383) (lf 786490)) (node (node (lf 131404458745999) (lf 1153055660595642472) (lf 131404458745999) (lf 131404458745999)) (lf 14832804045) (lf 3440987) (lf 810740298346299432)) (node (lf 35738222026805) (lf 16040943787) (lf 136352529055774) (lf 1153055654153191432))) (node (node (node (lf 43433863667727) (lf 1153035864822644772) (lf 43433863667727) (lf 43433863667727)) (lf 114362699776136) (lf 141303956283625) (lf 139649252048936)) (node (node (lf 22542605918217) (lf 130857722298476) (lf 22542605918217) (lf 22542605918217)) (lf 114912791167120) (lf 3244301) (lf 138551887888456)) (node (lf 33538661834789) (lf 1892547) (lf 3252619) (lf 136347495383094)) (node (lf 35738356211759) (lf 1957999) (lf 13087014970) (lf 936826793187803150))))))
set_option maxRecDepth 524288 in
private def p18286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a3e2af853d0b0d2a3601f80c0951700ec060458584ba1612544c039024129161a9832305ce09145224a878162019c0054a8587722862541ca6509912a0603b856c94ff00e40604a7d89d212542704a7b93b229e60598a778056030251ec47114790f0e1e1838693b314f42af89d894eb0e8412d497d836225f40db4a738a9215a2538c27f04860c2a537c41108161142536c24308760c42535c349099129a62a485a70491153e12283590a9e0c2a502ca05061928b651684a694b7296c2d349e78586279c2674a678ace14f413942718a7a09c2532c349057514262a4850894c7288c1a74a61891a133a241c3c70905297e14682b294bb0cec2674a5b8a920b1a52cc48d14af11b42674a5586fa118227cc4f90b35294e1f1842a94a3124c527c46d09a1293612e82c493b310fc1d989d894970c7c23a43fb872e0fea4b8c9710611292628e896293bf0d4c22189de948f0b244f384d2948b0c2c4b7856506dd14ee1ac82450a760c2a521c2c30852290627c857c947f11b451ec48d09a128ee1f4842a94730c842d284d6946f0eac2434a35873a095a235c28b05991196235837708c9284e1a9843f13bf0dbc4b8830c8b0f161c23a45a1857e156a2cac3b304e5163e01283a101cd161e18f826c8b0b0a241614571890e090c1d5826c8adb0a2c167456188060864124429f853e0d3a29bc4010585037e24689be81bb037c06e825a848f10ec2534015802a006418941a188e2284a0cec1bf034103b60cd819c81a7034c076423d847a091a162c36905890c36181830c86130c0c184436f86ce0dba268c36b09a103261b680c889a70dac26944cf86d6133a26bc36b09ad0b261b482c885870da416142c786d20b1a296c5370a59146e29b851a8abb15b42ae45598ada15621b8c58f06e10c862c383208abf161c2c245578b2a155a2a0c5950a8114662ca85188ab716842ad45278b42149a288c5a10a210dc62b883708683157c1a0455d8ac20d022adc55b0681155e2ae83408643155c19045598ab20c82077c0d301dd27261b389de89ab0d7c4e4424986d61352008c0110491260e1cf898284b308fc12c4255847e095212bc23f04ad283e24a8a0e94670be4141429985120a62518c37d079506760ca819d10c528be121827e945b154c2cd4a2b872a0f3229dc53b04d928a616f8a16944f14fc1184a258a6a08c2511c499092e0e1a29ec5870a79288623d85810b3f16841b5859f09a1287e4d6847a943b11542424a1b89260dac107847109a128660e4846f08f50c2e181830a942f097413845778b0a161c2bb4a0b89d2121222ec45d1415154e2b685528a8716842a14a15874a105a508c36b08da2842509c219140d2846201842d09aa15ee4dd85728af315ec2bc4a0f89d2138a506c0eb110d282e1b0831492cf222c087896694130d8c26345178a6e145a503c0eb0375144e2bd8512940711e42c9ca030b2528164fd8478817702ec0da844f08be0e1a05dc0bb0015280e2ca85829403123c22089ff83c612aa4ecc9d908e927f6181843f061927ee4b7858293f300cc00549f7888611e24d8c46d136127d606189f3837227c60eb851f0a53165429449ef8606091418449ed891a26da28ec5a10a390c1e183851c93d726ec2c049e984ba15562d08555064114d629b853493cf169c2a4c57b0a91258e23781c312c527960f4823a862b02e418a49e3865a27861d9847a937f0dac10e89be93bf0ca4177836e93bb0e9c1e649db808e002a262c4970989276618f827093af0d8418a450d8a6e14324eac03b0799274e0dc85218b0e14824e8c5950b2612b24d5c9ab0b3d273e24e849b070d273624d843893970d7c18a49c984960c422b5c56d0ad5271e2058411070d27162258457070d270e24781e1095527060b58916937f100c26945258a6e14924dec563137716842cf49b986d611c410184d0936f0dac238821b09a126d62388203136126ce2ca85928aa3154425585870b2d153e139853b8a9e165429d49b186d612344d484d10b2616542d149af874a13824b6c96d0b2511462238451070d142e2b6850a935b15ac2b6858a9357168429749a9891a12aa4d3c459090926961af824b0625268e1ef841893430e74187846a933f0e3c1e5413787b2012409b812c835306a44c3499d878e121a4b9c023061e02f227ec02312e50fc61d483f0871b163c27e43078b421602124c23d071a0c1c124499b855a0a841a744cb86920ae2261c4c3068a132a12dc23f04b526661d283cc932f0e941e54995809e107a287c3710a1e163c2b84993804a0e8407249918042263e1cf80e6931b08fc01283a104ad262e26e84f4857b08fc01283a104b10ade15e8343056d262614782b88aff13fc29cc57f0a71261e21a81708a071684281498587260f224c1c435034e119a4c0c11f022e0e541e4497f80aa0d3a4bec435072211824bdc04f12f30f64097453f8b0a161c29943d18af614fa1e7c3d106e60f3a4bbc3df083525d64608427118525ce11f830f073a096a1eec3dd07b60d3a4b8c56512df16542a7496d8b2a15924b5c3e90f15152e14982d489f313e42a5496985160bd416749678f7e1f1408287cc883f0f7c097441d883e0dec20e49658a1615b42d443f182ba03e21f5c3eb07e20e1a1f6c3ed07e60e1a4b1c16b037106860b581df0341011e023804b069d) (ReplayFast.packedGroup 6 0x13ac01c85b5005617442e185d508da13440e785bb03d2117411a85c903ea0d4c5af886889a311b4177832b13c616042c4858b13760f442b58a1706de171c199835509a226fc2e280c70b720bdc04387fe81cf08ec0f585b680eb2d6c11f8007048200243028a7f00ea279411d80bd06c20c4406284b5069d01d62f888750c0a2d6c53f8b5900120dfc1bc84eb079224bc16b82f905f601d4053808d01ce07a422e823503ea17a45b08b5f0ba9039e11f800706f2039c05e811706c20c440ad84b9046917c643a860516b629fc5ac823f000e0e0c004837f06f207ac305823509d60f2449782f905f6105c58a80f9011a045c06b80bd06c20c4421d85f10ba216f42dd85c508de070c309c355163117c62f886170bfa17d430d86130386100c4004b1583d6001c1c28009018a05cc55a80bd01ae045c0d9814f160712dc0a04ab5847e09041b08b03062121d63028b5b14fe08fc00382410012048455a85b710ea02f41b0831109622c525b1c7c30ba12d862e885bd0b921754195846f06a6167a55ac00706f2279430580e68c0b0dfc5ac80f706f20f2c5ae85b5000e1ef407289e509d62d8430b86050bfa186c2ff8b17065a2ad450c4b6186fe2d6407b8379079617445ae85c305de0cac2da800706f216dc0f587bd01ca279422e84eb046a17242ea81f506a611b42cf8b5f892616fa5aec23f05012d662778b5904752d6e2e780cd0b592d662778009018a090424284b509820d3a305c1eb0475180e09581408c03180416d82e70c05180630582df0c0124be11f8911807609fa43ac0d7024121b622a8a0a90bb217443a886d02fe24ba43ac17902ee21d242ec85d1222062c48c4613848201dc03f82d50c252d5e06b81b296ab021414982ce87ab2cc41fc83d509c12d4e191836e945b0d6c516830c94770bb451d47bf909a23040c588d08f7b1efc3de44af861e09621e1c3bd07850f6e1d283db070d12a62548333095d284e1958a1296a3056c08b4b4f819e1a4a5a6c11316812d2e06686ee80e702bc0394b45824a2d1407b4b49875203da5a3c4f104752d161bf800a96871bd410a86d696830e9c07b47738a7a285a321c77300f6190a07ac3a701e92cfe2da89f90c412cf613182fc967705cc1c2800a8f230ca43c84b398cc2034430f40cb8196033c31b4b378412080c0fe8742966b033c33c4b33875203d2103c207040a07e43a94afd80da0bfa579c08f00e52a7e0ad808c943b0334325490b876a07244604867831a064443b4859821a1f1202ec00f047a15fc02e481f90b2207c0cb885290b306040bf8804905b13bc50e460d8c1a002a405c80b105a219c0c2890a904b0e0c5798a9f082d004e00980a115f9202e405882503222162405c17902f6202a3cbc2eb0f2d1e6616e82e10f311e5e17182ef0f2d2cc61e983f8965f0b3416a80a306012cb61b084530621298e1b18a62965709e41c9801904b112061c7839709012ca619482df06dd2c9e026800a964b0ca4591c35706dd2c8619683b3151d29a61718401112a133c18e831f06de29cc16148958b4e16a42a4856b05860c6c1b74537880214dc2388a6890d30ca4177859e825704ac0978049028d211600c839304f2095a3e1c3b30b851ef63e18869108a040c3de47c3912a03f408487c2912b1f4c07f8894963f15e42b44b1d86c20d8c12d4b1b84c60f22585c3b50ce51efe585810d02021efa585cb0b0f6d2c6619582eb157101d6004800700e92c5e30b83b30c092c56062834e96272c4c17782eb0c012c4e30282e10c252c46066864c961f0834105872c8b1b163423d4b0d8c56033432a4b0b820e2102584c6d10dc205ac35e4b0789d608e200dc01b01792c161aa836e960712c41a74b0186aa0bac1b74aff803e2bf6022807295f710ec26a4af9809201ca57bc3ab05011d063a0846f0e6d2bd6010802506252bce1bf838308352bc607c83a909cd2bbe19d82c295db006c00f831295d7020c0054ae9891e12aa573c4930b3d2b961a482b2956f0bec14243818702119a292ca1b0a4a2ada571c18303712b8606181e3091e27c2291c20d12c6030c291850b01912b7e1b183f7098d2b7614482c68a6f0ba4144825d0a6d27c60b5820d13e2258a56dc46f08da1b5254bca9708f52b660a3897b027d27a61b489e895af0a242ab4ad5891e0fa42564ad382d608340f1891695532aa40644963841a258a501c357140515762ae859a95a312742734a038882280a567c37d08cd2b36566821d04261d0a566c72f042a1da2565cac7041e086c3984ac987662842563c217041608643a94ac58a06029c03b80c89587021c0574a3984ba28e2560c249137b26f41b74abf86a60c322a7c2e90a9d167e2cf836e8c8b11b42378644957b0d4c5024abb848a0c2a55cc4790b1b26b41b745258a4a16aa28dc51b0b192ade1078962956b27ac50d4a03940628024e9c9d30b49167e2cf8562956729cc1644ab1887e11e2557c3a701f12ab620182489557013c0054aa98a120b22553c0e9023d2a9622289fe95470e944e74aa1877e0f141c34a9f843e138a54ec4ed090927fe24789fe849b0f14126827c881f0f1c2444409881e10241c34a9b8b22129a54cc30913f727ec23a455b891e156a54bc5590b152a561be84628b3b075c296859c95270a3c15d4a91838611e22c3c35f13960c4c21d82430b0d)) (q (ReplayFast.packedGroup 6 0x113c22e86bb03be258c28e852f04610b1605380b100ee0b5c162475384121d4a53dc0cf0df529b658f842c945f01dc4b449ff876a10b22c3c2fb17790f461e88568889f113c37989ff0b0e0c9c1ad844f177228bc37382ef1392284c53d8566945f10fc1ad82fb00761b142378283075628bc5364587889e1bb44ff8911089e2ee41958357179a159c2af853d0d8a11bc37383b305de27842c381c301721ac2488c2fb12212f361b789c905ae1b9c488c24b12212db606b8bc6943f287c5b64bcb876a19c250fc58313662de24ffcbb9089e1ba44ff844f0dda287c01d82eb14262e1e05980c0943f0d5c19586ed170e1b9a4ffcbb9143e113c19583570dd21ac422082eb06de15944d989ff0dad287e2278bb90dd20cac1ab802f05d619c4362836f076a11bc0e48a1e940f085c5034a4185c2097403f840514812aa6170825d00fe2aa25dcc44f0ddd2ede04382ce97672dc409f4af7877219c2558c55f08e92aa6108840515511da617d824b056917360ee82348b97166c2b589c88a770ba429d444f80b62eda069c3271561016e065844f00b6168c4b780cf17722dcc06980b90ed1034e02d85a50a42157c2d1896f041229fc33c81d10d9e068454286fb0076034c38389a50e2a0d6c57b40d383a217342e5846d0d262ecc16b82f901a61c3a22fc0330181113e06786cf0e42113c38a832706b610fc5d8858313662f2a227c0cf179e1c1c10081c708de2dcc59c8bb9005e02e44d2867913961bec22f844f150a160428e81bb01d61a944e386df03c2123c5e64bcf8402071c0678bcf04622f460f086de979f033c1ae8531136628b436f4a85865a2a125e6c0c30a06147429380c90376076403b80e9024605925e5c9c30dbd2f260058b710106029a5e3c039155f04845578116806f00dc5e2c0b501812f0e5b880ac8ed302cc4fe871484a308143b4402785160bdc15c401584a200545768af5004d161616c858493fb0d6c4fe4ab7849600ec55b4bb99772033c38f80cf0dbe2f0657086ce8b2f165c2af8b6c977f0d6c4e14bbd80da02c25ddc35715730cac55c4a41885a29041644bb9819e1aea5dbc0cf0e3d2ed61d9832d0abe09b418f89e2976700ec5b880b097070cb41d98a4e96db073c23e455b8a06030c106855b01920a1c5c149f78a3a27da55dc2f916d927de2c089f695330a1c2ab4a6d864e2a62527c46d018608542498ba1149e168c2d285290abe11d40c7817d03ad11f61da831c80b7082451f402d80b611f401644a9936612a229dc35907662aec29d896f063e160c4f1447d871a13ea136c55f0a7a11f4536826c976311bc0e38478975f0e3c1e44bad85ba01fc5bd450985ba01fc064850916f515de18e857708512eae05882cb014d2ea600e8b8c952b0dcc54a41979262065c437481f903e218c4838185105116762ce89fe974f03e41d482d497270dcc5c945b9870a0e0c12085b8974b0de41bf83c88ef307243bc4ba384ee09d40908a75804a29d21a0c32106812e862368493042a28821bdc37506f60f2a5cfc02101c92e7617c8ac2973705544bd4b9982e606ca02ac055025d2e5e06b813e971313ac5c44b5991720604453459996b216625cac0d7028d27f619389fc933f0e3c5c9899e8f0f13443c3439b873603925c9c37b07f1200624688009537123c2ad8a9a9003200451f4463886a118a2adc36d0ab51e76193832d0f391d8e5708762972322541244b8f810a002a5c6c39f01c92e2e03b80a6971312542634b87887e25c25c2c21514a12e0e03b82d4970312342cf4a9188de2a424b8c2e7048a25c41b74b7f843e08d2231c39f08c52df65988ad107f10e061ba8380966f087c5834781842a2b9a3a9c20103f61e0212fcb3704be1d4a255c1e5088212aa5bdc40515b92de622083e787d212a21b8c3e707ca0dc21d8c25d07612dde2d680d10b9d2dd61aa89c8808f0d8424a804696e716cc06785ce96e30194035800a9673032c59c4b6f919208bc46c422d96de08bc11688ca96df22ec11588b892bf00ec4af8b5c96db0a0c13f8b6b8726096a4fbc32713ed2da62d1852903ad2d9e18183590aad2d962e4800a961716f4005447787662c2a018cadd148210b2017c0b914fd0006017800100610c7623b831d08f9156e061855a95ef0c9c21f830908fa090c57b44d1864e13425b1c1b7036210d40b945498112152a218c5db00150ec623684930802279a12fc1fd03ee1b520dcc087082a0b4a069c289080209242d285a70abe14842a48579058610b4215831b04be09841da83b107ca06e40dd84790862143c0694ad586b22aea4bac975117d2b361ae8ad493e3030c4f8454f864a153a4f0c32913c1277e19589de8a770c9429d479985c61e6211bc1e7046d216608588588ac311c42b04867832a219a565cacd099a2b2a2f6c1e90bd92d4e1a98b52895f0e742574991835e26425b0c40115de134a5afc9c905de15a45acc579085d2c6616f825d05852c562498a68945b078456a45ed89de115426145e78bce17b24afc37f06f20f2a43ac039079915462228550904b0c8c1ad843f0aa3154418645e787d2179a400c5a31366129a3ffc43f12bd186e0f3823a8c0b13b424445f185f624ba2f4c23f070a0de418983110172118a2dcc49f069d134621f8a2c81cf0dfc276882509c101d62e78b5916b601d401d80e716c6) (ReplayFast.packedGroup 6 0x17642df85bd0ba216ec57085d28bb317842ec85db0bbe070c396473b801207ac11d80c5156900565b880148e6f05042648499025d1636195858c8e5b0cac1ab836f0ace157c23d831d08821d022bbc441143d13e6027812e802b005401d80b105f20b5c05380770b0e030405c80b7164e002c5758051009e15dc0ee84f90e5a1cdc2378ad50e761b8c35781c308822eea39dc0c30a462c3c34d86b50a121ada39bc69d0e7a0844361472d8e5a1db43bf82110e791cb639687710eee151610685448e5b085c39186e10a8b123c06189130a0a14a458481d689f3198c27c86650e6e1cb439d87390a8a26cc5664737838611bc2208bbb0cc113e63a387490e6e1cbc3a78a8f09f22de22bbc16d158601dc11a823b028a07d426d886f09ba0f8c5c9834f01f20d4408f83ab123215dc329873d8d961a7436486c30e6b030c284457788de15dc195836f0ac6159c28185430abe11ec0e1872d12261aba396c73b0e5a2a3c39e457795aa1d6439f87350eba10140e184410aed2b5635d85230dbd246638886bd0dc22c2439181e30d4e101448c4ac389e2089c11c40158076029c0f58361002a2bac11a823b157f13ac11349ad81f2046223ac32b076627244d68474957b166c2b58b5294bb005c503c39501c9246e47e842511e9244e061820d019121de0d78b9e90df21bc0a38b9b027d21be010839b01ca05141ba804f02aa04ba42fc86f10be246c0c5891290df21bc43b8179126121be0bb817f10dd0b262a189bb059120c6075814c905311bc0e48a0685930b24163831f14b92016414883103322012501c32b14052ac6067868890030d5c195846d147e167c40085a5084e2ac254bc44b08112a461e083bb139d2a3e16e8b7a84bf1d4c12f4a8786462afa184c32306111e76195879c87c30c9456a405587c20152542c32d0641276619289d894e30c9c55e4a6b865a2a3a516c35d1459298e0d3843508d1294e0a2839b027d15461ab83230aa12806078811e93f70eec2444935848208fc15d47ad894e063c25647a5891a12b2168c41505a10926124831f16c11e3e177878e8f2b0d5c1a987a483730be40dc479385f22d522cac2450b291df6108877c8f070d5c5004775851e015a3b2c35713510b4604382f705160b422acc3f7099115562218a90889f0adc15c830f14d50ee64b684ac86130d4c184425384a60c4a160c089001509b61ff8a52823b10fc23a40dd85160bd4166406781ba1bbc03380390771019e06e86ef023a019c06e826d0aaa29fc1dc426d87720474033844f05820d8c06e8a7f016e0bbc2e0826d05ee2a1a136c32d06da1b1435886eb08de0ecc0e1825d04da2a5c2b3832f1391155605986b10dda0bbc4ef43b9823a019c16080dd06da11cc1d98263079e0cb43628a850d6211bc0e1858b05de24d43d6855905ee0974375411d80ce0cb416080dd089e0db422e811d007215543c187950eca11bc18183b90392286454b858104ba14743c98a0705ee0a2c5db8774823b113c160845d01ba15543c187950606047403383b308de0cb416080dd06da072455d8a970b02097428e8793140e0bdc5618774823b04743b24555889e0b0422e8067065a03741b685c10d8a1bb4237830306a627242b185670aaa157c12e8a850dd600dc58f430d95d6029a126c3b316bd04765a88688815327ec186406780ce2bdc01d8bb901ba2e1a033caf70076113c16082fb0be22ee406e8b950d8a1bbc1a9811d016602d45388283049a002c1df828f00ce298c02680a894e30c9c3388abb0b06093e4b78a70823b0c9c377803b0d8a0bec2f88a7f0ce209fc55d824f0b16002c2b5811d16a60b8c375478f85c61e3a5c3c6b10d8a1bb43778a058886070c237832706a62e1c5024bb98582244457b4a85950a1b124b2c96501912bde06e86e68583037437782c101ba1ba2160c35506560b0406e86c50d620bac1b785630a3a258c36b42c181ba1bbc16080dd0dd2113c5dc80dd065a0d54173836f0ace14f401c802b08ba1bb41228af704e52ee6227845d01ba2ee40604a85950a19c25dcc0b30dd229143764abb876a2862185c4010dd50b0606e844f172a0c9c181836d0dce00ec37486ef0dae1b141ac82eb018611bc1068b050ac615942b385690a0615544b7855f0af2032416083ab17960a0453f824301660c2a160c0dd00761b14193844f08ba2864338803715761bac160842c972b11743764b5187ee01b40f68b94966b00f42c3460f8732096a29dc31304a6002a0e8c2450c1d03760e880cf089e037429d86bb039a1b3c23789e30b0214744b186de8a770ecc2e7832d06da117453f80370e2a02cc18186cf08de071c54b853b04ba1c1c3878b1f85ee2d540054ac596e2029a257c963060e278a128c023095d0806100825083a3074459a4a2188da28820e8c1d101ba0ee41318473079e2302013c36300da0fdc0134a7b83da1a4a4fbc0a701620be4046411d957602144b44015816e005206eca7b019e1b7c01d86cf038e2c7c38a811d0d76037438385870d25047623789f712c503765b98b1f0e2a0c9c36786df03f6030c01d80dd03ba1a4c5b8811d166a035c5e3822d16a2029a08ec3b514322b142c040dd852a2c7c38a83270d9e071c23786df03f600ec118852f0a6614742af81bb08f603a41d583b505022cd406e811c963f1b3c0e386df03f6))) (q (q (ReplayFast.packedGroup 6 0xd5c1b785651366270c21f8b648abb039c2e3823f0482157430b86070c3a0b8c592848f03c20d5c2b289b3145a12b430883e30bd60d7c49a8afd056515760738ba50aba0d7c2e787c30c020bf44ac455d81ce17a21b4c48f06d20a242ae45a181862aa2038c2b505660fdc0384469864625c2218c8d503aa22ca073c0e716b616ca1fec22704690dfe42f837f0e821cf21bfc85f031e1cf2096cb730b8103e627684e481cf171c07c85630b9e0b8c0738b5306fd039e09680f90ac6171c5b985c105c60dbc4e48b530632039c2f8895f0baa17142d98a9d05120fa421d8a9a81cf039c304412d81f2158c2e385cf05c62d4c1bf89c9162a04b414485f70be217e21bfc35712bd04b650d82e316a610044e48895051217242e289110b8503e62e785c7025a03e41ab896c825b26ec50d896b042a001c004843081f32dcc2e080f90be21754073c00906fe0de42768a9d0c0a039c1e68495007229fc11c823b043e06b40468aaf03e604e405340f98a860dfc2e38b730b8208fc00483fd025a175427689a70706039c1a2848b062602fc11c823b09be087c0f9808d01f2029c09c8bc70b420b142eb85e5175a178a162c2c508d221c22d0c3690f521ed42d087dc88d3040c4464383818616ca096c5c716e61704171812d09da1752096c37907062dcc2e083fd07f20e1400484690c3604b42f388a512b60bf40b9875b124e12140ea81ad129d11a61c2837908d212121fec23f000e0e0c1bf8379165a13bc30583fd0bda02f453f80c113aa12224c7c1c5046125b61a9895e92d7124c20084d292bf08fc003800916ca2cb42e9492f82d607dc484431788b20c5a48cc11514b9238e1948a2891c30d84188488f873e298a444c357157a2a9208ec32507660472222c445150d21de075889290a711bc0e4858c90872ca412e8ab2900b0ecc51042e184ba0b842008aef14ad1f0607e88c0862f02e418b47a7888611bc0e18a708ed702e43b5455d8aba2b323d1caf5131d1e8645f884b01fa22223cac0cd0c45102653e844708111e3654884888f17065c3e0478781d607040b580f3111d1e162728aa309c51dfe0fb89c0874705ac4fa40ef80520e8c08380ee8eef00e40534407880e291a3b8ca250add1dbe195846d06760cc42cf476d8a2e15323b5c45913951d761b0834e8eb7030413d84888eb3087c388415f94de29f206ec0dd02be25a23abc36307ee2a0a165c2cb08391d3e1cf8876834b06940b647439666139a398c38f07f116461af824b056515fe1ad843f1361016e250805a895710140a6433589de08ea100c48f03ca07340b58201066a12ac5248590840311bc4f941f9840215fc3a181f90e5d15fe0fb81ff0e61025e46f88e308422382030c57f00c1024e04b80930f6108060fd82008e971ecc04e87e08e931dbc399820d0ed51d1e17883b311dd065e0848103108503b640280ed032d1d060cc88528e7f060c42f473d8e7a05f40c988548e7b218c0c389068e7712241c88a9c899f101c03e8a5b099d1cd60f382348e5b25b4582471189da139454e84e3091210441c889ce8bc3124c10785df82d62da450d45d9919208cc45d459d81ae0f0c08c457788de280a2a2c48f02d6078c2ce45379356286a1e5c06900de002a1e2c3c501962d2c31643c59672195a164c6270d7603343284249843614da063c9bb0a86100416480c704910d9e1b38191030a24521b3c83302f2209a162c0ff11190a4614882d4802b0b1400a803b0b0e0304059836712be2dc405383c515d602d4010802305020f2c0aa886f028607ac4cf43cb80ee08d411c81dd03d6267c278814302b2139c24583cb0a8a2b543ab873f0e5215dc3ae45458f161e144b5878687971d6c3d387890a8a1e321e2c03b06ce257c5b880a7018200542c389f7000a013c05e81e70c3608d409f814501c6183c1e58abf17250d9e01d80c1002a0f145b68367178d0f1601d8587002a0b142ef80a7016217840418ba305020f142ec80d701b2176c00545df858a173c5b842c5802a00ec16280c10bbe01ac03280bd03ce186c06b8b6d046a045c10f8b3b029e13c458181b28bbf0b1401d8587002a030405380b117460a041e285e10e22177c2ecc11702b6054411c85d902851c4601d87108bc300ec05380c103d608d42f0871196da27dc2ffc005017917860ad81170bbf035c1b3c0d901790b1600a803b0b0e257c5b880a701620b5c17c82c506ce198c38487110bbe1c94583821f0dc207d439a86a6858b0cac01d8587002a257c5b885e101620be416b80a7058a0dbc2b185670a06150c2af832b0bfe192c55d86528bff01dc2ff86cb0d922eb456e869d08022cdc36a45ff865617fa2f0c35306aa1c12162c32b01620b5c1b785670abe1784162874f15761caa162c0b105ae0cac1b785670abe158c2a1864b15760ed43a4874b058a1d1a2f0c32b0ace157c2f085630a86029c03b872d0cda1b2c36486cd076a0b16144843f14960b12396c5670abe158c28185ff92262aec33745e18cfa2aec36943678e461e5403b86e10da2198c24783670186244c28285030ac60dbc5a983190f422b5c3d145df8da21c243888663043611c41aa828905d610045c845dd83c615422eccb7d09e10f2e01d83cb0501005601d8015125e2d744af83ab005e1cec2ec85db8bfe17f430b86190bea2b842ee45d985ae) (ReplayFast.packedGroup 6 0x83405c85b50ac6159c28189bb0a7a244c51f80cf143a01dc33f86690ce218840f38a8b0c36030411a867308ee137401588e3167e152c33a45b586ae272450e8673151618822cbc66d0b2a19bc33c8357041a123c2da86690b2e19fc238886913da287433985a90c4200ec28589130b9b2dc45c5459786ae19a410680c3153a13b421d85450c3619aa2cac679019e19c22bdc57b0cd619bc33685770cf915ee3af87610ece1d8c394455b86be2a4a26bc2cd059e0ffc03b896509ad151e4c384848a5710ec3b2452394c215ec214451f94f2165226fc1bf125d12760bc817d1101126e2f5866083f307e42f7849b0416085c3a8449b8efa1d12245c48b093622d40bc884e8937064c0be88468917231c4248187114d111e223843887f70d8c15c43db82a2029a1c1c17106fd076e438817b10c1052e175872d159903e60a581db01f21abc36f83830d861b84220835708de070c23a8ab90db20bcc34380150c550e0e2df849b093a1814276875907861a7c33780f50d8603ac0e08896823b033431540f983b6126c0b7811d0296127424a834909160f6c1fd8a9d0c0a13b407c843b03ea087c1c185cf0d9e1a941e187870cf10e0e0f1835715d2166c2b589c9070615142de878d0d8d0e0e06183830f1a19621fdc1e30a3e0d5c1fd816b0aee198c061820d019a075c31c852b0ad6272437e80150d290fee28f83570ca61b4426f80cd06561e0c314859b14fe15ac2a980b313922c041b789fd0d8e1b2416b83fb0d99147e38e8bc10cc1137e368866d0882165c3c144d9819a18a21edc4d909be08e40ed43b987720dba08ec3db03b604743598683002a0b2208ec51f0d76052c1ed86bd0ca20d5c2dd89c90ac6159c281855f0d061ab42378913023a0b2403b86b914fe1ddc05b80650015147e35d814b07b61af419583570cd6147c34d85230d6627242b3855f15761ab2291c3b50d76052c1ab86ad08de07242c682c905c606e435b451f87b61af433583b50d760cac32886ad14320c1e183882887b7076c328814b0d760d5c2dd849b093a2a7430284ed0bce1d6454883ab07220f0c35983db01ea0ca417786ad0a8e0dbc52087ab0ac6156c35b44db870a195a0edc51f03b61804358814b0dae078c24a81ef0c2e1b120edc6010d62052c36b849503de136c0ed851f893605ba0edc6c515a6195a0a5c4950ba61b8c30086f30c1a126c24e848b0cca17340fa84df043e05bc36986a902961c8c30283c30f0e19f20a5c16b0186148c4b189f10a3e077429481db029610c22e6c601092a1bcc11c84950c021bcc2e684950c021bcc27687230cca1b8c306848b13e21b4a138c2710acd17a60e189148a5b14b40eb45918322215a1fdc5e90b22135403683fa8c1b125435f4601892a180435f8495045207bc30086070c1a136c46c4711819e194230ec17b1075186602d86608c0318040f28495045207bc24d86150c3205bc3bf86cf019e194a30cc2290c02079424a81ef0936136c0b78619019e24740b586528c330794367861782d6247230ac655019e1b7a308c9930621183624a822903de08b2296c52d0add180624a8609045207bc24d86e302de1b4c0df86008c13077c371460783c21aba2ccc3e90b3228b2300c16b120d17f63428699043619321e6c263079917ee00c860e8bf302940a145f787a6106a20cc37306ea10622fac32513dd17ce01f828281db03b42f98867100e064c41c437f86fe1cf442f437f8e7e0dfa2f9c0ed10ce062c0c7880c8be30d5c19589bd14b117be0fc87488bdb1234400459585d216522f5c22900cd15de0e1857688d30d54234453b86be14ea227c361089d1656193859481530c9c054403185ba00c22aac3270aa917a61af87688bcf179c276873b0c0a13942f48415000e1c422f4c5ef0f09172e2e58ae88bcf087c34d45e5874e12222f1c3bd0911094e1af82528baf175c4b388830baf175c3e281071181175e08281030f9904062eb81011092041442645d79082220c085888a820304043e045c7841e171623888688b071f943f3817d0fc515760ac89948a8f19ac07586ac8a330ddc518446181ae25f21c2c06707890b862a385a505c108fe1a984431571074608587b6833b00ac1d58a1681cf0d54144848d14d1001e00385be80e30d7c189400781ce17442e785c701ce01c40ce85d305c60cac1ab836f0aca26cc3c185bb0b6e079c2b3855f000e0e14004837916162aec2da80d717322d8c05c8460833b01d42d940718bae01c42e085c7000e00240ce85cf05c62c2c0e3846f047e00ec2f882810b8a0eac1aa858c833b2ddc2e0407181ce17442e0855d00e20d8411f845d06260c44059843b03a20cac0ce87c317620c740e685f2833b001c00485830a3216ec0ce8b0a83a315740388361047e0c4421d83130166117407385c1162e17d40e6831d0bfa160c28c819c80e301c458982fd0b82175c3ce80e7174a170c11f83b312ae07442f28b01048a159c2af85e30bf5179600380090c1a2d4c2b385f90abe178e23781c713c107460e8861480e317242e1855d0bae173c1a9807106c608fc12083b30bc60aec03685b68bc70f8c5af407186c608fc003824100120bfc03845d781ce17422aec0e70ba20e141bc80e70b8213dc2ae8461174a175c58b86190ffe18522ebc5d30b8e039c2e084f70aba0b8c3ce80070012)) (q (ReplayFast.packedGroup 6 0x47632a811d0dbd1f8605980b9104a039a268c0b3017213440734315862a039a26ac4d50cb51f7632d82d10cb91f6e1ae83688fb30dcc56747d7891a124c371459381861b5a069c43f06b6034c2c98ae88ebb1d7400547d195d62f0a3ddc0c30bc11ede32881c30ca51e96313863d0c56187c19c86288e971c9437082150cc5024e049874a813b1fb404e87c88f3f085410d86c289ab135432c479b87d21e923ccc16b123d1e3604f87e084130824327426b84d61e323cbc45109091e364a587d904d2251221cca2308720fb2320c7970c810906120878c8f271fac467809f0f8d0ea61d4815313451e2e12589848eab125456f430184c60c02399c01717191a8e0cb84c689970d142654197868a299207fc3a512ed03f607e878b112103f607e80ff032e218a07ec7bb01fa1f42135c6a3128e09ac3eb46a384ca099c3ed419182f221540bd880682f305e40c8882080c70f7c4bb8793025d017e1d28488803b007401282ba8007017c00180628c93098c12b427b84f6277214bc27b0c9108f62b48579085101861798296801f003c030823c8c930e9408a8a2a852f0bac324405d84ca0a5c1c5805c8c930bbc324430b86161bd212fc25f0dae1bd410786c480fb01f437546478f6e100420186a28c8714dc36746418f321e6c174879e80ff1904321807900fe191a320c6410eaa01f439947c384221aaa3e0c7c10c6601fc31247c180f201ec35147b78d56101438947b58e16091438047538ea62d0a3d6c6f1087e1bb23d2c35d0f49151e38f83e90e0d12761d2811e86cf13bc22983670a8e12723aec12502ce2d240b0451f8e9e03021f0c51f07c10146028875c866f13bc30542e188da1004170825d066d0b86236836b05c20974542476788de071c23d476188da2ab44f58aba8e5707b43958767167604943b0431586be0c523d5c2f1176914fe55d853f131d18260e38a271761181e304860688c7069c231473b89da1cea376c0e70dd90e8e10683a2840307dc10044d5934a06b426a42d985120b623a2c2410e891e8e22c80b90ed60c5c3d180c085b30b64526457593f20c32129c0b704a512a62b283e309510cee2148a430aea0cec4e847a9939a1c5a3d1c845090d1e36167800687630fa41d8478788a6282a3c2c00715d51e0e1db88fc8eff03ac07988828ecf02d40f680e1036d1cae0f68b568a6f14dc4c7472983ee263a126c4e5049a139a38dc1410e52051238cc1411752051238bc415000e271a386c9cf09c11c1621689c5146d1be60e280eb01e6224a36ec16d116d1b362a587668cef152c395463581b200d455745df876e10b22e4c40516311476175842c87630bac215424d892a13da073c65f0dba093407384ef0c161a42126c0e70e2a0ec438282eb06aa1c5c195836f0ac614744dd85c909d61b344b1867681cf18d438c86dd091e09341d8870506ba1b3410685df0e3627b423885a313662b340ee8235044e1c5407388690e1a120437c45df89da2a7438a843b0bbd093612686358c6a033438a424d8e2e1c641d8870507d20d7438a8691002a093437c477d87d21ce23b4caf902811d8e0198bc4890300ec5ce43d589020f523b0c0d717651d4621288d087630a541d887148d7313b411d45c98e362e1438b43b986ae123c0f183b887631c1436e83b10e921bb21d8c3b10b921d4233bc9e50d711726366865f0ec21c5c19580cd0c6a17241ab85770d7219dc4e4836f0df20b8c545870d016a2e3c4b446778ac6159c281855f12262aec03b86910cee01b43bb476187621b3432f84ed153a10ec2ef87518e321d4434845df841a030c1ab85450d22186c35c43b18e36197c10a84930d9a11c450d85a9019a033c28586350dda244c03b83b10e2e177c38c835710d21a443a086f88763286c2d2855f06562aec33b8039015e0b5c17d82f70ede1be41d8870c8bbf197c38d86cd042a030c24984ef13ca08ec35c81dd0bbd1d7e1a2834905691d6e01d88748ea30d8c0f583f717111d26067865e82130424080474585aa001a2f9c2f50be51d0617d803b17791cfe1f7812702891cf6153814686730854061849303c6177a19bc339066e279a39cc48d08e2086c4db85a30b4a26cc29084a7095a1eb4571472d8c0e1ac21cdc1010bae005c1cd4729803a281a304c1e50c11181e30386be830b20ac432818512111aa60c488a68d3711bc2c6449d893a24544308193125119f65a680a68ceb0424334461d8cea05dc30e4675923a0634413449d893a21c40c3893c80af0d0c1a38056821321440848b4d119203f4446467390a204263e78109119117d6352866100fe1c3a1acc3590be919ae339866b102519ce5ac866b8cd606340bd88a88cd720540bb88108c7f0bbc2c646218bfe031230bc32b06dd163e107821b0e710d9e1b0858f0f4623820edc36703b6203a2f4c16b0bd1183601f83c70241180630088ba8b2318342c888228c1b05e40bd88088c0323940be88aa8bdf0dcc52a423789da08dc27145b5817203022acc3630ab1165e2cb85b50c7d179e49588730bce064c0c88943035220d22f3c92b10e605e448b45d38a9619f2271c0f909c516d650e87288b2f1884066867886230d7c188457b91820424426440780fa101a2a5c64b0cde19e433684a10b2e0d5c33d857b08de152c33b80cf087e19c450e84750c4219cc00a86688a97) (q (ReplayFast.packedGroup 6 0x37e24683b101be193c33081a10ca50ec6246861f0c52189431b847113da0d5c20188690b4e18bc289857910620ec403b87c112d218c20d0c35705e614c4238859f0b4a0c8c29081a101ce07043d1865081bf086c33b80790806037c2d38513106213620d5c1ab0e3d19de03086a48aff15fc33b857f0cc61a7c2bfc5d30c7215fc394834b0e6a186c10f84f08e530cac066862b0c520ed40e485f917421cd410f863c8aff15fc31c46f9839e1de22bfc57f0d9e1a940e4877e8aff03342bf46118a4e184234fc6650cc20d5c30f86530cc20ed417988528c7318e4066871c8aff18a42bf86368cfb22dc0ea88a08c7703ac31d46758dbe1b8436186d90dc611bc1ab81e88c872c24392874b08e2274c0d1463f8d4e1bf407583b711150e8e2498471074517be2bb8724842b085410786528a7f03ec36a853f0d55084e2f7869d04261b5229fc5ef0a7d18ee079888c8c3303cc44346038da61b0c0f186ac8bf318ec30f86390c562b8431345ef958e1a7c10786aa84171b3c352820b0dbd0d2e330871f0d9e1b7c35d8ae10e390d1e1a58347056a04f415945ed85d6196a2e6c1ad0e410b1616287ce843b0a9439e421b843a086c34e456f8cc61b442b786a68b830b8c179863289b31364367457f86560184183c307157515be10b8a0c8a970d7425345378072173229ac2ef17690dbe10f836e8a63134c51e84030e5d14be2008ac08a4f1d3c39980c08a0f29e44ec44e389d608ea26dc3b5039224e226ac2eb15cd12b62018ac0862f02e422c83170ed626340db44a983de13dc46c44838ed2051a230c9c905de0edc5364457884223ca225c3750c05111e43780a6881707cc11d439b86fa17bc1b443198fb60c640a5436f89da138a13dc1f30469071607581c48227044c13d436980ae2e620bcc18b02f10d0611988b88643015c5cb41b580ae06d20dbc057036d06ce02b81b28363015c0d841f380ae07ca0f7c05703dd0c5624b84468177015c05d42bf80ae1182101c0fb073507f62f18a9483e308643b041e7846a015e02b81e714f507b61e7890a83cf015c0f681d903cd07a61d9863e83cf015c0f481ed0d11048e10a848d06b611c4181836b024628e20ecc0cf0c99071610c888681ef03dc08441ad8cce033431e41a39436294436840d385ae2bac05740618c9e0334312405780c21c7c02b80610e42018436f80610b9e034c0f886ef0cc208540ee81ad0c86152a091c30301860c9412e83210682141c15f891281a7079c349806181a6018433280cf0de5034e03081e70d2d018603080d302461b0c101848d06ae077423889b910d2168c2d589b30a6a1e6c4c780cf1672196c325864d166a1962091c0570dca034e030805701a608a42798123019e194c0ee848f03fa0d5c0678471136a14dc434843b0a96120c32c412383fa0d5c067848f03ba194c3318471065615fc434814b09aa1d22069c0cf0ccd018603080d30dae018603081230346079c0ee87a301ce1a14191814b091e0d5c2388a1b041e167c2d482d705c6142c326868d0d1e2a0448941a383ce015c34c412380c2015c27986f50d8a0d5c0ee8a1b0b4626cc4d4843b0909018603080d301e9018602b80f503ce048c34a81e70d0a0cac236848f06ae286c10785a50bda167c2af843f1576039c334802f01720c5454680608247079c34c40f589b61bc2069c1e70d0d015e0d1871f03461b7c06981a3024608a40f881d90cf219840fd85cf091e08a40ee86cf0e52071429785310196140c4d987a3122628b438a80770e0e0d6c5df84ad08760f8c243805704421a9407a887680af01b402b80a683b319842e781ad81ae203406540d38346034c38e41a3824608a40f881230346200411480cf16e60f14329865503ee06b41108b6d0c9e1be42a541ad83ba19543d1865f0646052c32d806d091e194c0fb83570fba0b8c1b785650ade26cc29a8ae9095a263c21d83e30a96121c02b80370619068e06987ed0247048c0f386930246079c0d1879483571994066863a8347048c0f387e3153a06ac27681ad0c0a29fc33a412382461bba02bc06d165600cc4fc8aeb051e049402b82ba82471bcc2e081f10c3220242a581230346121c0d58806834707e4110854b01ea1b1450686a082470d5c3d183c503ba048c21d844b08ae06b40d58717018200cc4fc803b0fa204942a487910f1e17e4254836e82470f141ab87a303ba121c407867d074a102c20a81a30cae1b1436b86ed0dd6123c061830305c60da45a986e90ac6159403685030a4e26cc48981d9095a01dc09183e3014e17e45e1467d901e121c1e287a303ba195c36286d70dda123c061832302961ba403682d10dd60b8c5a985630a06149c48981d900ee048c33e8164901f195c362820d0dad1e4619187908347038c0d189cd070d203601c803717922f1a404c03703e20f1406b8039178e17045e4480781e6040230cc0d30de115c62b883108a7f03cc50640d388e6034c3f183850cc9034e40487e3100e186419581dd0caa0f1432981c708de07dc069865f005e14fc2a5480980b6201e3f184da9003033c33247ff8de21c743f6c0cf0cc51f9e181835b0aad1f9630c86ee8fc707740f386970d261a543f086868f2b1e5432647e1891e1f84195835702961a3418a8ae90b3603042b589c906de1a2c179803b0c450c5621d843f0629) (ReplayFast.packedGroup 6 0x18411a81f5047613b4073803703da07c40d0806d00ca2dc41b280c50b7107c60438784834300dc3bb80a70ba600ac0d041ed890200ec0038bc8834306840f641ab81ce02840598037046a07d4030823b09da089c11b81ab037a1c7a0d5c4ed006e0d4c0f887d704821b4c0d586fe846f120401d8587046e001c5b8844684830d4c0d185dd0d5a171435941f183e21c9a10cc2ef0d8d07c619183530d8211144b785651602272438587410e0102860f880610f4602820f8c0a101ce00dc11a81f500c208ec2768a8b0ec629fc06085d3044e00ac0f881ed0e421c7c2e786cf0e0e151c37d89f90fa211c417483b705fa148c1ff854883db00dc1a9832303da0c8c1a987010f6a0edc4e482ef14cd07c6060802b00c200dc11d84ed046a089c0508a7f0ba61d8c54580e703ea0684091c7210e3e19842e786cf0dbe1bec3e8832502460bdc38741a1806e0d4c19181a103db1f5c0f6831f08e21b1c1db89c905de09c20f6c59f10d20b5c2e187d083471b0c2e286d88343175438087d1076e272417782f70ace1dcc38940a180c200dc11d84ed046a29fc22f80c1044e055c05280a104822f0a0abca53024a05540ab874513f101865a380610475063633d87430add01860c68037002a08d45bf84dd0342174c1e781a301e601820d1c1ed0346242c36741ed92161b4a0d0c0d7005e06820d1c037002a07c432981a3005e07b20f8c0370ec600540d1802f0b6a174c23b83cf12161a7436386c316160bbc2d088ef0d960bdc1498b2e8347039c1ab8037002a068c36389c905de159c2838a12834711bc15f81ec831b068c2ed818d0b75068e0d181ad069507b60f685d2835b00dc35f86bd0ca21ab43578357018611bc10680150d6627240f485630392140c2e985370191068e1a5818d806e005411a81f502f21c8c3318b090dc21bf40f183570186123c29689c882f305e436986030d861b1c1ab84410b9505e60e1846f0cea15dc33284af0dfd04761de8a0081bb261c262816e80f3207c0bc818d02ee200a030c63f0da100de03c81eb066a018401b8660813711b4195858d0666288203ac1771159018603a803700f207ac0308b37046a07d40d6866308da0cac179865503462b9c2d2835106aa0d4c2af865b01ce11743db87ab08f22bec32c4061813601d401b866300c200dc329846d06560bcc10c81f1050e2b243b78a1106660d5432c84cf0756192c32d85f30cb9026e03c81eb09c606b203dc43b06d101d630f803780f20cdc18180dd05aa01e40f580750c721364066811d0e42286c29285a50b4e16a4164855f0af2142c22e891301ce01ec04d83270e1e2aec2cb80d7006e002c092854904da050206ec2d500f207ac181823500f218e426c86450c7a18ac31b8a1b0926149419585a9059215ac22e80e706a603745a9430380f20b540f583fc85ab01e4275860a850f0bcc2564237878e183401f8a75050106861cd81a084371be43bd81c10f1106ae37184ed0e4e1f5c2e3407980f206aa10bc42711a106ee0b6837e834326b41e48baf089503a60c6883e81bf1b5437285ef0d8101e607481a100f2037c0dd80d70376183418b80e706060d6c10b86cf0cc2173c31b87210dbe1bec1b689ed091a030c17883250246168c2d385570e1e15e4143803705820b5210bc217019a079c2988652842f18a429881e6837706ec0dec6cf0cc21c8436f83390d7506ee3d28357035a0b24066848d0caa194c50d821508e205ac2d288690a4219640de803f078e2a9a074c1a109e2186c07441a180f2087c11b81e701d30d2c07480cd0592195433185770ca503a62fc862880f3037c10b85cd091a01e433086530c3e193c1ab82f308e2158410c840310d22b042d385f10cb20c6c2bc8663007e0f1c2038a3b0506103432e4079842e173406f821b087e03a406686cf0d4a28f403c85a90a16244c36f40e98b9a086c24686370c520d5c2388a3d10d2168c2d2862f1366148401f860d078e035c08f862701d206ec0de81770341085e06f841309da103c10b86610b66187c32c835705e627242b4857909da181439d83ab077a10b41ff870c842f104c06f84ed081e2a74302873b077a085c276861b09b2033416486df02d61b7210bc43b0b5a18dc31486250c5618bc3868357042e030c2d085450c662a5c313441381be10fc33086530cc6195423785770826194221fc63901be10fc06686cf069611bc209c05701ae104c15fc0e706b60afa21fc0df0c6e18a41ab85f908de015c06b82bf082702e45b142bf81ae039c1cd843f135a0eac15f80b30151103617a865a81bf037c2e9420f951e1db425541a182fa1d9206fc1ab0342083c06f43b181ee0d062938484841f015c1a086cf0e421b7c35d81c1041e17621a0c51300ae2c340d683b1041e033432881c10bb1037e06f81a10afe08d411d83410d9e19842e786370e421b7c1b680c3067227b43eb86bb0b46169c2d487a30af2142c07389130fce01dc03d809b050e1c3c16ac2d507fe104c206870486830d043d180e70a2614c6191835703ea2c3424781ad08e228f42cf85a90ad60bcc06ec1f510d22c042e0862f01ba18c21a0cb0d0682144e31480cd0ca50d061d880cd0ca2078c0e083408763187c31e83390c4d037e2bf81a10b9a2b2c06f41a18afe2a7411b84ed043e03cc0d080570a4e04220d0c6b90afd))))) (q (q (q (ReplayFast.packedGroup 6 0x18401c80c30d3219342db81e70ec600bc34883530d0e1e0406982268153030c342832b00c2037c10f86870d020c1c3348a7f0166039c34b848f15c202a4341802f09a21a442138a1281cf1a1c061868509d62794341816d0bd102a6061806106561a1406f821f0d020c1c3348a7f01661a1c2378357091e2b84341802f0fc2134434884a30151037e061868503ce1a0c0e188ba81871a4c0ec868880c70d5c5c040618c462c44349405f80be1c1c16e870e80bf0b8c1758702806f246c4814015802a23bc47b842311f1005600a8427084a23fa00ac45711e1002656586670f861b92003c00700be20b400486cf000e002438e86df00be07ac01b860b08ba005411a84eb01ce1e7437d81f50e42294424985a30b4a20144b7853d03920f8433c8b510e0d017e00383370012001c01b860b002a1aec275871d0df61c8436f8b830cc10026030800900be001c0f5803708ba08d441680e703ea1b8400a86d106a6124c2e286fc8013017c00480070c1613bc35e406180c2017c003860b105a13ac39240618012001c30584eb0d81017e003805f08ba039c1a980370c1613ac56d81eb046a07d43b18473002a0cac113806100c6030c32a84d50cb5018e036836307ee24d403140c386a60cac06185630aca159c4dd896f0a7a2e1436c83e10db5030e4e48b010ded018e03683f7028a04942ba4061800e017c22e80e706a600dc30584eb15b611cc00a85d50daa1c0423a81e908760724395867e80bf001c239800903d600dc3058015046a13ac0fa86af0d821acc24982ef02ae0b841aa86b7004e1ad2004c007006e182c27581eb046a089c00484ef002a07d402f803900c21b4437085d10dfa11c4249886906aa0d4c38480e700da094c1864061806e29fc05980070c1613bc00a803909d607ac11a82270012018407380b7179216fc29285bc80c31e9c10c89de80bf05d402f832b08ee01842498a4f0f6e2882030c4770d861b6433781c105de026a02fc1750da21b8433d81c10c85002601b80070c1613bc00a84eb0daa1c943808adb0656070c0f489e3065e0d542c0870b13d2009c389400780121c7c004800700c2015c0de4009800e018402b81dd00121c9c33286d30dc61eec35f400980c2001c02b81dd006e0d5c00486af0d5a1b04328858f091e27b40ab85a30d6626cc3a08acd0d690026030800700ae00dc02f8063091e030c119822701be29fc01c80b30bba039c05b800881bf174c1a0815d0bca0422061c03700c2001c031848f00be015c0918a7f007202cc2ee80e7016e030c004cbc9001206aa061c06100ae00dc0b68039000e05e424781dd01be2f1c09c8777016201dc16580c30cce194c20187988187030c06485050a1a14a42d581d7137e05ac36a412380c2001c01b806302f2123c02f83570ba6048c0c6833d0186199c3298471162a21a432e84810cb10636247803706ae0184003805703ba063436a81a104321b1c4448329164a21a4073814b0aca159c18f86c9136614f42958570834300ec3a08b9d0d920c64365418d82d607040b6890882f3085436a820d0ccd048e1ab803701e6084c06f85d90a7e18640e28403020611843e4803b0d8d037e355864f06721a72031c3570dca1954361848d0e721e7c1f481a30e821b6a02fc03700c2001c1ab805709e2037c00a8239091a05e437e81f50b8a1b42003c0070e3e018c003806100be13b4207805701f213841b7803714fe00e454e860504a2063202fc06100ae1afc02f803680c7174c003806100ae199436986e30d7e070410685d880bf1c8c00a8178800f018402b80f9006e048c276836f09c21cec54e860500be1d6c0608973031a26641a0858700c609fc1ea82f90286001c5b8418d8182015c1e38bc7027604e406c8bab0162029c05e82fd0ab602320aec3b10ba5048e01b801500c2015c07c815d0246087c0c6803909ce105420882fd13020fc4057418d806e0574091806100ae00540c6821f01f2174c10d84e7082a190417e88be831b018402b81dd03421b8438486fd0652052a091c03700c2048c01c81ed02722aba091c037002a018402b818d0466174c091821b1191048e0308057024606860bc85bb0359048e36881230d4d0636030805701f21d0c01b8015079e174c08085d7006603941bc818d0436082c45d418d80c2015c07c81ad02f206320aec037002a018402b80f900da068410f820300721ddc273841102ba2602101c03703420b44003821f002a018402b80f9079e174c10180b3046e039c1298aeb0eb908de03080570696018402b81dd035a05e42a8848f0dc1080e03680570182139c5a48101040604c44c9816101460ada0d0c03700da01840d081ed806e005402b80f900721ddc0f6823309c20fc44c089af023d07b62738af1093a26020d0c03700da0054030805701f2174c07983cf0202080c2eb899300660adc07282f706e60dd420d81a1046613820d0c06100ae03e427341578b8a1ab2091c63b0ba5028622c831080c302840308123060a02e405b81a1006e08ec27681f102ae01945b881ab9616257c2ea85bf0b660ce42dd4157806e08d43bb8157014d0686030823b09da0ff2091c0e700c200dc05080b3047613b411a81ab0ec606842e78b71044e2bac0f68777014e1bec09186cd00560edc2a787068343018411d84ed046a089c01b81ab0ec6) (ReplayFast.packedGroup 6 0x984020808080b7016c033866480b7080402d8654801b13dc25e800d0582077406581c90cc6198419581310cb22adc32d8771160104c60ee85350a6608c2088c5930cad035605b800a812f0af44c9400d812e0b0400384b9001a122a04bc05702d900b62f686608053281c01080c0801b015c0068919034a0302006c0c303de030c25c800d09d20b04111825f0c01003602b817b0042281c08880fb016604e4098891901aa030c1d580970582015445381ed01a21fa43e288831132010c00680290059025e160805503ba1bc437786d70d8a0cac237816b08f6146c0cf4055812e015437842bd878e0af2186c0c309e905ee00384b9061a204c0bd82c0861b0b040bd88c70d520b020c4c1890b0505f606184f682f705f40ca817b116905f640e817d102106260c487f302f61fd20c4c19503121fc2183c00b00a7014c4bf430582aa056412642fd846a07cc0cb4199833221e40c18856833306640bf89208193032416941b180f206c40fc42e18962127a0d9c1b303f101e603c881e82071f1c08188b885b704ac1ef83d30245075644e81d511590b26061862c83c7078c36b42a9819e187a14cc0c30dad074617582f30c61043e08781d0842706dc07681f983f20b22104c2db0531081e274824083f31c4435d41e7851a05720ecc175070504ae0958122812f073404b40678186019a0e1c43502b9061610981e680fb01f4350409580de02520a2c20704121aaa04ac0d9028d024604887cb012a1eca048c091055104b60f982b6808b01140054097837e1b4202ac1c30d8900be02a802f00ae149c0618987058204b411081f9012d04b602a802f00ae149c06181ef130e0b040af822304be025e05f806280ab00bc02b8527018607bc25a84c108a60b04060862100360d3c02a815f0446097c0a288ba80ab04b402a814280c716440c2402f812e04b402b80c3078a29fc01c8a8903b204e406c8251017a002c03180b10ab600bc17e41d9807e25cc14040978186025c53f83c4812f0f1c02b80c304a2025c1838b2d03dd025e06181ef077a11fc02b80c308a6130425a81d90c420c14111825f078a025c170430781b202f2182c3dd09c10c0e18188c3116205ec40c430386060c140bd881b0842205a182c8c108422312181c8b3084222ba04bc12d024e0f7404b81ad0285025e04b811102c50b860618bc707890b760c684e6813323b413288f4812b02543d8409181320242154c78d0ff904ee06183c4825b04b4003410d8af60434424412d82760b0425d84bf02590a7e154829e85ab187c065862c8453032c37741c9837e07343a640cb819e1b3c06780cb058206fc0ee872107461b7a065c229019e032c38e82d503dd00be01c802f038a072216ac229141e0b2c11040cb8bd6032a165c15f14150b0602b86bb0582015c164c0c30d610b0606780570ca102463fe80910fdd0afe38f8bd10ddd0a1e323890284f71c84200870e84e3196c38380cf0dd1040e0818884805f18d4017426d868e00ba129cad9005d07ae0f5802e849f120c017421d843a00ba0f3c1e7005d09063aa802e83930724017423b864200ba11cc71b005d08de38c802e846b2b7c01742338e7e00ba013c027005d089e3ab802e837b06f4017421f8e6e00ba0d6c1ad005d086e5a2802e82e305c4017421987de00ba09dc13b005d04f609e802e81b3036401740e181c200ba09cc139005d04ce099802e80df01bc0174135826a00ba098c131005d049e093802e824b04940174129825200ba034c069005d035e06b802e8287050c017421587ea00ba109c3f3005d036e06d802e81c7038c017413f827e00ba032c065005d01ae035802e8407156401741f387ee00ba036c06d005d07c60d5848683db1b7c0b586ce8193032416041eb81920f2a0f3c0c908710766064879683af032438641c981922b120e2c0c9171d070606489da837b03242ce41bb819214ea0d6c0c916e106ae06483c28353032459341a381922a820afc0c902bd06860648a22832703244e241918192114205dc0c90175063606489ce82f303241f5417181920fb20aec0c9070d002e064800a828f051c017415782ea06ea030c5e700c2063c0c58878800f001c0f74145828a19c40e086c4828b072c0df866c82831654325412d90a223240c9890480f301e40c84123828200ba003c00703e503de43d887d096e21fa073c34515c9037e0648aaa81a706a40b884370991032609680c3800e00ba054c145005d026e0ef84430c11018e0f880a680c321940cc8932805f00bc2fe864d00c22d3c344406180c200bc0fa827a80c31934349802f03ea2c1c558402f8b6e030c017806109da1a1c3ac8a9d0e7602a4340864d0d161684347840909da102a030c0c3005e026c34580610d2e13bc05440618d260d5c031869101361a2c34c8685005e01843d189110c9a1a0c3be868c80c700bc04d868b01861a4c342869908e201841a983230c9a00ec06080b3015213bc34b89ed00c6168c16b824e815300bc030803b0182103c4fd84850cd2264407b409b81861a4c342869908e200bc19482ef00c6193434b882d0d060d9c34883530f021a1a017c6930d2a0cac342864d01521a64017866903920ed455d8a210136160419f82e305d60bbc28180c90d1e1a34517868a805f1a5432680a90d321a14237832b005e1a0c2928686805f)) (q (ReplayFast.packedGroup 6 0xd9a07bc3bf06cd03761dd836681570f041b3409d84f20d9a048c3c706cd00e601c82a881030d8c0f983ec80ff06840b8832080cf0204098405188462312025c091008f02ac154403f8076030453a80d509fa117401283a1163a18444c6803b007e011c049804d00a1011e4ce8499092a125c0d1822304be0a0c16b80471466019a023c09d055100fe53a898d0076035422e802507422c74308813300ca2bfc025802f008e126424b81a10446097c0d1822d02c2047c5d3807f0ff500ee00c803b074229d44c68b1d08ba00fc308403b908a00640e8843b09fa0e7451a8b1d04b600ec01f8277028203740a183e3096e066408580f681bb117425880dd0361050e01783070285074600c81d108ba09542fd822a83a307442fd80bf13ad042e49b810b12b1074600c81d1045700ec12741d18032095c1bb81d903f106fe24581f8835b12cc265419985520bb40e88706830f1c7c400836e824f035c054412183320ccc16381870579018e093812080c3018c27e80608277023c09d412183d206b409d410f88fe009e0908141004e043c2bd87cc80cf0e6c186806703da196c33083c50cce19741aa832b045611b42974119823206fa1fac3b307350fce11084e4850b0a1409840c38a32030c18643f1879607b2140c28106cd0fbe0d0836306410fb624a8320850b0a1418841c5838a0aa2053c4e70795024e053809287b70f6c0a8809381260aa21f5c23108460c42171c6a50c9e033c1b842c9846209841328326850b1084130426b850a09ac1b3412987060b8c1c2402d805a04a427c42a985920aa431b43e185ae0b3209fc15903d1030e061813e8223030c088405581860152138c0c304e10c16061830480fb030c03e42bf81860afa1efc0c30fc90c2e061830a87bb030c3d6407f818601fa12fc0c304bd0f56061875287a7030c4c543d181861b121e5c0c309e5089606182248443030c11042238186088a08dc7bd023605021e4c35f01aa07ac4c443c58186195a1e1c0c30de90ec601d8366875b0a141b3431986860d2418c43a3807e0d9a16fc2df10850e6e06187fe871b1e0c0a0438787a2238a1c2c0c30ddd0e0e06186ea86ff038402b42c3858613740f64379880a0b7c2ef84610ae60cc42a185c886cf1bec32c80cf06cd0dd606184a8842708c41098267064d0dc606186a086df030c379436781861b9a1b2c0c305ca1baa054c0c30151063e4928181107904e609281e881d304e40c780e886a7030c374426981860e120cdc8df0f9209a446d416181e20582003c007033505ee003817a84d7001c135434b800e1a8a040c0070101067e003819e8363001c0d842db800e0b6a17ec00705f902560038094840f001c1034235800e08d2113c007044d080e003820281a7001c0694061800e018206ec00701b9076600381d882af001c0ab4253800e094a127c007049d0876003821c868f001c3c94241800e090211cc007047108de00382368467001c1194345800e19aa1a0c0070c390cfe00385e6867b001c218421f800e087a19cc007089d01e60038078845b001c1164337800e217219ac0070f7d04ae003812a8667001c4a1432f800e24fa193c00711990c9600389448643001c264431f800e130a18cc007098d0c5e00389488623001c46a42ff800e254216ac00712a50b460038836858f001c43942c3800e232a160c00712810af600389168557001c3ea429b800e252a130c00711a10946003892c849b001c46b423f800e24c2118c007119d08a600387f6842f001c3f54213800e1f1a104c00711450806003889a83ff001c45c41f7800e25320f7c00712a907b600388d882f3001c0d08179141104fe38b824c8247001c09f82ab024507a6003813e81db001c07641e383e605aa081c007020503f600380fc834b098c17f416b800e048a0a3c26304a104c600388d28003000427d838d00050436425817f115902a639686070349026e0038b6e80b7001c1094057800e051a020c007015100be57681c0804f043402d400d9336183a003c02f0136001c1b0813b01861ffc0ee86550582195c0e68027001a015c329816d02d607dc49181310446088402086588137077406182c10ffe009c195865f0cae195432981f70135077606183850ffd07265398b74837f04040a0c0c3028106e647e89010842240a0d2c1e30de5067e40a881d031e204a0cdc37d06ee0684101417b919e1d4446a41758bc6064209cc93d033620ca017c02f001a121207ac8df04ca236a065c44d08b60572040c217119d00b6097841f15a1009e1148660801b001c061802709d203d401380cb001a1982013c0c30582077401680270dad016e3e988590f7100b6061825f01960b041118653037e22ea006c0d109d2030c00682d4804f1bd436281110bc1003616080cb0ca6198c23781bf00b6126c19580cf001a19644f081e90b020cbc19883550a86196c013864f05a227a432e40278b92009c32e400d80b6126c067832b08de11cc0ba80f9037e00ec020864f03fe020432f836112220034016865b06aa2c04309869b0aca10ec1d5854111c21324519824307c6082432e408180762812020c5b10b5e11bc0a481b90cba0b8c020823f0cbd0106171832b011e11bc488865b06aa2c0430982890d36158c2b2843b087a0eb42a1854111c2090c104829b08420dc416182c70a02) (ReplayFast.packedGroup 6 0x22b40e9829880ff01e40f9801d00a20054003801b073601bc3a3836302ba022c233400786c6001c040841900fd022e0b08a5e80eb07cc00e805100ce07e405f838480a3022c03781f9003a07cc06c809501ee0e94178836f00ea014204ac1f90116034c06c834501b600740f980950036098c06580bc81b3022c06980db00de006c00e80d905e203dc13180cb130503660fc801b003a015445f40d383e601bc03c81f9003a0d8c02b80d300d20bc410f89870219034e00d807900d20d8c0f9821f0116007407b80cb070204aa065c36303e6032c3c58a5e811701e400d81f304720dec0458069025d022e00e81f3025a264c02b4079803607cc0ba806f00360e6c0fc801d03e601e40a08237039e0ed414c808b01a60e444cb805081a7019c47781df06c9022e14582cd02b215b203cc01b03f201540f9843b00de006c1cd81f9003a0d8c03c80e705660a2c146808b07560c742c5856b00a20e4411a83a5142a032c0e184dd0532034c26f80d10d9d034e1b286ed16a60e12045c74707460eb203cc1f3003a25d40f9809500360e740fc801d03e601441d2878b0702070c05e834480a3230c02888be80df00740f982a9064201b4037837f00ad01be00e82bc8037006c037801d03e6022c147831900f20364005408b83d60952037c01b00de001c0bc406f811601bc22980bc81170074069401b803a022c00d80d384ae04b42ff80230015006e04581f9003a0d8c0f9801b0406034c12880e68037022c229801a811707e400e81f3011608d418f84cb1752261c0ed408b83f200740f98345011609544c38320817f077c14c408b803a07cc03c8ba91326039c101407983f2007410381f303c603b423f80150752046200ec1f302de03940c181f90322050403c81330e9e1ccc4c982fd003a081c23f83030752175a00ec191028203940c181f900f204cc4c982fd0736073c1da836303e62e3400e828b000a1ccc3a7816f061a022c0a1824b030101e60f98057030601e405f817709620d8c017801a82ef06440a081f90736073c0c1843b05ae07cc23e85890af227fc1ff81770346092c0dc417784820a640fc830b03be07b205fc079032205040fc818301ca05bc0bb80bf0ce505de10381f308fe05dc0bf81a3076e0cd20bfc29902fe0cdc1d4810082ff0c2c21081cb03e105de098817f10b605dc435417f8262062c0bf890e80f307e40b78078832306440b781f300ae01a40fc807901aa006a0c8c18301ca0d8c0f98133073e03640c88143034a114c1278a93001506960c881430306039409981f908760b5c0f9839b07660694120825b03da090c19e8a6b0b4906960c180e5026606440d28277061a024c18283630962014c04641a580720646072813306c607cc0df82bb051606440d283a2832307cc072813306c606fc15d828d05160bf4549818304fe09640c8830d0117024c182808a84ff039409981bf03e60d8c15d828b034906fe0fc816f068a25cc0c1c0e5030606fc0998993044d06fe0b781be84a3264c24541f183be09420c1c007010207cc18f830d02f30a1410140e583e605e4003808104060c7c24c80e503e20c32072c36303e6078c0bc8321003a03940b78a0703f205041db826111f6060c457417983e608dc19c817903c60e7c18987d903c603641b181c1834207020bcc1e3073e0c4c07280d9049e09fc0b7836303e60c540bc84b1034a0a2c0e082ba82f30e7c2f18178867b0a6412f81df14a20f0a189c363067201a415380d506250ce60f98040830320bc486818104a109fe0f9806d00810396072816111c2078c1b1827f0e9e07cc1d1825901960a340f582ba84b303dc140417581020c3418f40e58712078c0b781a3053203941cf874f02ea08d400d833882eb126424b849504b205d423340e583e6001c0408203063e0c84186849901ca0a1624c81f081cb07e41b181f303c600740728a0706e6105c14281df06160cf444f438982de0d140fc416f930e05ba1bfc0390e6505be003816e86ef13f4060436f87d604c21b3c06b06fd0d2e0928af2836f0244243410f8072050205ac0b501c219cc08781b682730e9c1e64113801602d401980c081c7002c09c80e302260a5c0928164869301b4056430784f20c1a190c34306920c8219cc4b70081055e04088e1007e055a199c0930106002a11dc12504750c1e0a182bc86030a9432442fb874a0f32158c16b056207a2024c04915e50be60f0829885ef015c1c783cc85eb042c0d842ed83a200ec11540ef880610b4215838907ca134c248814d0a1e03ba170c1f3063d0b4e08582d2838b09dc0e28046858f019400542bd80da02c2154c06d04a90a6630a8298850700e4060427f82c20c4a13ec22b16d606c2047c08f0601069604781a48117023c04540b181620aa2056c0ad055102be05782a88287050c154410b82160aa201ec03d055109e61d882a880db01b4154427785ee0aa2051c0a30551029605282a8806b00d41544087810e0aa2032c065055101ae03582a8806700cc1544085810a0aa2041c08305510436086823084eb19f40f6426383e60fba12dc3630695096621982e084af07cc19c425583e60fea127c26304b1092e13183ce84570a0c1b341d184fa0d9a0d8c27f06cd068e17a8366833309d41b3417184ee0d9a0b0c24b06cd050e17d836682170be41b3403d807a))) (q (q (ReplayFast.packedGroup 6 0xf2009c06d009613740c38045000e014c02e81e90002005c0bd801305f2012200bc06d03d2000401f83e3008a001c1d58017011a0a3c15a835116be1a943878a410cc1005e03681e9000209b40238775002e002a02ec06d007e001c4bd80ac80a71374235404b83e600fa022c06d008709e4058403387960c34154806f03e61154190400f874a17da003c033052a01b402280070096000409a826b00a60c9414d820904520e2c021800f076e043a029c261064e085c100804300b9012e030817a800f018c003804503e6061c02983e300660a64054848f03c20284376835b057e012c1918b230aca26cc123848680c701140f98053015201b4119803300c610440c9848680c7011402981f300660f2c2444061827e02b2029c349010e01dc1cd8033008a07cc0be818712360f7c13483570cba0b7c1834033808a0e3c01980530496265c003805584f206c2029c06d00a300e40584033806601b4029803900a2045a019c06d00a607a4092800b0282014c022806d03e600cc02880b5015203f2029c06d00a6005c058405380da011409a800104da013e00580830ee9012e2358128808b01b401fc03f056d00f604c88fc80330e9408a83cc802723ac47c826511e5001e0028001000e004c01e801900a61ef201ec013000e03ec000803d043607a4031800a807b00040804013802600f40008061056100f6003803d01f62d0201ec013000a001c00087a10192017a009c00701f600140278001003e0064011805300260b14061847f00b500361118168800f0004006800702c605a40a081170032037a009c0050002015c01e81e8800f003400280010282004c00382b102aa07ac02540078002004c002804502aa00f400380ae808b07a40b2801f008900f609b81550095004e000801303d2049400c800a802707ac00c8005009e1924009803d06960592006c005009e0004029800d029e0ac432480550746050202ac001000a014c006815b000a0004029814f000a00040f4805500c704ec0324055856201cc0f44053803e0064028c1e902a2012a006c051000a013c0008063028203c40ae8053001a0154030c125001501560228166801b000403180f100ae07a409280c5167600340fc8055067d003605d800c80ab07e405481f300c1014e0008437086604840d94051800a013c0fa814101e20b7412f404f87320e4c00a404986e210141c1402587b607a2002c005033205c40008026800b00040028049004a05aa024c0050002007c0f440058092006400f80050002087402b8093011e2cf404389788093002c002c005004a0004024806500ad01260128001043a001a01fc00100ad00961cc830080370f541e2400780ae05ac00f804880030004033807d12e60302000c067003600fc00082a3054e0a940038487012e01044e5801d079603e402980d4803b02a40f6401b80020b5c01f8067000e061c0fc8243073611040be801b03de07941c2832b164615942b3896f16420c240b086ec8037019c003804f08c900060338007030e07e4000839b0882006c0be89048003006c0338993036e00fc000801b0742009412783c91395000600d803f052a019c0fc8025000e264c09e82ad0542000400e8487090a24641e5804b01f206a41a7401d830e0e6c0be844103de25740f282ef070900060c380fb074606dc1cd817d088200743ef80010ff1006e1d0802500ce001c4c9801b08ca093c04b83a30455006e01f801b05420ab410c813d0742009403380071326013c224815d0356178c1e580f9069e02a403e804b068e047c08e804d038a2a7c578404f861e00fc0b0806703f2001c1cd8463152a05f43c583b3031e07b200dc067000e006c4d08465007e01f4012804f00d206ea027c04f0015006e033803f004a0e84028824f06be11240f5801a80a3019c4c983a3012208aa00dc01b03ce0ae201fc06713260e8401286490746001c0c381f9007e0e6c02a8441018213f411f81e500a100fe1d1809106ee121a003c007007d01f60338993027600e2033c07f00fa019c1d080250c9200fc1cd818707be09a41e280d104f20b1c199407f80fa019c01f80d701e605041cd826905c6194c075817d111901f603387a314e901e62cc829880cf07ac06b808100fa050404e827902e2019c243839b076a09a447782f30cc1019e040807d04f201e40b88299034e019c1478255057204d413a83cb00fe0754118408984de0c6c139408181ae147c044807d053207ac04081ed05c2061c15f81e1078a03340a180b081030e840458081035a0c340cc8486811705f41e5848701ba0632044c08900d2019a044c079004a002c147834f009a024a03ec3a1004a0a6406b824f08ba1dac0be8375049605040c3839b09b607841e8407986c60e84012835f049e0ab415782a300ce01e413c804f8082013c0254079830e0a6403c83cb00fe0104118804f024a07842b6807d0ff901fe17982e5057e1c3c2b6808908d6082c161407991ea0bcc15f81ec80eb0edc4774067804a002a028c269078900763fc87df013e257200dc01d074a006a00ec0070152019a00dc00701520dba003c01d03e6006c03c8051002a01fc03a800705b501fe0f9817480eb0074028801b073601bc3a387d902c20742003c1f3003a014400a806700de01e400d8007073e01d40d082f3046a0f4c46e807f086a) (ReplayFast.packedGroup 6 0x5c1ec8019002a000c243843b07ce166c2b5855316ea0d6438a87a3006e030406a8085052100de05280390e6607a2015c02507d200d40988015072e00aa01ac2f9000100be117800080570e3c2434023875600ca00dc02505d60d541cd80150c2e061c2b4802d0af2002e1d5842c80030a641e281dd004a0e1409d82eb06aa006c1e1800113920ca42b3853d001600ac01c8141076e022412286ed0f0e1e8c0c380a90295002e1c2801b0786002c43684e914fa283c01b816d04420c7c2088184801700941c28329030e052c06080a901661e8c52286ec800300941e2838507a2083409d811106da006c1e18279006602ac0008383051214241b8800b030e123c060803d0dda035405b80650665002e4368a7d02be05b43d440018276042c01283d1005e14541e2838505d6083409d8279045602440a08001059e00d403b808707fe20c41b8400184f20bd40008293022605b400581f90046202a017c02500360f0c1e2838505d615ac2858b5312261bb409d80770f46042c13c82cf008e03e41a1802e803700941b584cd0532124c1c2835505d600ec1c1803f078a006c08880cd02160f44111847114361ebc2d18a9909ad00fe0128299070a0d544e485631376286c1e8403d804a0bac5a98b670ac900ee012835505122c52019c033045500de012843b08a611a43764015802a0e14250817d013500561cd829907d20bac1ae86170ad215e401b81410aca26cc1958015077228b421d83dd03f2035c05c805a806f0ed4217403582160b3200acae9091e078400a83e90a95004e17782e9002500ce00282808007000c59e402d80060bb2014c00304f9009e001803a804b000c13840218006017a00ec0030e6100660018b30802f000c1fc401580060d4a009c0030e0d0046118822f117d003e042827900aa02c400f800a801b0ca4056805916ea159c29e85650a82158c2a182e706aa0a240048585053a01dc1ff83e3015e067400a400983920b62003c4dd0795000e09d8007000601bc0f9836300da001454983670015000e0038143001205041db818704ee0b5c0368003070a0034592802b0ac6024c2818077078a0f4448982988007001c0a1800902820edc0c3800305f20982006c383070a0e1c592400980da00e4004800d0006049c0084009801e0034001806d03da00e40be80090023009408d400f87e200340c38007079601b413b814305ae004c4818233082e0df4078800f07c602a40de83f50021003e0938056801b001c13b800d083a191c1e58902801b003c001800d0072009a007c003000e050c0a083b704c2001c0a182770282003c17c8186801b000c0038277028600340a083b7001e098411788c0801f0e0c1c2837906e100360018007028600241cd817d0766049c0fb40098006001c0a18039090e03040a38021035e07ac05e800b01f2024c2ad804d053d000e007800300da001c0a18187001a0e94004812305ee04940a98117006a002a004c00f030e00341ff806d0756001c13b814305ae0e5417d80d703f2005c02083e3085215f42b58b25070a1c3c0f2825d0012290a00bc007001e061c0068297000601b40ac8092801f001c002806d0286089c03781f308aa015c06b824a801b000c0368007000a09dc0a1800f032e015c0208125001a139c0a78155002e006448c8092803301b40018057000e035c1b3814101c6040a00bc4a1022602a2006c299072a12841d582d70796005c00882bf0152078425280d707060c2c1e682df074e01dc006400f89420eac003827702860b5c1f1800f0796004400bc2d50027026c18540118532128415f81e1164a0c2c11e400f871e000c0368233000e050c007801108fe004c1de81ab031a273414f80c5047605b2009c38f02720f341be801303b20da40fc4013826a059404180a3022600a2008c38f00da000c27081d7069a03e41d383bd0282042409a80e1009d003e1c783e309420b5c1cd817d04962c6c270837d01f2035c1ef8299091e2c941ab8565136601ec25340038756001c13b814305ae000c1f181f3001e061c217857d0ad62c94352870f080a0afc18840038026001c002806d032e09dc0a1805700820e5407f800301ae092c1e6837d003211fc0b981b48007001c13b806d008203fc02b8013000a065c0a1829500de005c038818700ae07e402080ff003a11fc001804903ca067c0ff81950499000e0b681f90312000c27f80a90a720bfc18b801105a1007627081ed01d2191c44783411275005e0c381f9072a0e6c0be824b163611044d781fd0c8e2582009c00704ee01b400281970026010407f8017003313841434017800e001403681970442029a009c007000a01b4113806f035e015a004c3310675001e0098033002e001c00488e6802f004c0038224802701b40258187008a001c0098017008e0a64129801900020dc432781e103f60aac1608267065d006601f82150096094c000875f09ce084c00081870152078406b83c505f608440cd401780da00fc10a80130096061c0228007002e07a4000875f09ce0a6400c801d06e20f1410880f511b9007600081e10591005e0368013000e00b40564013808a01b40098017003a00dc01e8039071900f62ae8046803b01b401f8215008a001c02882fb07e5005e036803f042a012c02281e900021d7c270801705f6035c00e40178002)) (q (ReplayFast.packedGroup 4 0x41408383b704f21f12012c007001e001409d810b04d20e6c59680170e2a009c193802f117900360068024801300240124007800e061a01bcb75004900d6107802480630924012402d80620092015ca8f004900a65228024804f0914012401f86aa009200ec2eb004900060ef8000803707340004019840a000200bc0cf000100560e38000801f04ec0074011804a000417481cd1769003e0038025002a0ba40078187002202bc01388e9048a197c5968039002d005600380110cc2003c16983ff030e09e402a8047003e00a400d400f802201dc043800f0c9e00540008025075600641cd832d0cc22dd42b3855f0ece194a00cc007004a0eac0c38661003a2dd427485690cce15e4201851c802b001c000802505d2193c2d885af030e0054477814107660ebc1cd866111ea2dd427485630ad200e40a286670a2226ec2bc87cb0ac203ba008c1dd000e0094000813b003201ac0c38011005309e402a802d00520e4c06e83610381007601282e911e9006609d8043004a0004008c2e90021005e0a0824b002b00941748074800f00941f4803502621284003801d07ae0e3c00c8015002d001e00084a1002a00d40bd81ed000e08b200bc23107c2008200ac13b0002009400a83ab05ae01e200ac01504f200ca00ac02509420fa401a81310056) (q (ReplayFast.packedGroup 3 0x9c01480b3002a05041db8a770111005601480b302760a0a000c0070276006401080010cc20074436839b003e04ec13c8653002a008c34d4001800e04ec0fc800103da009418680170736006c00c80210cc2194c00f846f157210ec0ab4025800e04ec0fc800103da00642748661003b199c01d865c8033042c00740178736198400e801f0c2e159c2af865f0aaa194a005c0250032005c35286cf03ba1c3c010813b00561c8413d8031018e09e42b9800b006500ae16580068033009400c8149027600bc0a08039002e17d4387802b080a00b42a683ab0a2e2a9c0a6402f8032005c0a4813b0bea1c3c01a8405005a) (ReplayFast.packedGroup 1 0x2c14c80010276198400280030cba002403b800c800b001c0008661006e159c00780050026197c1b0845d165a07e4008839a802700dc2b3853d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18286 : (runProg 6 (evenMask 217) (s18286,get4 s18286 0) p18286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h56 h64 h75 h76 h78 h81 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u107 (R u75 Z2230 75) 107)
  have u105 := (R u107 (R u75 Z2234 75) 107)
  have u111 := (R u107 (R u75 Z2237 75) 107)
  have u99 := (R u107 (R u75 Z2239 75) 107)
  have u123 := (R u107 (R u75 Z2240 75) 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u73 := (R u107 (R u76 (R u75 Z542 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z545 75) 76) 107)
  have u67 := (R u107 (R u76 (R u75 Z547 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z548 75) 76) 107)
  have good : Claims4 f s18286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7134 u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1578,(R u56 Z2795 56),Z4592⟩,⟨⟨Z321,(R Z7488 u64 64),Z321,Z321⟩,(R (R Z1887 u99 99) u108 108),(R (R Z3099 u108 108) u123 123),(R (R (R Z5088 u14 14) u22 22) u78 78)⟩,⟨⟨Z993,(R (R (R Z7684 u24 24) u64 64) u88 88),Z993,Z993⟩,(R (R Z2101 u112 112) u120 120),Z3384,(R (R Z5164 u14 14) u78 78)⟩,⟨Z1313,(R u113 Z2515 113),Z3858,(R (R Z5662 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7239,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1619 u79 79) u91 91) u93 93),(R u56 Z2841 56),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨Z380,(R (R (R Z7577 u24 24) u64 64) u88 88),Z380,Z380⟩,Z1975,Z3158,(R (R Z5105 u14 14) u78 78)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z7710,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u43 (R Z2225 u11 11) 43),Z3575,(R (R (R Z5186 u14 14) u78 78) u112 112)⟩,⟨Z1330,(R u113 Z2558 113),Z3881,Z5825⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7399 u24 24) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u113 (R u65 Z1723 65) 113),Z2959,(R Z4774 u79 79)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R Z7647 u24 24) u88 88) u92 92),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,Z2015,Z3203,(R (R Z5126 u14 14) u78 78)⟩,⟨⟨(R Z1143 u88 88),Z7770,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2312 45),Z3672,(R Z5244 u79 79)⟩,⟨Z1415,Z2668,(R (R Z4152 u14 14) u78 78),Z6797⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z7443 u64 64),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R u43 Z1802 43),Z2993,(R (R (R (R Z5068 u14 14) u78 78) u79 79) u112 112)⟩,⟨⟨Z926,(R (R Z7663 u24 24) u88 88),Z926,Z926⟩,(R u56 Z2055 56),(R (R Z3258 u111 111) u123 123),(R (R (R Z5145 u14 14) u78 78) u93 93)⟩,⟨⟨(R Z1195 u88 88),(R Z7852 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2361 109),Z3739,(R (R Z5358 u91 91) u112 112)⟩,⟨Z1523,(R u113 Z2726 113),(R Z4248 u79 79),(R (R Z6889 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7194,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1582,Z2827,Z4620⟩,⟨⟨Z342,(R (R Z7506 u24 24) u88 88),Z342,Z342⟩,(R u45 Z1892 45),(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R (R Z5092 u14 14) u22 22) u78 78)⟩,⟨⟨Z1003,(R Z7689 u92 92),Z1003,Z1003⟩,Z2176,Z3464,(R (R Z5169 u14 14) u78 78)⟩,⟨Z1317,(R u49 Z2523 49),Z3862,(R (R Z5699 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7248 u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1625,(R (R u56 Z2861 56) u64 64),(R (R (R Z4756 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z401 u80 80),(R (R Z7634 u24 24) u88 88),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1983,(R Z3180 u64 64),(R (R Z5113 u14 14) u78 78)⟩,⟨⟨Z1078,(R Z7732 u64 64),Z1078,Z1078⟩,(R u43 Z2247 43),Z3591,(R (R Z5203 u79 79) u112 112)⟩,⟨Z1343,(R u113 Z2614 113),Z3885,(R Z6025 u64 64)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1756,Z2975,Z4868⟩,⟨⟨(R Z750 u11 11),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u92 92),(R Z750 u11 11),(R Z750 u11 11)⟩,Z2021,Z3209,(R (R (R Z5130 u14 14) u78 78) u91 91)⟩,⟨⟨Z1148,Z7779,Z1148,Z1148⟩,(R u109 Z2325 109),Z3684,(R (R Z5251 u79 79) u91 91)⟩,⟨Z1422,(R Z2675 u120 120),(R (R Z4168 u14 14) u78 78),(R (R Z6821 u24 24) u88 88)⟩⟩,⟨⟨⟨Z283,(R Z7448 u92 92),Z283,Z283⟩,Z1853,Z2997,(R (R (R Z5073 u14 14) u22 22) u78 78)⟩,⟨⟨Z936,(R (R Z7667 u24 24) u88 88),Z936,Z936⟩,(R u56 Z2061 56),Z3291,(R (R Z5149 u14 14) u78 78)⟩,⟨(R Z1199 u88 88),(R u45 (R u43 Z2393 43) 45),Z3761,(R (R Z5521 u91 91) u93 93)⟩,⟨Z1558,(R u56 Z2748 56),(R (R Z4352 u22 22) u112 112),(R (R (R Z6972 u24 24) u88 88) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7227 u24 24) u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1586,Z2831,Z4640⟩,⟨⟨Z354,(R Z7522 u92 92),Z354,Z354⟩,(R u109 Z1930 109),(R u45 Z3117 45),(R (R (R Z5096 u14 14) u22 22) u78 78)⟩,⟨⟨Z1019,(R Z7694 u92 92),Z1019,Z1019⟩,(R (R Z2202 u105 105) u108 108),Z3536,(R (R Z5175 u14 14) u78 78)⟩,⟨Z1321,(R u113 Z2550 113),Z3873,Z5755⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z7255 u92 92),(R Z167 u12 12),(R Z167 u12 12)⟩,(R (R Z1647 u24 24) u64 64),(R u49 Z2902 49),(R (R Z4760 u14 14) u78 78)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z7639 u24 24) u88 88),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,Z1988,Z3185,(R (R Z5117 u14 14) u78 78)⟩,⟨⟨Z1126,(R Z7739 u92 92),Z1126,Z1126⟩,(R u45 Z2299 45),Z3615,(R (R Z5224 u79 79) u93 93)⟩,⟨(R Z1354 u92 92),(R u56 Z2639 56),(R (R (R Z4123 u14 14) u78 78) u79 79),(R (R Z6719 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1772,Z2983,(R (R (R Z5060 u14 14) u78 78) u79 79)⟩,⟨⟨(R u16 Z797 16),(R (R Z7655 u24 24) u88 88),(R u16 Z797 16),(R u16 Z797 16)⟩,(R Z2046 u111 111),(R Z3234 u64 64),(R (R (R Z5135 u14 14) u78 78) u91 91)⟩,⟨⟨Z1186,Z7794,Z1186,Z1186⟩,Z2329,Z3710,(R (R Z5258 u79 79) u93 93)⟩,⟨Z1431,(R Z2680 u120 120),(R (R Z4180 u14 14) u78 78),(R Z6839 u92 92)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z7452 u64 64) u92 92),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1862,(R u43 Z3018 43),(R (R Z5078 u14 14) u78 78)⟩,⟨⟨Z969,(R (R Z7674 u24 24) u88 88),Z969,Z969⟩,(R u56 Z2068 56),(R (R Z3311 u112 112) u120 120),(R (R Z5154 u14 14) u78 78)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u93 93),(R u49 Z2505 49),Z3767,(R Z5539 u93 93)⟩,⟨(R (R Z1569 u78 78) u93 93),Z2777,(R Z4404 u112 112),(R Z6982 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7234 u24 24) u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1590,(R Z2835 u120 120),(R Z4704 u112 112)⟩,⟨⟨Z360,(R (R (R Z7568 u24 24) u88 88) u92 92),Z360,Z360⟩,Z1964,(R u109 Z3139 109),(R (R (R Z5101 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z7702,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u43 Z2210 43),Z3564,(R (R Z5181 u14 14) u78 78)⟩,⟨Z1325,(R u113 Z2554 113),Z3877,(R Z5791 u112 112)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z7263,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z2942 u105 105) u123 123),(R (R Z4765 u14 14) u78 78)⟩,⟨⟨(R u76 Z501 76),(R (R (R Z7643 u24 24) u88 88) u92 92),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1993,Z3197,(R (R Z5121 u14 14) u78 78)⟩,⟨⟨Z1138,(R (R Z7762 u64 64) u92 92),Z1138,Z1138⟩,(R u45 Z2307 45),Z3635,(R (R Z5236 u79 79) u93 93)⟩,⟨(R Z1383 u11 11),Z2648,(R (R Z4136 u14 14) u78 78),(R Z6783 u92 92)⟩⟩,⟨⟨⟨Z247,Z7438,Z247,Z247⟩,Z1781,Z2988,(R (R (R Z5064 u14 14) u78 78) u79 79)⟩,⟨⟨Z921,(R (R (R Z7659 u24 24) u64 64) u88 88),Z921,Z921⟩,Z2050,Z3239,(R (R (R Z5139 u14 14) u78 78) u93 93)⟩,⟨⟨Z1190,(R Z7836 u64 64),Z1190,Z1190⟩,(R u45 Z2334 45),Z3722,(R (R Z5293 u79 79) u112 112)⟩,⟨Z1490,(R u113 Z2714 113),(R Z4204 u79 79),Z6850⟩⟩,⟨⟨⟨Z308,Z7466,Z308,Z308⟩,Z1879,(R Z3075 u64 64),(R (R (R Z5083 u14 14) u78 78) u112 112)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u91 91),(R (R Z7679 u24 24) u88 88),(R (R (R Z988 u67 67) u81 81) u91 91),(R (R (R Z988 u67 67) u81 81) u91 91)⟩,Z2082,Z3337,(R (R Z5159 u14 14) u78 78)⟩,⟨Z1309,(R u113 Z2509 113),Z3829,(R (R Z5593 u91 91) u112 112)⟩,⟨Z1574,(R Z2781 u120 120),(R Z4484 u91 91),(R Z7036 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z7191,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1579,(R u56 Z2796 56),Z4596⟩,⟨⟨Z329,(R (R (R Z7502 u24 24) u88 88) u92 92),Z329,Z329⟩,(R (R Z1888 u99 99) u108 108),(R (R Z3100 u92 92) u123 123),(R (R (R Z5089 u14 14) u22 22) u78 78)⟩,⟨⟨Z997,(R (R (R Z7686 u24 24) u64 64) u88 88),Z997,Z997⟩,(R u45 (R u43 Z2103 43) 45),Z3460,(R (R Z5165 u14 14) u78 78)⟩,⟨Z1314,(R u113 Z2516 113),Z3859,(R (R Z5667 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7240,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1621 u79 79) u91 91) u93 93),(R u56 Z2843 56),(R (R (R Z4753 u14 14) u22 22) u78 78)⟩,⟨⟨Z386,Z7599,Z386,Z386⟩,Z1980,Z3176,(R (R Z5108 u14 14) u78 78)⟩,⟨⟨Z1042,(R Z7711 u64 64),Z1042,Z1042⟩,(R u43 Z2243 43),Z3578,(R (R Z5190 u14 14) u78 78)⟩,⟨Z1338,(R u49 Z2579 49),Z3882,Z5840⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7402,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1731,Z2962,Z4816⟩,⟨⟨(R u45 Z634 45),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2017,Z3206,(R (R (R (R Z5127 u14 14) u78 78) u91 91) u93 93)⟩,⟨⟨(R Z1144 u88 88),Z7774,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2315 109),Z3680,(R (R (R Z5247 u79 79) u91 91) u93 93)⟩,⟨Z1417,Z2669,(R (R Z4156 u14 14) u78 78),Z6801⟩⟩,⟨⟨⟨(R (R Z273 u14 14) u22 22),(R Z7444 u92 92),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,Z1837,Z2994,(R (R (R Z5070 u14 14) u78 78) u79 79)⟩,⟨⟨Z927,(R (R Z7664 u24 24) u88 88),Z927,Z927⟩,(R u56 Z2057 56),(R (R Z3260 u111 111) u123 123),(R (R (R Z5146 u14 14) u78 78) u93 93)⟩,⟨(R Z1196 u88 88),(R u109 Z2363 109),Z3758,(R (R Z5368 u93 93) u112 112)⟩,⟨Z1526,Z2734,Z4260,Z6906⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z7196,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,Z1583,Z2828,Z4624⟩,⟨⟨(R Z349 u67 67),(R (R Z7507 u24 24) u88 88),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u109 Z1918 109),Z3105,(R (R (R Z5093 u14 14) u22 22) u78 78)⟩,⟨⟨Z1004,(R Z7691 u92 92),Z1004,Z1004⟩,Z2177,Z3465,(R (R Z5171 u14 14) u78 78)⟩,⟨Z1318,(R u49 Z2525 49),Z3863,(R (R Z5700 u91 91) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z7249 u92 92),Z141,Z141⟩,(R u16 Z1628 16),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z4757 u14 14) u78 78) u93 93)⟩,⟨⟨(R Z402 u88 88),(R (R Z7635 u24 24) u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1985,(R Z3181 u64 64),(R (R Z5114 u14 14) u78 78)⟩,⟨⟨(R (R Z1090 u81 81) u93 93),(R Z7733 u92 92),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,(R u43 Z2248 43),Z3595,(R Z5206 u79 79)⟩,⟨Z1351,Z2628,Z3886,(R Z6397 u64 64)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7428 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1768,Z2976,(R (R (R Z5057 u14 14) u78 78) u79 79)⟩,⟨⟨(R u16 Z785 16),(R (R Z7652 u24 24) u88 88),(R u16 Z785 16),(R u16 Z785 16)⟩,Z2032,Z3210,(R (R (R Z5131 u14 14) u78 78) u91 91)⟩,⟨⟨Z1164,Z7782,Z1164,Z1164⟩,(R u109 Z2326 109),Z3686,(R (R Z5252 u79 79) u91 91)⟩,⟨Z1424,(R Z2676 u120 120),(R (R (R Z4169 u14 14) u78 78) u112 112),(R (R Z6823 u24 24) u88 88)⟩⟩,⟨⟨⟨Z285,(R Z7449 u92 92),Z285,Z285⟩,Z1856,Z2998,(R (R Z5075 u14 14) u78 78)⟩,⟨⟨Z941,(R (R Z7670 u24 24) u88 88),Z941,Z941⟩,(R u56 Z2063 56),Z3294,(R (R Z5150 u14 14) u78 78)⟩,⟨Z1255,(R u45 (R u43 Z2394 43) 45),Z3762,(R Z5522 u91 91)⟩,⟨Z1560,Z2768,(R Z4360 u22 22),(R (R Z6973 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z7228 u24 24) u88 88) u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1587,Z2832,(R Z4656 u112 112)⟩,⟨⟨(R u16 Z355 16),(R Z7523 u92 92),(R u16 Z355 16),(R u16 Z355 16)⟩,(R u109 Z1931 109),(R u45 Z3121 45),(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112)⟩,⟨⟨Z1025,(R Z7695 u92 92),Z1025,Z1025⟩,(R (R Z2203 u105 105) u108 108),Z3540,(R (R Z5177 u14 14) u78 78)⟩,⟨Z1322,(R u113 Z2551 113),Z3874,(R Z5769 u112 112)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z7256 u64 64) u92 92),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1655,(R u113 Z2924 113),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z459,(R (R Z7640 u24 24) u88 88),Z459,Z459⟩,Z1990,Z3186,(R (R Z5118 u14 14) u78 78)⟩,⟨⟨Z1127,(R Z7746 u92 92),Z1127,Z1127⟩,(R u45 Z2300 45),Z3616,(R Z5225 u79 79)⟩,⟨(R Z1355 u92 92),(R u56 Z2645 56),(R (R (R Z4124 u14 14) u78 78) u79 79),(R (R Z6736 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7434 u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1775,Z2984,(R (R (R (R Z5061 u14 14) u78 78) u79 79) u91 91)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7656 u24 24) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z2047 u99 99) u111 111),(R Z3235 u64 64),(R (R (R Z5136 u14 14) u78 78) u91 91)⟩,⟨⟨Z1187,(R Z7795 u64 64),Z1187,Z1187⟩,(R u45 Z2330 45),Z3713,(R (R Z5267 u79 79) u93 93)⟩,⟨Z1467,(R u113 Z2708 113),(R (R Z4184 u14 14) u78 78),(R Z6843 u92 92)⟩⟩,⟨⟨⟨(R Z295 u78 78),Z7453,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1863,Z3052,(R (R Z5079 u14 14) u78 78)⟩,⟨⟨(R (R (R Z983 u67 67) u81 81) u91 91),(R (R Z7675 u24 24) u88 88),(R (R (R Z983 u67 67) u81 81) u91 91),(R (R (R Z983 u67 67) u81 81) u91 91)⟩,(R u56 Z2069 56),(R (R Z3314 u112 112) u120 120),(R (R Z5155 u14 14) u78 78)⟩,⟨(R (R (R (R Z1306 u73 73) u81 81) u91 91) u93 93),(R u113 Z2506 113),Z3826,Z5544⟩,⟨(R (R Z1570 u78 78) u93 93),Z2778,(R Z4424 u91 91),Z6990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z7235 u24 24) u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1591,(R Z2836 u120 120),(R Z4708 u112 112)⟩,⟨⟨(R u16 Z362 16),(R (R Z7569 u24 24) u88 88),(R u16 Z362 16),(R u16 Z362 16)⟩,Z1965,(R u109 Z3143 109),(R (R Z5102 u14 14) u78 78)⟩,⟨⟨(R Z1038 u88 88),Z7703,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u43 Z2212 43),Z3570,(R (R Z5182 u14 14) u78 78)⟩,⟨Z1326,(R u113 Z2555 113),Z3878,(R Z5797 u112 112)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z7264 u64 64),(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R (R Z1677 u80 80) u88 88) u92 92),Z2946,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z505,(R (R (R Z7644 u24 24) u88 88) u92 92),Z505,Z505⟩,Z1994,Z3199,(R (R (R Z5122 u14 14) u78 78) u112 112)⟩,⟨⟨Z1139,(R (R Z7767 u64 64) u92 92),Z1139,Z1139⟩,(R u45 Z2309 45),Z3653,(R Z5239 u79 79)⟩,⟨(R Z1385 u11 11),Z2662,(R (R Z4140 u14 14) u78 78),Z6784⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z7440,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,Z1782,Z2989,(R (R (R Z5065 u14 14) u78 78) u79 79)⟩,⟨⟨Z922,(R (R Z7660 u24 24) u88 88),Z922,Z922⟩,Z2051,Z3241,(R (R (R Z5140 u14 14) u78 78) u93 93)⟩,⟨⟨Z1191,(R Z7839 u64 64),Z1191,Z1191⟩,(R u45 Z2335 45),Z3733,(R (R Z5304 u79 79) u112 112)⟩,⟨Z1492,(R u113 Z2718 113),(R (R Z4208 u79 79) u91 91),Z6851⟩⟩,⟨⟨⟨Z309,Z7475,Z309,Z309⟩,Z1882,(R Z3077 u64 64),(R (R Z5085 u14 14) u78 78)⟩,⟨⟨Z989,(R (R Z7680 u24 24) u88 88),Z989,Z989⟩,Z2088,Z3352,(R (R (R Z5160 u14 14) u78 78) u112 112)⟩,⟨Z1310,(R u113 Z2511 113),Z3830,(R Z5644 u112 112)⟩,⟨Z1575,(R Z2782 u120 120),(R Z4492 u91 91),(R (R Z7110 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7192 u92 92),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1580,(R u56 Z2797 56),(R Z4604 u112 112)⟩,⟨⟨Z330,(R (R Z7503 u24 24) u88 88),Z330,Z330⟩,(R Z1889 u108 108),(R (R (R Z3101 u92 92) u108 108) u123 123),(R (R (R (R Z5090 u14 14) u22 22) u78 78) u91 91)⟩,⟨⟨Z998,(R (R (R Z7687 u24 24) u64 64) u88 88),Z998,Z998⟩,Z2155,Z3462,(R (R Z5166 u14 14) u78 78)⟩,⟨Z1315,(R u113 Z2518 113),Z3860,(R (R Z5682 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7242,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1622 u79 79) u93 93),(R u56 Z2846 56),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z392,(R Z7629 u64 64),Z392,Z392⟩,Z1981,Z3178,(R (R (R Z5110 u14 14) u78 78) u112 112)⟩,⟨⟨Z1071,(R Z7726 u64 64),Z1071,Z1071⟩,(R u43 Z2244 43),Z3579,(R (R Z5191 u14 14) u78 78)⟩,⟨Z1341,(R u113 Z2602 113),Z3883,Z5860⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7406,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1742,Z2965,(R Z4848 u91 91)⟩,⟨⟨(R (R (R (R Z665 u73 73) u78 78) u79 79) u93 93),(R (R (R Z7649 u24 24) u88 88) u92 92),(R (R (R (R Z665 u73 73) u78 78) u79 79) u93 93),(R (R (R (R Z665 u73 73) u78 78) u79 79) u93 93)⟩,Z2018,Z3207,(R (R (R Z5128 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z1145 u88 88),Z7776,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2316 109),Z3682,(R (R Z5248 u79 79) u91 91)⟩,⟨Z1418,Z2670,(R (R Z4160 u14 14) u78 78),(R (R (R Z6819 u24 24) u88 88) u92 92)⟩⟩,⟨⟨⟨Z276,(R Z7445 u92 92),Z276,Z276⟩,Z1849,Z2995,(R (R (R Z5071 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z933 u81 81),(R (R Z7665 u24 24) u88 88),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u56 Z2059 56),(R (R Z3262 u111 111) u123 123),(R (R (R Z5147 u14 14) u78 78) u93 93)⟩,⟨(R Z1197 u88 88),(R (R Z2381 u78 78) u112 112),Z3759,(R Z5377 u112 112)⟩,⟨Z1532,(R u56 Z2737 56),Z4284,(R Z6907 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7200,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1584,Z2829,Z4628⟩,⟨⟨(R (R Z352 u67 67) u79 79),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z352 u67 67) u79 79),(R (R Z352 u67 67) u79 79)⟩,(R u109 Z1924 109),(R u45 Z3108 45),(R (R (R Z5094 u14 14) u22 22) u78 78)⟩,⟨⟨Z1005,(R Z7692 u92 92),Z1005,Z1005⟩,Z2178,Z3467,(R (R Z5172 u14 14) u78 78)⟩,⟨Z1319,(R u49 Z2530 49),Z3864,(R (R Z5744 u93 93) u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z7251 u92 92),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u16 Z1631 16),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z7637 u24 24) u88 88),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,Z1986,(R Z3182 u64 64),(R (R (R Z5115 u14 14) u78 78) u91 91)⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R Z7736 u92 92),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,(R u43 Z2250 43),Z3596,(R Z5222 u79 79)⟩,⟨Z1352,(R u56 Z2633 56),(R (R Z3980 u14 14) u78 78),(R Z6549 u92 92)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7429 u24 24) u88 88),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1769,Z2978,(R (R (R (R Z5058 u14 14) u22 22) u78 78) u79 79)⟩,⟨⟨(R u16 Z786 16),(R (R Z7653 u24 24) u88 88),(R u16 Z786 16),(R u16 Z786 16)⟩,(R (R Z2043 u99 99) u111 111),Z3211,(R (R (R Z5132 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z1173 u24 24),(R Z7790 u64 64),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u109 Z2327 109),Z3688,(R (R Z5255 u79 79) u91 91)⟩,⟨Z1426,(R Z2677 u120 120),(R (R (R Z4171 u14 14) u78 78) u112 112),(R (R Z6824 u24 24) u88 88)⟩⟩,⟨⟨⟨Z289,(R Z7450 u92 92),Z289,Z289⟩,Z1858,(R u43 Z3005 43),(R (R (R Z5076 u14 14) u78 78) u91 91)⟩,⟨⟨Z959,(R (R (R Z7672 u24 24) u64 64) u88 88),Z959,Z959⟩,(R u56 Z2065 56),Z3297,(R (R Z5151 u14 14) u78 78)⟩,⟨(R (R (R (R Z1301 u73 73) u81 81) u91 91) u93 93),(R u45 (R u43 Z2395 43) 45),Z3763,(R Z5529 u91 91)⟩,⟨Z1563,Z2769,(R Z4364 u22 22),(R (R Z6974 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7229 u24 24) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1588,Z2833,(R Z4676 u112 112)⟩,⟨⟨Z357,(R Z7526 u92 92),Z357,Z357⟩,Z1943,(R u109 Z3134 109),(R (R (R Z5099 u14 14) u22 22) u78 78)⟩,⟨⟨Z1031,(R (R Z7696 u64 64) u92 92),Z1031,Z1031⟩,(R (R Z2204 u105 105) u108 108),Z3542,(R (R (R Z5178 u14 14) u78 78) u112 112)⟩,⟨Z1323,(R u113 Z2552 113),Z3875,(R Z5774 u112 112)⟩⟩,⟨⟨⟨Z179,Z7257,Z179,Z179⟩,(R (R (R Z1672 u80 80) u88 88) u92 92),(R u113 Z2928 113),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨(R u76 Z499 76),(R (R Z7641 u24 24) u88 88),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1991,Z3191,(R (R Z5119 u14 14) u78 78)⟩,⟨⟨Z1128,(R Z7754 u92 92),Z1128,Z1128⟩,(R u45 Z2301 45),Z3619,(R (R Z5230 u79 79) u112 112)⟩,⟨(R Z1356 u92 92),(R u56 Z2646 56),(R (R Z4128 u14 14) u78 78),(R Z6747 u64 64)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7435,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1779,Z2985,(R (R (R (R Z5062 u14 14) u78 78) u79 79) u93 93)⟩,⟨⟨Z883,(R (R Z7657 u24 24) u88 88),Z883,Z883⟩,(R (R Z2048 u99 99) u111 111),(R Z3236 u64 64),(R (R (R Z5137 u14 14) u78 78) u91 91)⟩,⟨⟨Z1188,(R Z7796 u64 64),Z1188,Z1188⟩,(R u45 Z2331 45),Z3716,(R Z5270 u79 79)⟩,⟨Z1471,(R u113 Z2712 113),(R (R Z4188 u14 14) u78 78),Z6848⟩⟩,⟨⟨⟨(R Z298 u78 78),Z7458,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1875,(R Z3073 u64 64),(R (R Z5081 u14 14) u78 78)⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R (R Z7677 u24 24) u64 64) u88 88),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z2076,(R (R Z3315 u112 112) u120 120),(R (R Z5156 u14 14) u78 78)⟩,⟨Z1307,(R u113 Z2507 113),Z3827,(R Z5546 u112 112)⟩,⟨Z1572,Z2779,(R Z4452 u112 112),(R Z6999 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7236 u24 24) u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1592,(R Z2837 u120 120),Z4724⟩,⟨⟨(R u16 Z364 16),(R (R Z7572 u24 24) u88 88),(R u16 Z364 16),(R u16 Z364 16)⟩,Z1967,(R u109 Z3145 109),(R (R (R Z5103 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z1039 u92 92),(R Z7704 u64 64),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u43 Z2213 43),Z3572,(R (R (R Z5184 u14 14) u78 78) u112 112)⟩,⟨Z1327,(R u113 Z2556 113),Z3879,(R Z5802 u112 112)⟩⟩,⟨⟨⟨Z186,(R Z7286 u64 64),Z186,Z186⟩,(R u49 (R u1 Z1688 1) 49),Z2950,(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R (R Z510 u73 73) u78 78),(R (R (R Z7645 u24 24) u88 88) u92 92),(R (R Z510 u73 73) u78 78),(R (R Z510 u73 73) u78 78)⟩,Z1995,Z3200,(R (R Z5124 u14 14) u78 78)⟩,⟨⟨Z1140,(R (R Z7768 u64 64) u92 92),Z1140,Z1140⟩,(R u45 Z2310 45),Z3654,(R Z5240 u79 79)⟩,⟨(R Z1386 u11 11),Z2663,(R (R (R Z4144 u14 14) u78 78) u91 91),Z6788⟩⟩,⟨⟨⟨(R Z269 u14 14),Z7441,(R Z269 u14 14),(R Z269 u14 14)⟩,(R u43 Z1789 43),Z2991,(R (R (R Z5066 u14 14) u78 78) u79 79)⟩,⟨⟨Z923,(R (R Z7661 u24 24) u88 88),Z923,Z923⟩,(R u56 Z2052 56),Z3246,(R (R (R Z5142 u14 14) u78 78) u93 93)⟩,⟨⟨Z1193,(R Z7842 u64 64),Z1193,Z1193⟩,(R u45 Z2337 45),Z3735,(R (R Z5305 u79 79) u112 112)⟩,⟨Z1519,(R u113 Z2719 113),(R (R Z4236 u79 79) u112 112),(R Z6882 u64 64)⟩⟩,⟨⟨⟨Z310,Z7477,Z310,Z310⟩,(R (R Z1884 u99 99) u108 108),(R Z3078 u64 64),(R (R Z5086 u14 14) u78 78)⟩,⟨⟨Z991,(R (R (R Z7681 u24 24) u64 64) u88 88),Z991,Z991⟩,(R (R Z2096 u112 112) u120 120),Z3373,(R (R Z5162 u14 14) u78 78)⟩,⟨Z1311,(R u113 Z2512 113),Z3831,(R (R Z5653 u91 91) u93 93)⟩,⟨Z1576,(R Z2783 u120 120),(R (R Z4496 u91 91) u112 112),(R (R Z7112 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7193,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1581,Z2807,Z4612⟩,⟨⟨Z336,(R (R Z7504 u24 24) u88 88),Z336,Z336⟩,Z1890,(R (R (R Z3102 u92 92) u108 108) u123 123),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93)⟩,⟨⟨Z999,(R Z7688 u92 92),Z999,Z999⟩,Z2175,Z3463,(R (R (R Z5167 u14 14) u78 78) u112 112)⟩,⟨Z1316,(R u113 (R Z2521 u81 81) 113),Z3861,(R (R Z5693 u91 91) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z7247 u64 64),Z87,Z87⟩,(R (R (R Z1624 u79 79) u91 91) u93 93),(R u56 Z2852 56),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z7633 u24 24) u88 88) u92 92),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1982,(R Z3179 u64 64),(R (R Z5112 u14 14) u78 78)⟩,⟨⟨Z1072,(R Z7729 u64 64),Z1072,Z1072⟩,(R u43 Z2245 43),Z3589,(R (R Z5192 u14 14) u78 78)⟩,⟨Z1342,(R u113 Z2605 113),Z3884,(R Z5866 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7423 u24 24) u88 88),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1754,Z2973,Z4861⟩,⟨⟨(R u16 Z732 16),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u16 Z732 16),(R u16 Z732 16)⟩,Z2020,Z3208,(R (R (R Z5129 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z1147 u88 88),Z7777,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2317 109),Z3683,(R (R Z5250 u79 79) u91 91)⟩,⟨Z1420,Z2674,(R (R Z4164 u14 14) u78 78),(R (R Z6820 u24 24) u88 88)⟩⟩,⟨⟨⟨Z277,(R Z7447 u92 92),Z277,Z277⟩,Z1850,Z2996,(R (R (R Z5072 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z934 u81 81),(R (R (R Z7666 u24 24) u64 64) u88 88),(R Z934 u81 81),(R Z934 u81 81)⟩,Z2060,(R (R Z3263 u111 111) u123 123),(R (R Z5148 u14 14) u78 78)⟩,⟨(R Z1198 u88 88),(R u45 (R u43 Z2383 43) 45),Z3760,(R Z5410 u112 112)⟩,⟨Z1556,(R u56 Z2746 56),(R Z4340 u22 22),Z6915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7201 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1585,Z2830,(R Z4632 u112 112)⟩,⟨⟨Z353,(R Z7512 u92 92),Z353,Z353⟩,(R u109 Z1925 109),(R u45 Z3115 45),(R (R (R Z5095 u14 14) u22 22) u78 78)⟩,⟨⟨Z1009,(R Z7693 u92 92),Z1009,Z1009⟩,Z2201,Z3500,(R (R (R Z5173 u14 14) u78 78) u112 112)⟩,⟨Z1320,(R u113 Z2549 113),Z3868,Z5754⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z7252 u92 92),(R Z166 u12 12),(R Z166 u12 12)⟩,(R u16 Z1637 16),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z7638 u24 24) u88 88),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,Z1987,(R Z3184 u64 64),(R (R (R Z5116 u14 14) u78 78) u93 93)⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R Z7738 u92 92),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,(R u45 Z2298 45),Z3614,(R (R Z5223 u79 79) u91 91)⟩,⟨Z1353,(R u56 Z2634 56),(R (R (R Z4121 u14 14) u78 78) u79 79),Z6605⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7432 u24 24) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1770,Z2982,(R (R (R Z5059 u14 14) u78 78) u79 79)⟩,⟨⟨(R u16 Z787 16),(R (R Z7654 u24 24) u88 88),(R u16 Z787 16),(R u16 Z787 16)⟩,(R (R Z2044 u99 99) u111 111),(R Z3232 u64 64),(R (R (R (R Z5133 u14 14) u78 78) u91 91) u112 112)⟩,⟨⟨Z1185,(R Z7793 u64 64),Z1185,Z1185⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3708,(R (R Z5256 u79 79) u91 91)⟩,⟨Z1428,(R Z2679 u120 120),(R (R (R Z4172 u14 14) u78 78) u112 112),(R (R (R Z6828 u24 24) u64 64) u88 88)⟩⟩,⟨⟨⟨Z292,(R Z7451 u92 92),Z292,Z292⟩,Z1860,(R u43 Z3009 43),(R (R (R Z5077 u14 14) u78 78) u93 93)⟩,⟨⟨Z960,(R (R Z7673 u24 24) u88 88),Z960,Z960⟩,(R u56 Z2066 56),Z3303,(R (R (R Z5152 u14 14) u78 78) u112 112)⟩,⟨(R (R (R Z1302 u81 81) u91 91) u93 93),(R Z2456 u64 64),Z3764,(R Z5532 u93 93)⟩,⟨(R (R Z1568 u78 78) u93 93),Z2770,Z4372,(R (R Z6976 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7233 u24 24) u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1589,(R Z2834 u120 120),(R Z4700 u112 112)⟩,⟨⟨(R u16 Z358 16),(R (R Z7530 u64 64) u92 92),(R u16 Z358 16),(R u16 Z358 16)⟩,Z1956,(R u109 Z3137 109),(R (R (R Z5100 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z7697,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R (R Z2205 u105 105) u108 108),Z3543,(R (R Z5180 u14 14) u78 78)⟩,⟨Z1324,(R u113 Z2553 113),Z3876,Z5789⟩⟩,⟨⟨⟨(R u76 Z181 76),Z7262,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1675 u80 80) u88 88),(R u113 Z2937 113),(R (R (R Z4763 u14 14) u78 78) u112 112)⟩,⟨⟨(R u76 Z500 76),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1992,Z3195,(R (R Z5120 u14 14) u78 78)⟩,⟨⟨Z1131,(R (R Z7758 u64 64) u92 92),Z1131,Z1131⟩,(R u45 Z2306 45),Z3620,(R (R Z5235 u79 79) u91 91)⟩,⟨(R Z1359 u92 92),(R u56 Z2647 56),(R (R (R Z4132 u14 14) u22 22) u78 78),(R (R Z6781 u24 24) u88 88)⟩⟩,⟨⟨⟨Z244,Z7436,Z244,Z244⟩,Z1780,Z2987,(R (R (R Z5063 u14 14) u78 78) u79 79)⟩,⟨⟨Z920,(R (R Z7658 u24 24) u88 88),Z920,Z920⟩,Z2049,Z3237,(R (R (R Z5138 u14 14) u78 78) u93 93)⟩,⟨⟨Z1189,Z7818,Z1189,Z1189⟩,(R u45 Z2332 45),Z3719,(R (R Z5287 u79 79) u112 112)⟩,⟨Z1489,(R u113 Z2713 113),(R Z4192 u79 79),Z6849⟩⟩,⟨⟨⟨Z300,Z7459,Z300,Z300⟩,Z1876,(R Z3074 u64 64),(R (R Z5082 u14 14) u78 78)⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u91 91),(R (R Z7678 u24 24) u88 88),(R (R (R Z986 u67 67) u81 81) u91 91),(R (R (R Z986 u67 67) u81 81) u91 91)⟩,Z2079,(R (R Z3316 u112 112) u120 120),(R (R Z5157 u14 14) u78 78)⟩,⟨Z1308,(R u113 Z2508 113),Z3828,Z5584⟩,⟨Z1573,Z2780,(R Z4480 u91 91),Z7003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7238 u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1607,(R Z2838 u120 120),(R (R (R Z4751 u14 14) u78 78) u79 79)⟩,⟨⟨Z366,(R (R Z7575 u24 24) u88 88),Z366,Z366⟩,Z1972,(R Z3153 u93 93),(R (R (R Z5104 u14 14) u78 78) u93 93)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z7709,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u43 Z2222 43),Z3574,(R (R (R Z5185 u14 14) u78 78) u112 112)⟩,⟨Z1328,(R u113 Z2557 113),Z3880,(R Z5818 u112 112)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z7292 u64 64),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u113 (R u65 Z1714 65) 113),Z2958,(R Z4768 u79 79)⟩,⟨⟨(R u76 (R u75 Z593 75) 76),(R (R (R Z7646 u24 24) u88 88) u92 92),(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z2012,Z3202,(R (R Z5125 u14 14) u78 78)⟩,⟨⟨(R Z1142 u88 88),Z7769,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u45 Z2311 45),Z3656,(R (R Z5242 u79 79) u112 112)⟩,⟨Z1414,Z2664,(R (R (R Z4148 u14 14) u78 78) u93 93),(R (R Z6794 u24 24) u88 88)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),Z7442,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,(R u43 Z1801 43),Z2992,(R (R (R Z5067 u14 14) u78 78) u79 79)⟩,⟨⟨Z924,(R (R Z7662 u24 24) u88 88),Z924,Z924⟩,Z2054,Z3252,(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112)⟩,⟨⟨Z1194,(R Z7848 u64 64),Z1194,Z1194⟩,(R u109 Z2360 109),Z3737,(R Z5347 u112 112)⟩,⟨Z1520,(R u113 Z2720 113),(R Z4244 u79 79),(R Z6883 u64 64)⟩⟩,⟨⟨⟨Z320,(R Z7478 u64 64),Z320,Z320⟩,(R (R Z1885 u99 99) u108 108),Z3089,(R (R Z5087 u14 14) u78 78)⟩,⟨⟨Z992,(R (R Z7682 u24 24) u88 88),Z992,Z992⟩,(R (R Z2100 u112 112) u120 120),Z3375,(R (R Z5163 u14 14) u78 78)⟩,⟨Z1312,(R u113 Z2513 113),Z3854,(R (R Z5660 u91 91) u93 93)⟩,⟨Z1577,Z2787,(R (R Z4536 u93 93) u112 112),(R Z7131 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18286 ok18286)
