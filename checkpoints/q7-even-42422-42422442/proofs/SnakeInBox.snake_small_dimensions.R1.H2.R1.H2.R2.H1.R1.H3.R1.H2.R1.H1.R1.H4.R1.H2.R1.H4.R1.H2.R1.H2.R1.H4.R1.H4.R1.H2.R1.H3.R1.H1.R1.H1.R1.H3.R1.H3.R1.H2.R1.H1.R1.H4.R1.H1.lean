import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s33978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 138552156323916) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 1044923083876270092) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 8560136017098110894116) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 900812293645844612) (lf 3359067) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350157) (lf 116011631280196) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434513) (lf 792721504877281294) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167084) (lf 1071950177185169450) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44531361898505) (lf 954870333990141982) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030833321) (lf 1062972120223285308) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901705) (lf 11409719338) (lf 8120901705) (lf 8120901705)) (node (lf 8121131093) (lf 130854232637496) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579275) (lf 7527172381168909221904) (lf 10671579275) (lf 10671579275)) (node (lf 12819194011) (lf 6936741458422261956616) (lf 12819194011) (lf 12819194011)) (node (lf 1013431976714764448) (lf 846773497706807344) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 68727732084797))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 139653010145376) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 91268860657676) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 6936741474914936373286) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 129756533358700) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990867) (lf 7231916388498450808846) (lf 1990867) (lf 1990867)) (node (lf 140203907735759) (lf 846773492338098224) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015049) (lf 123158390030432) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852204083) (lf 15973736558) (lf 7852204083) (lf 7852204083)) (node (lf 1827037) (lf 1098979474081218616) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1062953972912488510) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 9371900839435329765406) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 96766150443016) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1071960076145508412) (lf 1925315) (lf 1925315)) (lf 1139548161054703804))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 8855446073854818779212) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886822541) (lf 8560090967907697573900) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 104464745218086) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 3375481) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 1044957720103157796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 974937) (lf 107761669537806) (lf 974937) (lf 974937)) (node (lf 62129722695761) (lf 9003074054247129382960) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 16912449571) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 6051171642093026263048) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 134150351650896) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 16375513168) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123156108132496) (lf 109962706092076) (lf 123156108132496) (lf 123156108132496)) (node (lf 97926681115943859833552900) (lf 9127460872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 15973220462) (lf 15638241477) (lf 15638241477)) (lf 1148553160883421374))) (node (node (node (lf 4899020807) (lf 3359055) (lf 4899020807) (lf 4899020807)) (node (lf 15772000427) (lf 1004406080392364044) (lf 15772000427) (lf 15772000427)) (node (lf 113813078204559) (lf 1044912086343876620) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873101) (lf 8560090984400371990570) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449436175) (lf 1004403883784994864) (lf 7449436175) (lf 7449436175)) (node (lf 1728663) (lf 1310868) (lf 1728663) (lf 1728663)) (node (lf 132507124990128) (lf 127555295051826) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12282159251) (lf 1144046259834699888) (lf 12282159251) (lf 12282159251)) (node (lf 8120639529) (lf 87970057682952) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232471756) (lf 801732003874881574) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1121530463204868280)) (node (node (lf 774711505958748292) (lf 16912924796) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512007) (lf 792714907673296908) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 6936768495413189017636) (lf 16577847527) (lf 16577847527)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 131955220676686) (lf 31339370061863) (lf 31339370061863)) (node (lf 1044953874296258756) (lf 6272631652368769122316) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915945) (lf 103365099356196) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723173) (lf 129757338566764) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192781) (lf 10738581518) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 127554758180906) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44533509398541) (lf 1144021518340046878) (lf 44533509398541) (lf 44533509398541)) (node (lf 131953275011240) (lf 12617244732) (lf 131953275011240) (lf 131953275011240)) (node (lf 14564368585) (lf 96766956011568) (lf 14564368585) (lf 14564368585)) (node (lf 136905641320661) (lf 107764756545596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 4093861901) (lf 12215107614) (lf 4093861901) (lf 4093861901)) (node (lf 1126004373065187498) (lf 8560054936911655288840) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843877) (lf 1098975076840013872) (lf 843877) (lf 843877)) (lf 14020088513050675347516))) (node (node (node (lf 2483134469) (lf 3227943) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824421) (lf 138555109113976) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162629) (lf 7231889365801174908940) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 792724799251415078) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1140957189) (lf 3178861) (lf 1140957189) (lf 1140957189)) (node (lf 103915728511117) (lf 1728672) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544200349672429731908) (lf 96766553096206) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144046262788374758) (lf 103365904662576) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 97317584773261) (lf 13691543628) (lf 97317584773261) (lf 97317584773261)) (node (lf 4094107685) (lf 720652915320127496) (lf 4094107685) (lf 4094107685)) (node (lf 1810587) (lf 1044938477575929916) (lf 1810587) (lf 1810587)) (node (lf 17114800375) (lf 1044942872669454404) (lf 17114800375) (lf 17114800375))) (node (node (lf 105014166282391) (lf 109962437656616) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114325151) (lf 9002839845076273135624) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 1062957274937262148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1139544861982818492))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222793) (lf 1004392885984198664) (lf 101716705222793) (lf 101716705222793)) (node (lf 1062962225558880396) (lf 8560117989505461846028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023324234301610) (lf 1071947978161913894) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 3473785) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485355) (lf 14161313828) (lf 7449485355) (lf 7449485355)) (node (lf 778311) (lf 129751902421006) (lf 778311) (lf 778311)) (node (lf 13577312605488510992464) (lf 6936804531906789441586) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 116558232961156) (lf 17046986878) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642841255) (lf 639585919246123016) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820749) (lf 15973122158) (lf 6241820749) (lf 6241820749)) (node (lf 13872496542763149099064) (lf 130857722298476) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 319523) (lf 123156845821996) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 130851011411976) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 6936723459416915230756) (lf 15906676901) (lf 15906676901)) (lf 3227907))) (node (node (node (lf 40134926016521) (lf 3490127) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538393350187) (lf 122604942393356) (lf 33538393350187) (lf 33538393350187)) (node (lf 999912930287337614) (lf 127552744914956) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 130307900154029) (lf 7231970447087142141994) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600015) (lf 1062965522348212272) (lf 7449600015) (lf 7449600015)) (node (lf 2023623) (lf 882795696850763812) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 8560136028093227171896) (lf 7852679219) (lf 7852679219))) (node (node (lf 819742003734659206) (lf 94567664025616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644513974) (lf 6272631650169745866760) (lf 16644513974) (lf 16644513974)) (node (lf 778271) (lf 11141382182) (lf 778271) (lf 778271)) (lf 8523833459)) (node (node (lf 1026915284114751620) (lf 113263120072776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 882786900220870668) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 96768029491236) (lf 15503777959) (lf 15503777959)) (lf 3375377)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 123159530176596) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874296258696) (lf 7231862344203410636812) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388457) (lf 1044925280483409956) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511147) (lf 1826964) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750363153) (lf 6789149494732342476814) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211023) (lf 8560090987698906873904) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907429028706310520840) (lf 13087637548) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1080961228892078224) (lf 130856044576848) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711885001) (lf 828760197903614002) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205973) (lf 12617121852) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1279072875734843404) (lf 116558836432926) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 1126004372394033306) (lf 6789194527430081380360) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1925349) (lf 11946688562) (lf 1925349) (lf 1925349)) (lf 139105067245805))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222823) (lf 8265060189303468556360) (lf 101716705222823) (lf 101716705222823)) (node (lf 100344827939109294114947140) (lf 93467883945996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 97867675353126) (lf 7315742795) (lf 7315742795))) (node (node (lf 3020005381) (lf 3342701) (lf 3020005381) (lf 3020005381)) (node (lf 130304812884133) (lf 1004396186398179364) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330671253) (lf 7231970431693979353102) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144045712696983758) (lf 8707746005082144538672) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 792713258540826760) (lf 14228676692) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1387172460931514418) (lf 6789032397843495747592) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1728715) (lf 12617678908) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 127556503011396) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191075032088930599054) (lf 123156577386536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 8707709954294892953608) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 130852622024784) (lf 7047258181) (lf 7047258181)) (lf 14093884496544365527102))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 116008409989132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 8560136003903971360780) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 129753513033766) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259855) (lf 1044951123167608870) (lf 4228259855) (lf 4228259855)) (node (lf 103367511432038938879508502) (lf 93469226991658) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13577312604388730732592) (lf 9002857882564526833714) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14228299908) (lf 1144024269602144328) (lf 14228299908) (lf 14228299908)) (node (lf 9076653869361651925158) (lf 828743704423890952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761933) (lf 792723705108496420) (lf 761933) (lf 761933)) (lf 136905641238713)) (node (node (lf 1368227) (lf 139649520484396) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 6272532573176966791180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 6494019616045590200356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935))) (node (node (node (lf 110512261111943) (lf 3375445) (lf 110512261111943) (lf 110512261111943)) (node (lf 24741897609229) (lf 1004392886386851854) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 87970863497230) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091597) (lf 103365502009386) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927828394321764490) (lf 10939924496) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7583703085) (lf 1044951123972915250) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 846767999343362086) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 8560172056890246201400) (lf 16577880243) (lf 16577880243))) (node (node (lf 153937533927446) (lf 112159850332176) (lf 153937533927446) (lf 153937533927446)) (node (lf 12819341483) (lf 8560027915313891016712) (lf 12819341483) (lf 12819341483)) (node (lf 1826975) (lf 882798996190953514) (lf 1826975) (lf 1826975)) (lf 16980599019)) (node (node (lf 127004935774343) (lf 136352864600136) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120437257) (lf 738678309214519308) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 97867541135396) (lf 66528037642281) (lf 66528037642281)) (lf 3490065)))) (node (node (node (node (lf 1597579) (lf 3522847) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 139652204838996) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 90169349013516) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 127554355527716) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 122607358967856) (lf 95119232770189) (lf 95119232770189)) (node (lf 696403) (lf 8560054940210190172174) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 8707691961886615994416) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79724190736521) (lf 1597622) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 15571083368) (lf 16308920467) (lf 16308920467)) (node (lf 1007691) (lf 11946590258) (lf 1007691) (lf 1007691)) (node (lf 1135043461982863572) (lf 8781713131959281877052) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10551960965571011592206) (lf 138549069316126) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1024061) (lf 792708306576998408) (lf 1024061) (lf 1024061)) (node (lf 1925351) (lf 12349341752) (lf 1925351) (lf 1925351)) (lf 139104664527037))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160359) (lf 8855365006862502707272) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 792710505600253964) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 101166210285606) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 3482023) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 950362886474530852) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117540287063797563540) (lf 9002857862773317533710) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946225) (lf 11811815472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 8707493781512778776584) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663131) (lf 1062957274131955780) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363702) (lf 1062977062656868432) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8191210140077751713934) (lf 139649252048936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 882780299124572168) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1099005863165591656) (lf 7315693605) (lf 7315693605)) (lf 140204310388927))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 950350790235832332) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100948774286038799349235726) (lf 104463000387596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016382146554406048989228) (lf 792726998274670634) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5301739535) (lf 3473789) (lf 5301739535) (lf 5301739535)) (node (lf 2886000655) (lf 1062965521945559082) (lf 2886000655) (lf 2886000655)) (node (lf 2023641) (lf 103364831641660) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 107764085456946) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 188423) (lf 1008922877850550356) (lf 188423) (lf 188423)) (node (lf 9076653868811560468630) (lf 747685508200841224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 1062939682751217700) (lf 16980386013) (lf 16980386013)) (lf 1121531563521933496)) (node (node (lf 3020234789) (lf 14228570196) (lf 3020234789) (lf 3020234789)) (node (lf 1630279) (lf 8707502790911056789516) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8560054952304818077732) (lf 16040927463) (lf 16040927463)) (lf 3227913))) (node (node (node (lf 110512261177481) (lf 3490133) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964941) (lf 116009483796516) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434569) (lf 81373390569486) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590573) (lf 8560172049193664806954) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 10940039198) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695672337) (lf 1098994319904112696) (lf 62125695672337) (lf 62125695672337)) (node (lf 729173) (lf 846770198366617642) (lf 729173) (lf 729173)) (node (lf 8121131123) (lf 12348686392) (lf 8121131123) (lf 8121131123))) (node (node (lf 253979) (lf 131951059927056) (lf 253979) (lf 253979)) (node (lf 16845873331) (lf 6789149491433807593480) (lf 16845873331) (lf 16845873331)) (node (lf 1585320401457348696) (lf 1098971778305130538) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089211)) (node (node (lf 1035920284480454790) (lf 116561923440716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135164195684672269221896) (lf 828750301762093068) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 9002839860469435924516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408153))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 139651667968076) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 1062937482385784844) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 8707709969688055742500) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812294115631238) (lf 3391835) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59927477755949) (lf 14161182800) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750395977) (lf 846764700405825550) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855504637150434525356) (lf 11409162282) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44533509398543) (lf 1008913529518686238) (lf 44533509398543) (lf 44533509398543)) (node (lf 132503030833297) (lf 1071979319478042684) (lf 132503030833297) (lf 132503030833297)) (node (lf 729161) (lf 801737500627714096) (lf 729161) (lf 729161)) (node (lf 8389566565) (lf 134152767569976) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302683) (lf 8855355968876922372112) (lf 1302683) (lf 1302683)) (node (lf 16845889707) (lf 7010528434717234380808) (lf 16845889707) (lf 16845889707)) (node (lf 1013431976714764448) (lf 96767761317936) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 68727732019261))) (node (node (node (lf 872488965) (lf 3326245) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 136355548954736) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 6494019602851450667020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063144) (lf 8560054953404329705510) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1140957195) (lf 3228009) (lf 1140957195) (lf 1140957195)) (node (lf 103915728511141) (lf 129757338665068) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 792711605111881742) (lf 1728659) (lf 1728659)) (node (lf 140203773485263) (lf 8560136023695180660784) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97317584773263) (lf 139651064447102) (lf 97317584773263) (lf 97317584773263)) (node (lf 4094058533) (lf 16376291444) (lf 4094058533) (lf 4094058533)) (node (lf 1810643) (lf 12349243448) (lf 1810643) (lf 1810643)) (node (lf 8523817079) (lf 1071961172301447230) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521357615247) (lf 9298275992726942973982) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 8560090965708674318344) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 12617777212) (lf 1925283) (lf 1925283)) (lf 1139548161054572732))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 8855446074954330406990) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629901) (lf 97865930522636) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 8560172046994641551398) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288686631) (lf 1062965521542905892) (lf 3288686631) (lf 3288686631)) (node (lf 729111) (lf 1044913185855504398) (lf 729111) (lf 729111)) (node (lf 62129722695729) (lf 129754184122416) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 6272532570977943535624) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321741) (lf 1212496) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164280) (lf 129757942218856) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 123156108132496) (lf 112161729380396) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747322053) (lf 9003056017858387312648) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 16375873652) (lf 15638241445) (lf 15638241445)) (lf 9408965512754617893054))) (node (node (node (lf 4899020805) (lf 3408207) (lf 4899020805) (lf 4899020805)) (node (lf 1053936882281627786) (lf 950363984375562252) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532717199) (lf 1062926485121794060) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873069) (lf 97867943788586) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113809185431687) (lf 3408255) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228177935) (lf 950362887279837232) (lf 4228177935) (lf 4228177935)) (node (lf 1827015) (lf 801730903557947428) (lf 1827015) (lf 1827015)) (node (lf 132507124957360) (lf 129754318340146) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10671546503) (lf 819742003263946768) (lf 10671546503) (lf 10671546503)) (node (lf 136901614297257) (lf 1098966279136378888) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 828753601639153702) (lf 794719) (lf 794719)) (lf 2056315)) (node (node (lf 1026915284316102818) (lf 17047142526) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503843527) (lf 801722106928054284) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 792723699739787300) (lf 16040911047) (lf 16040911047)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 136353267253326) (lf 26940786663433) (lf 26940786663433)) (node (lf 972888033719779464) (lf 6493992581253686394892) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 128108608430249) (lf 104464611000356) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885804043) (lf 3408225) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 130856044888174) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395921) (lf 6936714440123032567822) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 129753781469226) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 11275624488) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080961228892078224) (lf 14966816828) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711885013) (lf 1062946279015678000) (lf 16711885013) (lf 16711885013)) (node (lf 139104664576213) (lf 1044938474622943292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 156134677889036) (lf 109961766567966) (lf 156134677889036) (lf 156134677889036)) (node (lf 1126004373065187482) (lf 8707628889501600137224) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 876647) (lf 11812470832) (lf 876647) (lf 876647)) (lf 14020088513050675216444))) (node (node (node (lf 4630618117) (lf 3326247) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 139654620758136) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 765688907835981836) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 8560081975002093977638) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3020038157) (lf 3195245) (lf 3020038157) (lf 3020038157)) (node (lf 130304812916909) (lf 1826976) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544308438262711230546) (lf 6936804512115580141582) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1080995317913796814) (lf 104465416306736) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97317584773257) (lf 13691805772) (lf 97317584773257) (lf 97317584773257)) (node (lf 7852236857) (lf 6272523563778688778248) (lf 7852236857) (lf 7852236857)) (node (lf 1827019) (lf 1062952876085444668) (lf 1827019) (lf 1827019)) (node (lf 16712130791) (lf 1062957271447371844) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014166282383) (lf 112161460944936) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551833759) (lf 101164197019656) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 13154648132) (lf 1876069) (lf 1876069)) (lf 2089087))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 128105521225897) (lf 1004399483054063624) (lf 128105521225897) (lf 128105521225897)) (node (lf 1062970472097464460) (lf 101164465455116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941613) (lf 11140726822) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259879) (lf 14966620196) (lf 4228259879) (lf 4228259879)) (node (lf 974919) (lf 130851414065166) (lf 974919) (lf 974919)) (node (lf 111225344864161882050265136) (lf 8560118010396182773810) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14228299922) (lf 17047249022) (lf 14228299922) (lf 14228299922)) (node (lf 105015642742935) (lf 87970863448072) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 16375775348) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 134156257230956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 352291) (lf 131952938975276) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 134149546344456) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 747687703466000420) (lf 16443547845) (lf 16443547845)) (lf 3252619))) (node (node (node (lf 4899282953) (lf 3539279) (lf 4899282953) (lf 4899282953)) (node (lf 26941055131661) (lf 1071979316256817164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770998050958) (lf 129751768203276) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091621) (lf 846770193803214890) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 711647915559436422) (lf 3539327) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11142328842870677880846) (lf 1098994319367241776) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 1630359) (lf 1044925283436396580) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 9002857885863061717048) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393673) (lf 12214992912) (lf 3825393673) (lf 3825393673)) (node (lf 136351858475176) (lf 6493992579054663139336) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 792727003643379754) (lf 1843423) (lf 1843423)) (lf 8523833451)) (node (node (lf 10847144904496058220550) (lf 116561655005256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 40136939708425) (lf 81373256351756) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 6789203550022498926628) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408145)))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 131955623329876) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296242312) (lf 738667310071709708) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835899593) (lf 1062939679261327396) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 116009483894820) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843385361) (lf 91268994875406) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523735147) (lf 97868346441776) (lf 8523735147) (lf 8523735147))) (node (node (lf 10035389090457605750796) (lf 1490979) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466419) (lf 134154579509328) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 846774596413128754) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 8707908141265799938108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279072875734843404) (lf 123155906297886) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 1548349) (lf 6936768480020026228744) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 101165807829048) (lf 1990885) (lf 1990885)) (lf 139105067245757))) (node (node (node (lf 11074084997) (lf 3359023) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 8855355999663247949896) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344237589254090412032012) (lf 6789194529629104635916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 828753596270444582) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489029) (lf 3375473) (lf 5167489029) (lf 5167489029)) (node (lf 130303739076749) (lf 950356289404665892) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 846754800640425998) (lf 134705007206549) (lf 134705007206549)) (node (lf 1974385) (lf 107763951239216) (lf 1974385) (lf 1974385))) (node (node (lf 792721505079378060) (lf 15033720928) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1387172460663029796) (lf 6936606350433440595976) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 2056403) (lf 1071961174851829822) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 129755526299716) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104918) (lf 131952670539816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 8781496930589865377800) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 134151156957264) (lf 7047258149) (lf 7047258149)) (lf 14093884494345342271550))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 116009215295500) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028331806735) (lf 8707709956493916209164) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930605) (lf 134151559610406) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 7449600049) (lf 1044957720237375526) (lf 7449600049) (lf 7449600049)) (node (lf 1777875) (lf 96767761874992) (lf 1777875) (lf 1777875)) (node (lf 132507192107241) (lf 103366038880306) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 927853686511222860) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 81372987916296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1024093) (lf 846766900637040676) (lf 1024093) (lf 1024093)) (lf 136905641107641)) (node (node (lf 1400995) (lf 13423263816) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 6493893502061884063756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 6789167521225479897124) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 3391829) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964965) (lf 78070896263182) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 738671712278970382) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091565) (lf 8560145027595900534826) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927828394321764486) (lf 13087408144) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288670225) (lf 1044957721042681906) (lf 3288670225) (lf 3288670225)) (node (lf 6510288981) (lf 792727002838073386) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 107764488110136) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261056277933637640) (lf 113259361976336) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819341467) (lf 8707601867903835865096) (lf 12819341467) (lf 12819341467)) (node (lf 1843297) (lf 93469226434602) (lf 1843297) (lf 1843297)) (lf 2072827)) (node (node (lf 127005875298439) (lf 138551887888456) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 747685508469276684) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 6936804524210208047140) (lf 62129453998121) (lf 62129453998121)) (lf 3522833)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 131956428636256) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 6936723446222775697420) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 129753378816036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 122607895838776) (lf 130303739125925) (lf 130303739125925)) (node (lf 679955) (lf 93468018163726) (lf 679955) (lf 679955)) (node (lf 132507192090831) (lf 9002839867066505691184) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520417992845) (lf 109964250497096) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089971177395601554) (lf 1099008065611399276) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 614427) (lf 846777894948012088) (lf 614427) (lf 614427)) (node (lf 1117027414004498644) (lf 129754989428796) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10551960982613777399830) (lf 139648580960286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 8560081958509419560968) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 103364831084604) (lf 1990887) (lf 1990887)) (lf 139104664395965))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 8855446071655795523656) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 8560081960708442816524) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 7231970444888118886438) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 3506545) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707655931444491223180) (lf 1004406082002976804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406036) (lf 103363622961166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 8707908134668730171440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10109185075051814371347) (lf 16107724912) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 101717107957911) (lf 9002641686692668473352) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056347) (lf 13154549828) (lf 2056347) (lf 2056347)) (node (lf 2039929) (lf 15570108496) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954577) (lf 7527172394363048755240) (lf 123705863954577) (lf 123705863954577)) (node (lf 55530505183301) (lf 8707745983091911983112) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778560549) (lf 15570567272) (lf 6778560549) (lf 6778560549)) (lf 1148555360443678942))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 1004393985764278284) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100949364644900102929465358) (lf 882782498147827724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824868412175078228012) (lf 8560081977201117233194) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5301854223) (lf 3506557) (lf 5301854223) (lf 5301854223)) (node (lf 7449436199) (lf 1062972119015325738) (lf 7449436199) (lf 7449436199)) (node (lf 1777815) (lf 127554087452776) (lf 1777815) (lf 1777815)) (node (lf 132507124990184) (lf 1044932977064804402) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2080563219) (lf 1144030866671910996) (lf 2080563219) (lf 2080563219)) (node (lf 1515577) (lf 765699906710355976) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 11007164452) (lf 14832804045) (lf 14832804045)) (lf 1121531563521802424)) (node (node (lf 88255274378863047984037892) (lf 15033876576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 78074720927756) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 8707628904894762926116) (lf 16577798375) (lf 16577798375)) (lf 3293449))) (node (node (node (lf 756683911430455428) (lf 3539285) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538393350181) (lf 116010289102896) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523123217) (lf 738678309348737038) (lf 44535523123217) (lf 44535523123217)) (node (lf 130307497500845) (lf 107763548586026) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175854093) (lf 13087522846) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695639569) (lf 14966784056) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510288969) (lf 1062942980480794666) (lf 6510288969) (lf 6510288969)) (node (lf 8389566579) (lf 9003056044246666379320) (lf 8389566579) (lf 8389566579))) (node (node (lf 221203) (lf 136349106503696) (lf 221203) (lf 221203)) (node (lf 12684976283) (lf 6936723444023752441864) (lf 12684976283) (lf 12684976283)) (node (lf 1585320401457315920) (lf 11409817642) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2056435)) (node (node (lf 8486322021408760414342) (lf 123158993305676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527523827993837576) (lf 846764700271607820) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751456828358694338600) (lf 101166076067876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424537))))) (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 116562057658446) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 1071944681640542220) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 8781496945983028166692) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900812294115631236) (lf 3440987) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 59926672416781) (lf 127557510004840) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843418185) (lf 87970460336142) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368015970476) (lf 8707908131370195288106) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 26939175837705) (lf 1080971123556745246) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030800529) (lf 12617146428) (lf 132503030800529) (lf 132503030800529)) (node (lf 991321) (lf 828759098391986224) (lf 991321) (lf 991321)) (node (lf 8389566549) (lf 104466221613116) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269907) (lf 92369580261406) (lf 1269907) (lf 1269907)) (node (lf 12013887643) (lf 7231889363602151653384) (lf 12013887643) (lf 12013887643)) (node (lf 123709958095008) (lf 1044931881311469616) (lf 123709958095008) (lf 123709958095008)) (lf 68727329366077))) (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 138554572243056) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 6789167508031340363788) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 93469628776486) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3020005387) (lf 3309929) (lf 3020005387) (lf 3020005387)) (node (lf 97318390243469) (lf 134154579869812) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 8560081961807954444302) (lf 1744981) (lf 1744981)) (node (lf 140203773452495) (lf 8707709976285125509168) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417976457) (lf 13423108168) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236851) (lf 16376389748) (lf 7852236851) (lf 7852236851)) (node (lf 1810635) (lf 855787293226025020) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 129755123646526) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014166282395) (lf 94569274638376) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819292319) (lf 6936804508817045258248) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 12751994942) (lf 1990851) (lf 1990851)) (lf 1139548160517701820))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 9372062998708729348180) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472097464516) (lf 7231952416195958210572) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846250155) (lf 107763280150566) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259883) (lf 1071972720797663268) (lf 4228259883) (lf 4228259883)) (node (lf 680007) (lf 1071934784022380558) (lf 680007) (lf 680007)) (node (lf 62129722499121) (lf 130853695766576) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 6493893499862860808200) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 1071986463619268716) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466033208) (lf 130857453863016) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15033704592) (lf 113261241024556) (lf 15033704592) (lf 15033704592)) (node (lf 112713432342661) (lf 127552476479496) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 6494001601647080685604) (lf 16443613413) (lf 16443613413)) (lf 3162371))) (node (node (node (lf 2751602697) (lf 3440975) (lf 2751602697) (lf 2751602697)) (node (lf 1417261) (lf 1004407179904008204) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 9395896332) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639757) (lf 8707691958588081111082) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600039) (lf 1004406082808283184) (lf 7449600039) (lf 7449600039)) (node (lf 2023647) (lf 828752501322219556) (lf 2023647) (lf 2023647)) (node (lf 132506990739632) (lf 130853829984306) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12282224791) (lf 86871082516496) (lf 12282224791) (lf 12282224791)) (node (lf 12416630952) (lf 10738532360) (lf 12416630952) (lf 12416630952)) (node (lf 778319) (lf 1062940782262845478) (lf 778319) (lf 778319)) (lf 8523849851)) (node (node (lf 8412490009117514285188) (lf 918844287360794696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165191) (lf 828743704692326412) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 8560081973902582349860) (lf 16040911015) (lf 16040911015)) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 138552290541646) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044945627757707400) (lf 6789140486433576091660) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803301) (lf 8560172045895129923620) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723149) (lf 134154579771508) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843418129) (lf 738668409583337486) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574799) (lf 130853293113386) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035244958226898321416) (lf 13087604776) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131953275011216) (lf 14966882372) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272265) (lf 1071953478270435376) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 1062952873400860732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 156136825372684) (lf 112160789856286) (lf 156136825372684) (lf 156136825372684)) (node (lf 1126004373065121946) (lf 8781415865796572561416) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 106994141370981130044981282) (lf 97867272945714) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14020088513050138345532))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 8560054939110678544396) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 96768163708966) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167521805) (lf 3244397) (lf 5167521805) (lf 5167521805)) (node (lf 130304007577741) (lf 1004393987374891044) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704738771141) (lf 828740402130911246) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144046262788374734) (lf 882802289357127728) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 6493974569610265067656) (lf 13826023502) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852204069) (lf 6493884492663606050824) (lf 7852204069) (lf 7852204069)) (node (lf 2056415) (lf 1071960075340202044) (lf 2056415) (lf 2056415)) (node (lf 16712130743) (lf 13153992772) (lf 16712130743) (lf 16712130743))) (node (node (lf 105014032031887) (lf 113260972589096) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796011678) (lf 846751502105542664) (lf 139650796011678) (lf 139650796011678)) (node (lf 7315726437) (lf 127554087092304) (lf 7315726437) (lf 7315726437)) (lf 14093884496544902529118))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 1004403881100640264) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854107422429315212) (lf 7231970430594467725324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 9003056034351061729318) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891648401546) (lf 3539321) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288653839) (lf 1004399485067329574) (lf 3288653839) (lf 3288653839)) (node (lf 581655) (lf 90170692108324) (lf 581655) (lf 581655)) (node (lf 13577312605488510795824) (lf 9002839868166017318962) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 116558232961156) (lf 918844288233209928) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802505322663) (lf 738671711876317192) (lf 135802505322663) (lf 135802505322663)) (node (lf 761941) (lf 747687708834709540) (lf 761941) (lf 761941)) (node (lf 136905775554745) (lf 134156391448686) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 417827) (lf 136350985551916) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 720654015100207116) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 8560036937906308562980) (lf 16443547813) (lf 16443547813)) (lf 3293443))) (node (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416811) (lf 14161117196) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071978770998018190) (lf 130851279847436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057823949) (lf 8560136020396645777450) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7600770206283894702214) (lf 878288798419763216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 14161412144) (lf 1450033) (lf 1450033)) (node (lf 2023575) (lf 1098968478964940836) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 103366441533496) (lf 16846332147) (lf 16846332147))) (node (node (lf 153935386165256) (lf 1008906381753581584) (lf 153935386165256) (lf 153935386165256)) (node (lf 16644513960) (lf 6936714436824497684488) (lf 16644513960) (lf 16644513960)) (node (lf 1827023) (lf 828755800662409258) (lf 1827023) (lf 1827023)) (lf 17114833147)) (node (node (lf 100616656707719) (lf 123158724870216) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 1062930885316018188) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 6936777502612443775012) (lf 1908841) (lf 1908841)) (lf 3440913)))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 136353669906516) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 8560027917512914272268) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 11006509092) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 3539297) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577771) (lf 122606553661476) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192721) (lf 6936741461720796839950) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735143) (lf 828759093828583472) (lf 8523735143) (lf 8523735143))) (node (node (lf 10035389090457605750792) (lf 1491107) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12282388627) (lf 1099005866588143720) (lf 12282388627) (lf 12282388627)) (node (lf 1007709) (lf 97866467639346) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 8781695117560772362300) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 156136825651212) (lf 131951999451166) (lf 156136825651212) (lf 156136825651212)) (node (lf 499757) (lf 7010555456314998652936) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 1044936279357980728) (lf 1876163) (lf 1876163)) (lf 139105067180221))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 9298077857433082495048) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947084) (lf 6936768482219049484300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 8560118003799113007142) (lf 7449960491) (lf 7449960491))) (node (node (lf 5167751181) (lf 3441009) (lf 5167751181) (lf 5167751181)) (node (lf 130304812884109) (lf 1004399484933111844) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470204565) (lf 8560136005003482988558) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 1044931877553176624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 792721505079378056) (lf 15033983072) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1387172460931514404) (lf 7231754255613330292744) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 1728667) (lf 12751896638) (lf 1728667) (lf 1728667)) (node (lf 17114783927) (lf 130855037943876) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140627843104910) (lf 136350717116456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 103363220307976) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1310800) (lf 7852630117) (lf 7852630117)) (lf 115457101795695841518534718))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 122606285062156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197556295) (lf 8781496932788888633356) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722466349) (lf 6789194546121779052586) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080514063) (lf 3416479) (lf 2080514063) (lf 2080514063)) (node (lf 7449485327) (lf 1004399485335765034) (lf 7449485327) (lf 7449485327)) (node (lf 1827033) (lf 97867273502770) (lf 1827033) (lf 1827033)) (node (lf 132507192107185) (lf 104465550524466) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 188435) (lf 1080976073842098252) (lf 188435) (lf 188435)) (node (lf 9076626847213796245654) (lf 9933225992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 90170691551268) (lf 15101305045) (lf 15101305045)) (lf 136904835801273)) (node (node (lf 1466531) (lf 13691699276) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 6936615359831718608908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 6936741473815424745508) (lf 7449944167) (lf 7449944167)) (lf 3547567))) (node (node (node (lf 110510650499205) (lf 3424597) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124898317) (lf 1062972117136277518) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523155985) (lf 792714907807514638) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057627309) (lf 104465013653546) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927828394254614662) (lf 1135014318145765392) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7583703081) (lf 14966734898) (lf 7583703081) (lf 7583703081)) (node (lf 5973385289) (lf 801734202092830762) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 1044936275599687736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153937533927432) (lf 116557896908816) (lf 153937533927432) (lf 153937533927432)) (node (lf 12685041835) (lf 90169080578056) (lf 12685041835) (lf 12685041835)) (node (lf 12986944728738600517712) (lf 1044928582776586282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816755)) (node (node (lf 819747502366670982) (lf 139651399532616) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729796874249) (lf 765699906978791436) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8560118002699601379364) (lf 66527500509225) (lf 66527500509225)) (lf 3391763)))) (node (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 136354475212896) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 7231871351402665394188) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 130852890460196) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059277) (lf 116011094507580) (lf 103915460059277) (lf 103915460059277)) (node (lf 1745107) (lf 6789194530728616263694) (lf 1745107) (lf 1745107)) (node (lf 140203907735783) (lf 101166881374256) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015053) (lf 112163273752652) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094107699) (lf 15839420524) (lf 4094107699) (lf 4094107699)) (node (lf 1007643) (lf 882806691967041592) (lf 1007643) (lf 1007643)) (node (lf 1135041812513980628) (lf 130854501072956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10551960982613777399822) (lf 9150539910550412492830) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 8707655911099364409352) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1044938478381236284) (lf 1892547) (lf 1892547)) (lf 139104127525053))) (node (node (node (lf 11074183301) (lf 3506485) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222821) (lf 8265069198701746569292) (lf 101716705222821) (lf 101716705222821)) (node (lf 130306960629957) (lf 8707655913298387664908) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 8560136018197622521894) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 3539313) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 116009483239460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002017000365523092) (lf 8560145012202737745934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913457) (lf 9003056039848619868208) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 16644333688) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 76974940848136) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956932425629850) (lf 127553281785936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393785) (lf 15838576720) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10805821584) (lf 8855446054063609479208) (lf 10805821584) (lf 10805821584)) (node (lf 97926681079912863791333380) (lf 1044909887320621064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1099008062188847212) (lf 15906709733) (lf 15906709733)) (lf 1148555360443547838))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736873683535806474) (lf 950356287794053132) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929432590) (lf 8707745985290935238668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623227781164) (lf 8707655929791062081578) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 87420906365067) (lf 3539325) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210703) (lf 14161362986) (lf 4228210703) (lf 4228210703)) (node (lf 1728711) (lf 129753110708332) (lf 1728711) (lf 1728711)) (node (lf 1085498367919587504) (lf 11946033202) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2080563207) (lf 1135030264486920288) (lf 2080563207) (lf 2080563207)) (node (lf 466985) (lf 792721504474628104) (lf 466985) (lf 466985)) (node (lf 16980353237) (lf 765703206855852070) (lf 16980353237) (lf 16980353237)) (lf 9187586568371679461560)) (node (node (lf 95119098552453) (lf 16107618416) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 87970863480844) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 93469494558756) (lf 15638257863) (lf 15638257863)) (lf 3326217))) (node (node (node (lf 900799099506311300) (lf 3359063) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 116010825973816) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 747685508603494414) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127393965) (lf 1044928579018293290) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898509) (lf 900827138461597726) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124826914660876304) (lf 122608163618876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120967257) (lf 1071950179735552042) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867093) (lf 127555697705016) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 221195) (lf 138548129792016) (lf 221195) (lf 221195)) (node (lf 16845873323) (lf 8560036922513145774088) (lf 16845873323) (lf 16845873323)) (node (lf 123709890961569) (lf 801737501433020464) (lf 123709890961569) (lf 123709890961569)) (lf 2056427)) (node (node (lf 1035927981061849222) (lf 131955086458956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877768) (lf 855771899526365196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 7231970443788607258660) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473689))))) (node (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 123159127523406) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 10738565132) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 9002857874867945439268) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 129756533260396) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388905489) (lf 1062937482520002574) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298226494919463764140) (lf 9003056036550084984874) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361882121) (lf 1135014319085289502) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318323159184) (lf 14161510460) (lf 97318323159184) (lf 97318323159184)) (node (lf 15101272277) (lf 846773496901500976) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 8707746011679214305340) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 94568603549726) (lf 1269899) (lf 1269899)) (node (lf 855787295240175770) (lf 765686708812726280) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709958062240) (lf 1062946279820984368) (lf 123709958062240) (lf 123709958062240)) (lf 14020088513050675347548))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 139654083887216) (lf 57728185999369) (lf 57728185999369)) (node (lf 42336231399437) (lf 6936741460621285212172) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 6789194543922755797030) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167489035) (lf 3342697) (lf 5167489035) (lf 5167489035)) (node (lf 130304007577765) (lf 134155385176180) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 8781442890692871716878) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762366017742) (lf 8781496952580097933360) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316510998665) (lf 13423370312) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852154917) (lf 5239505895649074839560) (lf 7852154917) (lf 7852154917)) (node (lf 2056413) (lf 103364025778236) (lf 2056413) (lf 2056413)) (node (lf 16712130803) (lf 130854635290686) (lf 16712130803) (lf 16712130803))) (node (node (lf 88521357582479) (lf 12215189544) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325175) (lf 8560117987306438590472) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 107762877595716) (lf 1990819) (lf 1990819)) (lf 9335178535360133824700))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 116008409956360) (lf 128104447385737) (lf 128104447385737)) (node (lf 990904631520952460) (lf 828739302619283468) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15772246187) (lf 1044926379995037734) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288686607) (lf 1071979317867429924) (lf 3288686607) (lf 3288686607)) (node (lf 974931) (lf 9530114062) (lf 974931) (lf 974931)) (node (lf 62129454063665) (lf 134152230699056) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10000416900) (lf 16913031292) (lf 10000416900) (lf 10000416900)) (node (lf 135802102669479) (lf 6936615357632695353352) (lf 135802102669479) (lf 135802102669479)) (node (lf 794717) (lf 15838904428) (lf 794717) (lf 794717)) (node (lf 13872496543862660726840) (lf 134155988795496) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 303139) (lf 116559775957036) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 129751499767816) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 6789149506826970382372) (lf 15906676933) (lf 15906676933)) (lf 3195139))) (node (node (node (lf 4899086345) (lf 3457359) (lf 4899086345) (lf 4899086345)) (node (lf 26941055131685) (lf 116007872626700) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770998051014) (lf 8707908114877520871436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104127639725) (lf 101166478721066) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449403407) (lf 1044957720908464176) (lf 7449403407) (lf 7449403407)) (node (lf 1826967) (lf 846766899831734308) (lf 1826967) (lf 1826967)) (node (lf 1990771) (lf 134152364916786) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 92368640737296) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 6125057697579801018376) (lf 136351858475176) (lf 136351858475176)) (node (lf 1040479) (lf 1098969579281874982) (lf 1040479) (lf 1040479)) (lf 8389615723)) (node (node (lf 1026913085091496068) (lf 112163608428616) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 846758103201841164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 8707655926492527198244) (lf 16577781927) (lf 16577781927)) (lf 3326221)))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 139651802185806) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 6936714439023520940044) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 107763145932836) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 1728660) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 8707601871202370748430) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523751535) (lf 134151828045866) (lf 8523751535) (lf 8523751535))) (node (node (lf 10035389073414974177288) (lf 11544059948) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131953274978448) (lf 130849266360400) (lf 131953274978448) (lf 131953274978448)) (node (lf 16711950553) (lf 11812372528) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028053) (lf 1071960072789819452) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 156136825651226) (lf 113260301500446) (lf 156136825651226) (lf 156136825651226)) (node (lf 1126003272882405530) (lf 93467615510536) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1892581) (lf 1044932980823097394) (lf 1892581) (lf 1892581)) (lf 14020088509751603462204))) (node (node (node (lf 9463472261) (lf 3244331) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 7600977402648716738632) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 8707628891700623392780) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255283307) (lf 8560090982201348735014) (lf 8255283307) (lf 8255283307))) (node (node (lf 42334217707533) (lf 3309933) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 950352990869733412) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704738771093) (lf 101164599672846) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788341966) (lf 8560172052492199690288) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 720655664502898824) (lf 14228414548) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852236837) (lf 6567671468958578475016) (lf 7852236837) (lf 7852236837)) (node (lf 1826971) (lf 1098981673104474172) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 8707908145663846449220) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014031999119) (lf 116559507521576) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 8560136001704948105224) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 129753110380624) (lf 7852597349) (lf 7852597349)) (lf 14093884496544902398014))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 1044957718224109576) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097415308) (lf 846753701128798220) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722662989) (lf 127554489745446) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449485351) (lf 1004403883113906214) (lf 7449485351) (lf 7449485351)) (node (lf 974871) (lf 91270203736102) (lf 974871) (lf 974871)) (node (lf 13577312605488242360368) (lf 101167015591986) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 116558232961156) (lf 927851487487967304) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010591510958326464662) (lf 792714907404861448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 765702107344224292) (lf 8389369933) (lf 8389369933)) (lf 136905641238745)) (node (node (lf 1351843) (lf 138550008840236) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 6051171644292049518604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845)) (lf 3326211))) (node (node (node (lf 92918464454791) (lf 3244369) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124898341) (lf 14966423564) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523156041) (lf 134149814779916) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 8707709972986590625834) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927820697673220230) (lf 107214598701072) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288702993) (lf 14966718512) (lf 3288702993) (lf 3288702993)) (node (lf 9076798002143725928598) (lf 11007066148) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 104465953177656) (lf 16443662515) (lf 16443662515))) (node (node (lf 153937533648904) (lf 109960827043856) (lf 153937533648904) (lf 153937533648904)) (node (lf 12819341491) (lf 7231862342004387381256) (lf 12819341491) (lf 12819341491)) (node (lf 2089183) (lf 846770199171924010) (lf 2089183) (lf 2089183)) (lf 16980599027)) (node (node (lf 127005875314855) (lf 131954818023496) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 9933258764) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 9002812838871671652388) (lf 66528037642313) (lf 66528037642313)) (lf 3457297)))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 138552693194836) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231115) (lf 8707601870102859120652) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 8707908128071660404772) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 116010289201200) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901283135817486237712) (lf 765690007347609614) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735119) (lf 8560118009296671146032) (lf 8523735119) (lf 8523735119))) (node (node (lf 10035389090457605734408) (lf 1491011) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308953267) (lf 1099005867393450088) (lf 16308953267) (lf 16308953267)) (node (lf 761883) (lf 1098976175546335282) (lf 761883) (lf 761883)) (node (lf 1135043461982863588) (lf 127555966140476) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1302559) (lf 136350046027806) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 7231916385199915925512) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 1062950677867495480) (lf 1876131) (lf 1876131)) (lf 139104664527069))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 8265069196502723313736) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871749) (lf 7231916387398939181068) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 9002839861568947552294) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1004403882979688484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406084) (lf 8707709957593427836942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 1071953475720052784) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 792721505079361672) (lf 16107462768) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091763) (lf 630578719991365640) (lf 105015777091763) (lf 105015777091763)) (node (lf 2056395) (lf 107762072289348) (lf 2056395) (lf 2056395)) (node (lf 16577781943) (lf 134153572876356) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140627843072142) (lf 138549740404776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 8781505937789120135176) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1062977066146562152) (lf 7315693637) (lf 7315693637)) (lf 140204578824383))) (node (node (node (lf 13355835527) (lf 3490121) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 950349690724188172) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465414) (lf 103363488743436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 6936768498711723900970) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789811215) (lf 3441021) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228210727) (lf 1004406082405629994) (lf 4228210727) (lf 4228210727)) (node (lf 1777863) (lf 101165808386104) (lf 1777863) (lf 1777863)) (node (lf 132507192074417) (lf 8560172053591711318066) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 253975) (lf 1144026468625399884) (lf 253975) (lf 253975)) (node (lf 9076653869361651826838) (lf 738678308946083848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1044925284241702948) (lf 15101305037) (lf 15101305037)) (lf 1121531563521933528)) (node (node (lf 1351717) (lf 13825917006) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 639588118269378572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 765702101975515172) (lf 7047274535) (lf 7047274535)) (lf 3211529))) (node (node (node (lf 110512261111941) (lf 3473749) (lf 110512261111941) (lf 110512261111941)) (node (lf 59927477723179) (lf 14966587540) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412361) (lf 846758103336058894) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590605) (lf 882798990822244394) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 878296495940796446) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 1044957721445335096) (lf 7583703057) (lf 7583703057)) (node (lf 8120901717) (lf 828755799857102890) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 1062950674377605176) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 123154966773776) (lf 1269787) (lf 1269787)) (node (lf 12685041819) (lf 6494001586253917896712) (lf 12685041819) (lf 12685041819)) (node (lf 12986944728738600517712) (lf 1062942981286101034) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816747)) (node (node (lf 1035927981128999074) (lf 113263388508236) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485877828) (lf 792721504743063564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 8707691955289546227748) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375385)))) (node (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 138553498501216) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 8560036924712169029644) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 134151425392676) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884139) (lf 122608164274236) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728707) (lf 6936768483318561112078) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 7231970450385677025328) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520417992841) (lf 116561320263764) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825623077) (lf 15839518828) (lf 3825623077) (lf 3825623077)) (node (lf 104576584825608356753915930) (lf 101165002522680) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135043461982748884) (lf 134153036005436) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10551960982613777367054) (lf 9298113863140357341214) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16912982188) (lf 8781442887394336833544) (lf 16912982188) (lf 16912982188)) (node (lf 1990891) (lf 1062952876890751036) (lf 1990891) (lf 1990891)) (lf 1139548161054703836))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (node (lf 97318121808009) (lf 8855365009061525962828) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793800333) (lf 96766418878476) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 103365233573926) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 122606553006116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729159) (lf 882783597659455502) (lf 729159) (lf 729159)) (node (lf 62129856716849) (lf 127555160834096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 720654014831771656) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 130851816718416) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 15972810832) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15033704606) (lf 12215222316) (lf 15033704606) (lf 15033704606)) (node (lf 97926681115941660810297348) (lf 1062924286098538504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 15839002732) (lf 16443580645) (lf 16443580645)) (lf 1148555359906676926))) (node (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 950362884863918092) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 107761535320076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091627) (lf 96768432144426) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113809185431691) (lf 3359103) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600043) (lf 14966669354) (lf 7449600043) (lf 7449600043)) (node (lf 2023635) (lf 134151157219444) (lf 2023635) (lf 2023635)) (node (lf 1085498367919587504) (lf 9003056040948131495986) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671546515) (lf 1144037463741677664) (lf 10671546515) (lf 10671546515)) (node (lf 991289) (lf 846764700003172360) (lf 991289) (lf 991289)) (node (lf 16980353229) (lf 792724804620124198) (lf 16980353229) (lf 16980353229)) (lf 1121531562716496056)) (node (node (lf 125905692598437) (lf 16644489336) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 765693309909024780) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 6789194542823244169252) (lf 15638257831) (lf 15638257831)) (lf 3178765))) (node (node (node (lf 7379454313395251101828) (lf 3539287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416805) (lf 116011094409276) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412305) (lf 765699907113009166) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167116) (lf 1062942977796210730) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 26939175854089) (lf 918841536971112478) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318390276241) (lf 1062965523153518652) (lf 97318390276241) (lf 97318390276241)) (node (lf 794713) (lf 1098971777499824170) (lf 794713) (lf 794713)) (node (lf 8389599349) (lf 129754720993336) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579283) (lf 139647641436176) (lf 10671579283) (lf 10671579283)) (node (lf 12819259563) (lf 6494019600652427411464) (lf 12819259563) (lf 12819259563)) (node (lf 123709958095064) (lf 828759099197292592) (lf 123709958095064) (lf 123709958095064)) (lf 2072701)) (node (node (lf 1384489) (lf 136353133035596) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 87970326118412) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 846766895268331556) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p33978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66c40cc843103142fe2ab8580a17b0cbc6f850bb8a8e13fc83981712173223485bc8c70ff542d639587270b5142ce3508466a113422440750b18eee1dd42d450af806e051c00a80cea15b12843ba86f4a15715bc3bc83a90f8542a60728468a14f127425d50a5878612da851c419088d42862de8680a13f127425b48919126224284ec3db09f611dc2b285450af2392c75c8889059a2384430845ca13718dc3699026a13305c484bc18f212b41243fc509382f2055c820819aa1233dc40b8408582c60f84277408381060014042508f8ab21e8a827c60d209d3fd62ec85bd1fe9423634586cea0ab126482a508b8d321a742d450598ace4162844c8e1111141662bc888911c2203c46f9058a10f060406e81b0a0bb13e424c905ca10b144430c875ea0bf417c43950839112420647088dea0ff03e40c6507d8ee641ee2af86710f4941e61d281651ec541de1b2875ea0eb1864371507389fe15e2838c68f0f61160e2b58582a0df0f742084f859f0a1e2a836c8d511a541ae46b8875095521e643c889311b61e2a834c0ad00ce2ca2829c54d093205e482984f90955419e439906591aa214243ac8c710e941862a69060a0c7143c2bf5061893213cc2558f911ebd417e46a88e2a0bb12ac0b8905b90e623543fc50598336133c3d7505790e6235440845838a1e160a82ac4ab20a721d44638807031d41463c585791f0b3e14469504f8e5215bc30085a90eee1a643dd504d8e0e1c342d448179126205a825cf87031d412646a88048b0715642c1504789da1d6a822c7451122224c46550438ade1ca43de5041831e40fe40788e110051a262b58688a07b142c3ad41db805a076a81dc4211ef540e60488cea8bcf17a42f384eea06f190c35450138ef23fce39a87bc9fe307442f48ff286cf07441b3834709de17a4809436783a207dc1b3872b1fe13ed60e9837b1f6a098a81ac037019d40ce465903191261ffa817c091018d40b62e584b50e3d40ae2de8622a05316fc31150278b7a1a0a812c11d018d3f7e15a8fde916322c440e4feb8bbe3faa811c7990b8a1a1a068c5e50d510336066800701a1408628884ee9f7b17943218fbd03f9407e2ef82351fa14076075805309dd3eb626b84d91f59406e2ec86a8a033155425d50178e5a4056288861f0eb9404e02d81f8a023025c131500f875e10bc1e04fdf806e033c7ef839ea01b14f47ac8439019d402e00280eaa0130754377831a9097221c42550078876110c29e500587be1042801c799073d40060a08fff806e051a7fec5db0b513fee28484ee9ff316fc3124ff7807e12d40a74ff58da618927f9c05b03f53fc62f484ee9f2b00fc7ca47598eb213643b048a3917e228a7f7c6370d013fb60c38185003d3fae02a81fc8fc323443f04fe98b3e1aa23e2c7c500053f9e0c2838a8f8f1f1c0014fe58b921a027f1c1af01d53f862ea86bd0bed3f7e3ce87951eb13f761d8844107ad3d560e78f54900310f421b853c8fab1f5440047a98a6e112a3d0c7a10a4e1ea27edc3b107ad3f6602d84ee9faf17643124fd58bb2188a7e9c1cf00720abc0f04fd180aa07e2458c8d110691f463e888b0904b233c4124829839e01042e781e68cb716d41d7802b085e0f04382865a8f971f2c414489d8b1a1f4444e4fcf8766015c23285e307cd3f3633f8fcb8c7218ec29e4fc98c6e1aa27e3c1cf0b9a1bbc0f4800906353f1637787169f7f08a40e78fc503ca163c2c88fbe9f8b001400381f90b32098a416c63d04c51f7e41687de9f870ec402085cf07a53f061d880410b9e0f52416c8cf10593efe0fc8fbd801e098a227c4db06ad1126227852508913eee20e844a9f7322bc3f2c8870fc9212645f88489f6f073c02085cf03c934a6456881f917e207a675c64304c51a262aa85070b011a1634285910d112ede3f48b9f91c2203a079c5c10c4103c6078800f01e52e56377871a971b33ac1978d2897072e0c5c68b9505be2e7a5c6c2c9058a2eda5c1cb7f171a0b4c5c14fb5813a14f27d9c6ef0b7e1c527d8c5e51f5f18dc3584fad8ad61eec29b846690ab22e442a462b8ad614342c046298c56163c3144fab85ee0bbc4e54fa98ad6127428384ee9f4f08341008b709f4b15ac28785829eff15ac7bf4f7d8ada3df27d1c0910526031a7d0c40307fe13ba7cfc6430d55191632282629f3b3e4c3534f9b871e3e663be877b0b513e5e7b581b90827060400f440d8826135c2064f95876212d42e583d69f27190431f853c9f23222c2ffc8d510e517f62ff85890bf93e3e2a684a91f1b06347c5c875118e201a7c4c547031a15dc7c3c8051f0b23544454869882e10ca3e9c7d310d13e0e286856b1ef614942bf4f818ada0f747bfc41908d13df61ee846c9ef70f742b584689ef31de43df4f778ad6155c2bf4f758ee61e9a7b9c41908891abe5bb8b9104222e6a356c6af0b321ab27b8c80f11c21fda7b7c7af1edb205c44988e890db191c29e4389908e23444364387871214ec1c34f6b82be05fc0dc4f698b7e18827b3c6650cee16a27b2c6670cf216a27b1c18303653d8635d86b71e253d7e2b184f30a8215e27aec1b302fe051a7adc563092a13fc2bd45758a86158c24584ff0ae93d6604780930a793d5e2d185911eab00f40f44f5382820c6a7a8c1c703b530466088029004a2cd2608cc1100462dba7a7c0370191) (ReplayFast.packedGroup 6 0x45f63b68ff2a29b197c87a50878ada0f742775073930e41ae2b8908687f70e940b283528623271c0ba910307f641cc1eb8511139e3ddc8be83110376261c439c4f9231d1d860ab817906b6449a254c70520d50f5e28889c7122218647bb90f1229a148c25487610ebe13a420484110b9600d41eb44a9938615ac28889cf0aa60d6c254815302ae261c4df81bb0e5a25a406684ef073e02b41ee8399138a11d462744a989f2144424c905d02e21bdc3fc875711aa13a44398409076e12a2188c9cb02ea0c444d250bf8ad642fa8bed10307f641cc8a6c56b0a22161a839c175138e15e64e484f3139e154c2b1857911162354439849922fa12aa469c49911a50fee4e38499220605d44e78553138213d41fd850f1392158c839888b11aa21cc469c70509550fee4e389c1220605d44e78553134a0fec469485190a21fe40b784cd02ae0ff44c3849322990fee7bb83fb0772270a1fdc06b09ea1264254887311aa21443fc816d02de0d6c26689bf07f61cb42f6875ea31f05e482ac70520a9217e46d889310bd41ae24c8553073241aa8c6c6f70eb141961ed886907f2419442d517d8e0a273a469d15902ea273c4e0870502ea273c3b289c909ea154c2b1857911162354469917ca0d741ac3c55187a0ce0fda862c56321890c464b4831105f6461a8c5c0dd01c2007a882c5050aa644128c4c40d081616fc2ee8622a30f25a44e589cf13861a140668651015a30f282ac553073241528c1c5630af1440e88191829edf0e8c7b751858a0a0d8403585f502e640cc3a35183934a2734282836102ea273c1a889d0a30310648bfc557088945f61cc878a86a31c8c3b2855307321bfc1a8878a901f15a440750c9839e43228bdc7710ede16a2429c8c710a545e685c816ca2e719ac8b9480d908620328bbc5590afd45d62ac8584a2e7197c2d451718ab243c282cd0590986456e2608f6ea2af455c4b445858ad606ec2c247fb80d21fea854c57107ba42a28aac0e513893fce2b883ab1fe5213e430884ea28315c44878911090611dc4e189c50ce2039420c81b108d2112c0bf818107ca43ce060801ea0c7126425444b7815a06421e3c4b7214a0f1c341480f82ae066a402c54d0fff1c0482e47fba282045442988c70fd905d63fd85590ad605d43b989a50ffe418c4e647ff82ae05e42b4850522aa1fdc3fc87ff11c22354449880f100a232c0cd83a106c214142ac856b0afe136428387bd138e27442a6915b21e545be43087e8a237154488d44bb8a1612ea84cc17902ae42628b6c54d20a945a68b48756a2d71ca43ad51698da60dbc3d047fb82ea15a44d289c90a8e055c27f9073111a231c3fd835d02e1459e244848f08fa270c4e08f8113891f3600188870f9945962a38179218315a48604ceb83a633aa8b1c7130b5145867db840ca2bf055c0b8515d814204c28adc393031d45664e891038ade440a8abc9c3019a02b42458bfea207440c4df515582ae0d840b851538932454a859c3dd2165237e82487ea82eb237c0ba8986a2a71c0425547f390861fca8a8c559229f143c2bfc56b0afd21864708860a29700c403d513d805e031a894c55921fd20b60e9882c82eb15ac89489cd0ab2418a0b6c175098605b2894c56b134a44a48a5913d13a1452e8a5912906c214142b587230e8e232c44987ff02e205d40a980651ec645360dd8968a29715642fa90f1138143ce391855921e5452684088b291bf237c4c3504f8eae42b482751478a3a14540c744bb893a12ea8a2c49909ee1c042a684aaa14b12748525143815a11d408951418bea140403483db08f60ff2809c571074a404a89fc03b018d237e2b888df075244f680989be91bf269446f89d0916f22e445b504789b6411a89dc55f0ce21e7a89cc53d0f3e432c3388422a26f1cac3008756a26b13bc3ab861907cd44ce2af879ea26317c43a3512f878e12da25dc70f097544b627c817091bf0d7446f46af9c56089c35748dfa25226fc890907901a627242b381c501ca271434b90c52176222426684cf11c2218446f845f0a321eb2895c55f0f4944a61d289be86a31d141a888d2a24f154c869909502e13dbe2b38f6ea227141488951258a0a154c24c86fd0956448e87e8744a24315c40b281830371447e1cc86ff20a144762f783fca23702b40c65119883214f288bc56f2205445638585a8a08b13f47af87012089444e0b890330e8944462a6870120a90d4646a88c2869f0d3c2768350a21f202c44988daa21b15340ab905ca217435c3a04f6f9ede066a884c73521d315bc87451078a4e14a41c5510589321bf42555103874e404a880c5530a0a1bf482a50798ae241e287fc56b0b0943f62ff88c2a1f71c043a250518ac613f42a29050a1f312641dc84a6a1ef230c3a248c1a102230243ec8e110fa134287ac72f0e6616a2879c7a30dee1d12878c56b0a1a15fa877c8e710cf22e443350ed8ce2112a875c6fd20b943a63b687bca1cf019c0b950e589fa151c2bc50e38ca217bc7a150e18ae20ea47b150df8a0217bc3a350718ace0e8c83850dd894214f286dc5df0c4943660338b60a1af132c1fe50d58c1a432c2d450d38732063a868c3fd219f13340b750cd80ce05ba865c65f0ee21e7a864c5c303c5431e27d84910aed12ee2ae84baa18b151c83950c38d1e1b3a80cc49d203143068398157112a)) (q (ReplayFast.packedGroup 6 0x158c2b981bf232e46ac445885b111e22dc44690b700be05d40b8835b11aa27048cd82ed024645641ec83ed07b62714846846ca3431a3c3d6519b82ea158c02f91972356222c42d89cb06b623544e091350ae606fc4e1919b07b20fac1ed89c501ca11a40988415014210ca8cdc563232e46ac44488610ae643540df48d58a16187c20888d509d2273c8ccc70f0eb93bde4e789c313961a143288ef6a26b158c89a91978a16151c7c751358ac6142c89a8f8f9f1e272289ac05f02ea158c86789c10ae606fc89a9159a356222443090d5937e1cb486a9120a26b0f641ed89c521cb039420c8468a19f0f0c8694f89877205bc82d90628ac7158c4e3854d09f205d47c489c321ca01e44e083b920c621dc43d88550faa433c1fc4f899f12158c4e3854d09f205d48d5888b111a17fc42990b7095605bc0b686f7099a0d6c4df9017138246841fe4563938e017c2b189c321cb153427c817521ca418c43885ff173e222c2bb89c90376261c0bc81572207066c1d19158a1cb0edc1dc90d31381158e2b18f89939238ce2878f76995b1a3422b4563938e15cc0df856302363e222b1c4f90a9a46ac44585ff20c605d402f83b721a627041f983eb111e22dc44488610ae606fc224864b0ac605ac4df83630e5a3bd486a861b026232b44e582ed046a1b2c1738e328ac7153427c91ab111e22dc44488610ae606fc2b1849902ea21f439090d502620bb418286d11395435606980e50356271422e868b0d2e1f044e850d38c3e1032863c76520e1184e2e083ce86231cb43ae4175a2060c44285861312d2431c0ba8689139212448ab849508fe27041e189cb138a18647dec3dd081105d686389a50c2625a40328175139e154c188868913923ef48d550c78c2607141889103201f142c7c74613934a184c4e0806b0622440c2858f8f201e272285dc031006a12e2849c1671f4f014427748e18796427a309c6130622440c28589a50d12272447086191f4e017c807d0c51f7b223485b835d02d93e9e34489c9134a103483783c3138a270c2388b61234636b2470c3110d1227240ba910313963e9c6da89cb0912459c4e1811911c13e9e34489c90a1636d4244847d138627141e18f9787ba102a309c3112206142c0ba890f12223e3c0df85710c2618647cb812b0dc61b9431b8fa70d0e0f0c85284090e120f7c2d44fa78b8a171c3ab84e908113e5e30c850b1f1e272424e89cf12221044206906f09d613a41ef83e10786271489a89c308e23e541cf83991a4d184e18891030a163e3c0df89c902ea273c4e5861322aa049447089c30d0a466a7c7c5550afd184e4e58175139e154c18891030a1626944e481bf22aa43145e0888b111e216c45b88d50bda184c7c786d11d72194409488e113853e3e10b81e31c293e2689089be9ebb058400f48e18ab60f0c8528449088e171420d868091ab103483783b70786465a468c60121a9233e2b29198878f12741e347fb88f61fea463c563217523162b49092917f15c47cb48b989323e3a455c5631f11229e2b88f5c9137154c86948998ac6431a0edc5bb03b5225e2b190e4810b15c404248938b6e403a443c1d31f79210e1058fa6833b15a40ce457b8ac615ea12ec1cb04b90ef61d783bc877f0ebc1df43c1875e0f0222cc56508b112ae24c84aa894f126425347af8ace1eba0d0c569034106662b48198833f15a40cf47b18ace1ec23d6c5670f591ed62b387b488bf159422f445d8aca117222bc56508ad116e2b2845a907f210c41f47f191261fc2405c8931015215e44988568f9322fc3e447d9917e1f6243fc8d110fd1f1e46887c6908f2344423481d91a22072442c8d11155217645c885c8fdf22e43f74883918e231241dc8c710751f3e46a87ce8277235409d485b91aa216a41cc8d510711fd647087f49067238441948419082229a426c84110991f6e44387da8b1b233c2c647c5919e1f122c6c8970b19220644d858c90ff22642c6451f910a147a3fac8810a3d1f3e441851e89a321fc268413b8fea04ea001c7cf00051f263e48002a35b175c0f5c1c903d5066e2b4819aa35713fc2bbc5630aed46a6377814306760c6a852c5090ab642923d9c5670f6544be2ae912e9fd707447f5501183a6404280bc363202d3f460e88fd0a073074c81c4b958b9a2e52322c1d30c893de62b78f7883d3073c0f441e7839e079a1e7c3b1079d0f561d883d48deb128437a4145894605120f1c1cf03c507960e781e483c3073c0f041fb83a207ea0fec1d103f916062b5858083f307440fc41f783a207da0fac1d103e912f624e84bc8973127425c4423876a108a1e8c3b107a10f4e1d883d288d315b423445878ad6161a1f3c3b307cd098e0e9826288d715b423544678ada119a236c56d08d91f0e2b787c28f7715bc3dd47bf8ade1efa18dc1d506353d4e0ea8f52836f15c40db41b18ae206c27b1c5711ec506ce2b881b2836b15c40da47bd8ade1ef23e0c56f0f8142fe28690bea2430e9489051a78eda410a856c72f2159407e0e8901e9f7f0a3c7df51a58a1a3dda7b5c5711ed5468e2f6821f081a3edc6aa51a18bda1d628cfc75b0eb244dc39390d4837315c40dc519d87be13ba8cdc6511e7946660cc851b08b1455623e915522cd465e4e189c50ca2105c2185195802205328c9c4190895464628886190ead44be24e8713225d) (q (ReplayFast.packedGroup 6 0x270c0b9817507d61d847b88689138e273c1828f89138211bc4e291c3139a44144388b9f23ea04d4099805f00e646d4067815302ae41ca7c4c30500f2187409b8135081a00ec04680ce8ec3273c7b8817307d61a2448789c302ea272c342848508e619444e089c50a1a01e41ee906f0816185c7ed803f19b90fae48789c31ee206ec4c381570aa21d842ac9171229e27044e6857f0a06141c4e383eb1f111d860ba90cf060a3dc40dd898702f2055c4e7915d0aaa271c3b0914113991d867b881bb130e433c4e7915d0aaa271c27c8175060a243c30d87610dc61b943ac85c50c6e1a1a867c90f13863dc40dd898702ae05cc0ba89cb090a11cc4e089c50a1a01e4837861f139a141488191d69ebb059c7ae490f9ee2155c48790fe9223205c0cf490f9ee2155c0ba890f122206ec4c38179219e0c148a789cd0a0a45744e786710dca15fc30886050a0e45ec4e3907b0f3e0e4c37b916ca2bb3dc48a789cd02ea0c140bc81570afe141c4e39141a20a46d47c6887100be2e7c8ae8198a19f3dc42ab90cf229e27348a091b0a19f433c4e28f710aae459c08d91551efd459e20c85570896111c2e386810c6e119c8aac4d70afd45062828f710376261c0ab83eb220605ba7c6c5531f1a4412867cf7102e6272c23c91a513813dc60b981751392433c4e69155060a3dc44e1848308e227044e280790c3a41bc2068509138e450409b803b1fb6171c2e786df04b61a841ad89d10e4641128a0c17313923dc44e18483138205d403c91550c3a103423889c5060a06fc85480e5084204c401d80ce9ee305d48aa8305139205cc8b389c108ee271420c91f123ce017c7b889cf0ce2157c225811908d211ac27586a1228227444c391f7874645928fac0d301ca261c8f9c15702f206628f3c54709fe04d406980e5130e055c8f351f182e627248b389c108ee271420c9155219e273427f81bf0a8e0394234846b09d61a2c35089d10e46460c44490810f660e848f7c183037147b63b28786a2cf05d48aa89c900f2187420683b70786271c2a084ff23c13e462a086fd1ebe3e442535155939213fc0b989cb22ce4554069898702ae47a28f5c7950a7947a62a391e7a30605e48f1c889173e0662867c9c902e605d48f489cb0c360c1486789cf0dca19c44e1848308e227048f189c4a19f05d40b989c923d2272c2a291e7219e017c03c89c108ee120c4e289c31ee310642a284ff23d6034c072898702ae05e40b78f710331433e0ba817323d2272c1828137026a028406990cf138a03944c3815702f2063481f8198a3d3123c23e89c1138a479603c91e4a3cf27242a284ff02e605d486789c523ce272c30d91e31382120c4e1841923d2017c08f91eb88d61a2c35089d10eca460c444888d210242dc3d684cf02dd47a64e48545219e27140b9817523ce272c30d91e31382120c4e18419060a13fc4878911037e0394098846908d6030427583e50d161a8445f89d107421d943d890832305479e8b3848f023e27048f2c5110c3e41ba8f1c0790a2241ba867c4ff02e605d423b84711382270c03c90d3219e0edc4e391e1a0c617fc4459182a3bf0ee4831843123bb217443b51dba0c617fc4458576a30f15241dc918720c5476622b86c90fa71f4c45d51d786be05c288ec3db223947560af801ea3a71c8c3b287aea3a3060c0d8478ba28e1e2a8e7c6510d99471e0ab91c6a39b41e44c351c7a38e261a8e5c8d70f1547262e583d2a38f41e44df51c58832119a38fc69108b91c6638f85930e3143de27c86fd0a9612ac82e85ff099e43da8e1c50f0b0d22c67a888b105f9470620b845882e705cc6da51b982be0512833d06707f145662f281fc910344840df47cd874206e2268c76d0f7d0fb63e6888082e70fb44e6835f237213441f689cd0376261c0ab8505220605ca268d15907da27348dc81bb09a2261a8dfc80f102e23a439ec68f0f6513468d883eb82ae05e42b4850509321534881912d137e45c44e091bf101e204440c85ff20c612ac1f5873d09a146fe1d083a322122742881c1790fee2e7c88151b987da27341af91592372271c2ae849d1392158c4448861037e46fc26689bf0ae2060c3b991210a7a034c072841508b227128dfc9c90ac6223485b83ed139a46f62828170a3730fb48dc51bb8c3a10328dcc9cd1392158c8dbc88b0bfe45128dac505220a46ce82d816ea2b30fb44e6835f22b146c68d789c6a32f024406750d5a1aa1d028acc9cf07da27348ac89c7232e46be2aa85070afd468e39187651edd465e4e783ed139a27242b1888b2092447c28e889aa2bb034c8ae51598aa6441437e85ff20ba222c0ab8563130e06ec4e451358082173c0f450d589960fda846c76d0f753e3e20b84569e53412444d45638a8e46aa1f6c5630a163e3c2b1919707da15cc27f91ab037e22244468861216e05bc26690d491ab05d41b189be87db23544e484ff07d92356807856287db158c02f850b02ea235430d830507da05ac4df83630e5a347c12d875d007a1c440f443ed82ea2354182861b0ac644d42b981bf232e46ac44690b700be05c41ad825b211a27047e1915907d60fb47945159a32e4562846c50b08223bde274875e91ab158c89a91972356222c42d805f0a1605d44e5908d02d626fc1b1872d1a3e3bdc46a870f0aba427c3ae85c1233700fc1e9508d9396) (ReplayFast.packedGroup 6 0xa046ea52cd84ce09fc13d8e6ea59709bc1398ea4a59309ac1348c0ea58f04f40b45195800a4652962c03d258717340f4509182ae424440752c1807e3f6a95fc5dd0bb613ba94ac5bf25294abe137827b1cbd42f695792bf217a3b4a95fc325064e3822957ce1f255e3c7a95ec5c9056607a295dc7010a92448a95cc3b920c51d1e2828883216e1d1c2678170a56f1bc47a952b58dde3d4a959c00704c547761dc91dca5630a8441652af86463b9a956c2610b514aae41f88cca49b151c27e924ca5534a242045217a2e21564338921720f52f162fa8bc4a54f01940b641518abe19c4222414b82a200240a552a5937e1172951c5110c321022950c5df03f94a7e0ab8179234546fe39191b3874646fa83fc15702f213e42a691b3095621c443d8b9f101a41fc0cc51df89ea477a82bc19b20ae12aa94ec35f118d4a6e8db8f5ea53300e406350c385ee430a94bc097003d4a562de87a0a5274314794888a9fcb18f47f25291a27e1172947c5250afd4116391835f20894a360488262a5171b643ac5289806a3f6a943c3b50a794a1606d8198a5070edc22352818a8215da93fc6a108cd49f617b80d5022949ee27681b8a4f3191c04e8262a4ef00e40f452758e461d1230bc60b0c2e16a2939c5c50c6e16a2938c779071549be30f875ea3431d948d0526d83ca00140fc526b842e3a72934c84d1045499e2e383d2a4cb05e40cd526387ce13ba8eec54910d247742535261894e497e87e8740a4bb200c5cf886124b725a40cc52598b7e3da492bc59b0e2d49562e583cea4a71874208525189ea4152927d241249b3e1c8c146ed8dda1c5a925c08d018d49262748410a48f0f74233524591161e2e824906d0f15490e28c8434a48305e40c7514d8cd6453291fc7270de948f633886e4a47700ec1e852398a72112a91bc03b0b960f5290ac3db1f1d476e2a084f309060ee48ed51cd81c6007a8e3c3d50b8e112a8abc05503f9365e39f8d96a1a31ca43af49cf823611a24e6c3ef07e62f02368c64b0da1272e844857693931db44e3c7290f75271618b86f4938718542d4471f87b61c7a4e0c5cf1fb526fe433888e92d3133422c43d788e23e3a0bac6370d0505ce1eb817502e644a44e7417382ea0f5c0b98689138d05ce0b9896907ae26fc4e08067138627348e391b4938705d41eb91c2937f05d41eb89878a1a161a46ac5590c552266824818c82eb05cc4b489c902ea271c4e588990922270c28489c0913327242b189bf11122e7c0b9896907ae41e44c34579815a48520bac9c907ae05cc4b48579139605d4248847f22ae27044e286710abe3e0420c844b088a02341e280c682eb22644e6854709fe05cc4b48563111622342ff8853216e12ac4df81751382019c455d0d102d905d62b1888d216e0f5c0ba861d115605b439f8dba915705cc4b483d71156473244cc54702e625a41eb81750c3623543f6888d0ac6226423f89c122ae271428886710abe0f747c084190dca112c20880d305da028402f810c930f261c0ab81792455272e4e489cb02e625a424a83d71b6922ae2b18889173e13fc0ab8179033203e445549c382e625a40ba8491091611fc4e089c3138a18741e18fbca1a31cfc8685123a24612aa91ac03b07a5480e90188e6a467115c87787ac919f42dc4675231811a032a8d9d1b30955234e2a588d2a45f14dc226522d806a01f2915c0d5033148a621a885d1011463630f861507a5235627c887511aa4634255522786be05b2912c7730f3d488e025807ca3af19448eb52218752486290fc07d243b00440a3521b8eca12a290cc7790f79475e0568c6aa27f219c40a4f89a2f614f2487c7650f5921461af8171099e1d121ebc17312d2475c1eb9171235e243c4e180cd015a2142487c17323ae0f5c7c4913f0ab215fc26b91af12d245c44e080670ce22f044878c79806a00bc224490f82e625a403e8011009605247bf890f18f1485e29b844b2427111401d83d4a27f15642bf84d722e227044b4848708f6270c4e2867108323dfc2258445011a44fa7c4c173139625a49098f88a42b1544824885b031a146c2195213a3ae45c41eb5211806e031a907d05b02d948368a287012245481e7b3841b0889481628c87ac9f1327042498f8893a30d7c380911290a3271c4e1817312d22704033848707722cdc5f58c5b00620f421ebc17312d2475c4e78851240e270c05680cd240a2744907855518ca121c4e083d72419483e4e791d710a205cc90380cd138648144e8914f241b0d444e6520b8b52482620f869b08cd48160b98969015a15ac9028c650a4a121c23a89c121662712903c55724090d462828350a40b453c4e691fd0afe141c4e3435186be0d42901c86708b548062f686dea3f71d948d8c7230f5921464e791d702e625a44e591fb234a27040338e33139a46c42f78503220a17fc42851ff806201f28fdc9cb12d2270c24691faa3fb0d7c87b51fb9396273c4b489c3019a1a14056865118c547e600a8146a3eb00bc22351f18b361c528f3c09719d5233e4098865119d475e0b981c4a2cf13341fc515d8e461eba8a0c6970f65442e7c984630845440e1ee8468a19f0f6c22c487f8bee21fc4505073806a0f427d5c5ef22153e264b4830d1f563ae27b8c2f70229243e06c89c487d7106c29e41739ee20fac89481728ec313ac2344173921e)))) (q (q (ReplayFast.packedGroup 6 0x29227eec03b0b8e3f72a0bc97713f6121c4f6541595962c2c13d8aeea4db001400380f4958f177c11485c324d929ae5358287158d2a8e515869714152a7e54f8aa305122a52a09c1d503a60e3a958c09125612c0637a85a895b72b6c56b827316012b6e137828915b5292e027807a949329245255411a61617daa07c2671575503600580cea70300e49c0540b82520702a04c5c300720792a03c04f025d501656f827114dd500e19f83aca803177c0fb53ff8bbe0cfc0fb53fd85162c7a9fdcaef14de09ac56f53f98b7e189a57bc5c315ed4fde3f080b695ef091c01981e495cf08ec57b4ac18fb62082527c5990d0529265248a4f042e2b02524c2191491292e55a8a4b043e2b9a9f5c9910772262a57bc5df009e07ea524c22514912b86516869714192b3e2f281f6959b01540fa4ab78c5a1962556c5df27d5293657b8aad149a2b84101821b15992ab657b81ff156a2adc1048221155a4fc45244a4d83fe080410a8217159e4fc45264acd83fe2bdc56693f114954fd602781f8a7e7013c0fa53f1809e4fbe2ef81f88a4314b429092e6a7db13ec4f553eb83f2004c2d450598eca41629f4c233009e29962f281f894b7296c1658a64a7cf01240f553e58ada15bc35653e38d7a4f862ea85f8a7bf12d496053dd8ada15bc36986aca7b73ec41648ac6a7b319a42d453d78c864f5a940c4f325014f5e2f286b0937710a44dd53d58bca3f429e9c09700aa03d257bd3d315ee2b8410c8ab6a7a74f4c573821d15694f4e10a822315814f466fc8efb04323a6a9e7c219043e2e429e6c51101014f2e0128f50a793016c02a8468a78f18f414a9010a78b16e42c58d299a521962986c5d50b664c342c5c0291ea116262c4858b0cb14f0e42687dc9a2334441918ce4a7830d7446353bf8d2e1ec29dec3db08ee116251fc4ed0f761ef42f2834b03f928e60178119269d28ce51c8a3308ee28fa517c489145d28c62398479146128be23e848f145d28e6238848314714eee31b867ea77301349c753b78a161574387909ea76b1a7c1f184668797156c20c866d079611127c4c55f1f114ece2de85c50ead4ec627d84770aed4ebe16a82e71c5115ee27d857aa75b0c0c36f53ab80aa4cfa9d4c47d0d1a4e9c3d684c1099615dc4df8456a74f239c47488671122115c25f8576a74b30d46f0828b1d494e8e30a875ca74318f42e4829b0d054e7e14c8039019d4e7614d935e91831c8c460539b916e223a9ccc55d0abe3f6a9cbc00b002e031a9b3c5c70b961e825b3d367043208341128b66a6cf4d9c10f820716ed4e569ca93971d514d9e9b38b6aa72f37a41438c3ea72b4e54704827d18ad4e5613d82811831402e80580c8a72700240645391a72239b470082671d454e469c8826904f637629c8cde504de396a9c7c03101014e369c68ddd18620a1c738538da6fa09d41378c18a6fb4df47044c13982637fc1388c4e982709d41378c12a71739ac61582871bad4dde9c59377184e09cc607537784f24dda9c5cc531c0609c47375389a71209d41438ddaa71330bc1378c16a70f09e47865363800e4d8a9c2c6d320554e0e0d1809501d54e062e481e4912b1fcc44a537f815a045a9becc5704e239c29bdc5cd03c54de65fa826f17e14dde1458dd4a6eb00e40f05373939606629b8ce931d3a0c8418f8ec71a1e4b146f4536f864e352a9b6cde918320a1470d536b980e36fc13c8d7aa6d30c7c6ad5367842637129b2c23f03c14d8e00a814ea6c33d648c580c6a22313dc888535f8b92078a8abc037029d06562f291568317062c28b8194a6bb1024127840aa6b713f48c153598aba19ac389879e8a27116c2898576a6af187483753558a8615da9a9c0e901ce007a9a8c03b269f0234064534d8dee42929a5c09101914d2601e84bca68f00f402084b8a68b16742d086aaa687176431093418b221aaa99fc1fd0e6617943e1533d8742459299dc39b03214ce6284906ea66f07540e983869133226440853358a32115a999c6ef2663171438b532ba13e4cac853532f9eca1e92996d0a7213e0504995c03f028d4ca62938529071923063a288c10f594c9e2f381fca64b3dac99181b9117e14e41f28468a64713ac0b184692643108400f531f88da11ac275931d8a7206e298dc63b08454c662848410a62f098c321863d0dc14c562cc8620a31700dc01d84b8882717bc7a241b5a60a06d20dbc5bd04a906d68c59305036e06d40b18412a62701cc037801ea57b00e495e5311811a03ba987c4ff23054c362fc930b9082208a984c3e501c611a2983c59f0e3546ee03c91baa5ab4b5466a530582fe057c0d953038e0a4182980d269077946e60bf91b8a5ff055c46352fd8abe19f43d252fb8bf201b497cc7db11494bde0bf853ca5eb184437252f381224bc601780c8a5df11c4976c41708b54bae2828850a5d302b41dc8be8a41b13dc90652e78ce61e92972c773071547560b191d4995b121420b83db19594aae9558330a5c7052c67052e18aae43fa96fc07925bb143420852db82f2203a96cc6730f414b5e3919124a523167c34141a181b64a440d052d599b20c8c666487990f212aa3bbc7770f854b4e7a08edd064e3852968c81f0fc54b3e32b878ca5934b2496892cf1cae0a1c61152d184ce09f413d8c26a59f09bc1388c34a5934b246f08c0b04ea3742964d2c91812) (ReplayFast.packedGroup 6 0x1bf486a5523815a0ee445c552182f222e28e3d1c7088d06462a880b50321547e1d68da4976f2edc0ce4fb99f721962a8ec0f119111f4e34887d2aa3701e409b44a78772129c90a5243879242ec8c5934700853eb67d686a10a4a149c23384e90f7523763288553015a12340c88809101a217446e9242a42b11bc90a551981861122a8bc3c3081954560618136aa273fb429e55118a8a460a3e9c6cf0fa61172a1dc0db2875543e6c58b65042e356a92ec0d7082e49740c854e1899a538286ac48521a948a60569229096d5436824818eaa1711c48e055098d425402a6cc5f10bde26a2253d4d9094d541e1dc84a6aa0b1fcc43d50d58a920ee42f790d4894f13dc2a484a6aa071cdc8ce548b8532522aa80c735074e1f02a7fc5c7079d435628090d4a4c313dc93050d5894e21dc2ff885511864352a7ec38d0847191c21154fb88ea21a2a7ccf990a7953de1db805f1f2d53d62658f8e9f2f14347cb54f3890e045aa78c417140953be283918b20314aa61ee850d255251a27b2cf5d1eca421aa76c7e10fad52b66d794ad1b592ede5db81129f5b1a847d6857e88630edc21854eb8c3a1b7aa74c2671c11539e2de862080df01bc00f54e58746474aa71c7130cf21e9a8aecb9f21024572a70c86108bd537e3b692e6a8db11cc06d946c80df3d740f6806f01c653761f2805ca9b701e420854d990ce21daa6bc6a108d5535601c9484a4af163c92b4d119a22346aa69c5e504b153462ca859d0c4552ae2c794aaa99f16542ce8620a24713dc89154cd811a532e02580ea938301044e054c9a6ce0f3aa63c03d03cd53162e293cea98700f4a4654c1811a03aa7b2c7370e623d92a5fc5970b461a0a39cc6f10e7152f60fa81f700b2179a80cc50720324724a0754bb87c23fea948c593252152e613d8e1aa96f073c0e982b6a96b17bc79d54b389b2136c1aa54b18b8e18ec33f54af8b92079aa56c5bd0c4252ae2cc867ea953055c88954a78b22167c38b54a5a92e4cc2a51c04b00f5526e3b2949aa94316442cf8714a577094c95d825aa93f0a4ca45549d9d3a3c0435e8efca9371e1c8e944d589aa14f2a4cc5c50b8e12f2a4bc5930b3e19faa4ac41708e21a5c9d387b2a9271a5c06c92eca9230f8420853578a124d5aa47c6ff10a14d562389354a91b17240f4548b8122032a8e6c0df23991ebe39183a30f5d522612f838ca90f20a420654858b9a079aa41c0d3025952067388e5f04f63772a3fc76d0f4951f62b683dd1ff546163919184a8f71c6469054798cc616a2227c4d9089d51de7888e8304ee3cf28f6c6fd0cae47b2a3ac2691af551ce2388a0890a313f48c1888d110642dc42854718b8e4b02983c3dd28351dde2e293bb0eee19fa3ffc35f0ffd4aee02781fc95cb164498343c78a120f1a3d7cae50f5d1ffe95d84cf0ffd51be246869128da1f4c8e7546d8d224bb2a35c005000e03aaa34c50d20dd490e3c6851524851ffe2a487fea2bb457428e880ea8cf379c9208e5ca8cb1c8c4f154638dfe1c0450b54618766127c277545f8caa1b3205cc0b9017e007aa2ed02b0b7a293aa2dcc6f064e310aa2ccef31dfe10bc62554578b2216643135455a6be078c2e6879ea8a70f8402e54518822102ca27c5c11fb55136025802f00fd43ee27b90fa8e9312642a487ce8c9f4bb43e986ce8777121432783bb08611d0e3a184c10e91512e391868d0f6643bc97654498e6a1cbc18d54478ca217bc242841707b6476295dc5052575511626b8580a887160426b84db08d2508e29c81b0a573152495c4aad83a22ab29e2c28b278912de2a884b6a0ab149482a518789ea461a9e7c63d284528ce5178a32946311f451852cb843a4f3a920c26725953e462798f908937151c920413b893604ea8b6c5cb22d94e162ec9384947f016451f539f81224e7a9b2c03326c942ce287916a91a713e446948938ade42ca0edc1c703b51f0e01588928de71bc42cf859b0d561bcc3e1540f8a0e503a897c509225d43ae2a990eaa8831a3499a87b0a64311b423583e526411efe399872f2162422c3df4ffb893a3feaa1fc47707b6115a885c53d20ab026488544a9a0aa1474254543d830615c43b9855f0a793dc60338f70a49f1504279924ea877105c9de543587620ecc2ce85950a1250d243cc70510f11e1e471906d0f0d50e62838555213d50a61da85a107661674a14517f87620ed48bf543787620ecc2ce85950a1a50d6204840b00f2188aa14c6a908cd4e2e11f81e496cf034c02f812c90872d9ca1488431b9a085c5be4c1398264e2aa19c4cf033550c60068019285a033aa17c1d726ee0a249c45057870214f2732ce991cca09fc72a4e9984ce09cc74c49538a9a415a4a7c95308e2120c4a7495392a611dc4a6542d87620ed40a8542b876a0ecc93f542996ce2e6c6f282051c554a8e1d883b32545509e1209408a84b142c25c505782f2415aa11c2950d0550860b484eea83f24ac1dc893092b7255c4a883b912b550767cc838aa837037c2108468a8334eec33f86390f75473e24691cea4031a2c900540f8aaa12e28b6c4b507a9270e30489c2a28313e48b6478f8bb218fc2d447898f1214543c7505982f24162844d1ab21120672860c81911d64502572c5150a3a430256ac3d508892ad655a8ad515ae09ec5584ad584d2503a55acae5156a09bc56a4a49a802)) (q (ReplayFast.packedGroup 6 0x1db43cf5443827e051a7b8c49d09421c72262c4931ee1115626284550f9d481622e845b09964812877c0e5288606ec292852908d21ed627581b0833f067c0ce84cd099e146c28e845f21de1ed2aecc7790f75575e3a885bf24ae189aacbc33f2b2d575601185ad085e574e1f983bcaba30a6ca465597845607d268dc0f72b2e27b42498a1a99cb346c690832f19c9573e1ca8be6ab9b18f480845138a8e460a25fc8150a26219c25f845c91c31c4428588e0a88706eca2150558a7241524e2c731138952c621b94b0a57313d495c544d8232513289cd28722714d8624e9360a647057c991506588de4192ae5c70f2149572630f840eab8f1bbc38e4ef789ae3bdaae2c5e5206d15ee248857aab87181cae0c3df0811145e06d8516aa6f144430c87570eb254dc1b255bf832a0952adec067178156ee30d875ea8672e7c84087b10f661474a1955b986b61d72ad5c3630eb90e5e1cb95aa981f0a1460755b78e561d7a581c889235529ae5358b02ab6b181c3af50b9a17205baad9c5c50e3956c63b2878c97af2f5c0828ca2ab5f128c250831aab5b19a4354558588fa1a44ac2544189965102abcc72922d61d5c30d836492234efc47480db12213846abc8e1113dd55e62479578ab57194c3c655a98c321032ad3c5cb088956961d193beab47004c00c83b301d611a2ad0c60d0eb1454e27e9152a9eb11c4a7a44318c9610c2a45c0392915567e1798114813f107404f5287893e4a1aacec2751cbd566e33a844aab2f565c4b7849513dd1b262f786c8ab33377470d82791831565e248848f12f156563388448ab27128438d55918cfa1e9a8a9c54122a5563e20c846aa9f312742b68419276a53e288cc56d2231496e4308b9f0a3a146492d558d8ada10649da8f730cda198486e558b9f021882ac4c5f9077a561e42388a09f57019c7d55585899a1172ac1c419248d56062b693b521b9145e3dd87bd0d160e84289819d0a2e146c2bb89bf08b553e61e594f8a1bb16a47cc90dcaaff105cabec0d724b5144e40a8b9f10ce222428948938832224aabdc1290dc955be3d287a30cd61c6a87ec3e308d91d0e380914521fa1d0a876c3150289391e2af90ec9c23123cab74bbd977a38441028e468fff11e43ff525fa4be12aaabcc47d13d1435638090d4aad70f8c2775565873a05caa54c03f081552562a19494a907445c4ea51859f0e126a86bc48928e5422ea418888a06742b484543ed8d2a0fb2466c76d20f51ebe33e8172825b04b497081570f5e201481947afa1ae14140ab87af025a157c0bc95652aee28848c2835f0e46457ca5488cd0fee1fe437b877314362e7c8248671060a06643d380d3072604ccab4c0a1031555960ab929d13da2884852835f0e4655a2402c1571009435e39d911706be553a402c35f100940ce94e8a1096cf002c00d8146825b559409648cd8a0a0d7c819915e825b04b428281792aee28841af83a321211ff67ac80ce825b55ac282815702f255e4096957713f628441dc92b9117221c443d80a1016a2e7c3ea8173033205bc17f8b66825b14140ab81790f5e55dc49a893313f60d7c8af90910ffa1f5409683a110aa233402f957b143617bc24290d721bd55ee3b693590f7d55e6ab5850502ae55dc4fd89ed00f20d7c8af812d8aa205e43fb87f9173e41240cc818d01a60284096557782ae4a728c2c9b1230a2882213c4270e91481e2af8079214a0f0c385840d0c16481c30b50a7a14e12f42848fc28f7f1efc3de55758e8e22323ffc2f10ffd55ce20c9308aae3123c24489e6aadf11dc504556d8b8e3f6aab5c73b06da0d7c6cc55698dee52a2ab3c2731add559689487aeaac7356c1008d68aac30504aafc03d029d45b601f916caab7123caad5033a066437aaaec4d708d1556e444857a87af0f6c2bd888910c20f5aaacc55f018619f48c95557807a07827b3cf670f4d555616c8d7aaaa72d946ad82051ad155460ea81d106b14e6e9cd86ceaa9f0da46cc554d82f24242aa5c70b138955260bc819ca8a707b4a29554787424422aa2c5270f79550e3568dc0aa7f445c4ec553d8cea0c0c16054ad8ada10641e593b51f3214f48d1d3091fd943ae1d1819c87f30f6c23783f89f1b171c2e2909e8fff0f6c06d87d28f5f3e343d78a1f25c23e343d78a1f14021a243ff8a169f1b54f4970817902ae43ac7c691b5220a028402f8871173e0664069812ea1d743aca9e91a32a7e27e4328898713f21cec4f585ef090a52b2a41c86128d943ae0bc91a302ae54fc509910121d63e348da910507360d84050805f10e205cc4d98b9f05fe520c0cc5541a12a457aa9fc6892a7b1ebc94f8a210f5e54ee88b89daa34705e48d181572a7a1a244ec910121d63e348da839b06c2028402f81732a76269aa9ed1a30f5e276aa9bc4e909b2536e30e94daa34705e40ab95370d12445ca9e8361234628644dc8f8d236a0c14050805f026d54f60bc815721d6468c50c553b85fe04daa9bc7af02f2055c88b91a314413dbe3918f6ea21f443c3c647afaa6e2784862888921021ebaa9cc17925251ebe88b87af145954de27e95112a6b222c8248179113554ce1d189f4aa6311c406d92ec825b04b405a952f85fe05caa96c5ef0bea26caa95c5990d01474e8e9905f2209224644893b08b47168c3405529879a111a43cc54b10f1549e025801eaa4b) (q (ReplayFast.packedGroup 6 0xcc9c555d59af609c46ad4db78856041c4c04da99b52353c1438d6e9b5309d41388d529b2f167c38e40af84ca4b147aa85ab0b9209948648023007a365c0f081ff0452575413c8db71b525a9c6b285d7009217ec45088a5108e1f6c1de80af00d957566bb8d751ae23574aea83f30bae593ab54c23d0eb15a9e6db83f31b51365e13296a7007a3d542e185c903c208f46cb56a7807a099413c8d791eaa170c0f08d75047a36f639f8d6c9b2f36f46cb8db6ad4b36ec39f8d98ad47301c6c5826b1af55a86ac385fcabc7167c34344ad9eaa4b0c38e95e3095a4d1ab4fc26501995a76b4e828504f235aab4ecd7704d6361a601cbf7180609b45fa43fd87fa439ab4dc1bb20f15a66b368f6d20e15a5e286928f248d49be288872d06c649bab4ac5bb077e49a693481daad135a2495c534980824d22b49c06708f6043ab48d1d509dd5a3e1ed847b08b9413e394904ea59f154c1cd92ceacd30bbcb34568d8aba127425d870f276e1e7c01f880124cd5a2e0df812cad1321c44309214ad0f0e84b42c7292431217e42f878ca91f154ca4756838a9a12aa8e5c8750a3a472ab40c5071eed59fe0e28da2acfb00bc03e967b801e0322915c17902ae1fdc5cf922aacf3155c223418d8a9a0632b3bc61f2ba559d62a880ad29f559ce2ae853cace3157c33e962aacdf0fa41dc848717fe48ec6d351dd8a021bf48ee566d81aa43aa44ac895235549760bc80ad08ea4972b35d57f10054cee055933aacd302ac08b56678b821d5ab32c58f0bb21c743ab56638a22421aae9c5110821531e2e694c7070e4ca437788292bc555162e694c69cef1ca4aa28fa49b9716c4ae94cc383061de41d4838c977b092c31241d783ae372c1098bbc83af075c10f8bbc997f32fc6614bc997923d141f98f34997f2d241f98cbe970f39dc1f98b86acc3392c1738cc69823009c608565f9e3a39c416d8e3eacbb0e8c8388f6d24c90ade96482b702e545e68bc9182a2471c041af9122934707540e983908fa703643e9499f92f60bdc5114099813203ba4cec99f13461c144ce499f8dfe1c044cf565ba83e249ab2cc2791ba154ae2c7952aa4831c044ba50fba8c628a43828a14a0431c8c87d4f618c4a188c39690209e333c647b08f0b0d6a3c3278ccf0f1e2a1b0478c4e03825204740d84de19bc24b349208e569bc33784701826d1ba9254e27c815702f22314848832b12a5595e7768e09040638fab2ac0cd0abe3d62764cf1f0e7e3c5a6f5c32f1bd50c961928dee9bdb3b24190832d1bd93b266f983271d91432612090c8a913007c7f69488aca71a6c92354878c32521c42156518a9a063ab27d5870bf5585e11e9616ac9b0a8c9b2564b8062092409094a286cf0d9ca5e56498b720a2c2c552038d2e036490187acac8f21848408f8f2c8b132c3d643978aa60e5ab21c4892355590638e875cac7f052c698514d873606420d0c3db0341412e82590c4a11b453436a908cac7b132c22f563b81b60704644563989b248821f5c3eb0b5158de02d81f8ac6b1ca491056338e525762b18c68f286558be3d187590eb6176c8bd55a79e3638241398e70a42f19c42ac87a50f42485c29b95a6ac5b1564339962b8ee60e743d250198aaa42ec80c56298b7a1d62b13c0bd018a007a3e0c7290f813f462ef8fd0ac4b336466b832b19bd588e2e083d4ac4310a41f883bcac3f0994341561d8d6e114c24b561b89b60d14b064367868a0d9ab0cc5990c49585e15181e2ac2b022412ec63304b9584e33a8448ac1b3fc40fd805909dd345e202960c9a27003c003807e99c7338c689832f0646345a671cce319ce0c946764d139a260c9c69756119b16322407d8c06a713003c003807aa6ef4ddc9c4828d04ee302255bc6b7156d101e2038082abfb009cafe806cac1f4d4451c840aac1b170431350e78a06439a656c04b262105fe0bf81b0898f194420b85530d1a1d942b383db195a48cc43184c710b641b43e7843503121e32907d20f2571582e90788d2aaff21845cf81792afd5826691831f1a31581e6988cef06463462b02cbb507e63c223a5c5bf0e961c5ab01c011002a03baa25c4732895580621793c4abff1a34af655fd9582076aafdd049111646aa524ca4929794dce0bc84fd0a8e4dca844c179211157e60dd862aabef15d444ac895022557d61d4818324323de427691e703714f0e9e183bcabe700ccaf8c5c303cd57be251849d029d47ae3ce91eaa7570b2474453a59d7e1cfc7635359a6b23afc35d8eb8a6b31afc35e8f3aa22b15749ac91150f3d4cfe023802301f201b293dc5ad0bae0fd436085f8901b451443d880d0315490e00380ee9c930b2c1698e48981f4e946074eeba21649ea1fec4c3099a0ff2768c069090e2f02766c1bb130d058e99f93ab02c606e2703c509248537be7038def1da20ca47664e07abde381c18f8eeaabdf0c741918df8abdb21848409204ab431cac39385a9209a5682af5c6a1139153d684088610d2e53d43d655e98c7a18e41c655e788ce11ac1f280eaabcb33ac00781f8abc71c74a128716abc3021c05b55df9bbe37d41068dc6a74b577c9d2827b04fa314a9d2d5df187a0a1c9d255df85120a2c13f8c34981f577c6078c0b051a4e92607c283181d577e6f38c170502380a931c5e724c557763b6908ea287105c23a80d908b645bc8a155db8aba) (ReplayFast.packedGroup 6 0xe6492290c4a4871734ae34c33851e4e2a612c24329093036a428756909f00149214459986630341338c2487f30f6c1dc841707f2213c22c443390ba10ca97bc61b0db94a8610a8e2ca5130944950825aa4e7157c88c523d8d1a591a701ce032479498e182861b0dc9497647388672429487e3b9968c9a9f052c68748cb891a353a464c14b1a4521561ed84790d1a4cd48d843fd80ce17bc24990df1192232c42a903107f9482e2a69122a37f080c74b51278d5a3b12873c50f219b1cb430d83630ebd42463568db08aeb02b42ba8f879f0e062a833d5531349419616a9432a07f143cadd500d90b210d27e9c0372d8539ce0bc91be9b971534281906720c536e60dd91c29b1f05e4b35911a997b143c8788619210a15543ac84e91b1d233e28190cc90fb21f4438950681af035c23d83db02ae233c8734c9999320b1c1688e72993332f41628c989b2b4d1c9614d8f8812574c2e592889b0b13a4393920a9aff3f649314d7d80ce4ae4a82937e9a9f05e406a8d4e833705e424d903f033535e625192f690db21b41c84d758a4e19226b8c72b0c021d7a6b6c6e524e61b8a44fc55d093a4edc38784bb0eb240f41d885c1007e2d9c272872b0e4e510c2d4917b113d35ae018921e9acf02347a74d638aba142c387919e9ac342548964d5d804e372a6a7c2f7015a2eda6a6c013003a05a4a304cdd8a161d7a66dc06707b6036423d811522de1172669ce350432389a668c4c30aed333e1dc906498ff146cb1e4c7d867e2b3a63dc031029930160bc84f921212ff62ad94f897e7154c1cc88c4979b16fc38a8b598b36189a5abd35f26f61e825a5c54d11892ca621693c4959b154492e49bb82f2055c89348a58d2e450a44fcfcb0f3d1a0e02383f300da4be42fe45fb8c6e1b5434141ebabce03c20e5c03b201904e62e0923481971b0439f83f5044e17f2010d6ab1ab600845ad8daa815f175c024927b113e20940f54021815e09e413696ab04ca31fc01080cb1ab604e45fb96c11b0904e611e90c91fa63002065d6ab1ab60084057827904ca032c6008d9500724b0c6dc8cdb02720c846c740cb815e09e4325826501164324601408b84ca5b02010cc7f015e09e413696ab04ca00841f483f307de032c0e58d5117e22d5c0458037018e492c6898c7b05b22d620e5cd83007a5934594808b23f2031a065c02107e631fc057826d2d5633345a5964d19a5022e0938b60804331fc057827904da5aac010808b1aa23f4c5fb408b804231fc0578d6d076e192c0458fd30891022e13c82651fa60c1c0458bf30bae0b645e681211652009c1098cd08117032c5fe808b179a0b8460285e5280e07e2045c5ed076e2b34090833f165210345ff808b17f1032e16b82df05ba2fcc60293d51799022e11389ba804302bc13c96ab04ca022c010802701962d640e58bf116ae049c92582d918f5072e0658b5904f209b411f82d91a9d032e13c826d1aa22d741168d6b05b2357a045c0af04f209b4b5582650196175c0458d5117ee357c01c822b258635fc6c4832119a604e46be408b8196175c057827904ca022c11e82291ac62fcc01c92c31ace0c846678d61027305040a3408bad5602bc1368279019617ec2eb8b59008e022c2db81cb17e204e4b108d5482730ebc42287c502723ffc66645fb8bf6356c2eb826504522fcc66e8c7c8bf7175c1328d5117ee32046af81cf0072023402a822b258635fc6c4832124ee334c6be85950282007a065c1ff0b6e02bc13c826d2d5609944528d5d019635445fb8d6b1abe00e46a7822b258635fc6c4873f0bf65b1466940cb914a35740ff85b7015e09e41328d6d045235345f98c7d0bf600e4046811d1142032c42396b09adb5aac6ad48a583fe16dc057827904da5aac13282d91ada228445288470fb60ef42128d7116b2011c03680f71aea08a40668bf09aeb03345f94d71815e09b46c54d6d83fe16dc13285fb1ada35445fb8d5f007208ac9618d7f0e7e36226b6cd5b1a9b08f41148d6317e61cfc01c92c31acd2d666a68b5904522d5a6a6c233047e35326b5c2651aa22fdc64080332d7d35760ff80af04f209b4b5582d919a2353c6c5823f1ab5353e1328b5716ba2ca459f8cdd80724092668ccd12d5a227a668c5b70bf219546e596ad108931fe05782771b452fd6852814a96b7099489a40afad56353c13280af226a35c2057c64b2d56353c63f8d6b2d7207fc11e82411aea16b41148d5d0bae2d6c1f983b71ada099466e8d7919a21cfc01e80af0bf62fd4b62c8a1108e5b12b5cd6ab1a9e0994aab8cd09b7b01242eb821303d535aeb558d4f0c960994b4e8c030072078413296ab1a9e192cb4e8c03007235ac9618d790b6a31fc5ad81ff19a23d542e185cf1aea35c41f986c32d8a212c45296b91b7a17f2b62c02707e60efc6e584a5084a5b0e0a7801520695b062e19276ad7307fc11582451aba35d42eb83f30d8617e263fd6ab1a9e192c13280332d725a746b58c032d7a08b46ae82cd18fe5afe08c924aad7b0994b5dc03303c15ae6b558d4f2d6f09949b256b580fa5ace00780c6ad6310941de50db846a436ab57c75106d940960469024ad5709cc6bd4cdd84ca4b142e6927717ba5aac66e56ad904a4f9ab55c27919a15a9e6a78d5904ee354aab3d6a70512559ab53cd7704de367a813c6d9204d593e124836ca717))))) (q (q (q (ReplayFast.packedGroup 6 0x24b62dc93ca92473ae463282851e7924866328f3d0516385248fcd8b1ad20b3c6e049118d12155c85f8ad491cb151c8444413a1c213b485540ed8826251c48c892d01da2394942881911d6539488b894a92131d941d1891091ff151c922487d82ae59722b2c5a10b2a23fa24cc4f7093215941ed887c8827242420988e501da24b4a168935125613f420b847126aa222443080db12d24dca484c413125a50b48b8962d02e650c44958927016a11bcae448fd8ab2145e0de90fe882723f4076892d0b42167449d89350e92252c353868d12761cec28b8927299e104a28bc00d00324694a1b892b0192145c47948fd91fa1d244a548fd91ca24b447e893a920b02ac08948fd88fa23b2472c8e511fa24d2472c8fb0032004c48c907911ca4482481c00d002601f400c80c9125623cc8348926920313b491048e5837603ba42ac86511ca215247ec8fb01da24b43a489011296240c862888921021a5c47e49038aba5a32480c92d01da1d24480894b0b4a1cec2ca87150b42167449889470dfa1ac434b8f4c920303b427e892d076a127ca1e892b126246dc9aa48fda3f6251a3a4d1171231043e02f810e8a3f1a5c8fd4517815a31b2076c5170a3e24fc076892d0b4216743a489030d4e24243a489050d1a23f247fd17f2d8e359247ec00d003a58f44a647498762003400e8e33254623fc47e91af12020524a30451f927e03b4287856b0a3e252c3948d4c8a3f03b448f8557127e24b4495851f08e611bc638893a8a3f03b448f85551262126429f8179125a15942ac89470eca155c49584170a3e21d43a488e310c624fc490893b2546249ca0f84f520c524863468f8f0996243a48fc93f229e03b2255c4f90a9a204440985ff216e12acb55912c923b06f42c14903927e16842ce872911df1aacaec40ed81da23bc4af8903074e2482481c0ed127e23bcb42895e91df03b428b890311de24b406d815702f20664794881091df03b428b893f12b2240cb5689530746240a28bc0ed0a2e23bc07a8920923700846c348ef8a2e24fc491850f2bce23bc006801d2c7a05241d8801913ba247c71992a301922474974891a924724fcb1e80ed125a16842ce86b32c6a1a9c4ae868d001a00744a6451781da24fc6dc893487af155c0dd8fa481db24fc49683b1001a00740768517125611c44a783d7254658d449195e70a16051c4ad8d36924758d449143d7925658d4496896108e21a441eb89510a22579c491494f81da145c495892d08e2150c34b894f01a62556af68b02929f448448c451781da145c47d894f125a255423e88ed268a255ca80891c929f145c4a7908b268a54044ee508b925a11c447d894f11da25824a7c92d08e2150c47d908b235525360a48d488a2f03b449f892d2546253c4a68517213a58cc34b8908a13b24b449f80ed2546253c4a6963325464e9c27d909d26aa2224430943aa13b23b44ab4517a13a509427d83d711da145aa12d2a32c664e9e4768950a13b4a8c84e494da546253c496868b129a427647f83d711f92536951909d129a13ec4a7892d0b42167428b87ab0d61145e4ab87290ef2145a84ed2a3129e24b434583d718e34a8c49348f78a86105c9d396470f5a2224260857691eb319407d8eb8881f144420748ed81b61a5c1d184bf033d03d60e2907881db24fc638801301ea006447a80ed11da15ccb1d892c91eb03d41da849f287a23d427f9511111617fc46988f712e931c649f857318e203d40e24c7181ea003400e88f70292006400980ef125a036463840f5925a5b2c07a4c8781b643aa483c3a3286503d6ab480f5120e23dc27f84a91201241e484892d076200342d0801d0b3a241c9db942d0d4e24140a796c891ef0ec4006801d028e156ca1240f58ef255a449683b10b4200642ce8013222e271c0fe86ab01ea584c84e86d5089204a447b80db191123de00c85a104c623dc0108c86a13b16742d08779138e1aacab4892d285a4a8c3bc89c70d165a141d080130b3a445c0fe9165120e427447e55698b421674ab496790e521aac8555679aad224b42d0859d0d4e252c49d847d0d1a3cfaab4d6350762584c2b996ad076a127ca1e894b128e05cc3b290c50736222c824906d0f1a192cab484489acb0ec41da9678990f35dc6b282d90586321c08e8d86ad97151c9428b9f11124c3a942c15702f24a128f1c42b20c5158e0bc91e30ac55b263468d48ad8f030c34044b98a1215741d8800d003a051c25c56c59cd6396413d8dd6ad87386c63582711d155b060dd92e095bf09cc56f56bf9ce23aa41368f1aac27030cb0956b98dfa24c2a07d40f258a50e2b58c573037d57261d891af283e316aacfc0672b3e1444493559f87620ecc02f80672b92249aa17c0d92b3d4ddea1793769bd737bcb588deb1bd95ac66f7832b1bd9272e4e59264ad5b151c2a9854d12b151861dc8d3a92b30ec44ac495d92be248c0b2946092b325749db8958ad571bdc1ad90b2ad4f1564b4654618e5a5182b46c773250d353688b92211a994a1e2b88183250d59ae2a683a312a551862b5850f28c157ce12395f2aacf559cb5355e78e5a579ab1ec3b1001a00740a3940eabcf15c40b29460a0b30e8c82c55bb8a6614b427755418d22283a82ec35f20b95416282835f137553e6aa0818aa8f30a8c9bd54078cde51e299ac5bf1ec14be62878756a48b) (ReplayFast.packedGroup 6 0x14dc9da917a984f395c6138c2f04d6314a617cc271cde0a046174c2785060a141368c26aac7005400480cea03700bc0674e558b1e16443584ddf893a59ca6e9d5631b1535de72f827f1d15342e6ee8e651bd133fe3cc87950dea45ca67bcdd31caa377a60bc0211aed302e60b8c0a897b157425e4cf599ee33fc1908cf497db2fb413582791a152fb65f0826d17d936566ca909e9ccb099c1368e1a9bef099c13e8c30987b5ac46f44c238c6e1b4c80d4c0b987a302c14596589817302c1398c229ba739946e9826d1bed33beb048ceea57f4afc31356c982ae4f02b63c55d1c0d5ac672f8271187d5a76761828b187d5a6660c8de904d63772b4ac031028d5a0e300904cacf3352cb33cd23065a33ba74cc5cd24ed395674c8e54ac4700ecb1154f986be1414a7c566185da042c07f8bd6aca70bb49b6827f04fa31aa8f8c58f23e130161b08c04ac8f055c27f89caac771ab497492a8a2871a448a15621acc23cfa9c9c01527253fa62cd8fe8ab231dcc6c9c55f2b2136366aa8d93063e36326fac55b0a16427a6f2cdf5043608846f24df59d2e085c6fa561d8bfe42723dfc7790f7d10d624686510869230628a88c09cbb06ec2c14cd18fd21fbc5cf888f19a2066261ecc171bce39741388c3ca7bb17bc24986cea7330c7c1908e1ea48b098c93c81870a793e4e0bc911098075a74601495b8516256a775c4df1dd5360e26f8f9321691e2e2a9878a990b3e2c95c4c81875249125aec5b700560ef259fcb3f1782321407f8d82967f2d74081810b167d2d765ae810119013e8636b84109ea316cc10f8f50949f163c5274b018e0e1bd23dcc55f08951ede08e9310835f074c1bf8b00835b156c88c40958a1613ba029c5d90c6e1aa43dc87b727ba17040d681af00a651ac04a853d10024e649dd41ad8b823e8427786210a160f54a7f946b035a20027f1c55b232518962e182410c49014e0298fe2ac372d946d58d5b07e200b2afdc55f088d57de288840a929f253c5ff485f8a8e57ec0c544358a36147442f8434abcf4cac0a54ed59a0e0b4c6964e0b9c160c7c76a55df9d5232ec1668e3ea43b001490e55c98cea568e061844aaad318a478b554b8ca2286aa9ec1ef06ad47e600391f8aa4f179c1ac487989f221e2a86c35f0e0234823b0c35f237906e63b081b8aa0f002403f54ef837e368aa67c7290a1e42cc2df875ea99b2d9cb03546f8aa65432a30c03d2be106de2e481b6a8a717242e28ce4a42710649099192a87735fc1ab543386564182a18c531093a148c22589c084a7094c4ac89a4a857127426e84d32ada53fc01a8410a85308b49fa5427835606fa562c2c9158950963ef80b6a7ff0914af853a789ba134c2085381893a128caaf5373866e0e32525c23714954dbe01a956c8bf316cc10385d70bf14d5609481c4a68b1b5431b86aaa5f308cc9f84f558f324be256cc49d094631ea24fc02f093e128c0469526955f2b645618277155d2b66144826f15b1135624e84a322ad125e26984d487130ef41c4849690df0404214886e98a709a46294ea584ca09b47aa8bde9caf3a9472b8c2304ee30d272bc28d04f2395a752cc3d1cba09d47524c17982e09f4142826b1bb5305e6048c1704ce30ba604c26d04fe302298ccfc32a8a427a980c1790eca5a6297cc5c51ee14ba62c785910d514b9e74782db1ca543e627a90f8a5a314942334def8e323392697cd2f18be3cb42168f329b6f0fc46db44618ada1374230853c9a5f34bc79e842b18d534be214842f18c933b604b80ea9773121c5dc4ce599ca33b4673832d1a5d37b64f983b9142d0c961928ded1bdd37ae47e81c0864b0c946f54ced99ca0ca41958ceca4e3048c0d581bca0af0e0c82b525f8046041c036486fa36e0fc4424886f2c393ff63988ffc88b3116492f8ddf04d6374a92fc27d04e23952922c18324e148a61e792552ccd420e84191faa3db1bf4a834bbf87e62efa482c2f91209373649d82f711e50efe1f983be92a713b4b0d44c98a9a254a22ac4c908a9258617b8dcc805b00b44b051df832e5ac28dfc02d2d29418e27c9062a033141c80c51b78b6e58825bcc5bb16f13f9614d8fe4a21f1ca497c4c1180be3042855c1192999427627c9682a117107cb294407849e101a6e0c23927fd1d2e375874a9b4f0ed46e04d978ef6369a0b3c1671b2d4226a1480eca0ab14c482a4c2580663092834c2a5284d3eae15993808847027421148e18ab623827d2d42b01d93e3e17781729e5314047d544f789ee497a715c54f23d9373606c946e8c9f11cc3274dc78a92477a6e2c0c32a793706ad180ec9b4f1cc4aa54d9780e2514a66ec55925cd334e2aa94ee96fb00f40a34b79805a0f02581c58f0b361cac3048ad599ba1c724e5c5471395236624595f690bb154442e851b0a32443c25b485d8aa202b421a922910ba147446c878c938b00bc92549698ef627124b0c5bb2602076a4afc03b1fba110498c926692bb16e47a8495b8d5e4b44b2446af805210b407e80b6841f083c4ad86af044608845be495b841e2de471382251c69083e107895b041608345d3495b841e2e441098e96841f0824108820f173525664ad89592bbe08241088de492b7256c6698215043a38aa4adcdc71b8a088c6e649598402081c8df49578b22365a4a8d36f19dd253e6d7842f1b4d253636286b71a19)) (q (ReplayFast.packedGroup 6 0x3142341cc671c2e0a1c789434d8846415a1a5c34b069a35fa230c37d065f0dec211853c836f4d1c98c9485214d04d62ab91188133015c26e853d08c20262099d26916f101be35980f701ca39bc09a806f026607fc18289251922395c9898131036e1b4c958825b04aa338c13280b9008a07b498483e506d214dc29c895f0e760e3c8048cf51a962e341978b4d19d21a0c6394cf599ea31dc1638d0699eb39a46ea8b81204639aa671c0e51cde4c4c182825504b604c40fd8e2703fa0ce4b0341b7860a039409881fb1cde563c98f846b2642149429b841f017e06dc2d486870f461bbcb0341b78b2606dca2985c5067e0c6c6714c91839e4af49898130924b051cb4a80370261094e072912083f71a7c87e4133826a04cc037825301ca39bc2b88925192205cc3378ee7263e11ac7be846d0dc606940d485310a6e135c27483e507c64afc3ad912103f64024a09838f19ea0a6cb4a90351a213b9e07291210da63fc44d38959041e00cca574c91826a04cc037825304ca4d7c98b8de0924b0394957425381ca39bc877812906061b5436c935f2b1e11ac7be846d083e49e426b84e907ca0f8c0fc81731826094c1b6875727661a1c387904d1266249449491db125d094e3af8ee72cb101be099813501ca094c0378c9102520c0c36b90c908d649e45734c91a54203940988c911d9f00e4af84c9181ca3b3c6488172a543039409581252be6303c16092a1255f44841b252a1a2425b3a037c253026604d4182806f024a57cc8cfcc0f22f30b040b9406f860a04d403781cf03a641de6e882b902e501be18280e50262094c3088e6f00de08bc67a927680df0c140728131026a3244037506786d24a22648c2651ba249e481c846a80df03947378305026204d40b982b9017e4c940a3806f06fe33ba037c0e51cde01bc648503586ba269a767c30301ca39bc16082b9024a074c8908ff119e9094e099813521de55ec36d86e502560c0c1828ceb04a533fe5da8e09043e3c5a3dacc571e3609e4738425382e64ddc89a8449081a34bc4d589e713f613fc1ae806b0a8e45e2099c13501ca1ed434f8253000a002c0998cff06061b5467581f9206a3b3a823d04d0f4140d60999365007204ba767cecf005e559c8334ee786be27c44ff848314393b3e097803315cf4ddc0b94253826a03947378ecf1dce13ac23485370a72504a09ac0e504a639bcb628ecf026647440b284ed09b61ed436b8cff20ee039412996c519fe2b9a099c135005e04ca67fce6f060a4c4c09a4ae784a641e41b6939884a75b140728e6f2242094c1818305073e0d943b98cff0d3e1a6c36a86d719d644540a58ae728aa1e7c8048cee95cf0e7c07291211fe20d943cd87591bce2b9a67fc303073e0394890830506ca39bc98f846b1efa11b41b78525083e135c27483e319fe40d491293f90db540d6826919ea0470fc4afe4c91a4c60da2129cc9104a60e7c07291212d8a39bc4d39313026233d481182b5047255ea811c39f01ca04c4157839f01ca39bc09880bf264a051c67bc36f19dd33d60728131017e02e499194dc9923039489081ff1fe20d9467b8253073e5b14737902316fa0abc0988033264a52141b7835d192233d2811c0e5224207fc8118ff1959e3fc4236502383fe0d944ac81ff06ca082267bc253073e039489096c51cde0a7414b837502625a5498996d084a703941ce825304c649e434d846a84a70e74b6280e51cde094c0928e27003e00e41ce8e2701ca448467b928906d2186c95082549c4f4c2420c94e899ef0e7407291211cde0d94713869f0d364abc67b8671204640d4b3c4cf7a2420d943b98cf70dca379cb41860d208e56842d491ef06de2c02713c0e51cde389a129c39d01ca4484b628e6f02624c4c9f996bb04a6389e98f846d06de13a41f18cff0dc1094e1b2869f0d36389c6f38459134a08241294e27a09a1d643698c0b2d9d32466488c9d05b2389a648c2c3058e3242b68c36519dd5b1607291211229508e27f9178a733379c6cc4ee781ca47423dac0e508d611b429c87b49d9f039400f932328464c226f3c35f13bd378eb628de304de379a6f1cde31bfd37c69cc8ecf1be20cb47734b598b262d62b67c20913494e669cc8dfb064e3c0a335c66b0ce24edc85a803f2322499aaced48d25861e82a74c005001e033a97dc0490bae4beaa40cb9304de2dfa2f5c4d709b217aa9d2d3a51d39519e3b9838ea59b314c754959d187d1a0e0138682a54345643714e6f876a39ba73ac529071d314e6298e71050230c2720d401195e397c71682d71d5532be6578e41058a3892657c2c3059639d2573ce67195e0b6471c420984122eac57392a11d3a080471c52a184064a82104cdfb1bd208841048b7515ce373a957c9a524d72eac6fd8de904422dd25d5d26b175608545d0526b843649aa6f1d6c504d2378a6f3ce6b04ce3a826f0d4811bc253a47544de1a55e09a46f44ddb87660ed423380ec9ba337849668dd104d20a0c6ed4dd19bce09dc6e852cd9bc24b341449466a037024480d56cd88ce5ac68f3927908d159ce95981e4a1f3152487c56599e02399c16d8e38ac131b842ec86e4a99b15743b7870b0f45503679f82db1c9539be1d9846901d9395e0ea94cc9ac305e40ab8d610319341600b940c9397120c4e54d039a0a341c18e8d0298a709ac1348c56985f) (q (ReplayFast.packedGroup 6 0x127420c81352612061464895291fd9291634b8a44aa3b114406c951c8c931a6c1308648aad715b439b956aad071a5c4df567ba3164d1c15d46a1882e1a82a88c4fb2a2157b61638e70a11b3e94846546f863e3a4a335c70f0cd544deb4388c4a0e31d8c83850cf9f3221b42d450cb837a1a22335c50b226e157486584bb0cd61dcc88a4e5783fe04ca350c46f219d117635096328337126c0cd90490986395a1e3c4bb2c7a0f1a0b8c76508ba57b443187f728de05c42679232a8db060c2b8872d28d90fae7cc83ea937f11c44df92eea8df146ca3748dd8bc613ba21ac0ad086a23728d5c72d0a1612748d58352acd31cb41b1903ca8771cb4285849d06c6405ca1d4fb58a1612743b9855d0e1e14f499692cf072221b41ce8fb4a4bb1a5c92e93beacb312747c68fcca43f12ec1e3cb6709761c3c2ae849d0ae2060c3b9921f0f461e7c1ce8fcb0cd60f1a8d5c35906c60d9a4dfc9bf23555946020840cac6f0b64738563185b238fa773c6511dcd0f9e285849d0ae21cb40b2907922420f9c277521f8ae2060c90f43e7823e0384091962d1f9e0f9c30086e2ac5b1864a8b56239f961a02afec4db03610fe627a846f07f131feb0990bf18fd574e2ab959a9afb121c6be55b986aa3dc48a055a18e561c9ca034c85815a32128c8c39d060d3216642818aa0b738cc287854d197a18641ad875709d2574c204805f076e416c0b64d6d8c3214448c884110dc61c1c2f18d6cab233f042245585a0c2231c37b95b8a8db51b4890537f891a4dfaabdd157006e0054064407380e64a227cec5e31f39517e24089050d1a57b43f452138912517a851c55f2145472e2ab9212a28313bc2f396369ff315348a091cb21391d6e3ad8ff90ebd12a627c84a8a1b716f486d52d9873a4b628e0c3db08de21848e055518c3a1b92a9fc6a11ef9548e27a9522a7b319ec9ec518787b611bc8c35095a12a5942a3dc4a50efe1c14a3d471f88f21c7aa78c5ff257153a62ab9192969b0c045a6505ba0b6418a7b5cf6b0635539648081c529c3048ca5754dd838a2402a6ac3a91ef152be91083a909da47ba9ccc3a926bb060c1c8532588ea4e62689c02f1a26032297ac2b91d9e0af2913c2b929aa0af28e7c1c51b3146c60df8ce09f0b3e14a8850838b36420a8a1d0b1138d4476b1a81bd2385420e2cf86aaa0470394ac74eeb8be61b3a773c4890d992d3633792f4950758b40b94925942a2494a9f899102ae28641d192db102642dc3b04925aa7e249450889a113b241e489080d3150653c47734a8381ca0712492ca1501d2060c541917122ea1dccb1689eb12ea019c49287ed216e489a492c173124a59a406c8487140a45dc4fc84d302692a0e50c8a1506a2285a492c1731f1e2492522c0d92d1d24be3b98559075243a49928b4c87fb0bdc8a140e993b2284c50a9023148a445c2ac8a190e463bac4ba835f07fa27ac28680e913f202b4246892f140a18ac1ee81bd2242583c0a58bea925f284c88b8a1908a21a340a586ad1a9103a62868a15126224bc5418a05083242fc7c083dd037a039c074943d0296128c00f8a7d078a4d741b64a8392ea445c50c85590ad6284c22884810d1a44744f5850d217e06f40b28183029634fc54195031f393bae50a911714321c8cb4d931f132129165088eeb038a41e45224eeb94222854841912101a603947755083ad162642811c9d92046151c8415023a04628545098a1714221c8c3b2868f2362239c3f788b7263e2644890969b01a625d417b84c5239e27ac8d289f8a23b124c42a8853223951b604c84eea27f51b489f9284a23b1414033911c8c93107c324534ba6960ae2a29cc3f17b6040c632460f8cde183c3725419800a59ea9fcc3a311954e660568551082e55fc80644c788e6131a9bbc72927665062953c35d254d236617b80ad11b14d960f7903690bb1944246885ca59f14dc29c838aa29b41b4824914d0a3a4b3a99dc5250a6e1e8a950c7590e4e1c72934d6090dc24a8420c9268a64b13647bb531f82f246ca98cc1792cda3db4a7253178bb21d7a957c7652cb94a8637284452c46112a364c4790d91237e0c588df022d1f4e2f783db05ee1f4a934c41b0d611c7e06d871ea107445c5098a15142e286427e868f2106460a87ec2731d8543ce1ce9590a0b3584c4148dc49fe34e54723d2b11bc131fe7e08dc4934331fc4d08a17291e28524d0cc7f13b215cc4fc89a120f244840e280d301ca046c7238eeba18a22244308a13142a2814ac2929c9c8f45f472384151dcf151c50a8a0514320d7c34b935b118e53844444a4589fe264450a815723d204b406a8974934331fc4ec91171dce26845224c7f93b215cc7f88eeb20f244840e280e52242034cb1a90c51112222c43090812092285c50c8a050eca226c34b8c7f0f593bae77589d8a047445c50c4ff18e5a15cc4fc855f0ee6445c77581652d1a41e489083a52aa20714069812301ca046c6748a19218a22245098ed514093bae88b8a191dcf47dc4c84ed58d2e11f4af64e579116144a175c2f705d533d676a8d24934355dc4d04ce98ce2391c372913b08365a0a671c54720b1324605d90f298e74cec28e8396982b02ac0c54b8d874658c2480c90121c12de63bc8b4d830615c41d492211dd63de2492c0ab0219224644888e88d071a0c4928e01051a3052492c2890516) (ReplayFast.packedGroup 6 0x288a086c0ab05f22414a2f810d0926282c02f8f9713e10cbe0c18773074a268c2ac92870ad6099424e85072d1e4d846ef89490e260fac2d4841f065d0cc6198892502e225ec055818b100e42dc0b6806722e227c2198c1830ee60e944d181650ab24a1c2b58265093a141c6cb8ddf12921bdc389952706260cc441e8839101640c4461818b25d646f6055897a9293141c0c183a5265a49e41c8480d84ca0e7c515880d12fe5a6c4cd880529f2286405a85071eee280a406c35f129625242ac856b015653e40c5880d1336201c50c83a50306059444190b7093a141c6cb92eb02da1bdc033932d13ea44bca9351a3810a276c132839f11931dfc4648de706d2348c8b3d1af0295456e2c995e2a18310648d19118a0830e8c8608c868cab4104329865514014106512865713f9403e4f783b913f9358e05580b512e133d69628e08810b02140b947f7a08247ca042c085032e1fdc80781bf086a287c67a814b073a336267ac0850fee403c21a8a1f22b6145649a8933074633d428a8a1b06b6358a8adca1d06be0e8c28a500f8ff246bc21a91511a4b59ac50b451582ae05e4462954d0a2a456a67ac1570746597428a88c48ff346bcb3589248fef021451087f714561fe48a88a2c8ff312a48d78a188fef055c0bc835f0f1653e48de8a2d01421fdc3fc8559173e41240c78551140619f48c99285141d23268a889e0886b0e8c5f943c7976a041462b434b858e32ea042c173010a0f1c4c98a21086a0d2c4648d25029628440b88a1d073a0e9483c91212582048c0728cf49a4b0d2c4649671201d232649a8369073a487cb1f434b869623241ae89b113b60bfc6928253140d34964ed8a21142205c450e835d1362052c34b839d25820e9469248c991920d2e2b8849d0aba5bb41ae835f136228744ed850b09764edc387872d02ca4cb480b835527460d4c1a595592335403e2b8877303060e741d291211bbe0e340728422886b02141e381c5086a264a1e3c3c7133646bc4c8817122a2265a2c1c1bd0b06265c0b8868913210f1eab2963f02e60f1cab2900ea2c7452c4b3806b12dd452e03380651351416e34786971411403eb1e850702ca15642b587730306365cb4d83a52242504c8b143c7878e262244fc70f02950f1e44f8369073a0f1cb1f489f873a227c6f38eec913f227cb1f4d2d9f325b4a692cd251a0e34b416282cb19f24d946784d7fa43a452a039c00503ba01ca67ac6ad19e90f9e8b388ce85f70f747c1960f18c905c6391920a810b05ccb7982fb13260f9c0b889fb143e28843b288791422154c4ed8d7f12ee0594396947d140e105c24e85710a1613bc1ec80850eca24d44999079074a44848d580d301ba047c18a869708be007c43183c920da10343c686192a9535fe07b80f487cf05c44fd900f12ee287c510876510f22844285849d13b61cb483c912101ca048c0b2857109de281c6bf89ed08de44847e7869724ba392475b4171943e28843b288791422142c49a893302e242941e18709201e25dc06195c32da905c651083e7143e403c4bb89ed20b6030c50d8a210eca21e4508850b093a276c0b2817101ca3f8cab595ad2b1d05c64f6850313b61cb40b2876510f22844285849d0ae205c4503505b87b20f6c8728a0687cf287c3b288791422403c4bb89db0ab619d4061919307cd403e07b81c5086b41e44ed42fb85f626644cd876510f246bc4c842fba01e10d417d8db912f90bee8078435142e27847198a01015a32140c589f3100e202443a87ef213a1bdc80b905b136e289417d806526fd10d6b7a876510f25bdc21a969b12e910d6b7a96f70eca21e42a98e3313f210d40568a130316439c40389af216e4a9ab7bc76510f227620b8c68d08f235fc0b29121074a034c1ab835b02e15bd6516900f09522862b79d6f3143e28841a88a1cade746bc49290fb213a21ec2ff87d511863fe49758a28ade31cc418b83fa8f171bfc3c588c30ff24baa960c39d0ce641f478d87a11a6227ec38692c11e1210a4788516381320e341c58fa904c24cb439b9162aa7b57cc5da47058e0a284a3efc7372a7909763ef825caddf3edc2245333a66633bab76c39d1dd95bae0e08d98add30e743398f74adcf03b40728e6ea6c303342ad9360adaf001cb6b54e1a9c22402b72c3032a295b8e2a6855113f1472e2e091caadc341e44ee56df8bfe0edc83156dda4aa53fc3cf56dba2e61e7ab6cc1bb12015b5e20e91c68fa712043e956d5a7b21122197c77318ae30643cc8c6b04e60cbc61856d3a55a0e32b68c55521e14aae9559274ad9f03dc8654f89883255ac7c450199ad64062669c5070aaa462c06491f919a523de23888f69b1f11d46c753219bb64c82acbc0bb1f755546182955090df009c4374c09850a30221dfc5b1077d256e043895a8d5f0a2c357495389c2254a93dc21324f555fe23a957ea7331de49cc4f51804a3d425aec42f16b92c063938b00938b04644e24cbd9c6632f2831c54d20c546de01391b6a0ab0154acb452b8a564152af5c9c90d321a74af580ed209922ae28088aaacdf1294b37548783fe521a794c4931e5123d636a88f49b0b1cac6c24fdf89aa3f7a357c0870d5d35362b78d4c895b173425641d780be075a8eec46f23b9549e86787372a4d5b160c3841d21b95aee65d82cd1d5123be39788eead1f44d4a0756878aaa)))) (q (q (ReplayFast.packedGroup 6 0x34aa774c5e308d139b6b11901c9c03173c02081e7060207a26ffcef72ced087e2f293e90c861b5c0ff821f159e07e463e8339222e4b3c9e486b09be739b47894bb196da2ec41398b80974b37fc786421f843e38045b682271be5087e10f821b043a2eba10fcee9043e2e92b2ec5d70b6617dc985858a996f32dc5ea828b191539b670082731cd950462d9821f28223d4204ac49d012937fe73582731bfd06de28381b6a94352848f886b0acaf040464f564583a6190c82352899d9e4a22b1fc00f000e02027f1cfc31fc63f02944d5f302613f66384903c947f166c2f0966484a315bc1289289147e3f627eac5c31fa9588e2b89690910f445c44355e38bb2170c31353e1a7c22eb40818b46a38b4714ae1c4d71eed56b63ab95878e5a0d92abec02300d955aeab58b3301f62d1aab5c0ff020a2f5256ac759138e1ca43ba8ad4aa970fbc2014d298b7234a449653e1821603fc65949c5821622c24aec1d31f3122a607f88b0904b58dc65d404585ba3c12000c0011c1200e415293e100023824152949f1ce201145da93e91c7e0b644e24045800238241528039084a011471f949f1ce20b648128cba808b017c2f2822927aa07e47db8cbb008a3c24b028d5d004e21343ee894900d90006a4f8e710c661094139953d176a4fa471f820727d238fca4f8e7104e618cc2d68f110d82196445488ad104a207c4ae8001235954f62d684251ea2208c3e88cf50cb154ce14786432ce5549e1f487d924be3c42a7cd49f1ce23584a4f8e71297b368c93882d71e09527e3219364a8bf10649e453eb87ea3c429f0c1ff03c14f2e09c93cb26914e2e08e809127154f2e01d9024a71748446984139976a04e4784537f847e0a3caab8d30a6cb0a4c946483da03e20f29b0c2e91e094d261738cba938b271465d5335853240e2960c2cb25573c141bf87eea50f0b3c78e91e7243d04e6b028d5d2b0e04e292ec2c31ce148d60918da2a43f0b3465d51bd819a0a9413280cb81963c4285ec6370dc53fee1a384ee880710a401641398d6a4f82065ce09176a2c1c58590bd1e1200ec06581ff19fe081410d813908060ffc71f8eed28a2177c4a98ffb068e52f2065c03b0b722ed4012892d1042208c3ed87d1108246f490f858f0b82172c78b8f1f07ea1b0493d80cb00da38fc77680450bf207e290fc03b176a48d47ed83e90a1201b40228047009232ec71f901f20de1eda8dec0f709161254a4f89839306196285ece090b722ed45838b0b07e210a48db802d109607fc67f8205043622bc71f8eed156e177c78e89530dae50040fc833900b64cd485e51a38b920a9c9c54a31851e479a4c1c6331ce1021e0448087146239c24c0cf11020e10b44c1848f130143362e39234a197046c6d150958256368a83ed5f30581201e4038e7096cf028478d82c1085e2d9a7dacf09236e3c427c4ce71047e08cc15f8e3f1472358616c8cba99eb1b047884b679f863c2251ec96505ee265251bd533131528c69e38cba92e727ec50883b913d925260808f10920b06ac6d148e385ce3c72470d6051e2d236e2ac947e91ab28c451b8485147917e60ff824b049208f41188f17176a382471f85b327964c2c2fc48cf919e035406d8972919f259406c898e91870834100820b1e2e54f47044879a4e232ea41ec2e1197520e61388c56901b153cad8480b931a19444cc43eb882e0faa404ceed1c12595c10d93e91769201e1648f1c8ff315442a98a008f9f28a409689988e274fac4c64457882e1a34239845687cf019c2818853216e0f9a22bc5670f9e218c471964508ad0fae2b487cf1022218cabe42f992ca02b44c64085810a0434698814b03260be48d78b67243a47e45838b0b04ca288449a83eb0ff242bc01b8c91240e5674a21813d028227b47048ed3217a140c18f8327095e1c3c3898eed143a0da493a8f891106281c42a907d14351fe61328c57016a27ec3fc94c30cca382413882631ce11fe61328f1b0f420a2c67a42f99a62052c8d782f88fdf0c7c76945838042367a28ac27d1aa51166132830c872f00bcb5a4193810a0434698916702962c1c5858265143e28842a983510eca287422c8a1b0ca60e5c78d88db29861a144058e090ab6238434096230c7a05dc73882710325116669883eb0296142c86689da87d709944d881d92aae382217cc26512ee07140558cd905f22fea198c4b31f950cbe3b2887885f347e4908410d810a09941cf91a3021a288417c8a1d065e264c198966b14210cc604291a3021a09941cf8a2105f22874197851513250cbe49a89330ee615c483c9121074a060c0e2812301ca046c7da814b065e33a45f780b513f50cbe5108a070d2e286c35682f11a190be6282835f02e2284417c8993037e53e409680ab12ed0be62ae893512661dcc132857120f244841d28183038a037409180e10236377c93c839106260c54955801f0dee4d2422c8339195e30f2086c265073e4544406810d2d360be41af87f9132d0be6086969b235e249427c8171132e05e484a915e821b09941cf810d037a0be41af897b132e02ac0ab818b100e42dc46788d513e10be60868265073e160c865892502e246f46b0410d84ca0e7c2ac8773250e44841d2818302ca034c4d1833106b60d741af96f1136a25ec3ef80ab0316201c40488750fde0cbc4929063213a0edc37b810d2db6) (ReplayFast.packedGroup 6 0x3c6c10281ff03923c5c2eb85ad00023aa436180af18ae0a140b982c104ae090c77685f905fa20dc451835f0bed17e60848f1084af1f5c5da40af815e00047548e3f059a32ec08c967e815f07240008ea91c7e081412a87f505324a1a000cf1b03923c5c71f820503fe000462b80af047e09247048eed051605cc18082ff19ea592441187d1051616b4b2e8a1b12f21cfc05693c50cba18bc82840af9c7e072478b8f1b040a2ed40ff80af1e2100060e48f171e36081412b8127047e00bc7d18e091ce209cc0b98f890002597a12bce3f04ae0a9401c902516ad095e78b8e3f1c12095c67a87c50bf239c4a4f82931e3a0b9c65d811d061917e65da82730c660b640b985f92a7a32ec17f93512c091f162d681ff060a0c04066842500024f2c78e41c99e361f14754881b03911c162128b668c6357b475441c98f8a3aa410281c90c2a182430d8e3f1e3624ec50d89370c62315c142817305820af412282cf1e3a59143218a25138642d47ec870511fd1f1610281c90c3e186c71f8f1b03fe09041268ce71c122ed462b828b2c9201240b9882105fe1f6c3e2897900ce27ba0e4c1c91d5238fc78d893918ae0a1410281730582091c1678f1d0bb252dc0ee81df1b4634c40e281bf2886051c09881ab003a0504a0e493983923aa478d82050c62206e3628f108c633aa471f82cd197618c43fa90cb13791fd692e8ea88c633c6c71f8ea903fe382413f8173057218c45da824f25823bb2318c5b904fe1f2a0e4ce3f03923c6c5828b09040a07fc120824d1c122ed40248ce718ae0a2cb24817310420c0417f87db0c621f16788810724be123c4bb4631ac92206c14580251272286c51189790a8e13f40568107014615dc69487c5111218c4317817b0fe9339e71f8ce70d662d5c08e8d171ce20a4c1864d179c7e52f45abcb571975339e0508e3f040a09341768f1b1a2e32ec08e8ce7143625e48de854729f2225468d847f2b062822673c08d023a0904180817324224e2c6734d179c7e2d5ea7c88e2939702444e2c12525e126f604882992531269627d89ca9307595c750492d87e65a846ae48c39cd64e1c62748858eda4bf22c4c92d261649ea201c2a5253108161028e3f0b12100c78b8ea9041a3c6c36189b28faf041401193eb25f51f2e01289c51e21100e1028e3f110a2ed4af98885176a3c6c75487d71186269470482c11e221f5c3e583e9080a100c78448858b123aa478d88851e22012446187d70d8a042c4de82cf05fa3c7441b8f0d2a4e3e1c86248859e363aa43eb88c31c12221449683e91042212c1678f1d1f6a3f5a442c0491d523c6c7048025125a20843ed806d0ecf042c78845898ece1b947548f1b0c321f5c46189a50b122ed483e8ea90f97513490f45898c32230c3eb86b31e22042c17e8837106a207c3e58849110a24b48db8e091e123f0c212858927cd211e0268fa68ecf1b947548f1b0ece211c5da86e1059a32ec78d8ea90fae3c442ec8d171e1257cc4d28f1b1c120b0420183e92899211e3eb89a50d6601241678f1d1e22042c17e8837103e24b470495e32a4e315c14c925c8faf0994142827f18ae5024704476791863aa2329c0332909031e13280c6861725f403489f2840b0c2c71f8c57040a1d9c4238f1b1faa382407b89b31362194c132828f1ce2022416c8cbb02422ed47888023130610b49fb87d68ca705cc5ab8653136d3f56014964910421f6c4d989b113062ed40908c339976256c788498381ee0124036848f1e21211e1878767840a0c2c62b8f1b0ece0c0c0b9828b016a3824b7789aa8ecf1acc3b3873b040a0c2c62b8e3f1e36211c704909525663c5c2eb85ad0bee228444289670b5a02ac056937f1305211e359873b0516597478b86191362259c788849113511d9e102830b18ae38fc78d87671faa0c3c4d98847176a30cc9a4ccf51e2d211e01180f7136626c44da93492a961f5c3f0884716ba3c247db8265051e39c4044911f816e12247884fd58ece08141858c571c7e3c6c704964910421f6c88f80f7136a4d247ea954b809255f29a4c3e92a5a55a288fc767061d3ed62e08fb48ecf08141858c571e361d9c704967f060605cc7db80b5089226aa84acc57176a3c4408389668ecf1acc14596490b72269441183030fa226c44da8967015a4f1432e8767223d380684a830e840b38fc7008205269148e60a09694840b08141098e091e2e170c6d1830f024632ec1738f1d2a6658da700c30b1c7e48e49a48c571e36084c78b86d71e223c74083842d05ce32ec6d1812312e238042245349976a4254b3f4fd5a12a2ed2619c5c31faa30ca959c6d70b8630ce619965ea47338fc7048205040e2ed478b86d71e3a0b9c65d81212cfd2d7e5af8bfb020e366a774d2790d5a40dc8f38ee8a45f078c0f0859125651ea629387a89ac3149c91748258a5248e23dcd07b0a6e1ee2185c8251ac2527c71f8f1d26920a4c1854d61aa9638fc738811d1ac1552e1878825904a527c71f8f1d2a964d2608e9348aa97527c78e8f1b01220a4c063803b005e3c245da8f1110de4e2c65d4825aa960a9401c9025104a38faaa5d65f0dae3c6c71f8e711c123c5c7888273040e0004aa589a505b23c2418193511975599602c8f60a03b445c5674f138a22020a786c5c31fad3bde2ec86ad0d524ba432091031fad339e67c8ce704e6)) (q (ReplayFast.packedGroup 6 0xb3c738832d05ba0c7c78f8f051a623b4c1a492b4859f0a5444342259976238c65d821f00020b647388295293e3ba4186812f295e06fa10fc21f1d522ed416982cf1c7e4f5478e83c71e2e089435e89b2878f0b4c10f82cf1fa238fa167c21f1d522ed410589b3059e3c5c3638f10859f087c5da8ea90416242c4d889b3121a0b4c00085bd1e220b3c244847d1e3a26ac4d686370bb24e1420c85a90b5a42d41618c23087a0f1c73842d3843e3aa45da8cbb2bbe0b4c78b822513661af478e85d72bd90b4e10f80010b7a577c5838b0b0571087e7548bb50ece18c40ff8ea9176a0004788821f1e2e1b1c3eb88071e223aa410f8f170d8e07fc5da867d045638246f082d28cfb087c7888ea91e2e1b1c5da83f513de10341db8979143618c40008dff14461fbc504847113fa11041e18c5301d205cc7c8867d14491fbe7888ea91e2e1b1c072899523be368a10fc631000216f440381d10bbe08bc11c8e091dda087c31e8feb222e03446ed85a9062e1fba10fcea91ce20adc162821f1e09201e3188ea91c7e0b2c78294271b4518c67548bb5000232ec07f86311e2e3c4436383f5143625e44f78131081a11044af89fd07ba51ca318ccbb2d7638fc11782391dda3824754863105a24aaa3fac15709fe47a23ebd5cd0fae09941698e088fc3000492f806d18ae00947d58e088fb716f42fd85d92b164d123ecc2a726bd1f5e14d95cc81a318dc06847758b1e1dd23e5c3451ff51f162e482b30d0d1dd62cc86868e0b32541388c8a84af095c59940cb8196120c23889e8877f009c1df46b588ea122c50343c789421dd41e387bc8c5f046465645f9946628ec520846f148516b631b85d91fea1aac23295f6878f15bc82b42fd945e2352131c0832946144401a840884af2e041388b6c8477095c11d826285bf00cc0f342d38b660094458417f8a161c243ab415f82be05fa12bc25717a9098e64f80fd1d41089e31e822684af30d40818c4e8477042407d8cb284672ae4571827d14bd089e3b99244844700cc12b4221878e2e4c61a81071d41032e4f6846f140d02be2e29628808b36a45fd400180023c6c02280af1f7e3aa406581ff045e08b478b8bb50d86088499a8c57050a041417e8837106a1f643f082271976088c0b942278c5e1b94ae2422380463aa40828f1b050a4cfcaf083e90e0908860578001019608bc78b8f1d1e3601147df86dd1d521b0c50d822119760b4c782819b120a2652065c001008a032c05742219e3a3efc16a8ea881973efc75480cb0bca4f5480e8acf285232ec99a8bb52ad61f144b3822105a2448477694031e09032e7df8ea91e362c2c5838f1d0d72032c4d982df1e2e0b4c16a82231e0a32ec82a8eec81973efc7548f1d0dba3f4416a8cba815f032c70480af008a000411385e5046640dc31794af29dd08ce78d8ea904fe16e4359823b0dc9089e0578e091e363aa413f81730582000478e82d305aa3c1465d821f8696368a065c0af008a00047048f1b0b723aa413f80cb0bca4f542eb8cbb27ea1acc5da8217004a22a2065cf1b1d523c7435c80cb0dc226ca065cea9042e086413140af9c12032c78d8045015e527c62b80010bca08d478b81ff043e40dc3178c32815f000411a8f171e363c7435a862d04662ed40ff8045043e286c0578c5705164f149868173084a0fa417f8980815f3c7435a8293015e49e408e8cbb1e2211ac2298a08843f07fc1828301015e086c0b940cb8002011406593e927aa16b4a4f85d7176a32ec1818c57043e03e44b3421b8516315a065cf1d00023c6c065821b0d6a1a3c78b89b9222e500210dc9b30db63c7480f93ef1976016c788846d08a626b2065c0011c12086c7768f1d019633fc36d8e008197407c6e093611975011678d8b0b160e000411386b3008a032c75486c31e2e08bc16f40cb808a089c3598f1b16162c1c000822905be4d22022c2271e36011440d8ea8808b089c78d8001008a08d49a440459ce23c6c7048273044e1acc0008173057e01144d885f91e3a4fa418780c30195011673880010f963c749ea8809008a32ea3e5ce711e36089c00085f98d6a20f478b434b82361f5a11dc1ff04761f2c5da42df8b860ae62fc94008437086c10e8262844f000411382b9045208bc1168ea92d7e2ed40b98631057a32ec3728f110216432c4bc42b9844e3c6c7388633000238241398173057e0ae411a823306020bfc78b8bb5143654f48de42279ce200041138ea905be4f541a542df844e201c75442639e2e4fc45da42278fb639c400082df0bca4fa49ea81f903ee32ec02d8059044e3bb4022cc7d0089089e5da8b0b160e089c4d982630fe9089e5da86d71e2e3c44113810107ea259c4d4830322c10b7e16f8e708feb089c78b42df9e3a368c16f82e110f23c123edcf1b1ce218cc0008e0904e605cc15f82b90fb617943fa911703ed1f6e7388f1b1c1209cc0b982b9057e1f6c00047f59c122c2c58385e527d207e40fb8bb50fea33fc36b92e90bf11fd60b989b31a520c0c21294188fb73c741708cbb023a407c36d830e8faf01540d594c08f8b4f54098465da7c2260c5c9462fa22e06522fcc5df27de016cb3245d78bca407481b45ad8bca5792131c5c31ec1095e9e68c0c840b1d4c3d041c9800a5aca09cc26504c502be2d69039019a3e8c78e8425007600bc09c40019c7e) (q (ReplayFast.packedGroup 6 0x449c4068f3f0d8e1d1a0c7c18f1a7e052c285870f0aba4cb48d5418f891238444fb95cb029625346868d4505e21eba0bbc18f228e05dc3e687b09a43510439e4d1b82ca431444585ff2092222443085711a36289c512889b11a6523c28d8a1314464484396809501a603941ec905b08be282268dd0c5111641b42a3912120f2048c07286ad0d7a3b1479f86c508fa283c50683992b611ee633980c30f71345e08f81c485a70b4c4f04cffa3b6274a67ac2f113c62754347921299cf31a4625873f18dd33767648eec99b702ac1cd818a999f11cc91e46bd8d661af241cc35f107132ce103965c98130a1460445f99cde4c8a17ec2fd0bf106de2aa81b68efb09947c746498efa1922581c0cd160532b671381c882ff1c9c0bf4c9f8e4e3f624a9c4e712a532560669216990b033466e4c7f88824332580c76f160131f606695dc98e70594a3641af8c8606ba00bc0172d89314e9518d6c987b150cb414c3584264bea436c77d10d930ce2728d8298133a946044bf9884a59ba4dfc543137d2c0e3448c7e8133138c04c48d19606495a29dc55f0ce2565c89d853b0f521dbc06088d123aa380a5e9c69719b52d9e09186e096c711fc4fb4b57aca65a749b64b4b987a37dcb4c4b2798620a2c6ee4b09837e36921b0c36122612c1627993ec8337066c4c448bf83a64a5c45f4acf8a8a3e12560c49d0a164502521c50b0ead2906248848b13cd270e88b89de9303065cb4548058aa620124a4c0211b7d238e16882dd1cbd22ae1358e8a910f124c033888310a642dc2eb48059eb6222c824906d18e5175e4558f2881a3312c74e82851dfd03362eb91510bae221c47180d1072603348d7855921e21de4074814b2db2270c40289490772445c6f383692dba34724a4c949131918c64ee89d30bde277a066c5d70ab2221c06891172aca0e745bc8de706d2358c06681bd17f1175e44388e30726445c4c096d90c6246bc4c485d713b118c688b8de706d218c451dd1af01d12606443911701a20e4c51d873b2c6a06f434489891302276251dc8e3110e034488b8de706d218c407486890aaa2de40de4631894a18c22ebc5d72d56414a4c0c197037a290451d8197037a25ec4c38980948327fc51dcb4b074239da4c0cc8513e1252651d8b4a91c7221c1c989810aa2238c8d78949124a44dc4c8494991c646bc4a488870726270c28791172af21bdc82989889387265c2649053074243ec88489de91c726044718173110e034452089c311e12906b1a888692931cec47883931f26034444388e302e6260439d89c3094a052c7d6898f148245c44a4898a94831cec44391171481270e252814b0ef23fcc1b48de70c6215648b886730f3e49544e18d1c9303221c068898113fe1ca4b429151074228045f9922113192606068898101a20d7c39d88870ef2238c1c985d7131a3fccab28a41894a1c640a583692a19238e132839f0ab2453c443911713be0e4c068888704ca0e7c2ac8b79222e46bc4718924947f1c0482e4a3baa8e2752519cd690586362a43bd1c110b11fde0bc87f6886721dc28d8432945f44847b546138c2653fc37249c38772274a229c4f508a5260e51f86b0930346bc4fc494988de0ee425296891a6e1a2c30994ff0db52016402898a927346bc4ba490b8a0a0d7caa6490580ce53ca478d1af124922a688b898881a322a47bb850f25c206ec8d7839301a223c4492854d132e23144ef83a122120e8c51548f191523ddc28792e1037646bc1c9892511c615cc1c991170219238e1af85d7131103464548f770a1e4b840dd91af0726034449290fb20a6265a068c8a925c23ddc28781bb235e0e4c47180d11249238e4928f931331235617b88c18d22336a06bc35f01ad22a644388a3a5c23ddcb1c81bc910f15cc43cc393010920f691691f480a301447bf43498a960d22197c32f142920e6282872322461c04460483789f205ba41ac64b1f75206e1af89fe901b0d7c505480999221122403c9b5025a26123f7d28320c51f861af8a228faf17bc75e47678b224c5235ed05b2a811aae03589e88cfb49044bd4631a1f61c640a58d208baf055c0bc854d212e44b22d6c6511019153e24095fe8a935a6c4ef40bd883a02f4ae9446386320e42229c549199d0f1e6d98d8902162d8a1a4c54f13f10c360818109164d0bfe0838bd285a745344ea42cfa0822832043c08708d908964bd89f1090e27fa10fc47b1415034637e8ff8810f11ac26b85250b01014e7978e0d04e639e2000c21f0002014c91a830e8003014c10f8309176a3c440438f1707ea087c65d8949008e014c0008265054e382467f8f5115821f82043c21f00a60c2400085bd19762c2c58382951ce20ae4b18405380a603dcb3f4053843e2ed400080d1278e39c4029823504523c5c7048025044a25e44bb830d04ca0ab47a88c571042021c3f2911e80a7087c00080d1278e38fcb2f8f11176a012406881ff043e00040298f1707ea48d44bc8977061a122413282ad18ae021c01180b729da55f2029c0010c6e4f1c73881ff160e16f412085d918463824355846508c60894479897911e225dc18690f52162123c24482650f7a00b40298f08844b0bfc08e883902e5034610f8bb51976089471f82351e2e034478e8f110d760fd422989ef1efa2822068c21f044a38fc1148e0904623bb465d800101a2) (ReplayFast.packedGroup 6 0x1f2e02d87ca9a1b074c9564cff853a4a3267ecb25065a2b2a1abc73706ae0dbc1aa41d783ae2f0267ac0a501090646926819099d350145654c8f95964ff45374bd997b22f3c1468c8e97b30a241438bd897bf09a45ef4c17850209d4679491b923609a460b4c95992a09ec1448d86992b35441418d5898a70a347614bf7885e04ca5f8cbf717f609ec5f84c3d812e49e4322853c982b44d422486e50c2249da5fec49d0ab60304a894ba984f2397a1c2c38524f2125a567cc0f205e3742560d1351b2901166d49379008929261968dc2937f356c6df828b180d08361d191d2841738dc74d8201041608346fc8ba92be63bea1a9d4f110210586995932d02c20d4a4d1c2f51dd5109e2ff9049031a109c831489982f2226496d496d971a556a4a6cb8d10e1246621889588df71bec96d472b8e564c5a469d1af1929226e8bd932e910f02944b643618a0a0d8242ec06717711d860ab922b0ec121462cd86090e56590241bc6c11d45203630495b68f9b4a843af47b187660ec420447ad80e2524218ccf991fda007c1c583191a591e3639585112b691d1e05285788e8b2e7c1d1906521d51bee0ab86fb10251c0e34790c32292243a37dd0b7106d1be66b4955519111aae0ff8d8b1ad2374c105865316c91a56234846b07c640da349c547284519ae2b9853a8c9b1434a2846498ae615e2318d1a50cea155c9344613a1ea48622d6c593063515e61cc80848aeb0e8caa6453b8732064a218d3f31491003e00c800f000e0054218451b87321e2a22dd32d1fce4caa218d3372911105627f815721724c3a1f6c4452562111a1f3c88711190f661cd84ff159d0e760089506865f4e6c8c142d38abe3d9a0b1d4070c92058a160d11712d506b61958740831f01a4a17418bad1248048c3411585ee036408a417da9b254b44f7417ba6960b020acd3691b21032e395919c814b032c0bd83691bce02942b991ce819705ec0658573014a0714862888d122a24644b592e30cd6278447f83990dee15d40ac40cb8ae602940e280cb02f605f2065c17b014a4314445904913ba25ac24a80cb02e6062c0c789e10ee60e7438793b71b260edc2bc89d4831f431444688ff0732217437b815993aa37d485283b702b2274a0c5c573014a0714971417d9bce553a0bdc0a50ae603d20bbc0390191058e0ef85a882b312441f34155a43a47e407740cb872a3052059c49d035902c634f869b208d029605287790a8e02c40598de706d243144639423111a054c4ef805f21c2060c1d4874702c647bc2f68123041e09644d340b3ac6a0292058d013014b02cc065818f09fe4314444888b111a4204824888313c6244c48b81771bce277c4639465208a1d1c3a2815502b227642d786f70df21574b748173072a451c0c587ad014a02c421841778196245448c80b3031e19ac4ec90610dee14eca9b8cff13a902ce065818f0a8e13fc8628889111622344309081209242dc4f189e1243623fc44d876513b21bdc28d80b313ae05dca7a89d482ef42944e98697287d02ce82489e10732062c050889b02f605f438186fb2436276483687650f1a245448b89131232060c0728bfd13aa0b4c059864d02e60c0c098805f02de054c0ac83ed02ed032e0b2818f0ae2151c2b990c51112222c43085ff030644841d290792dce034c06e80e5023e048c08d832f0ee6268c06583d9141e28ac94e915310a2133450c86f72a16377c5018415214a4ef44fa43d98ee6431444688831112218427f845b0b5a24946ef8415277a1a5c22f83d9099a4a749e089f1136a1424a6d45ada18a222c2ff904520c62a8c1db89bf2b2a27fa22dc773101a282c93a90210dee281424e855d2271032e3b9866b0e5a33a40a58c530c26350c5aa8d3b01960fc44f3432fa18a222c824888910c20cbc5168a0f291e12a447f889b1456286437b851b0e5a50ec9de89b91582521c4fa432f8a8e116c2d68c3d0d2e255423b832f145228044f9904510a24d34492432fa91e0e6447f832f13fe4d344f845ad941a523c505445ba18a222c2ff9049111221842a3872d08b630f434b895508ee16b44d0809507b2117c28d889b140258b44f945ad8952418c4f983b72b51116e3968547141a12a447f8a050dee59a44d68ac106ba521c35594228863000c34986951139063e0c789e313ba063c862888d1106151c347845b13c210c46f389df06d24084a1187471e02276402f85ed0c624ce435644318ee6060c862888f116e222c2ff885b0ae2151c2d689d701ca1ec43e689d519ea05cc1ce88d313b215746ef870f276e3dd420a843091a7418c95c83b713a63df48f283dd0a223bdc20447cd8abe439426e91188f63123c24489d31f0227522d6c68f218a223c45b88892102218423e8ed51a42034c16883a10d9e47bc2f684db02a613b4463958506b646644ec445ba18a222c83685ff2092151c44d88d307321d942d6851b13b2062cad889d527520284325855b2326275a0c7d0c5111221842a396e71a36063c49b8a2722420e9483c80d30246039408f86ad20b62824977895513fa384422d95cb240e0f0c28491892149116e509814b20c234cc6868a8b0dee0b14a1e90f324f233f20c7cd1b02ca431444488610ae244841d2907901a6048c07286ad0d7a063c23e92ed1daa116c5888a03082a50f20c7c6bd0d5a4314446818f1416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c01686f70dde12d447d84470a720e441d089270cf64d64474831f1dc919ee50d8a2514461514a4d8a26805b166c1cf8669056219ec2ad8425021a0aac132801b12d237c41bb814111e61c54a58892b028e3bf4779802d0062273238ac00d0ef6166c86e893115f50b2647d8373059102ce2ad841901660ddc0c28df11fee111a2edc1c111a23662086c00d021a176431b85db003616f47f485a88bb7003408685d9003616f431b85a91f324eec39785db0f7a420c1b9836f01661c6485645db801a04342ec801b0b7a18dc2d4872f0e2a003408685d9003616f431b85a906af1c240a5410d8bb61d2caec839319ea0e7c15582b106ae525c2ed80cd126a1bbc212859b04ca043449d8f69205a0fa401688d100f206fca8a493b8726327c30f81931342493c58289992436266a086d497084a166c1c9902b193e1d3c08649358b3607fc8158c9f029523ee6f4946f1d390b261648eef058a399a164c4e7063e3b941648e6291a307040ac45db86ae525c2cd839f056237c4378871517ea539a016cdfb005a3bca273cddd059238721abc39f05620d5c7a984e70bb637c23a7c9a1249e26122edc00d073e006c9ec85db053e0aac46895d91c820e4c67a83ac89cf00341ab8f530b7a0e7c158829f003652ac7cc84e7072214a40c18df1266256cc3a780cd037e23ea495d09f0a16379a273c3571ea60e7c158837309cd0cc67aa83312b65139e6f893312b661d3c259892a86af0e7c15884e706e60dbc1d28df1266256cc3a784b306ae24aeb2c878d95f62b2c18f8af486af00341cf82b11be256cc25a93310556099400d80cd084a4f642ef88d10f1a0d5c9dc926b037e586c6c644e79256139a498ccfd0a7a2c8c1968ac892570334a80890d037d249e73382c91e0124361c98cf48ac337a474e832d1d8d139e1cf82b109ce240c2b095b2920736645248d5a8ac30334a52874f0ac223ee1cf82b1155636646ad9659063e0ddc6c844e7801a0ac41558265003610949ec85df06ae0d3c22784e109ce0ddc1bc8801029612942ad932d1b56356c355813291e707fc0fb895891d337a470c86c71c2909f65658a6f04fa2bba40bcd0f1a0209ac5f747d795ba2bb41358a6c8f63387c1388c6e8e9331a470c82711d111c5681e814a8cff4c141b791b88ce700346b894068437086c7048c19051a386a10dc67304363c6a339c289050e31aa310cbed181233ca2d2cbed19f515862598560857308d415c45a1957a2afc29e459d819a423a2cace671dfe09e46254567806252a2010c0211b5d15961388dfa876b19cc0b9401b876a15cc0e7801b0016075427f8147014a151c47c81bf25aa33546668393063e426225ccd7b1ab609c460344159ca20b6c7a443e79ab636441938dc2876b24cc0e781d50016006c0a380cd2c0d0ece0e981cf296e4b240b943b1a1e605ca076c58f2681007674e8e6704da3bfa00cc00d0f4202bc2ac850f2c5d004e1ca8084801b0074006855d00265a3447d40138ace0074009963d1301004e4798013127600740068567097258f449383e71269004e00e8567235e004c4c080132dce23ea009c00d285a00748d784b9038a240a006c013001a369a009c3b1014a24d2006c00d1cde034c6ed868b076603b41da927f2dce159c4a3894b11f647ec1d188e9102e5522006c4150ace004c2d0859d0b2a19fc00680190c42249c4a3892b21c624ea00cc01d002650d2006c8f3001a006420a80c90b2a168433f89471256475c49d4415803a5a0449a8e6f01a6029420a43b1a35e007600e89470762004cb5c893e87631d2406685a50026165400e871507620ed43d885651bb624ac2ab917f07da3c7c74786750daa05cc1348ec68acb15943d8892a8acb1d242d280130b2a007438a85a10b3a15948bf8d65234a1a04a7389270ace373449d82ad0fad1ec62ca801d084a16843d8867f0e921694009871501da0ec449d890d0ca250dc7cb92a91b9a53441268ec0921b004c49f8931124e549449d485da3f6417c8f647b18f6210942d280130b2a007438a83b12cb63cda3d8c0ed0e92376c7378425076216547cb92a914721b4c6974749926a159c94d89308acf004c49f401d802624fc00e85670e9224d447d894b112e05e44448b9f21d6034c737401d8e9242242b3942d22e200722b3c0a52d4e24d200ece6f01a624ac498892711f60d4c8f94013803a004c0768e6f01a6039449a84158fea23ea00ec01d0a1e42243948d4c803b004c7d28e6f2dce034c00e8e3322a246bc495894b11f6251c498856702f247cc3b281c3884e204200ec0132dce31c40e1893511f60e8c0ab8ce30039070e7d2894a803b251c4d2942d1255004e0e1893511e60034009801d254601f41d88e33235e249c495941f10b9070e47980a5003a4a8c493849100ce15cc006801300fa070c5b0401d91e6004c006841500f624ec4868065003910560068013082a01f4288861f0f61105649d959f003b007449a96ad014a105447d401d81da0ec4006801d2c7a3e5c0a4892709262d4a573c2891bd1246e48d8582857b309c15e81728af732e4b5f8e5f04ee3b0a150c2a1232d0afe15f8ae687cf0f9c2bd4d218ee61c3c9db87a7202e499a0cfd5a51eda067a65cd6bf04d20a0c7454cb5ab4e32d470d82771bb932d613782891d1532ae6558cb50e7e32e268dc55d29c5) (ReplayFast.packedGroup 6 0x18c631881729dfb57240b9417b82f605ca007c00f02e51dd613287749df7099491847b98f7205ca1cbc265072d3bde132952a8fb709943ed4eeb84ca44f205ec0bd02e53ba61328ee89dab09949174ed384ca406a764c265272d072613281c8844f09941134885910a05ca760c26521353aee13293749d4b09949084c7198e205ca751d6e502e53a76b3d8172984f309c0b94c09981205ca74dd2d902e52c0e5818172905b09944164e99a5ea05ca73bd22702e5183e3078172969b2d340b94e6fa5fa05ca3fec2650ff939b6132959c9cb709947e94e4184ca558a682c2651a0938de82c8172995b09946564e2784ca5ac270dc2652d99293e1328a4e9c2f0994b2a4e1184ca503a701c2651d31380613292989bff09949224df9aab205ca6fbc26521412c9e59381729beb0994aab4ddb84ca57326ecd61302e512b613284ac9ba70994813417584ca05d26e8c2652005373613290248bf709942fd41cb84ca072a6e5c26521913716132937a9b83099493b4db3ac5605ca6d4c2652be9369e13292789b4b37140b94d9f84ca4b0a4a3c94702e5321664281729b2b537c0b94d9384ca52326c6c2652985362613292909b0f0994a5f40b9817205ca6c2c26528b9360e1329454958f09945634af784ca2bda6b8c2652811148629081729adb09948f34ceb84ca33aa6b2d3ad02e5358613293709abb09949254d5984ca4d7a6a9c2652589353613290ae9a8b09948084d3f84ca40e269dc2651f6d34de1328fc68c8b099432246698cd205ca333c66702e534ce1328f5685630ac40b942b3856605ca153c2a702e507760ee817283d309940f442ab855605ca151c2a302e50ad615a8172855f0abc0b94299853205ca14ec29d02e50a96152817285530aa40b942ad855a05ca062c0c502e50a7e14f817285370a6c0b94297852e05ca147c28f02e50a5614a817285270a4c0b9426184c205ca148c29102e5078e13281e283cb09940f241e184ca0782183c265060d0c2613283088cc7198c0b94303860605ca180c30102e519d633a81728d0b0994342468784ca1a1a067c265019d0aee15d81728cf319e40b941df83be05ca337c66f02e51a061328680873f09941cf40bf817e05ca12fc25f02e534b66c981729477004c2bcd67102e505c650d8579144a284c513817122a2288a504c1652a05226e44d817282d705ac50d80850732454451249d18bfe1fba24cc363101905ae4bc816b1436126451181bb0ab2265451387230ee614160ab8a230a0a03343f089d12a9a444c07483a10dee141c22d40c3818605ca24cca23025a5b844ca416b943628944bc8a23144e1c8c51d898725c204b469686fd132a43bc4fe900f13de2824892849907b605ac2378dca9a5b1a240744a3b837628ec10689949a53484426a93630ab63d62686c395249e284a67ecadd19fa09a41338ab899fb2b8c1378ab2982f049c89e47a78ab21e9a5f3c28318cd2cae5f3828104d22caa5f3cb2d04ea2dfa5f0cbe119fa3aea5f0c26905063a125efcbdf1a0e2f9c1358cf897bf305c5ef8be099fb09dc72d47159f6e4d7c9ba8714992b32546cf8d5304fe36025fec6430b5100360068bfc9137003444d4cfb801a343218cc00d0631058e006816299ef0034b1342d3801a0b4a679c00d26a5184e00686128163003405848bf801a22fa666c00d1cd92576006895c997300348604c9f801a588a648c00d228531c60068d2c802f003400b4c33801a433a617c00d2d0d309e00695a0981300349ec4c05801a32425fac00d208d2fb60069032979300346174baf801a42d25b0c00d186506be00681ae8f7f00343df4b53801a3ff2593c00d280d2c8e0069172960b00349894afb801a361255fc00d23992af600691d49493003482749cd801a44524d2c00d2b19256600690dc92970034ac04947801a3d9205cc00d017124fe0068f5c8f1f00343c7493b801a3fb20dac00d0369185e0068616926b00348bd4931801a4132495c00d21e9249e00690b0923300347cc48f3801a3e6a2d4c00d0b51007e006801e91df00342ad849d295923a6b61959904e62c9a35dcbad0d762eba404c3a318091f060a58cd88b470e6c04245978b2e168a3bbc7771c2e09bc7424777851209dc6ec474fa5622e22397cf0b051a318238acd6128a91c261348b688d4f3aec751828d187519ee00688088ac333ac15f437393ba278432889d4866338444f68a0708f2286a016c331005a142c2b0402d86e600b41cf82b12665158600683730b8a0cc400d87090ac218dc39585a88ac300b41cf82b119ee1f0401680cd072633d48d84373805a0e7c1589678866300b41cf82b12cf233bc164c5c52b8d00b6016814a828f03341c9874f136104362b7877706e65962057c1ff123100b6006802d0a1604341cf82b1053e0aac00d875902fe02bc3af84e50e5a42d47a9863705920cc2016c10d073e0ac4155802d292e52946f88f53222e051c97493ba828f051ca4e8f03144a1bfc51141479be20c540a3835d0062096c0f9c35f136902ce12d81f8805b0034086839f05620a7c155801b0ab600b49ec93311be215841b78f53062a02cc0f781f30bca42940a3938f007e49ac4d9892726b20d7c5e489f08167113c996402d873e19a415882b50b361dec05988ef073e0ad415880cd0cd21dec059859b0ab6043414f82ab0c96)) (q (ReplayFast.packedGroup 6 0x2c9c25082b115a237c457a823906ce1d541b64ad1805a247c33a86b3056a3e54100875104720db2100ce231d0e3b720bfc91f005a19d4359829f056a38c456886d315a608040bf8f951a32388e711831f1886393c76c4e239de6393c6254d19805a0ed4337829f05561d443768369183f19e40c183a50721080656982b10402085450981ff2d5e38e2569c02d0da60a7c1558e5f1c5a0b6c7624ad195a20aac75f4ad19c62247c01686750d660a7c15882b50556006c68c8ad115a638bc60f8e23064e0c7c01481090112393471a8f951c8616ec2158e4f016e07fc42187e310920db41b283bd184e1d4c84983e9271d3466718891f005a19bc33a86b3053e08047258e4f058639841938d189c9f042401485bb1161392e15a8c689c6338c4725802d0da60a7c79f82db1d0538c61558eb51c9e0a7c1618e7c923f247c06596351219247e065891f005a19bc1da829f05621bb40c18391074a0da46774bd7820603f4596463f820218fa17fcbd702160bfa48fc2b112a11bd63378b2712321bd2016c02d123e0a7c1c9939919e92c363cc8950805b0dbc016829f0556343c69a82c51a01247e01680cb819a46c2016c0cb005a0a7c15583930cf2404c67a4679819a06fc6bd8d8b037e0b0c1628d69067e2c22333cd7b058a362a086cde91d8e0c9c74940cb805a006c0a5836906ca142c06587990f5e19e433393b7175e00fc8c68756819700b40a583690a16247c90e801b019614a409f893b2bce00c4086491f82964ad47a9932d0ab6525a065c02d06d203341c980cb123e2c320bfc17f25ce0c9c73182db1c612c36158810d07cd05fe77283271e990436016836503fe052c1b4850b093a129490e82b105560e4c3a684b50ea209540fe94ab0bca1094aec8b0d264e33d496340cb829600b41b4850b093a0d948fc921d0562006c0668031049e007c0bf813d021a07146b58aab07ce032c2e284b318123f32086c02d06d203341c9810d123f06fcb1a8cf4821b0ac41f3802d06ca01e48fc921d003600c400f813d046e093c0a583690a16127415580cd0b8a1d3425a84b3123e0434b1a91d1193e05840728fcf26b20cc479f410d805a0da43a6836503fe142c25282b1075a356c6d5810d084a04ca48fc29f0556006c1c889192b76178c48f402daaca00b2592d45f03f92c36565813316192bd657a8acb064e2c92743c31f1df1394e06681be95ab006c49587bb15aa1bb26e3c33f06c9346673c93df1d0d0d6639a835892a3254468c4d799af225dc2468a1a9af3122c24489789a1b1acc6864d29819a26c24d0c393249e2682686d0d708fa27da66dca1b21ae27f266cc2ab056a04c251dce63064e3a3a509ce531b9e0c9c71848efa13a3e2c66d486d96b611320c5c4171b8e192c0c5463facc22f5c07c8c38836336a466140bb90da37fa04fc0bb014a21e45098a3b01ca10648729309215213ac1f186950d52027c31b863f11de14a42ad81b11f82112406181290af528ee50980bb0d59284eb6080bb02c202945108a3b10f2284c1cc8f1c94771a2c3469023140d284eb60867b014a28ea49bd467071a0e948044463960e0606536828115d903865d7809481bb091c37240bbad820374052912113b5027e05d8181013d037606e84630cea20b4070855f126e0e7c0918443259924de231867501c2110c2e48937060a284c09b493788c6356433a446381c2156c231855f073e24dc08d812308920af469d8fc11ada53aa49bc46301c2156c49b843f1a763f04182951a926f03842af8463073e112408e86e11ada246a33dc0a5143d118e070855b1bb23f04aa8867a81c3118c070867b90523762070c46301c2002433d8d3b03ca11242e1811d0dc919ee2e481e50ce9038623180dd01c2073c00f8c0500823764320cd590891118e06e80e1039e24dc231801f008219ea231c1cf126e0c1432086df0c0a170c66c841b0b5214e429b824701ba038400481e91d4606ac2314c158c0a534a320c937060a582449b8641182a077c18280e5039e1ac437287bf2be606ac751446386320a5c2314c15860a305266ccefd144f2d6c222464181ba0384320863f11dd284e01981e8926f038449b80dd0cea198409c83050ce2289c477843b1425289e06e86750cc204e418286710886284e1cf92cc91df15c46bc81cf003e301447749378cea17240f485370a4e00e4477c041088d1dd66d194751b1514162d883ef0baa562227fc5b107e630d21e5c7751f5d064e7c6868682e3498c1b2400d8ab60f2c20c9309276a15b448c88ef001a54a20b5c4e11bfd05860b08a250732064c0b08a25144e0294671899482c327743b98a27126e0584511872309fe286c0b58171019a156407b8d970026141468d8995030605941d2912118e2231e04c87378e6e3ea227fc0a52aee26520b0cd29014a058499e899482c31cb43b985730a8e029427f81bf132a231c2ae870f0a16058422d835b07264262463c1571426052c686956519b250cc4634d29943646bc0b8426584ca34a260bc265182d1c5613287148ac309942b04f1f84ca3fba339c26522b5165e132859682e719cc0b94c3d84ca30f268dcd1b02e53c36ad18172870b09941c2407380e605ca67dccfb02e530561328c14958309945604acf84ca2b3a781d59b02e50c6618c81729e0354640b9416382c605ca67bccf702e5) (q (ReplayFast.packedGroup 6 0xad43cc84ad088e19ca15ace03030603340df837b18050ac62ec8bfc8557090cb5e429f84ca5a7a11cc0a513b50866052897683e70d740f9421586f602ea100cddb026107d63cf91330aba396a0f8cd9b17fe0a1c6aa405180a220f403e4051809601420f7c0a503de07b44cb41ef87261e2a0f6c1790a8e0e4c82541db9c163bba0e3c12b024a0aea0bfc6f7019a0e4c0bf899320a628443878a1f17e60e84b42887882ff394c37b817f113e33820bfc39311fe43148c2899882e7097c00f41598046006c0a591f9243a0dd40a084b31d3a007a070c1591b3102560b0805980b21afc3628f4880b33cf435c8f3e805b238c64d82c51951008e066802d037e008c14f82ab0cce2c22016c023005a19bc00d83930f7e33d202ac0cd0389008e1b78022809f0d9430d8368804700b4337866300360154070892b00461b4c2ef89270f75008e07082b1005a0ed4011866f0cc6013c56a8df0809f038415582b1053e00b4027805500b2008c04a891f0cde006c5f68f55068a445c8ac40e1805a015407085e50da60ad415886b3009e016433186b108a2247c33a80231be23e5470c8c191c2a383c08483ef005616c40bf40958ade15b49ed8ab08047015414f8173012a008a0b9c05900aa013c016829f0562006c2508add164e1794562402380aa247c15a82b1005a198c33a866f009e01640b98023053e139a011c01b0da617945f686b118324b4c70f8e19021216bc011823727e9008e2288e190d662dd401183f502fe383ca389339233505fe215838882e70d6c02a804f123e00b433a83b505620ad432583930dee3e540fa833503520d9c41d823911ae103460c8e1916ea383c3c48e1507ea10ac51a40e180b2013c14f82b109cd016e4ba896f077225c202cc04f05620aac6f44055809e0a7c15882ab1b9e37741618de8809f0ac402785ed055605fc02c825502e60db439d8055005a1acc15a8a131966516a02cc17f02e60154027891f005a1acc15a801b03b6016402d8369068e07bc37a405b83fe16cc39d836303fa174ca0885f7114220742c581c680b319bc331801b00b601648ca81f103da2c9c1b4923f0a5a03820edc91f243a00b40b9836d1b8e1cec0bf804f0d660a7c1558a6503f2174ca088b8282ff05fc0b9891f0062292c0ed820100aa0a7c1618a3a840301541588a1282ff05fc0edc05505620aac086417f82fe076a0fbc5711411076e02a82b528b5071e59d8327165d06a611b836682ff013c10c80f70b6600b43598029116105ce1588df100ab015448f804f035200b41da85b305560ad433a8f9502e6208c420817f0e3212940e391bf1d65071e75983ef1d7106a601681a900aa247c33a8f95009e1acc15a85b318be3cb40148109116106a610a8055005a013c2d981c7076a0a7c1d781db104621040d485d51fc24f8c39d83f324ae4cc4373889d0c6a2e3c73193f5063e08dc73341a980aa076c410884b042a00b448f86751f2a3d5402785ed0cc60ed435982b1056a0aac1ab873b24ae1c640fb84a5035246fc1df83ef04010d5e02a81db1046210410a802d123e19d47ca8f55009e16cc2f686630d660ac415a82ab0bee17f42e983f307de07dc0d48201840208dc5e041f78ade15b43588b20835307e40fb81a90f960d1210ac02d05620aac10a8055123e19d47ca86b3056a080447d4215805a0aac10a83b50cde1bb41b4829f183d085648f804f05560ad414f802d0cea3e5402a82150b6605fa10ac5b3114220740ed858b02e630741618c2882ff1cec01686b3003617dc2e98357164d05ce0ed858b186d0156016891f1eaa013c14f82b1055608641038e2d03fe0ed402a81f506ce10c4296852f067e0e4202ac1ff0bda2934965834502e5013e48f802d076a0a7c15882ab02fe1d5402a81ff009e3d542728a4d068a05cc6f28ba7042a2e6a0b9c3b5003600c49fa859b24ae4f340b944e5812a07d41b3404f83fe13942f383271d962bcc5788e9106ce085c0278ba28bcf07fc58a8ebd27a22c5c10b83671786013e018804f279a0db202ac17f0eaa01542f383271e8d179e0bf87551dc1139618f832d1dbd01560bf8755123e00b433a86b3056a0aac7ca80550bce0c7c27245e78d663a5c7788c491c9e3bd2272cedb18823b5c7278e90868b006c02c804f04b606a42f391410dd62c9a0d4c011000a12bc0a640559eaa05fc3aa891f005a0ed414f801b00aa02540d4805b00b207c459386eb09de07d63a984af0e3106a614f817f012a3d540d484d909da0d1c99341a982fe00b433783b5035207d40fe92570bca58ca0fac01b067e1efa0d4c29f02fe1d5404a8f55005a0ed41a281f528060cfc0fe92570bd21d4c27781a91b750d16016866f053e0aac00d89190bca3d149d58ebe83eb0a7c9ae829f02fe025448f802d1eaa0ed41558391027e19e40fe92570bd21d4ca1040958ae215bc296852f28060e4202acf55005a0ed4272805503f207d42cd92570bd20d1404a95b289cb1364272836680ab016402d802d0cde0ed402a95b30e2e025658c809480ab013c02a802d0cea3e542cd81f7067e00b433a829f056a0aac66c8c99081a3ad461d8eaf1b6e2e6a3aac02d076a0ac415585df0eaa2bbc47d810d0ea208e44a995d70e961c64a5d81f88eab00b400d85df164e0aac3aa81ff03ee4fd44b496af17551d56016801b0bbe) (ReplayFast.packedGroup 6 0x28344f9847b018a2d220a4c557235e002c00b8103234a38cc469858501ee033436a814929420724180808322960e120e4c41b0aae15fc8d7841d0a6e134c066856b1bfe0724ac885608393107407b84031969052636a844b088a00ec72a83d48207570c7bf40c581b2283205ec53b1459005e00b85e6806f3054358401781ee0e2405e80cd001646942fe80170cda00dc07b82ff00fa004406291af07a9031606692c91c2205245ef40179c6607ac00591a52242031407b81c9072e419c71981eb11a6161400591a5019a17f489080c5017a19842ab856b0cda03dc01b80c7002e18140c18ec9095a31fc1cb92b101421acc708936323e20f441868bc102062d3a186c1ff084a139c18681010a0a0d1c75a8ec7045624b439f85e8861b329c6528ca3061a3282282c101275e3ada1e8cfb107a2139c65481011cb20b6471444e781fe042c1348c9687a32f041e8810384d2040c5a143d1968a2dfc16c8b76817b033401b80f70aae17dc5138ace806f03dc2ab80cd000e02f401b85f70ba60f442254037819a03dc8d280bd0c42002c2fe8007105a0bfc01b80391bc6139c28281030c6352045b542ff85fe2caa310c007072e31e4019882d2591031607b877d06d6020c6f385e8817b033433a80c5017914162828b448bfb03dc11d83970cb917de20e8da70ba517a664e8b9102023a52005c00b017a0c042f3cf770b0a141c31840c5818a14b21c2c2951782283423d89f2862b0c541b4400b819a03dc0f5800b1aba068c0d591af0aae15fc8d291c70a6e4b3c1c2838c801707ac0d1800b01ee213a2e9c2bd1c0241da005d1af03d6039c07b85570ba6002c2f3803b1349179e20c8557019a464c223882d078a3f0496486d52389174e20c85571aba46948e340518832155c02841eb81ee07aa2d8c9250b4b1bf447745858b0a228a02ec05d003d16162d891af1c662494066855721e216942c288d30ba6177e88b89e08ba70e6c37e9053115116c68d78e33019a155c87885a50b0a3eb44698a291416265c2a9839b01b61fda2d2cdd91f8236922c5c12b010502f605e8e3311a60db406691af029637ba05ec0cd1052162c33a80bd1c6e11242018ecf0dc9162e4148ebb0c8114561f783f5170a09bc5b743ed87da2acc561828315710fb61f6827b05122ba21f6caff04fe2b8a1e3caaf15ba2bfc1398ab88713155c6d383ed071202441e343d18122155c6d383ed078f00ec06343899b4e155c225882d1eee143428396d6852b2ed45e58785178d098e02b8515235e3eb414a8e3302960e24131439d873228021c4c3dd1a860e241c8c74712f90e263a38a01090e27ca131d1af00ae145414a91c30296453c29285231c66143c066856b03a6482470d8469034e06ac13184ef220e1cb43938afb184e0c6c3068b4d0dca00241ce836526ca0f4481a8d1f1a3a2f946db8b50852b46bc0a5871921f6352a106c53b13e5015e02b81eb8aae145a02bc8fd1f5a06f48e1868900ae28a4515897b132e27fc1a483a3015a226202bc1eb037a470c344892511fa015c7d6820d07120a5428b858706171494aae4295837a1a24492820d012e51ac80594cb28d20f4415a86fd07220a54185907f13190c2e185894e87231c641e3438986020e2404b94cb0e3243ec1e34389967e4bccb08420d92fe25f4106896483d706f46d38e1b036f135c2c3405780ae1b5c1ab8517012e14940f5405791fa3eb40668057036e0e2404b946b02f6308c2e94389871216c4234438989ae162a185c225090e262c98c89f4856b27cc5008ded12fa26dc1858bb8836f0e241c8405791fa3eb4066948b00ae369c57b8e1b07ca0f747e18e1119da11ac0758c2312e225f402d865707363c1a02bc057291623f47d68573056a57cca4588fd01d625940bc897d10523e5c0db896f24a225d215ac24702c603ae17f80ea82c714ec4be40eb97820ad42d2405791fa3eb406681d3012e03ac02b92090bbe181430d824502c6179c2838719232a06f4b1245e7894203ac02b946b0b8603342b58ccd16a61bc41d69107037a16022efd46b2be1174e0f585b18a4a145a2d7c93b129516965eb8b448b1706f42c3452d83ba45e228ad1772252134c26b851508d214dc6d38c848a2b15642b581a3187a2a0a131d14f0a4a46bc71992470c320f7495494691ada2d34131450584f62d02273c0cd09ce040407f8d0889cf31d408593e104f6323217fc63f05fd13964d48487135512b620c866d129510c62188bf105021452218cbf11b020a1c6a84391819a303c567969f007646021c4c63d0b7a1a1a1abc46d08d6135c94743479d5a110461c430d804e141205dc0bb073d0ad61869661178102ee05d8e031aa61e6415a8da70b490ad63cd87930f3202ec7018d530b4a2a1c1bd8a890a7902ee05d82b4868b277488b8160856b192c7018d530b9a1882068c0a5143902ee1ba80bb1c06354c068828517dd03461ad8d6081770e7c6e88e031b8a0ad4068822b0f261e6c05d8ec31c0637446e282b501a208ac3c9879b017630fc13c8e5f1c06371415a8dd101a208ac3c9879b01762bbc5768da70a7902ee1a28375068a0dc405d8f250596394205dc34701760a1452c82cb14c50d1e1428a5a868b0cd414288aa866b30c41368c6a864f301c6df82851b1503467018dd101a10c36b30830c856b2d6c70185290a72)))) (q (q (ReplayFast.packedGroup 6 0x445cb1986990a1e006c0f5831b00163eb439480cd0ade470c2bf91af0a46052c0b8800d01fe0c14931861b207e4ecc34392b105360b2463b81310352341c1668cf08593047cadf40ffa22e58d41b2903521a2344407f926d2be105c628795792c661a6434e801b03d607541648171299d0c6e88b850f003607ac189c39913c10a3e4448384842f085c14780cd038a41e40f68964851f085c066888703da258a10bc7ab10f107de2878559019a1dcc0c1859d0f4a1bdc386909d10f620fc3ea896b22420e9497295e9071a0c4c0ea93c70932259c1ae816d0666458c10b8a7b03ed096632186dc845f0904184405d951e01746c682a680bb1274251955f093a096411785230e1214cc02e87a5248508be117805d05460c6c1ba828f15b908be9c08a8680bb2c7402e85350a6608bc1148fbf15ba0e3c1518df5051f09e4528422f893a128caaf805d051e5934117428f8a62148c24e81671f82017422685350a660d5414782a3071d0d5612c84df09c20d546e58a51093a059c7e08a81150a291c21783f313c901760e785350a6600e415284d508960c6c1c78fbf0122373402e444bad6e0a9218dc0cd26aa338212cc259047a3aec1524259847a1f6412c82a31bea2a1c5288259047a0a8c0f080072c2e164413c813915b9096624e84a32abe0962178c5330a4617343764259847a1f6429a85330942128c117873b06360a3c9b9422f8a6a14cc39d874682cf1bd4020816709ba134c41493ff048610420b3c6f5105213742698167048208fc20841678dea059c5ad82af004650c20b3c16708c60bc20b3c463045e059c3bf86f5093a27042e781cf0942137c38e90150896096487d8aeb16362be458986c50c3a1f82225c5310946148c0388cf70895118e0b3877f0dea12744e085cf039e14c4250852309a63f742318f030cd2302438e861710a243ec5758b1515f22c4c36387e088c71bd424e8fdd08c508be26e84d3045e08b420841678dea12744e0816716b60abc29885230046112a14cc97d05ee28920b3c49d0dea173c25081670eee1c7437a849d138214cc73741678dea01040b393ff0dea059c9d382431051059e14c873f0e0a148c3bb849d0dea27040e785310946112c24f8cf702ce20a214cc299274d1c1637a8b5b09ba134c14c86f5093a270426f875d0a6634b414d877d0e0a1d5451496a515491df641486f485331bd424e89c1039e14c4250852309a62d6c41482990c2e1c143348f771e1a0704554473fab5e1cfa14cc299053650c23aac1bd25be06fa39fc5350a661ddc39f849d0dea27042988523089614cc3bb85350ea91dde5ad86f48eab0a641c74747851e0e3a39fc29b071d1cee53f8a87051a2942384ca7f151a0cac53e47058a6a14cc25084a3071a0e3c1d2831a8deb1374269840b09ba134c378d5f308111bb63d28f7085e32c74583828315d9009e08282f1004d1bae14093a484f709ec11946e794da089a33ccac9159614f213dca5d04f6295a33ac73f1c3119ce003882c864b33940a083248cdb34fc235466796e209bc5c446618c6209ec3848b6a8caf364c513464195422a4c1448a9c827f128c09f88008c7f369c256886c8c6b35cc6cd826f1aa918866ab8c01050e367203dc84700f517f66aa8daf0512366a02ec4e109ba128c02e45f7974a17a62f482770512375a2f4ce7f04de384a2f3cb6904ee2dca2e9cc6304ea39fa2d2c7050b4916c62e4803d03c916b62d68c2d051a3a122d6c27704ea319a2d2cbd1179e09bc5ea45a38d0a18ec99d85c52c3d16163bb8df28a8718f42e486868a0b156424b917689ff09dc63544e797b232da0f1c1e103c600242d6441b88363782256c82d000e5742229cea918a630fa0cfc55102f24c945668783033d070e0bc81c325b5106e2bd92bd2599100e6f08dc12599030e3d180c30f410fe66d18dbf0512356a1f5c00b2d3d0f461da830125ed0e5e4e4916b0e561a8c4984389878642940a8912f0e16106c2d443858a86590a1a8d06b02be2c121a3d1211a2e41e2039d52f00e5063e23d818e822b120408a4027804e13fa108c21123590cf66e88022861b046c6b342b183a60ac217fc0cd0f4d0b3e60582ba843f0cf495b41d583aa1bbc2d441eb8eda410caf58a49138e1ca48b441c98aaa26420cfc47507d5052636a87da81ff1b5c94440fba66e31c2055c475077202ac08280ff10ee21a2062c0db0d2e067a061c76f164502ae1fc80fb08a500362938e748017002c719800d12f602ac1a8800d0016234c4be400d8156155c71988d3018603140a4800d124a15341d18899014205e4391904122ba283443884190fdd003646981490156030c062817912861c8c00682ce829302ac061929f018b234c062899902075a6c4f040c58b0a234c33540c39c66234c51480c30b0a15cc2d140c39c662c0c0dd899702ae19d406194e9141602ac4698909145102ae2c28e33018a02ac51540c58b0a234c51640ab80161614055897f160606eca82899a8157002c2c2897f0b0a38cc1cd96c1133605e488088f08017002c970401780ce27a2005c00b002e040c17691a511a616140558a0d145a2f4c4f940ab818a46bc005801702060bb48d28e33029224941cd80ab00ce169410f88de829316c44f840c5829246bc00580170206469471988d301ee033433a83010db6020c8a58bcd052a) (ReplayFast.packedGroup 6 0x41e40f683af03b2356c6fa8ce083db03dc1c980232aca0c0c1548291054605846ad8dbf1af6301c01480892c2a20c43f280b70ca202140f689988e8f1cfc066812311011cfe02a919120f20e7c01182a905220a8c3a38dbf1af6301c39f9615029620bc25288490f8636ac258c4b509624cb41f347478a164b8a39fc0cd0382338239dcf330d863cc2395cec3187e3acc72f871d80560224b0a842f28491c2e3ce8fca8e1316fc3c7470585022ce237ac283051a2cb2376c6ed0d8a20da376cf0b0d863a82374ca53152e0a0454e46c7938242fc7e046b585022a62334c0331b25188e66b8cdf0642335230bc50b2b55176e1cf8296875f34a40f6898484f32e1413c8b3483230e4c00983af0322185a2dac23d1be9166e124830688531ab479f43fb86061b921c4c50907120f0c30195c0830f04a44a4405980b21b840b0409d830e3d6429e809d11d10eae24e959286bf1e3458f8acb06ea2b7a104c0cd0cd208246f883750756008c1c9835f1ea610a467a83fa885310a480082ba8853166c2c983032a5e188a1afc209019a0d7c07a83fb8382240a1afc9691be20eac011835f1ca6240a1afc36f20f228bc0918334841303341d585ed0b7e40b438c874b1f8a1c5c363820907f6176c1fd835f0a590826252820916b207fc6f380231bf63bfc779813308523be2104c0cd07d2379c35a85b504111b1e33485bf1f8a0eac38c84a50e96529c92b902d24b240a41f481ff0d6a058401180cd0d52379c1fd88d12a5e016447d46b59bf646fc779466987561de42ea80cd0cd21d2c9108693837e0382334c3ab0ef237c42eac14106de51243de43ab875659e22dac301060607cc8e743ab8b7e008c6778fc50f3636ca1acc3ab06b10d7e066898106bd06464d0817903210ebe1d78a148b1b15c406681c1154e2a541968a9a8a67264c244898c8a5b033450e81ef14510efe334861686bf03344c9889706be55d21d7c0cd07260344299899686b305941ac433586ea4004167419b819a0e4c0cd89da855747e409c426b9a820c8468a40bf817e14b20a6c03d27fe290c0a641cdaca6009c19a8c6b039a0a0c6368c571ada0dc45ed82d118b1009e1428027007a351a013c28505023c6c5ad8f3305da02ec7a5826b1d1607a40f085c306ea3d0c77183211dfe0aac1158bc7004e39420e6d65305da0cd463586b90c5a0a0c62b80bb16b631bc62f85b5075e1a4c0ff86b503d2170c1ba8c69188617540e683210dd2312c43f858d04861c0442283bf16791ad601e8bee8d2737d45f7467d951e14f2128c2511a0119a6066839301d205e492791111439185e0668993132e4a6c4c84615838a25222f3c3f31e7514ce9278a1c8a0f2c7c577827f1595139602f869289c31dcc10ac37106ea0852255c64319f62ebc46e4433815a1544a9192b9077210ca00cc5590a1e033440680190e0e226a24fc4791b59116ea7e853c87231ec474742199ef21ef40fbc6371255058e02d896502c625dc8fb897e82c715cc0b1893900b624748b881f6842f25348a241f792fe25ec39184a512de085c4b8800b12f217bc0fb421792de25ec2b9801321aa2a0c4bc41f792ea15344bd867d09ed03161d180c480b70b044bf821712ea08641c8805b12f2052c347883903ee25ea02dc391042e0864066800b150645c46b1969f00b6532462f439185820e4210bc21708b625fa10bc96b0f5608642aa80cd014a05940c19121074a0214009839912fa085c38587731a36231c07d445ba02625aa10bc55d042e0864283877312d60e9422d449980665942231c6e52bc61b8222fc0391df511365d885e7051209bc5c5444b991203f460343a78d6a27ea1c2ce15050e31921aac72d0a1e1d7a19bc5251ae90cce272896686370a1c53642c9814a26c213dca41282d09465f782791a8d08ce10b897e83fb3874746827118d907ae2c381292d3d05ce04880ce82e309d46bd400d801a44720a9c0cd11b503fe13d823305020a1c559400da35e58d40f5850f0afe149c4e386a502e214949848523238603fc7bb915126ee05cc39480cd0ade445c0fe82510ea20d948f292290592490c612800d273e054a164d19f20ee272c12a4251a22e07ac287857f0a4e271c35281710a46470c07f8f7722a24ddc0b98729019a533cae3800d0592467c04889c5023609447c1875a859307ac287857f0a4e271c394875f0a463ddc0b9856f13824e7caf98f9702a704c423284ef02a6143c0a59685074203fc7bb915126ee0b244ca880b0e2634e2164d15124ca12ac5f98a1683d71de407f915102e207ac4e341738a1e3ddc07f817322a24dda0b9c0cd11b605c407f850f235e470c2bf81230a4a149c4e38173220607aa0b9c50f0afe149c82189c7235e3ddc00d80ff0e5248a418d82c902e608f41d38364859346bc287857f0a4e271c35282c882e703348e18129057e143c2bf85290a4a048c09591af1f3e4c24234814b09d6010c199830906ca0cdc0a5814502e50cce10d952e86371ca48d7850f1eee15fc29389c7238604a407f80cd299e1d7c3958fd70c4a54bc15f911719d64d8c4f0839b0caa34aa164c17101fe07ae84180ed0e3906be433845e82e3443c00d80cd0a1e03fc63e8f7726ee42cc0b8911706c905c639482450496182430a87792d0a41dc0d78c9081ff0c6cb1a80ff019a46bc0de87c081ff)) (q (ReplayFast.packedGroup 6 0xac0148147019a02dc670803102823fdc0a796eb094a36ec6d58dbf1ab608745fb40b7811241e480492b50cfd022601380a1006a008c0a382bb005600a40448249039a0db2044c029028e0154481407f804e0e4201ac147004e02844748b4b005600a419e81c704e201546ad402b8052051c050802700562d2c1268306805700a40a380a1004e008c15d824d00561b5c187402b804e028401181470576093401481db009600ac01a840500fd00ae01380a10046051c15d82070d66076c80f802b1d1637747468e251cf618b4b0082031cce592c680402b804602846978449281a008c06680b7082a0224319802a816f3cd416d8e44805716dc0158659115a22bc42487e516ba1f0c05b83e9092212944b94207804e0284011814705760934014830e83b7009c0508023028e0aec0ed92f9043e081c74682e71c49087e0138c9b19960b6c6494207804e0284011814705760934014830f0d66081c1708f3e840f18cc21682e11c3a16e47dc86ae83b7008c0138e8b1e920b84664402983b6051c050802700522d2c138812b1ab500a60ed8029028e028401380230576048466482e11e924fa416c8e5083cf008c15d41db8052051c05080271d16008c5a5812b0971071e0138ddd14763a3c6808141065a399c63d964f043e290a014c1470142009c32582cf11d2048418181db0052377464d8e830b72256c21686af0fce1f4455b8e8d27d2389410382031d12399c2e084050bb22ef2014c147004e028432588e9038e00a42168db4805302240a380270142192c474825d028e009c050864b11d2071c07b80b70052356a0edc147004e028432582cf024223a40e381db004e028432588e901ee1c746bd41db828e009c050864b059e39ec66082e105b23cd49f48e44839b3c4c3bb414783b6593401981cd03ce051c2c793f51465051e02a81db006607340f385ab10525214050964d0412008caf980f7052234bc0448023019a0a5c39d802b016e1f8c3f388490fa20ef41e084a5053a3d0c2f982c9028d0a7631986c30cb63d1a14bc0230142009c395429181425934af980330412008c0e688290dca112469789fc83b700cc0e688290142593410495f303b6009c72f8e8900463a2c36180a10dca11244fe41cdac9a009c11681cd1cbe38941668c9b1af6047c02a41db804e0284b2680330412008c745842d1d050736b26822d03b638b416c8ca905ae3aac0e68d8a8413364c04e41db858608b401382c7195e324c6b481cd819a06ac08f81c08167090c16f40af804e342c73290fc813b009c0e68ec3175230fa02ccd0f16aa04145f74027813a559406680af236202741b882a7052e0dd40578cef06d2445c1488d0f004e495c1308023019a448483c81c501ca1ac402c40af813a009c1b882a70e321274011829d019a12d425982ab0ae2076c0e280af06d24484072844908c102be04e802706e20a9c38c84b50556487492b8375052e0a440668209015e0d1c059834e815f02741b882a7052e08240138719095e12d424e84a500460a741488de7015e37eca2c81331de5076e0138371054e1c6425a82ab095e0dec0d9907909da0da40ed42ab813a009c1b882a70e3212941ba829700460a7406681bf0d2636fc6ad8c071b560db42178e5683b702740138371054e1c6424e925706ea0a5c148820903b623ec3c692bb1bce58341658e38817718343a895c72b71027604e8dd1004d0276013837d06f60dc46d3809d1b3e17340038ceb02723de42cf822b0e2e1c6c3cd8497158102766d3837d06f60dc41ba80bb00360e7c3cd82a7092e027404893650b2216642cf8ae5075630cc8c580cf1f46111409484b514ed02761b8839f054e1e6c6d3837d06f6323c6ef8ae502724d8c5488a8f01390436003875a8177009c6e8802701762d5c013810d06e20a9c5728cfe821b0e7c24e80bb0f321e6c28384e0812b093c040402786e20a9c04a8297004e34cc1554027812a0a5c76a84ad021a2d6c1c980271a1e0d9c182839f097a0efc6d48cf486cf025414b810d1ac6025414b839f021a028404a8297042b157c31f410d812a0df410a810d22664af45f742158bb60252086c095273e2fba04ac375019a37c41b3911712d208540118291021a0db41d790792242071407284b10d5a0252258c6e50dc22d3415843af819a06fc1f3421586ea2bd44a8837d073e052c24e855d04290d9e1ba83691be10cd63218612854f5a14115c90d019703340df80cb25c505fe06681bf19c203340df8d5b03fe142c25284b11b564edc1cf802302fe04cc6df83e7085e400460340cb8a16129406681bf0726032c15381ff010a08ac6ad84b11b564edc1cf8023026646fc6df8483085e217a115c0cd037e2df40a08d9102fe370c39f83211b1636641b1822b1ad20b2ca8f42a7819607b4a3095450eb2561c52141ed819a06fc153839f00462aac1d7850b093a0cd43c4869306ca0d9c0f686aa8f134ad40f68158866b03340df890307ce0d940f68334854f142c387855d276e4cb441483e6845f08bc1534019819a0d8c3c4929500311e2e26c92488f130d8c1aa4785a87a06f23c1d167072a0334698477d93323494516425984b20af23bbd5ad0eb11d762e2874a8eb7255c09c474b8c7a1a02229c1cd08a5174e46185d3051a09dc6154747a11a1e8239fc2412d5107b639f8747222e) (q (ReplayFast.packedGroup 6 0x61e0088f1a82ff00442ac947f0eda16740a388cd1ac65a7cae7415f8a86002c7f24159801a24942ef8de706d2052ca3d414f80224e520a3c0111aa6051c9ca414d8022128467e81d30c7a16a20a3c0111aa6391a09ec0110aba377c24b8ac1156904de0088e151e2209bc741413380223782082c011062a0c92070c01104090336008891a819700442bd40af802202bc65a40b78022070464a40af806234fc05783070dc102be0188d3f0dc2004401880911d4a34fc672824b0db5027600887a0812b0c5c1b4407f80220fe203dcd3f0dbd01be0088cb480ab004464a40358022559a018c011043500b60168e8b051a30c2016c27509fd00ae0088452804f055c51f401d8ea60db2008c011019a0e4c67a90130471004600880cb054e0e8488b819a8023033400883932a760212008c01103de0074ab28998803b009c00e80cd1301009e00895650a590046013839f006200b40088055006a01bc3cc8d8d005633a403f8df1065a0ddc1b78ac918321c2c1538dd30cea02d44ff406f802200b41cf8773004e23a46a9879f0aba052a02ac011005a009c02a80cd002201bc0df802d004e363425c406f802200c41cf8393029615745bc8cf480ab23a42da809c806b009c2ca8c4b1cce36342b2401180de01541cf803506ee1e743b980af003a00c4016806f002218ec03d8d590b920c14b0f407b80de00b401384b88023004409b406f806a0dbc1538377005a00c41cf8773003a009c00d807b0f3a1e6404a87d727f62d2c38591eb04121724853800700120864b0f931b00de064204ac39f00f61e6401a836f054e00c400e80952cf202dc182836c816f0e7c03d801d006200d43b9879d06ee02bc31d812306de0a9cb0f8d89293228bc1df409582460dbc0668d59060a362451781be80f700d41b782a7005a00c41cf801d004e23a404e8b5b024634bc03d84bd012a078c88b91210321025601388e9013a08f440d859480f751e46cf879b1a6e2e5411e8229089e4d1a01ac02d00620e7c3b9801d00f600d40138250806b03343ce8799161a360c01a8d930b920c1411e8dcb024617ecb0f84990c7611ac17e809480f700b41cf877300aa1e743cc8b0d1b0600d411e862280ab009c4a4402d803a00b402a807b016e04a467040b79a1e09b46a3407b80aa009c680405580623532016c031019a00b47ef8571037e2aaa016c39f257a00740138b0d06de34d4670811b025200b2018c39f0ee6157c02a8031257a10ec03d8b0d06ee02be548867c80f70154018839f0f324af400e80c10ee61354800944315ea401a018c01d00aa0e7c3b980272266380c0c3803080ab00741cf807b016e009c02a88e90ce202ba05bc55f0ee6006c851803f2bde32e2057c39f004e23a43cc802b0ee6007405794e10baa0eba057c02702c21ab435e81fc80f701541cf802711d21e6403f867119d200ac2af877300220334b338b0d06ee0dbc33e82a7083210dc6a18331081a092c1b64055873e2d6c02a807b0f32112203dc01d016e0e7c2af8715047a2d6c3b9873f0f3e19dc3328d8d097a02bc1b7807a816f538404f40af819a06fc311409584d63be203dc01d0036184c04f819080ab02746c68035804e205a00ec0550039008e2f08738803b00740088027180e35ec5b2807b01f204146448d8b006a12e46ad80231b7e5854417881f2c923d44aa9901f1b7500d600e8c0700222d9403d81051b1600d4151407b858208ca01ac0271292363467040298ee644ca00ec0cd038a338406681c5002247e40a590011d4a3d3c25282a9055e1094a878d5b07ce04cc25a8daa80230044014801d00f600d480080e080f700a403d82a91a1e009c680801d002233bc1b782c51a6901ee00e8029002201ec0188127073e305cb4f835f0ee6385c1328a8e80f70074014807b024e049404a407b803a00a400880af073e01ec3cc858c815f0074008833d2cf101ee1cf8795053d00760148011004e0abcb2692bd003a00a415795f3004e01ec05b80af04da3a2205bc029257a59341578e030022343c05b8d6080f700a415792bd2c9a380c03d83211a8e3b8c05bc39f06f207d2057c029055e4af4b268e0300f60c846e085910b1e009c00d826d0d863404731839f06f25584aed89cd02c100a60088029004e30c462580af2c9a00ccaf98c3f0586308411694850eb207ca057c0290022312c60c831f17de48e4621407b804e3a3c7a5826d1d8d00c60138d0b015e35da008c03100f600440928ce0812b009c044cd7b1ab6099c6c5407b80aa00446704031805200445f7402b804e0222008c011005601ec1b6402b80220da401a802b1ffe04f40a5803102be229c08c862f068651f46b54035824a0152015c01106da08dc01390ab1ca61be2008c02b15b200c401a80111ffe48740a5822b027a142c394875709de100404a4011805200ac03d83650e5a48e4a2d8c192be6088c008814c80f7009c1248243011100ae612807b005502265a581e680f7052c11582a7075205fa015c7530e9a309456c8031004e0d9401a81a9005601ec0958e53024a2d2c0ac8359045500ae56c875300521d3461280310056301c08c8fff0296057c0f640358ade08aa015caab00f500a601380a1006a008c0a382bb005609240148d7f019a00a40e28ce0805700a40a3802b00aa0382015c029019a071404480350046) (ReplayFast.packedGroup 6 0x365c04c86930e6e03ea309c49f1316184c4f9917d13a5184e130800d0a3627c20bfc5590c261b0c846817e8c13274c88b8a36893f127c4f58261032e5b3a24fc0d50a9a13e48f9907f10261fdc85b832b22bd09864e9911713ea27b413091f713150cce182817c81630c0c1da80b10dc10b4e3b98c7285931dcc25d93b7007e1c3c2ae872d1b2e185c357860905a505f60be82c9130a26c48b283a30e7d05f639f87ab0ae6127c0be9171066626a44b3874d001646bc4d58433135d1d360be83330106259c8a589b3061e0bdc5cc43339352259c2498333001626ca3a3c30f05ee1ab475b449f8a7626da0bec17d13561d1c2ac849f130a05e43a689b322e215fc4d491af09e226bc1dc88b9016a2a0a3a6c7470e9a45444da474d8e7e127c7398984893f45d43a3417d8e8e156400589b322a226d43a6898521de06ecafc89ad135218a40be849e8e9b1cfc3a39151136a1c8c005931f13651d1e39f87470e9a470c4d789b7136a201cb4d8de725ad1d363a389af136e06ec43989848e8f1554344873f136e1d940dd898502f2055c8a78f6f13691cfe4dc9117134d1a763d48098863f0d0c18f83f107f113562f984d507ea198437346598c6a19643ab40b3abe602cc3e6469987320e746f680ad17d1101620281f507e20aa21d3cd230656352a189c1c5052108b61d3848b16c5004600691172c6a0044189871680231ca4aec86990d3a4864b1a800d003657ac74d862d037e0044591822d06fe2c0239dcc2704b22eba2adc0a513f51486094852080ff04a403f42158eba4e8c3a5410d821a053a0c0c18106bd043614b810d0ab618fa086c297042a04346cf4335a9aa0ea419a8222831b05e48f98811209217fc8f1818c8e7329441438a788e5f0864135427f8abe082613f820906e11c2e3b992b10e165a7a2c8c5912c3109fe022822704120d7a135c72f04d609fc0f1426b84d652e2397c1ef04d63b0a395d69f00611c766b8802a8e3705e4820401180221d1a374c0110dd11bb600886ec84b3004412c40bf802202fa38bc01129dd0bc600882f08b4b00442d24631802218c2330c0110cc103fe00880fe87db00441f6471580224df22e9c0110ba5116e008845a8c43004431045fd802217f20f8c01103e110c600884308c83004432043c780220f1a226c01108990a56008829489cf0044273465d8022197212bc01104ad161600885848bef00442fb45a38022168a201c0110805030e00880c28e17004489546f9802239b2373c01111c106c600881b08d8700446ca46bb802236922b0c0110ac11ac6008872e8d5f004469046a780221a9a355c0110d750ece00883b28d27004468d4683802232aa33fc011159d0c66008831885a70044169417b802205ea007c011001d02c600880b08cfb004466e467780221ee2110c011044108ee008823a8ceb00445af4665802222122c1c0110b0503ee00880fa8cb70044966465980223a6231ac0111ced18ce00886828c5f0044a66462d80222fd2311c0111a05184e008947e857b004415e460d802232022f9c0111bc5176e00894c68bab0044b2f45b980223c622dac0112bd116ae008919e8b3f00445354599802255ba2c7c011266d163600894128af70044a644565802251da2a1c011282914b60088ada8a43004454f44ff80221482270c01126cd13560089390897b004460944b980224ca215bc011056d12d600891068967004447944b18022306a257c0111b9112960088aba88c3004453044538022297a227c01118a110b60088e3c885700443d1441b8022313220ac011196110160088f088803004473443f980223a7a1f3c0111c750f0600887a4877f004478743bd80223a9a1d7c01117650eae0088f14873f004462a439380223c721c8c0111b410e3e0088ab8871b0044702438b802237521c3c0111bf90afe00882be86fb00445b6437b802241da1bcc01119f10dde0088ad686eb004457e437180222c2a1b7c0111a610d9e0088d2686bf0044583435980220e321a7c01107150d1e0088f0a86870044750433d8022313a196c01116650c960088bfa864300445bd431f80222e4a18ac01119150bf60088bd485bf00441c742d780220e1a167c0111cd50b360088d6e8597004471042c3802239c2160c01117010aee0088b46855f004464142ab8022315a154c0111e210a9e0088f1685470044776429f802232ea14ec0111e090a161408285030d09fe13f8186852f004420d42918022368a136c6f5173909ae1418ae6805b004401687b484cb3a0c13a8c6484c302944f6425d837e12e2128c129006908de00885790ce232d2099c0111b35011600881330af232d49c68de10ce204a49708395008904ce00881330af232d433884588467004431a4133826615e2116c0110ee900060088000808b00440228000845700449c642238022330a022c1270256011210fc0110ee6060c49b421d802241ea10dc0110ea21e8210cc0111fe10826008938d105a026c6d3855f0ee619e41438a6f0dcd081e102820707e22e3c1348ba0840f3acc1348e7a840b3ae41348e8282c70b040b142038022114c99a857a83eb00445da41ef80223aa20f6c01117662eb4599862d1651079e0088e3e83c7004470441db802209840c88c80839b50648ac41c780763bea0d4cda7248d066e1f8842b27864cfa0c8c5bf03a9))))) (q (q (q (ReplayFast.packedGroup 6 0x194a008c3b506060af42d5809d003602c4386801109fe083c30d83d103ba1cec12c862d006e178c070836305e213bc8d48db304be12d455e83ac841f0ed418182bd00360274386870702fa0c8c107860119f5083e12c86dd041e17943164323876a0af42d5809d0e1a1c1c00d84ff01c2086c1b282f10dba36cc255833b068212d2186c1c502962f7217fc891277d0be60528a208283366414881410652356a0a0c2910036338490e91f9007a007c0a0831d1b2109861308d9906520cac6ad8dc32a8a3382130c17d06ca09846ad83231b2233840a083392d2a554a130cce106ca0db4396814b2a8a51845214225841e05f20e0c4d5081a02620d7c5250a6e0f02089cdbb1b6a0fbc6d540d18e6a059484340518132124c02840ab815625ec08989970a9203420ccc9a302f906360bc8547097e066426184cd254a15da089c11313862a8c5158a0b018b05e406d80c5190e410428c8815099606ba089c0ab12f6044c17c818d0382265c0bc85690552089413089ff102217fc213909d0ec61e0437b859d1451098696d89df0746445c51542258aae10649708f7709ae11a4069811b23e6111cb6f88108227287417c81c1132e13cc112811304c202648ed89fe844b07044cb818d05f22874511928111122e3411242f9924a07044cb818d138628ac1d19647235e28720c6c9c303190bb63bc8c2e831b0bb40c680990382265c055897b127a28ac1d182f913fe002c5118b8d10fa21c43b18c2f124a1bec1f8906285f307044cb8a2b07460bb40c68099235e24941a992da85db063404c8a1d090613ec24789ff144609860e0899702f2144c4448b9f13be098406990eb2a1228aa130c4192b1e535c3458907145506360e089970226288c0c68a1d091227fc0d8c1b11f0106360e08997235e24942a690f10a4a155c88189ff01a613e40c641db8ace381a0e0c0ab12f643bc0684113822628748b88fad145210d45154113822654fc0d8c0d30fe9044e8fb8a2a815724f40558a1d01a2265c0bc8113036212542458491144627fc04c88931456338cb368a29173e0e244448f5f124906c605580d101ee07046da4113941602ac0688997143a11fc4768224815703dc0558a23133e076c0d88a0b01b21a441fe89ff138628ac356854f0fd222cc08a811321861b3402f80a10bda192c13088d5013109862ab850d08223314412869c844b270c51541b183b606c48d2805181ee026402895bc836327fc05681db01ee06c20efc3dd0a1a3dec7be903b0a62107c35485e10bb2327cb1d85672d8d076e0558a23091a124c4ff819fa34a0262055c0ab01ee002c4ff81db132e05e46f58a29033e11d40ef8a0a833f076c07b80ab132e37ac51480d502f2002c4ff819f03bf3eb4515966d102241241cc84b6833f03dc50580f114e6067a0edc9df001627fc05680f703b608940d841db8ae6070c8b8853b1451070e02d90f10a4e3fca055c1c30156282a0e1c0f7038627fc00590bf14460264028849321b1070e0568689124a2fe44c38098815703dc05589ff001642fc511899f11820262055c689124a15341fe8a23130e026405a80ab114a28aa0d8d1af02ff3194abd8d4281af1dcc1e040b5a35e016c06b81bd001a016c04c89251152002c0bc817f29060ee423784f51172062c05a830282ff3eb488b89d681af3eb4005800d00b6026406b91290b0e249426c90ff0a4e1eec3de868b074205fc0d889f7038628320d8c00b001a06c409689fe8363161c26c90ff0a4e1eec345968882ff265c4c6898f133a129a06bcfad0016003402d809901ae23e44cb898d05f2263c4c8817f23ba266206bc1631f5a002c04c80d713ee28140568bf881af058c00596e3001a026406b8a15036227fa06bc09901ae058a0d8c0ad2afe0ee442c94fa826b11e41ed85ef0a021c7c3ff869110ca218442988b307ee1b241db864b1e01042e18186e080b7016c88b80a513c224bc4ed405b84c2029417f805b244103ce03384930bde0bdc36788bb116a40c442b88830bad016e39a800d13be13b41d491ef0e6a034c02d800d013203cc0be916306d6379c04182f317221fec1878fad13ad03ce1d4858f066a06c40ef87350e66016c006809905da03cc1b492ba81e7026402d82ed0752163c19a81b103be53542768f6323de1ccc26f800d0446060c3bc81db0c224d0ca7380f3026a16aca1c967d061a249414a86fd1a1e042c7a042ed83621ccc26c800d04460bb418091af1eee249437e85530926127c0ed8f408aa735f44fe449f892652d217fd2210e6a276a169c06902f90986b1a94af2db20984a7283a90b1e24040d88335023619bc5a684630b5509861d4858f1ef252bc19a80e501d9083637b82fe8133098404c896f05a608344c542d3893e279c16989f3032e154c4f586090385154e8d78260838715a42a992db118a070c40887812c39127e24f898b02ae098400589ef05a627cc95789f5093e262c16989f304c20034a8289f0893f02644b796c104c10b4e13082d3235e27aa169c2610ee6167437b909d10e22e7c169898b0c124b6a169c09912de0984106d69b13a5026610682610c26143c04c849f131603dc2ac89d302962a3c169461393e2184c4fa87230132482c4f540998132083630982610ae6083204cc49f1316274c0b282610aaa184c07b857300261dcc0c19121074a) (ReplayFast.packedGroup 6 0x2c04ac039269d00f600e803d0dc1015e01c80ce808702ac7d6877d23fa249201ec12321fd00be318866106fa099c160401d803a1b4c0118357005e06ac8d78fad007a010c1da87730ab245dc6ed84d708ce14e409c8598808700743698023005e3eb41ab81ab007a46bc38c83ad12d2010c00d85bd0db2015c3028403164d015e00e86d3004600bc7d68357035600f48d78719075a25a4b4b85bd0db2515c1b681f3155a02ac0be877d0dfe082a021c01b0da616f431e801506fe0a6c2d48df10c0a0db201ec02f003a1b4c011835703563eb41d691af229e454429285270a52119c2c684eb0e5a143c300861b0ad61e0c05d8969164d00be00d9167005e00f400e86d30a4a119c1f293b50ab214a4291800b2d2e46bca7f83570b7a16d425c868725620c4c04b8043063100f600e86d30a4a119c1f2855900465a5c1ab91af023e015c8ff8247049e00f4b3c4057803a1b4c1ab8023023e5a5c041403d8c36093c1238fb319dd00be00e86d300465a5c1ab85bd0afe135c904802f0096047c041840723fe1814123967903aa33ba017c01d0da615fc26b84670a7214dc90484d3229e002cb4b91af29fe0d5c2de858f06b20d3c95882f106263ecc082802f21de098a017c51704aa2afa00ec01d0daa0d5c9e38023024649c425c857f0a2e135c0d184670a6e0d62011c58721fe135c968401d805e1b8c011801d0a4a00f405993c922b2299419f825a807b00742ac85290a4e148c01780570dc61a7c31b94690132002c8d794ff0dce172418987c50b5246bc7d6800b027212cc87795610d32058a00ec02f00ae008c371863728d2026400591af29fe1b9c7d6857f09a6135c01e859302260c4c0af8517075a1dec04a831712d204e4a598539030a00742348abf072a07720afc11321fe008c017800b21de06ac0b180eb2d3e0aca04ac6e30afe135c87f80571f5a1dec04a8517027214e40c28469157e0d2c9ea865b03b902563bd8fad001643bc0d581a502c602540754113805e002ca3491af29fe1b8c2bf84d700ae00f426990ff004615ac059811325620e041c1910b026208ea089cfad00160adc1a584690a6e14e404ac139224243bc0e6405783a2073c059403d8d3e18dc02b40238dc61a7c31b800b005e51a48d794ff004600f42bf84d70b1e015e59385a91c4e17240e0403d8ab214a429380230dc61a7c2c684b9164e057c0894023805e51a437186370b26128401e8023097212d4958805706260c5c09881950165008e294852709423eb42b580951f9e06e40d9857d09de1c9c3988023069d06e626d81a70b0d02562948525037100f6371863721fe15fc26b84db007a025498e8468812b169c2c9800b0a56068c4a54073890e10ca01ec57f09ae453c87f84a10b4e164c005802f28d246bca7f86e30d3e15ac28b8919040614e40c28469157e046c12c82b705ae00f418b8095102e0654039822484b312842c98637062609568b380428407442c1ac92b1026104e616f8359062e0eb2059c84304aa05f203ec119024a021a017c07d040600bc005866f07d604942c380cf09ae506a03ec00b016604e433791af255201f404183010477098c15b407d827219bc00591af25524dbc1da80b3234600cc8d78163001601f491191950d3208ea09cc00b02720c2c8d180330dc618dc12c8686861704e4005831b0daa18dc15b80ff061504e62e4813906370d5c37193c7045504e62e48112802b18f409c8ddb000e005499040b381661724337811306ae048437141138daa0862059c64b0226468c01982590dc61a2c87780b284b31be41da40b3a35e017c7d682590a1e02ca189c00b05360c2e1788686822746bc00592a9013243bc9b7805f0c963eb4089811f02560d5c0fd83b3056e1a2c31b85a909420bc43438259184e143c3af835b0efa0c2c28189ba86172634907899085e315ac1da8559044d096649280ab04b2266c12f899884b30964130c3a30df5097e39186fd0a961d943c3890e84b328b40ab91b48227044c04c4203840604640928587061643fa101d1af00164aa4b3e4091a35e002c37286db012217449548203057e049cb4f83011a25080e10180af0602020a101c303060a58fc6754091a35e002c83989871f06047c51c8263057d01c60388035012200aa063cd3f06f5024601a809106f634fc3704091806a080c3704035806a096401d808f0122031c69d409184b200ec038807f012109660388825006905c60b88c06818f0c140634035806a01c6038800b16b6086418283950625076667386eb0cf903862f59004806b2d6c01a803080e334ec038817c80f700c421e88010cf20c6c1af4071872a07640f14035887e110403880e12b2e01ec69d82590252191401a420f89d6450203dc0e108820c1410785cf0b8201ec1bd42598c8a0dea107c44101c201c418286e50c0a257406540e196b6110401d867f088200ec048cfa300dd01c62208439007610fc24b80e109ba128c24e825907da0f1c10781d3012202bc183801f246e01c4929420f81c2083c12cc49d02ce3f02107c44107da04a432040e1888210e421f91190a7a2d6c283852116b615c407880e1119e29d41448a7081c32d6c283803b094a3e8c29640b180d6026201bc5110c321dda008c011006e2a0c0e28261062500de1da861b06021b92008c3b5013a0c0c2d5801124c6)) (q (ReplayFast.packedGroup 6 0x10e8b289810742469c055403d82a631f42e290e903ee1342019c979090e27f2011d453004603f40848ca8804723d4663401d818a2662004c00b1f5a007400480230066058c01e83030b56046403e81250d16470c89480ab008611a429280e2808702ac34490ef07ba02643e7812d131a266c4c8899d01be43e201ec03302c600740048023007a002c7698da70b56386c09581b6807b0dec09382be806700cc04c80f70046002400e800b235e00f49c492f10b56010c36b969680870074004800b004646bc01980990a1a0f7420492a90b96024201ec033013214341ee80f70046002400e800b0c3a01dc20492a90b9602bc01e403387d203dc01180830012007400580332cfa0c042d5403d860205ea019c009003a0fac018402380a6026401991af0046002400e8fad0016013c26b84f10a1e389c02b80ab124a2a0c2d580a1010e17b401e816321de02040348999140237b4a90403d924a02ac01e80690085021e02784d700ae02fa034c34900d10206501899b07725482034c6fd0e4613da027c04f0046098c3c18302809f008c034857f0a52098c00e86e5004600cc00485ab1a7e1a6c1f284eb0d3e074c05c916721da051402781912cf101a6004801d00ae16ac034857f0b0e14944e7406984c6008a02bc0330046389c181826280a700cc8d78009003a002c1ee850d1f2e51447d0803b0b5500ce011803304c5010e0398a00807b01cc5014033803a00cc292846b16ce00cc29292470132156429f90ef235e00747d6800b238602ac09687cf131a266c0e48713133a47b4391887524c2235c2f68e2b1ac900ce00e8023001200cc6d3810a8067119c23584d70b02048c08d85aa804746bc004801d057e002c011923b00760f743264023801200741bd82bf001600cc01181af0ab245dc89484d70252119cb4f86d7016100ce0198f970132002400e82bf06f6002c3bf803d0bee1134b4f81eb07ea0c142878bcd0b0900f60198f970132002400e837b057e002c181830102c650640be8069007a453c29293b503f2010c36b85bf0ea20d5c19b81d51ace33ba021c77f0dce075c243839c807b05f43bf809901562f345e240339f2e0264004801d06f60274011829500660c0c18082d302c500ce004801d057e0dec05785f7023a04a41fa83f1010e1b5c02940239f2e002400e82bf06f6002c01182510605008eb4f83010569002600e800b007a15642aa89c100ae025404c80330012058c011804301020c040be8069012e0a5415a4097807a155402185590a52149c92182de81030c1c12081048087002413140238012015c00e82630579002601e85550ab20074877800924c6010a004c03d0a4a4c248778033012a026402b8523039e00742b5817d00460af437286e108c604c42e182b108ca143c57d84ef2be25184004816900d60d744b4875116a1008e01e817d0a4a43bc01980950132015c00585551382156400e8fad0606008c2be812308d611a436b84e90dce04146758007181a02ac492839b145a20244cc4023860600cc04a809900ae002c01e855513820074011812f0dae28c40824033807a1494040846907ca00ca040c04b006700cc04a801d0102091c11f86e4812b002c01e855513820f7428686f11f2d015e005803d0aaa27042928057220628e47cb4057801600f429285591f5a026402b8a3908d61a2c04a90ef024a470c055812d131a266c4cc885d039102560058057003a5a7c68982a501b9015e01e85591f5a15cc02b90ef012a046c8e180ab025a14ec4cc409580ae00f4005939f0a4a11a426b809503d60c0a04ac03d0a4a11ac34d90ef276a14a429381cf003a3eb404a86e480af002c9cf80392d3e0324152808d00ad02562e180ba80af00f4292846909d213ac26b81630cba15542ac8523003a4d8c37280570c36196202bc5c30ad64afc1228719074d00f60058097007a025402b80b3039e007404e8c850b9a2f22059c03d00ae025c00e80eb057a0c0487f90f124e2162c2ed80b281d700f413140b1a29e02ac180817d21fe43c4058858b178a026201ec057007a00741fd40e3a1de1a24315812d013226344cd899910ba264206fd05f23f5015e04b800b01d6037c02b80eb012e00f400e80e3060a04840918d3b28d2160404c84d7020a48246a240eb803a00f404b800b08be03ac36d41058dce174c2d683ef07ea09e45dd40eb81c628c401640e38dbe35b415e4097807a0074372803d229e43c404c809706060c040b180ab02fa17d403485172242020c1b58de7174d025e01e800b21e23f0c04c8097060e08fc1ca86e6812f025c00590f11f86026401e914f003a0c140f0800700661b9c055817d0bea16b46758da708d5025e04b805d001615ac01c87fd0549025e29b8096817f0074372403da29e002c878803d012e108405f816301c6091c120817701d5038e2e186272bc6177423640bf807a025c20f85390a6e002c87885c3229e073c7d690ef03f6189c182824702624e7c05dc1390b51025e8aa8468807b43c42e1914f039e0074005803d0d361b5caf1852b21fe025c071811b057a35b405f85ae812f00f487f800b0d3e1a6c2e1856b0a56073c0de81a312b100f604b803d04c5025e04b803d21e2170c8a7801d057a09048d790ff0c4e4ed42c581af179a02ce0b18099003a002c0be91631da20a545004097807a) (q (ReplayFast.packedGroup 6 0x12940178031012e01c46fb4049805e025c0248047004a369c31e8031005e37dcafd8dd2809300c40128087009207d4047802d0b4a09c401784010b7630440cd84bc811f011c01293c7009200c4016845902465752024c02500920bf4018845902460c92036c175008a3c7a024c1f5005e106c0238031004a025c19e83f1013216f4069845308c20c2415c861f09620524173839e808f00c40fa802f005a30440128187015e025c49091b707e221343ee80b10092023c2738047010e01b2024d01f0612116425881ff01ee012403640b1830e46dc42687dd07e20a2c08380b109ce407c18484af03fe552a058c5b7010e066a057c41b05160e1a018c02d0062022e01780af004900b60178025005a022c057c6d9012d024e0178096811700bc04b802d045e0092043c1ff061100b60178097005a021c01285c304820c1ca9981e707260b9c06e829e810f00940178ac7012d01c60828226805f022c0128071060e00bc049803103fe08a411e8086812700940388458811f040408382fc811701c4012808b006a1162045c0712d3d021e07582a280e300bc0128071006a0c1469d8087007605cc0374087804a01c41828d3b005e00c2038c02f004a0d14038803b02520004344808701161704a2784391221022e0c385b9293e17dc360858480e300bc018802f030e01c432a8001234a5a047e0407196b600bc0388153000101c601782bf068a3ba40c389210d6e0e7c145838c805f2d6c2e3808b0126587c04780cf00e200bc1a280af007e0f2425d80990ece02ac2f78748815f022c049808f020a02c49334093811e033c03885c7079a07a4022408f811e033c038808b005e171c01286851dee52c42cb8f1f0d020f0c1e686390132031c8b6810b01fe024c31280af097a04fc07e91af066103f655f846a8127009408580fd045208f40008093077e0fd41d54093868a1a24091958f012602ac00686bc812717bc04986828217042c01240c780e2022c34283cd0b8e3c7c067802f004a031c085c257075e079412086ab0689031e038808b0d0a0f0c04c83cd0b8e3bdc067802f004a042c31280c6821707a407e40ff813234ec2c880fd897a0fd43a440cf80e2171c012808b279e0f0c21b874b020a4f1c24e82270ad615bc113869506620dd2038c08b005e171c0388fc107aa0f3c003803f105a031e04c8025097a011412b83f51e3e1d240fe90db018e033c16582710961033e16d8378818f0e2c16d84ae815f11841bb8271094901c60458071087a02c2047c08b011d024e173842c811f1164012407180e2022e0178025006a1b64a15808b01fe2704115408b8db2001415382ab06e20aa40fa83f5020e02640b1878b0a120c141078410805f00942208c7f005e01c436c895e80e31a1408280b0805f3f7424e8c7f088200ec2e3802509c60f841ef83ff07ba00bc3428d87020a24d43fe402f8f6e00140fc829f055207d4182810102c500960128071005e00ec2208c7f0b8e3f742848d05019e0a840478093015e022c27183df07fe037c6ef80fc815f1a1452789350279022e0128071005e1104b4f8c7f1fba1424a6d895f1ae20862017c08b005e0002046cd0d13f611cc503402f811601c4012808d012e16f405786850e96110c0178076815f02340458071004a02bc52780bba5620112057d15100e2022c082809721e2539a046c02500e23eac0458345012e023430585d9013202bc18f408d812e022c038808d0a1a143ca73408d80e2022c7bb91770d0900be18f802f0be6042c1f88267070d022e04581190049022e038802502c619740468e01043101c6038816305de07ba038c187004a01c41a280bb0dda022c0634071804a044c0388119880a1cbc04c8097237635c2089c02501971cbc9cf80ca821710041f882ce804b009401541099ada06a2082c559000103f685e868681bf149c31c89350325009632d8201004902c68788000815f0aa435f8392804b08840b14005804a001404c82a703ea0fd41544025854e07d410981e6800b0fa404b86b3000a03dc18183051a760a9c0f181f5004a079a002c005060e058c15381f503ce0aa408382ab054a02c40f18589030d001604b86b3060200d400280991f8602bc003803b01be20b438a40df830e24842b0863307ea037a057cfc324ce47240574005812e0c0401a816301d603f40e3867524e200149ab8509079203c4b0187ad034e22fc08286d50ba9041615f823d0b2900160828005000e03bc00481c4820b2704ab68fdb0b9602ba07fc6732ad903f60b181f50552040414f40eb81920ccc0b182a703ea079c1548101020e012414f82ab011a0844415884124f60dbc0c38ea5055900962d980251869038e19083af05ce0aea06fc1ed06f9032606481e681bb048c14840c98dae0e4c173829f052249c4172829c817f502c9c9821e817702ec36286b7077902ee1a186b9077d02e6096898c81670abc17082cc81630c1c1564097881a1b9c04c4095a386261c3144091868a02640938121025654bc124824d0c4209744df81f10bde369c19880ab08d21a5439484d7072e0852043c6890d8d020e1f9809881030adc13e80ff044d01f63a0864b041901de878809880af35e44fd8971092a27f2029c86108e2036ca98950b24b61152027c05b0752013c76689da809f163c1a28573044653943df8da90c1d) (ReplayFast.packedGroup 6 0x2f02047d2b101070aa479e856505124e7c70a402182520082031cc6500c61cbc033c0390df1018e2af969f0aba012409380631fba103483485bd279e04da031d69f024e04a4031840d20d217f2031d69f024e00044e0803b02e617a2026cc3718ba0a0c20d403798b62cdc630840d0105004e1a2848f0ae6065c0df8133068a000c2478545261e223c45b839b0fea4594a9782e90331004600180992a6a5442001c5df145a000c50f867b23ee2662001c037144a00445008003141a004c025c3fd02c5004e01b85df0006289450686ad002228042398a2d0d1a36c406281bb1331000e00196970006004401b80930a1e177c4a192e9002640ec7bd85250a6214dc29c841f16c21aa4b318607200a0134b1d90bb0bf224fc00f83ad02860d3a009c5df006e3fa4974800307ba00445008a250126143c2b58a2d1286004cb1d9469093a155434481db023e012c0b1938327f22d844cc80e71999004e01b80112776000c1ee856b0126177c51689430c3e181c158878f13c2004c31586890a46285c7b0816513320e8c04740138022280401b8a250bbe28b4009899927f2058c091801d82360af2009c1ab03460d62008c003006e024c287856b0bbe250c2ab92e1003a266400995831f024ba40d181a716c200442518cf3078a3ef461191808027004c0b180030aae00dc51280930a1e177c5168a0d0d1a120417b80d90d5a1d1caff8cc50c3e1eb445980ef262220d4366401d832e4b840de80138006177c97080930a1e007450695831f02046c08f906f184653a2001c037144a177c5168943012e283400990ef1332000c2ab841907464b6c0308819142e23ac8388c2e80c3153496d8899102202844e84003812e283400990ef1332019c96d8813216e204442d80990a06055c50087f902f200dc51285730bbe28b44a2894110fa4c7c28c876b0ed21c941dd889d010a15d40b7831d1132018c030813b014e000a033c097141a004c87789990bbe0e8c516401382c6026405785df145a00dc51289e10926024c2878573171a26640b283a503064484009808501a6019c26287eb0fda1fcc2ff90b7117a4a9c0b690c302fa0d6c19585ed2de21f7c84e831101f61c4450b40af806e28940b182f70bbe28b434780990926025c50687e911661b3432580af00ce045a057c0a1015a53a45004097813200dc51285df145a11e404b816301b257fc3f480670229025e01b8a25003a28044f0969b227e266200ec037144a177c516868d01260f5c00e40378126177c5168009001628345008037015e058c6c78097133102be0058a01013211bc02491af0316285a01bc009141a024c65e91af06b6285c0578999221a278437b926f006d02be8d7800b140236e40b180ad08ea05fa04bc00b140236e40b18475015a0364a49886310d6216c3f99675076e025cb498098812f043cad440938bbe28b405587230126287c04b816100122834057871b133102be0498a1f0206177c5168093143e025c0b08009141a002c5008163016211d488d80af100502c60498a1f0bbe025c0b0800b14020024506841702c611d451680ab0e46147490140af90c2524a04bc5df145a1acc04b829902c6024c50f80ab015e28340588a01091a02b405b8099017f143417d40b78d1e4f7445d80b38fe22412058c163234a0142057c8a50fa6067c50040978bbe1acc0498a1f015628b43478e73133206ec87795428127177c51680ab0e4602942a3899926b605e44448093173e0e8c5c6966d0e8a05840b180491d55024e8408b9f0bbe28b4052899902f20e843d9819d0d162b8416a80d301aa2e340b1816100923df4ac780991402120c75c408f82f2203c40885ff0df653dc831406f8da253a2012d5391419004627790871f3900160088025000a086c3724005802201bc01280050126498c0478634812707140a0401180de0044002870f00920a4c15280452726455c05f8ce080df0094002870f012601240378773043a025a037ce030e1601ba049c72f1c0600aa012c3b5004a024c01280050ce20ed43878049012f358c1864025800a006c32f870d175e1c1c5918671076a4af49588219009217ec0b18137004a421413d402580920c1c0b182310b36009413d4005813a0ed433880972d3e025c04e83b5015e0c1c94586d9049208c41ca8004815f02741da809381261cba04bc09d076a01243978095a57a024e256865a811f012404e87070e1a582467d408b868a04b42994087830602da03fcbbf1e5501c61fa83ef177609dc5c2406d94ce0a1c2d0404986060124000812b052101261ca8302808f0e5400040318a824782017cead07e63ad2016c1311bb6196a012c60701c100060178025005a00048348096800300940168001293e024c36b80310b0604a401280010dae1162018c5bd00d900060178097004a0004183823501921162000c02d004a0004045807e800300940168129023a000411a80e300620094016812900024ac411a811d005e011c024841505ce0f9a024c18702520474099886f055d011e0128049005900c601680250062022c0238459009304a41c840478062022c0128459005a009408e81290165000604a80008063078c0c38273058500b6016808f00920c54038838b00620b642574031805a00bc0248047012e16f41c784a500620ae40124071808e18f40168049071e)))) (q (q (ReplayFast.packedGroup 6 0x3414284801d01be1ff200fc015004204940008007003e09a42068099008e00a4017803307e24ac473e4033a56239e2017c125000209a43a74029824a0004134840d013200a41f783f525622e12014c12525622e1a00fc40d0132007c014802f173100a61f783f5172d007e206801f0131008e00e8081008d0086011856b008e001c00e857f09a60082011c047002a06fc2b88022803f3ad45cd83f11d5d0056003801f019a007c00a8029000e4e7c02a4029802a001c060801f0052367c02a402d80721cba00fc015000e4ac495e8088802b001c1938015000e007400f96a30dd2089a011c007003a0604010c2270cb5007e003866900021ad452a40158862001e0038049004200544de969f0ce2002c30a4015800e01241838021047e000400a8265000e0084024801500462d6c1838241003e08fc000802d006e0264146807e804700540038049060e008411f8bc104824f1c5ad80328043001c0248015003a00843b98023078201041544023800e01243854021846e5a7c25e400788b2008c00380150042174a011c0351b26372c24c803516b6468c6e592bd000e00540118098806b001c00a81368067058c0168037013203e465f401f8d623ce2003c007003a1dcc95883c0800f007402380070c7e4e82003c01d0ee6011c01a882d000e18f41a28033003e01146ff80012bde1ce2022c56f0d7a167a020c82d01361dcc6d3801d0b4201b41438a69044d00d66d3882d0136125c31e93c7061211640e9812b047e01e42c080910ae205ac1a84033802a0074a4f864327ca1dcc6ff805d12424f9400e87730c8637fc02e801f01da527c10493ce803f116400f80330ee60c2400a801d006a048c09093c7021200044908fe3048200dc1468dae806b369c2b6869508d211ac35184dd1bfd00ce6d3811d0cd9007e22c801d0066007c20c80c10cae011200fc459006632b408e856d003a3904682803500ba00e400f93210ffa506c3b8876d07c61aa201ac03308b204a400a823280670c2400a84bd047e099400040238002008c01b8275170d008e1a38c6104ea39f200ac0150066008c0058458804700cc0118099002a058c23d84930922007450d8671006a3dcc50340338046026400a8163012e008c04c801502c611ec2438493006600244fb40158082011c0248057298a361c527802301320d142428479010627dc63e90370029015e02c8047008201240118099003a0d1402b848508f2020c2de85c713ee454403190ef015604ac05c40638002018c03883f11c1a09bc73c40718cce0002031c5150001016602380410046026400e85c900af0124b0f863b0bf60d14053848508f227dc235846702465112020c041008f007406b40418ee6008c00e80470a6a14bc29c805725c246bc09491c72bf60104031405780b20124011801d00ae030465c833080af57ec5ad827e808f01c402c80470ada49ccab984190946017460280572bf5011e024802300e20cc48a88505235e10740238da7172a0b7a038c01d0855018e1138044808f20b40224023804601241848079008d01660e781d30089008e0118459060e19c401a861d02a21124206841d1dd5015e3c8807a8057336c23e847313f5008e8b8802b0046015cb4f8163003a358c116856d21160714529936b009b1dcc6ff402b80465a7c00e91711ac629b41558a6f044e07140b84023803a43c40248345003a023401181232206168c0d740238092008c1848345011a440c29c85370a620f742b6807923ca04bc05581cb011657f4205402380920d1404680e50612022c8f280aa803b14942af855900c600ac00e8049068a0234041910321520f74091812101160c24b3b80aa803b008c2ae855f01262704031801d011e01c404c80b107de013402c828507f102c6353828517ce113a038c55f00c6024c2ae89c100460074038802b0a4a15640478327023e440c04686e5068901c6000840d013202c49cf807117c10076011855d0abe024c4e0806315ee007404c80cb0163000402c83f104da1bd43824059809a0a141468eb0803b024c57b802b004615742af89c100c6156429280592376434c1a280ab011a491c88190a91ada007404540598126008c38e402b804615742af80931382018c2ac81632d3e025c04c802b005b0c1c11f8058804715742af80931382018c2ac802d02c65a7c04b809900460c1c8d1805984821032011c1630cb64e8401186e315ee18742d880588047196c6b68022812f124424389fa805b024c2e487970abe018c2ac8525012e029c32d93a1000a02ac058802d15ee090c0ec402d8b92029c01640b18ab2157c04980970a4a018c2e480a7015f4e7432d40a7809217ec1a2808d248e020a04bd2bd0127018c2ac855f0a4a025c04981c5014e04a410c40a78456053c9e38049068a023488180828127018c2ac855f0a4a024c13540978e5e018c2ac855f0a4a025c0538049068a02340419247220617ec760812109c21032053c1632d3e08ac9e3844a812f018c2ac855f0a4a024e3958049068a0234041924722064c1c08e856081070264ab8848513f5018e03180a10abe020c1548281070a099475c85c91f7e4f1c2fd96208107018c050892312425adc0318001051a3cf2031c55f18ca157403180992476020a047c55f052e4e7c39740839e5a0aa4041808f026e081483491a30bce) (ReplayFast.packedGroup 6 0x1d9422b8ccf03124032010c02100260034287800f08a205848a891af006602642379151005d00ce024872d0c3241d43ab895713050086006800f0026058c06c80ad08ea00840b090e702fa0bcc0169171005f000c8d7814b07320d9a016c16308ea458c04c811122de1a82010c3fd001f003c010801d02c2114435e86ad234a3cfc23c8098801f004c88b8a03001e008e012898c801f008422886ad13fa008c00186910ab200042b580130ee65a6c1d281832242003c077845b243a2a2a011c01d0c91008600589290042058c0118003009211448d789f9005a1b94371864b0d1600bc05a8a0304be02ac28783cb0cc6260a017c00b0042058c8d789f909f224a401180031d9a463c4c6402d801600840b191af13f224a401180030bda00b4766898d01b647cc40886190bfe4414055402d801646bc4fc89290046000c0098099016a280c03480ab21ce36e40be898d00d60982011c04900020ed464286e5013a1b843b7870880430084005801d1406004c0118099148a21ac43387f311ce147c05590e7031e05f2011c0130046002c873861906aa05f48d7835b00ca582c4fc401da22e004e00e8013005a016c8b891af02b100b601689e2802700b400e801305f2013ca6e40218042000a016c0130f56058400e80a513b60084014c53b000500860008a82803b004c00e8021001a0584004898913c6275c012c6970189008600e8013003e276c0018013218a22245cf83451312338c942802508ba278a00fc00506890076055801d1312260400f8162803b232400989dd003a06f4010800901e2233c6444021803a058c4c4801f81aa00a200ec0ab003a26044c4401d800602ac6f390f7235e2762009c02113c6004c4ed8239003e26244ea8b8d051d004e00e91710025008600e801322e2004c4ed82391312007c4ea80210086058a010c0d511b1007e4ed8239131200544eb81b1003b00744c4802102c6035400f80298fea276a00fc02102c6007c00e89890026000448a8665007a27541d088ca8043007c00e898900262454010803d001a0e840164021803e00744c480130086276a00fc01d131202644f1801f12da276a00fc01313c605e48a880ab28ca46ca00ec01300b608e44f1868f003a058c17b801f02c602648a880ab00a24f744ea88bb015a02ca00fc2f713c602645e989d6803b004c02d89e30472026472e90ef0156275ca3288551106379c86f40138006004c11c801d037643bc4eb8021003e4b844ea4021802608e400e90ef13ae1a440dd89150d6642fc4ea8473212243bc0dd83a90c1a088c8708413036a1bcc27580ed056201d496e401f8132016c26389e2803b004c0018163003a02ac00f802113aa1234014809900b617bc4f194650e0500a611c816313aa02b405f4021803a02ac0b180130042026402d80f30d1e278a010d1a50471007e001801d0156058c009823913ae1f4c4b080210131007600980a50472000c006853a802700740098989000605e4407881911d6431c4f1800d003d007600180ab003a004c4c4817922ca203c4ed88110bfe4414b6889d8803b2624009801d003f45944ed401d81320074009898902f2000c00f89d70d221c7c23c81a10052219c26780ab11ce468400689e2803f026400e80131312007c4ea8485005e1acc1b983ad13c63c8434794ab1f923c8a017c00d005b242c055401f802626240bc8003122a155c20c8061101e276440c88eb218e0bb44f1401d802626240bc800302c64c0406a82f7003a124c46589e32a922edc4ed89d5102a02840068867116e007c38f806f13ad00a63489447026a2752009c003002626241d189e3001a008e28d80aa804346944ea401f8bda02ac2f780990be205f400f89d7131244fc94289d5102242fc2ff81bd220a01e4a8b8924803f02ac4c4946907ba017c3aa8157236a1a24492401393120e8c4f183a100061acc4ed8f79002a007434589d702c61a940df90c50fea223c06982e305a222dc77389d5164a3e046af8013013100760018ce313c6244c48b854702f2035424a8f5b05ee201444a88e519a2158c444888f014602a41d0927d098605740ad8833116e1f1c3e48f79104e20bc345832f0d9a36f4b0a82ea802b11f434880db0319001e35e81608003007406b8007003e000400e969f08763ddc87f84d30f09001e00f80150002001c05d969e800f1dcc00a8001000e00741f6837b0a0e008432380870a79008600a800706f6141c1f6801d0099007e00a800700450056000801f137a007c00a801d00424e8406b4021800e0074010401f800e019c32d4015808e007c3388007003a0054040401f800e025200ad69f0003001c00e8047003e16f400a83b3005a19c432f802f0c3a181404c85a9018618bc377814724aa00d40008029048a188c1408033063a2f8a01acaf7049e33ba019cc47188a0fc4598402f808e001c00a80af0e5d00b600a80070cb600a40038015008e00749d08021821a1dcc2154015808e008463f8099002a049400392b1040e0002014c0070432011a010c047003e0084303860b0c063eac05d8d848043011c95e80210176011a010c007008e007c2de802d0052008495e8542805b059c0a64021800e00b40104029808e007c2de8007126a073c3974021803a1ff200fc047002a0084092801f18fe11047ee803b0b8e257ca1584e307be)) (q (ReplayFast.packedGroup 5 0xbe04c8493124a10cc40d402d801205848778163003614341ee91a503be583c40d80ad091a2faa012c0ab0012058453e8025013214348438721241900ae1ad824b049251a404c80258bde1d0a011c011001600248778163002600340b082f71a9d005e0008013235e00640a5830f1a1d00560098011001600340528028801b0594006873522fa016c055947d0a1a518c0a58719151a0342005c01100265a6c00880a50026002c0e18085073245c4001400b800e0044009805b141e002c82d86ad224205546a4400b82c6005c04c800b13ee02b40398a052032334c1968399072a2a0c0014011802203d40094011800e029450382530025001e0088015000e071200ac01520f2004a00ac0112a3a058a008c011004a0d140118015014a22a2012c02300220d1423e869108a210a2011c013222e008c001800100220d14348800708a215e401584288047004c3bf91170a75004600e8023004a0294016802f0022266a016c0250a8e008c04c93b11112420443084770092114434b9205287e146401a82fe804b001c5108033000e288401289fb006e00a2012c007144201242288013084a448483c811b0052060c2b88001000a0ed43b980ab057a1c8c01c4023800e1144009802d00060014055802f0e46008c01b8025132615c43b983a503060d6401cd20b0846377c508403780021aec04f80328047001c0168003000a02ac01787230092008c2a3869708a211c4a4a8955006b0b4416e82e31d6e39649eb8e288047029401180010ced00be00380050156000417c8a211336151c27e81790a26222444580530cee280a016c007005a0be451096cb133500b600384a9005a1dfc017853a806700944c9402f8eca1a5c0038ce311ee00841e190a51bb21bdc1ec402d942228640528ce3132100862ad898c800f001c007c01d0cd6000a003c0210156003c2ac802f02fa001c0a980330c961a4423982f50be21b2c4598861242a01da003c001150600b4017817d004202ac007845102c2001c23982f50be21b3c32788b501b6220c4cd872306c100b6017817d001e45c48ba816301b202b4179802c805f0004017803315060582019c55900021b0c1a2402f8026445c0078559004202ac009802f006602643e98163227e5a6c4cd4033801e012c00795f9227e266a017c6b308a21ab4010800f08e61a442ac80010156105c212856b005e026402595f92a5e3adc588803328963c9c163834d1d0100ce16882c51c9233149e98e80805f1c8c1ed85ef0a02215491991d911061d8c03e401980360062010c00d08a2008435986ad001e11cc348857322a20efc5878003017a194423984170aa2) (q (ReplayFast.packedGroup 4 0x43144468883216e000405592eb0dee10aa000c0010ee61a4c2ae849d276e12ec285870f23f200fc1d89225128e0f4a002c00d0016264400780010009003e006800b132200244c9930300050016002800d001600244c990610dee0ec2002c00d001600244c984f30a8e001c4c780130042476c9818f5f0062418404c8003111e0edc37b870107ba22dc0558005202e26540be91170a660bd44cd868f0d9a0cbc21785ed10be103ca1984e4801b0034055800913021d840b1400d803a00340148009003a003451083a302ae499440c88eb003e1cf426083a3001224cc00984c90aea28441ae82c902f9003600e81790026006c86291f71116412494992ff2d92126c001943302fa0b2450c40098026445c006800f001246bc50c854d22a2009c0554009a35e00341d1800f000e00242648a04801300240b0800922a202ac10b80e8801b003c00085730016001c4c7899b010a00346fc898d22a215440558723235e448c4c8400d8ab243c40058007131e002451e8163132a1a3c00080130132003405591af003215e42bd830f0e263aca006c72327ba14042f788b5110606b486f400b802246bc008800b001243bc0b18013001a058417b8015002e02ac2ac800102ca24940a58023061e00ac012802d0132124c2f7802f08321ebc22291cb1a79) (ReplayFast.packedGroup 1 0xb0012000400183990e2d0006002855d001a002c47c80091326001c4c780130ee6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33978 : (runProg 6 (evenMask 217) (s33978,get4 s33978 0) p33978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h27 h32 h64 h76 h78 h87 h90 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u26 (R u14 (R u12 Z471 12) 14) 26)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,(R (R Z5766 u32 32) u96 96),Z990,Z990⟩,⟨Z1873,(R Z6927 u16 16),Z1873,Z1873⟩,⟨Z2659,Z7456,Z2659,Z2659⟩⟩,⟨⟨(R Z191 u76 76),Z3733,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1109,(R Z6206 u10 10),Z1109,Z1109⟩,⟨Z2059,(R Z7056 u16 16),Z2059,Z2059⟩,⟨Z2782,(R Z7620 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z360,Z4232,Z360,Z360⟩,⟨Z1240,Z6588,Z1240,Z1240⟩,⟨(R u43 Z2250 43),(R (R (R Z7226 u10 10) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2962 26),(R (R Z7767 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u109 Z659 109),Z4868,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1506 93),Z6809,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R Z2483 u104 104),(R Z7334 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3165⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z1006,(R (R Z5782 u32 32) u96 96),Z1006,Z1006⟩,⟨(R u109 Z1931 109),(R (R Z6958 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,Z7492,Z2675,Z2675⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨Z1131,(R Z6278 u16 16),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7111,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2821,(R Z7654 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z385,(R Z4496 u27 27),Z385,Z385⟩,⟨(R u26 Z1311 26),(R (R Z6708 u64 64) u128 128),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 Z2313 109),(R Z7255 u10 10),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R Z7804 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z750,Z5302,Z750,Z750⟩,⟨Z1572,(R (R Z6828 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u113 Z2516 113),(R Z7367 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,Z5828,Z1028,Z1028⟩,⟨Z1988,Z6987,Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,Z3858,Z286,Z286⟩,⟨Z1147,Z6332,Z1147,Z1147⟩,⟨(R u43 Z2213 43),(R (R Z7157 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2852,Z7683,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4581 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z6733,Z1392,Z1392⟩,⟨(R u45 Z2330 45),(R (R Z7281 u10 10) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3073 u64 64),(R (R (R Z7842 u64 64) u104 104) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z5464 u32 32) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1756,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3680,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1077 93),Z6068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2035,(R Z7022 u104 104),Z2035,Z2035⟩,⟨Z2763,Z7583,Z2763,Z2763⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨(R u23 Z1164 23),Z6456,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2234 107),(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7726 u64 64) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4720,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1433 12),(R (R Z6773 u16 16) u104 104),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2381 u78 78),(R Z7309 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z930 u90 90),(R (R (R Z5670 u27 27) u32 32) u96 96),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1819 107),(R Z6905 u10 10),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),Z7425,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,(R (R Z5770 u32 32) u96 96),Z994,Z994⟩,⟨(R Z1884 u104 104),Z6933,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2663,(R (R Z7460 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1113,(R Z6220 u10 10),Z1113,Z1113⟩,⟨Z2063,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2063,Z2063⟩,⟨Z2786,(R (R Z7626 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z369,Z4252,Z369,Z369⟩,⟨(R (R Z1249 u87 87) u96 96),(R (R Z6599 u64 64) u128 128),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u107 Z2270 107),(R (R Z7232 u10 10) u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2975,(R (R Z7781 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u14 Z679 14),(R (R (R Z5248 u27 27) u32 32) u96 96),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u93 Z1514 93),Z6813,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2490 49),(R Z7341 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1016,(R (R Z5786 u32 32) u96 96),Z1016,Z1016⟩,⟨Z1955,Z6964,Z1955,Z1955⟩,⟨Z2679,(R Z7506 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u14 Z258 14),Z3810,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1135,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1135,Z1135⟩,⟨(R Z2177 u10 10),(R (R Z7117 u64 64) u128 128),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R Z2835 u87 87),(R (R Z7659 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z393,(R (R Z4558 u32 32) u96 96),Z393,Z393⟩,⟨(R u26 Z1318 26),(R Z6715 u16 16),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 Z2317 109),(R Z7260 u10 10),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3031 107),(R Z7818 u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z756,(R (R Z5373 u32 32) u96 96),Z756,Z756⟩,⟨(R u93 Z1614 93),Z6846,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2521 113),(R Z7379 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1032,Z5972,Z1032,Z1032⟩,⟨(R Z1992 u104 104),Z6996,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2731,(R Z7554 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),Z3862,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1152 23),(R (R Z6346 u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2219 43),(R (R Z7169 u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2861 u64 64),Z7688,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4586 u32 32) u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1397,(R Z6742 u104 104),Z1397,Z1397⟩,⟨(R u45 Z2334 45),(R (R (R Z7291 u10 10) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3078 u64 64),(R (R Z7850 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5468 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,(R (R Z6882 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z7402,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3321⟩⟩,⟨⟨⟨Z160,Z3686,Z160,Z160⟩,⟨Z1097,(R Z6080 u104 104),Z1097,Z1097⟩,⟨(R Z2044 u104 104),(R (R Z7030 u64 64) u128 128),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2770,Z7598,Z2770,Z2770⟩⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,⟨(R u23 Z1168 23),Z6478,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2238 107),(R Z7195 u10 10),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),Z7736,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4803 u32 32) u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),Z6780,(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z934 u90 90),(R (R Z5754 u32 32) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1837,(R Z6910 u10 10),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R (R Z5774 u32 32) u96 96),Z998,Z998⟩,⟨(R Z1888 u104 104),Z6939,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2667,(R Z7474 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1123,(R (R (R Z6232 u10 10) u64 64) u128 128),Z1123,Z1123⟩,⟨Z2067,Z7085,Z2067,Z2067⟩,⟨(R u23 Z2797 23),Z7638,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z376,(R (R Z4332 u32 32) u96 96),Z376,Z376⟩,⟨(R Z1253 u96 96),(R Z6662 u104 104),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u107 Z2276 107),(R Z7238 u10 10),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2986,(R (R (R Z7786 u64 64) u104 104) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R (R Z5271 u32 32) u96 96),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u93 Z1518 93),Z6819,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1020,Z5791,Z1020,Z1020⟩,⟨Z1964,(R (R Z6970 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3817,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1139,Z6300,Z1139,Z1139⟩,⟨Z2199,Z7138,Z2199,Z2199⟩,⟨(R Z2839 u87 87),Z7669,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4568 u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u26 (R Z1330 u10 10) 26),Z6721,(R u26 (R Z1330 u10 10) 26),(R u26 (R Z1330 u10 10) 26)⟩,⟨(R u109 Z2322 109),(R (R (R Z7264 u10 10) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3041 107),(R (R Z7826 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z772,(R (R Z5377 u32 32) u96 96),Z772,Z772⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6852,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7385 u16 16) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,(R Z6034 u10 10),Z1036,Z1036⟩,⟨Z1996,Z7004,Z1996,Z1996⟩,⟨Z2748,(R (R Z7563 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R Z299 u78 78),Z3868,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1156 23),Z6382,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z2225 43),(R (R Z7175 u10 10) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2866 u64 64),Z7703,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4620,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1408,(R Z6754 u10 10),Z1408,Z1408⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7295 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3093⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5472 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,Z6888,Z1779,Z1779⟩,⟨Z2574,Z7411,Z2574,Z2574⟩,Z3328⟩⟩,⟨⟨⟨Z177,Z3707,Z177,Z177⟩,⟨Z1101,Z6112,Z1101,Z1101⟩,⟨Z2051,(R (R Z7037 u10 10) u16 16),Z2051,Z2051⟩,⟨Z2774,(R (R Z7604 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4010 u32 32) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1205 23),Z6514,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2242,(R Z7206 u10 10),Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z7749,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R Z4860 u32 32) u96 96),(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨(R u93 Z1494 93),Z6788,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z972,(R (R Z5758 u32 32) u96 96),Z972,Z972⟩,⟨Z1850,(R Z6917 u16 16),Z1850,Z1850⟩,⟨Z2646,(R (R Z7443 u64 64) u128 128),Z2646,Z2646⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,(R (R Z5778 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R (R Z6945 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,(R (R Z7482 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,(R Z6248 u16 16),Z1127,Z1127⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7102,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,Z7648,Z2815,Z2815⟩⟩,⟨⟨Z380,(R (R (R Z4476 u27 27) u32 32) u96 96),Z380,Z380⟩,⟨(R u93 Z1299 93),(R (R Z6688 u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2309 45),(R (R (R Z7247 u10 10) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2995 u90 90),Z7791,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5275 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u26 (R u14 Z1538 14) 26),(R Z6823 u104 104),(R u26 (R u14 Z1538 14) 26),(R u26 (R u14 Z1538 14) 26)⟩,⟨(R u113 Z2511 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,Z5798,Z1024,Z1024⟩,⟨Z1976,(R Z6976 u104 104),Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z276,Z3830,Z276,Z276⟩,⟨Z1143,Z6314,Z1143,Z1143⟩,⟨Z2203,Z7143,Z2203,Z2203⟩,⟨Z2844,(R (R (R Z7677 u64 64) u104 104) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z406,(R (R Z4575 u32 32) u96 96),Z406,Z406⟩,⟨Z1388,Z6727,Z1388,Z1388⟩,⟨(R u109 Z2326 109),(R Z7274 u10 10),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3047,(R Z7833 u104 104),Z3047,Z3047⟩⟩,⟨⟨Z776,(R (R Z5381 u32 32) u96 96),Z776,Z776⟩,⟨Z1742,(R Z6863 u104 104),Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R Z7390 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1040,Z6046,Z1040,Z1040⟩,⟨Z2018,(R (R Z7015 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2757,(R Z7572 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u23 Z310 23),Z3877,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1160 23),Z6434,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2229 107),(R (R Z7179 u10 10) u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,(R (R Z7717 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4676,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1412,(R Z6765 u16 16),Z1412,Z1412⟩,⟨(R u109 Z2358 109),(R Z7303 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u26 Z894 26),(R (R (R Z5666 u27 27) u32 32) u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1784,Z6897,Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z7418,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3353⟩⟩,⟨⟨⟨Z186,Z3713,Z186,Z186⟩,⟨Z1105,(R Z6174 u10 10),Z1105,Z1105⟩,⟨Z2055,(R (R Z7047 u10 10) u104 104),Z2055,Z2055⟩,⟨Z2778,Z7613,Z2778,Z2778⟩⟩,⟨⟨Z354,(R (R Z4214 u32 32) u96 96),Z354,Z354⟩,⟨Z1217,Z6562,Z1217,Z1217⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7218 u10 10),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u26 Z2950 26),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4864 u32 32) u96 96),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1499 93),Z6796,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7330 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z985 u87 87),(R (R Z5762 u32 32) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1859,(R Z6922 u16 16),Z1859,Z1859⟩,⟨Z2651,Z7451,Z2651,Z2651⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R (R Z5767 u32 32) u96 96),Z991,Z991⟩,⟨Z1877,(R Z6928 u16 16),Z1877,Z1877⟩,⟨Z2660,Z7457,Z2660,Z2660⟩⟩,⟨⟨(R Z192 u76 76),Z3735,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1110,(R (R Z6210 u10 10) u104 104),Z1110,Z1110⟩,⟨Z2060,(R Z7059 u16 16),Z2060,Z2060⟩,⟨Z2783,(R (R (R Z7622 u64 64) u104 104) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z363,Z4236,Z363,Z363⟩,⟨Z1243,Z6592,Z1243,Z1243⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7227 u10 10),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u26 Z2964 26),(R (R Z7768 u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4879,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1507 93),Z6810,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2484 u128 128),(R (R Z7337 u16 16) u104 104),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3167⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1007,(R (R Z5783 u32 32) u96 96),Z1007,Z1007⟩,⟨Z1939,Z6959,Z1939,Z1939⟩,⟨Z2676,Z7496,Z2676,Z2676⟩⟩,⟨⟨(R u14 Z249 14),Z3795,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1132,(R Z6280 u16 16),Z1132,Z1132⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7112 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2827,Z7655,Z2827,Z2827⟩⟩,⟨⟨Z387,(R Z4512 u27 27),Z387,Z387⟩,⟨(R u26 Z1312 26),(R (R Z6710 u64 64) u128 128),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 Z2314 109),(R (R (R Z7256 u10 10) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3005 43),(R Z7805 u104 104),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z752,Z5310,Z752,Z752⟩,⟨(R u23 Z1592 23),Z6834,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2517 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨Z1029,Z5843,Z1029,Z1029⟩,⟨Z1989,(R (R Z6991 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z7547,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u23 Z1149 23),Z6334,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2214 43),(R Z7158 u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2853,(R (R Z7684 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4582 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z6735,Z1393,Z1393⟩,⟨(R u45 Z2331 45),(R (R (R (R Z7282 u10 10) u64 64) u104 104) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3074 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R Z5465 u32 32) u96 96),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1768,Z6876,Z1768,Z1768⟩,⟨(R u113 Z2552 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3682,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1091 u87 87),Z6070,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2038,(R Z7023 u104 104),Z2038,Z2038⟩,⟨Z2764,(R (R Z7587 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z333,Z3882,Z333,Z333⟩,⟨(R u23 Z1165 23),Z6458,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2235 107),(R Z7191 u10 10),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7729 u64 64) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4772 u27 27),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1448,(R Z6777 u16 16),Z1448,Z1448⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7310 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3105⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5671 u27 27) u32 32) u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1827 107),(R Z6906 u10 10),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7428 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,(R (R Z5771 u32 32) u96 96),Z995,Z995⟩,⟨(R Z1885 u104 104),Z6934,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2664,(R (R Z7467 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),Z3759,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,(R Z6222 u10 10),Z1114,Z1114⟩,⟨Z2064,Z7073,Z2064,Z2064⟩,⟨Z2787,(R (R Z7629 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z372,(R (R Z4274 u32 32) u96 96),Z372,Z372⟩,⟨(R Z1250 u87 87),(R (R Z6600 u64 64) u128 128),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2271 107),(R Z7234 u10 10),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2978,(R Z7782 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R (R u14 (R Z692 u10 10) 14) u16 16),(R (R Z5268 u32 32) u96 96),(R (R u14 (R Z692 u10 10) 14) u16 16),(R (R u14 (R Z692 u10 10) 14) u16 16)⟩,⟨(R u93 Z1515 93),Z6814,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,(R (R Z5787 u32 32) u96 96),Z1017,Z1017⟩,⟨Z1956,(R Z6965 u104 104),Z1956,Z1956⟩,⟨Z2680,Z7507,Z2680,Z2680⟩⟩,⟨⟨(R u14 Z261 14),Z3811,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1136,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1136,Z1136⟩,⟨(R Z2178 u10 10),Z7128,(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R Z2836 u87 87),(R (R Z7666 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z396,(R (R Z4560 u32 32) u96 96),Z396,Z396⟩,⟨(R u26 Z1320 26),Z6718,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 Z2319 109),(R Z7261 u10 10),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3033 107),(R Z7819 u104 104),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z758,(R (R Z5374 u32 32) u96 96),Z758,Z758⟩,⟨Z1617,(R (R Z6847 u64 64) u128 128),Z1617,Z1617⟩,⟨Z2522,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2522,Z2522⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1033,Z5984,Z1033,Z1033⟩,⟨(R Z1993 u104 104),(R (R Z7000 u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2734,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨(R u23 Z1153 23),(R (R Z6348 u64 64) u128 128),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2222 43),(R (R Z7171 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2863,Z7692,Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4588 u32 32) u96 96),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1403,(R (R Z6748 u10 10) u16 16),Z1403,Z1403⟩,⟨(R u45 Z2335 45),(R (R (R Z7292 u10 10) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,(R (R Z7851 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5469 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R (R Z6883 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R Z7405 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3688,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1098,Z6092,Z1098,Z1098⟩,⟨(R Z2046 u104 104),(R (R Z7033 u64 64) u128 128),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2771,(R Z7599 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z347 u87 87),Z3886,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1171 23),Z6486,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u107 Z2239 107),(R Z7197 u10 10),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),Z7739,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4839 u27 27) u32 32) u96 96),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1464 u76 76) u96 96),Z6781,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7320 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z960 u27 27),(R (R Z5755 u32 32) u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1841,(R (R Z6911 u10 10) u104 104),Z1841,Z1841⟩,⟨Z2626,Z7434,Z2626,Z2626⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R (R Z5775 u32 32) u96 96),Z999,Z999⟩,⟨(R Z1889 u104 104),(R Z6940 u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2668,(R Z7475 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1124,(R Z6234 u16 16),Z1124,Z1124⟩,⟨Z2068,(R (R Z7094 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u23 Z2802 23),(R (R Z7642 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4473 u27 27) u32 32) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1254,(R Z6666 u104 104),Z1254,Z1254⟩,⟨(R u45 Z2299 45),(R Z7239 u10 10),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,Z7787,Z2989,Z2989⟩⟩,⟨⟨(R u14 (R Z696 u10 10) 14),(R (R Z5272 u32 32) u96 96),(R u14 (R Z696 u10 10) 14),(R u14 (R Z696 u10 10) 14)⟩,⟨Z1519,Z6820,Z1519,Z1519⟩,⟨(R u113 Z2508 113),(R (R Z7356 u16 16) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3191⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1021,Z5792,Z1021,Z1021⟩,⟨Z1965,Z6972,Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z7525 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3826,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1140,Z6302,Z1140,Z1140⟩,⟨Z2200,(R Z7139 u104 104),Z2200,Z2200⟩,⟨Z2840,(R (R Z7672 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4570 u32 32) u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u26 (R Z1331 u10 10) 26),Z6722,(R u26 (R Z1331 u10 10) 26),(R u26 (R Z1331 u10 10) 26)⟩,⟨(R u109 Z2323 109),(R Z7269 u10 10),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),(R (R Z7829 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z773,(R (R Z5378 u32 32) u96 96),Z773,Z773⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6853,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7386 u16 16) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1037,(R Z6038 u16 16),Z1037,Z1037⟩,⟨Z2006,Z7005,Z2006,Z2006⟩,⟨Z2749,(R (R Z7566 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R u23 Z1157 23),Z6384,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2226 107),(R (R Z7176 u10 10) u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2867,(R (R Z7704 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z512,Z4624,Z512,Z512⟩,⟨Z1409,(R (R Z6758 u10 10) u104 104),Z1409,Z1409⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7298 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3094⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5663 u27 27) u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,Z6889,Z1780,Z1780⟩,⟨Z2575,Z7413,Z2575,Z2575⟩,Z3337⟩⟩,⟨⟨⟨Z179,Z3708,Z179,Z179⟩,⟨Z1102,(R Z6145 u104 104),Z1102,Z1102⟩,⟨Z2052,(R Z7038 u10 10),Z2052,Z2052⟩,⟨Z2775,Z7607,Z2775,Z2775⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4012 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1207 23),Z6516,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2243 43),(R Z7215 u10 10),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4861 u32 32) u96 96),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1495 93),Z6789,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R Z7326 u16 16) u104 104),Z2435,Z2435⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z982,(R (R Z5759 u32 32) u96 96),Z982,Z982⟩,⟨Z1853,(R Z6918 u16 16),Z1853,Z1853⟩,⟨Z2647,Z7444,Z2647,Z2647⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,(R (R Z5779 u32 32) u96 96),Z1003,Z1003⟩,⟨(R u109 Z1924 109),Z6950,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,(R (R Z7485 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,(R Z6256 u16 16),Z1128,Z1128⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7106 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2816,Z7650,Z2816,Z2816⟩⟩,⟨⟨Z381,(R Z4480 u27 27),Z381,Z381⟩,⟨(R Z1304 u90 90),Z6694,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2310 45),(R Z7248 u10 10),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2996 u90 90),(R (R Z7793 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5276 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u14 Z1539 14),Z6824,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u113 Z2512 113),(R (R Z7364 u16 16) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z5807,Z1025,Z1025⟩,⟨Z1979,Z6977,Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z7532,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,Z3831,Z277,Z277⟩,⟨Z1144,Z6316,Z1144,Z1144⟩,⟨Z2204,(R (R Z7144 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2846,Z7678,Z2846,Z2846⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4576 u32 32) u96 96),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1389,Z6729,Z1389,Z1389⟩,⟨(R u109 Z2327 109),(R (R (R Z7277 u10 10) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3052,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z812,Z5382,Z812,Z812⟩,⟨Z1743,Z6865,Z1743,Z1743⟩,⟨(R u49 Z2532 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1041,Z6048,Z1041,Z1041⟩,⟨Z2020,(R Z7016 u104 104),Z2020,Z2020⟩,⟨Z2759,Z7573,Z2759,Z2759⟩⟩,⟨⟨(R u23 Z320 23),Z3878,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),Z6436,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2230 107),(R (R Z7183 u10 10) u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7718 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4692,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1413,(R Z6766 u16 16),Z1413,Z1413⟩,⟨(R u109 Z2360 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z906,(R (R (R Z5667 u27 27) u32 32) u96 96),Z906,Z906⟩,⟨(R u43 Z1789 43),(R (R Z6900 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z7419,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3357⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3715,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1106,(R Z6186 u10 10),Z1106,Z1106⟩,⟨Z2056,(R Z7053 u16 16),Z2056,Z2056⟩,⟨Z2779,(R (R Z7617 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z356,(R (R Z4216 u32 32) u96 96),Z356,Z356⟩,⟨Z1220,(R (R Z6568 u64 64) u128 128),Z1220,Z1220⟩,⟨(R u43 Z2247 43),(R Z7223 u10 10),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u26 Z2953 26),Z7761,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4865 u32 32) u96 96),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u93 Z1500 93),Z6797,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z986,(R (R Z5763 u32 32) u96 96),Z986,Z986⟩,⟨Z1861,(R Z6923 u16 16),Z1861,Z1861⟩,⟨Z2652,(R (R Z7452 u64 64) u128 128),Z2652,Z2652⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R (R Z5768 u32 32) u96 96),Z992,Z992⟩,⟨Z1879,(R Z6929 u16 16),Z1879,Z1879⟩,⟨Z2661,Z7458,Z2661,Z2661⟩⟩,⟨⟨(R Z193 u76 76),Z3737,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1111,(R Z6214 u10 10),Z1111,Z1111⟩,⟨Z2061,(R (R Z7062 u16 16) u104 104),Z2061,Z2061⟩,⟨Z2784,Z7623,Z2784,Z2784⟩⟩,⟨⟨Z365,Z4240,Z365,Z365⟩,⟨Z1246,(R (R Z6597 u64 64) u128 128),Z1246,Z1246⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7228 u10 10),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u26 Z2965 26),(R (R Z7775 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5198 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1509 93),Z6811,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7338 u16 16),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R (R Z5784 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1943,Z6961,Z1943,Z1943⟩,⟨Z2677,(R (R Z7500 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u14 Z255 14),Z3799,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1133,(R Z6286 u16 16),Z1133,Z1133⟩,⟨Z2155,Z7113,Z2155,Z2155⟩,⟨Z2830,Z7656,Z2830,Z2830⟩⟩,⟨⟨Z390,(R (R Z4554 u32 32) u96 96),Z390,Z390⟩,⟨(R u26 Z1314 26),(R (R Z6712 u64 64) u128 128),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 Z2315 109),(R Z7257 u10 10),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R (R Z7814 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z753,(R (R Z5317 u32 32) u96 96),Z753,Z753⟩,⟨(R u93 Z1610 93),Z6839,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z1030,Z5861,Z1030,Z1030⟩,⟨(R Z1990 u104 104),Z6994,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2725 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨(R u23 Z1150 23),Z6338,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u43 Z2216 43),(R Z7160 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2856,(R (R Z7686 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z455,(R (R Z4583 u32 32) u96 96),Z455,Z455⟩,⟨Z1394,Z6736,Z1394,Z1394⟩,⟨(R u45 Z2332 45),(R Z7287 u10 10),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3075 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R (R Z5466 u32 32) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z1770,(R (R Z6877 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z7399,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3683,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1095,Z6072,Z1095,Z1095⟩,⟨Z2041,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2041,Z2041⟩,⟨Z2768,Z7593,Z2768,Z2768⟩⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,⟨(R u23 Z1166 23),Z6460,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2236 107),(R Z7192 u10 10),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7731 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4774 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7316 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z932,(R Z5672 u27 27),Z932,Z932⟩,⟨(R u107 Z1828 107),(R Z6907 u10 10),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z7429,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,(R (R Z5772 u32 32) u96 96),Z996,Z996⟩,⟨(R Z1886 u104 104),Z6936,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2665,Z7469,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1115,(R Z6226 u10 10),Z1115,Z1115⟩,⟨Z2065,(R Z7076 u104 104),Z2065,Z2065⟩,⟨Z2795,(R (R Z7631 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4276 u32 32) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R Z6652 u64 64) u128 128),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u107 Z2273 107),(R Z7235 u10 10),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2983,(R Z7783 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R Z5269 u32 32) u96 96),(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨(R u93 Z1516 93),Z6815,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2505 49),(R (R Z7347 u16 16) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,(R (R Z5788 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1959,Z6966,Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3813,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1137,Z6296,Z1137,Z1137⟩,⟨Z2195,(R Z7131 u104 104),Z2195,Z2195⟩,⟨(R Z2837 u87 87),(R Z7667 u104 104),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z400,(R (R Z4564 u32 32) u96 96),Z400,Z400⟩,⟨(R u26 Z1322 26),Z6719,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2320 109),(R Z7262 u10 10),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3035 107),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z764,(R (R Z5375 u32 32) u96 96),Z764,Z764⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z6850 u104 104),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2523 49),(R (R Z7383 u16 16) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,Z5992,Z1034,Z1034⟩,⟨Z1994,Z7002,Z1994,Z1994⟩,⟨Z2742,Z7559,Z2742,Z2742⟩⟩,⟨⟨(R Z297 u78 78),Z3864,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1154 23),Z6356,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2223 43),(R (R Z7173 u10 10) u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2864 u64 64),Z7695,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4592,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,(R Z6749 u10 10),Z1404,Z1404⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7293 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3082,(R (R Z7852 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5470 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,(R Z6885 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z7406,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3325⟩⟩,⟨⟨⟨Z164,Z3690,Z164,Z164⟩,⟨Z1099,(R (R Z6098 u64 64) u128 128),Z1099,Z1099⟩,⟨(R Z2047 u104 104),(R (R Z7035 u64 64) u128 128),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2772,Z7600,Z2772,Z2772⟩⟩,⟨⟨Z348,Z3984,Z348,Z348⟩,⟨Z1201,(R (R Z6490 u64 64) u128 128),Z1201,Z1201⟩,⟨(R u107 Z2240 107),(R Z7200 u10 10),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),(R Z4844 u27 27),(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),Z6784,(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7322 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z970,(R (R Z5756 u32 32) u96 96),Z970,Z970⟩,⟨Z1847,(R Z6913 u10 10),Z1847,Z1847⟩,⟨Z2628,Z7435,Z2628,Z2628⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,(R (R Z5776 u32 32) u96 96),Z1000,Z1000⟩,⟨Z1890,Z6941,Z1890,Z1890⟩,⟨Z2669,(R (R (R Z7478 u64 64) u104 104) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z231 65),Z3764,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1125,(R Z6236 u16 16),Z1125,Z1125⟩,⟨Z2069,Z7098,Z2069,Z2069⟩,⟨(R u23 Z2805 23),(R Z7646 u104 104),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4474 u27 27) u32 32) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1292 93),Z6682,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2300 45),(R (R Z7242 u10 10) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,Z7788,Z2993,Z2993⟩⟩,⟨⟨(R (R u14 (R Z697 u10 10) 14) u16 16),(R (R Z5273 u32 32) u96 96),(R (R u14 (R Z697 u10 10) 14) u16 16),(R (R u14 (R Z697 u10 10) 14) u16 16)⟩,⟨(R u26 (R u14 Z1536 14) 26),Z6821,(R u26 (R u14 Z1536 14) 26),(R u26 (R u14 Z1536 14) 26)⟩,⟨(R u113 Z2509 113),(R Z7357 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1022,Z5794,Z1022,Z1022⟩,⟨Z1967,Z6973,Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z7526,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3828,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1141,Z6304,Z1141,Z1141⟩,⟨Z2201,Z7140,Z2201,Z2201⟩,⟨Z2841,(R Z7673 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z4572 u32 32) u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u26 (R Z1333 u10 10) 26),Z6724,(R u26 (R Z1333 u10 10) 26),(R u26 (R Z1333 u10 10) 26)⟩,⟨(R u109 Z2324 109),(R (R (R Z7271 u10 10) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3044 107),(R (R Z7831 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z774,(R (R Z5379 u32 32) u96 96),Z774,Z774⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6855 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R Z6040 u16 16),Z1038,Z1038⟩,⟨Z2008,Z7006,Z2008,Z2008⟩,⟨Z2750,Z7568,Z2750,Z2750⟩⟩,⟨⟨(R u23 Z308 23),Z3875,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1158 23),Z6404,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2227 107),(R (R Z7177 u10 10) u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2870,(R (R Z7711 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4636,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1410,(R (R (R Z6763 u10 10) u64 64) u128 128),Z1410,Z1410⟩,⟨(R u109 Z2356 109),(R (R Z7301 u16 16) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3098⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5664 u27 27) u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,Z6892,Z1781,Z1781⟩,⟨(R u49 Z2576 49),Z7414,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3339⟩⟩,⟨⟨⟨Z180,Z3710,Z180,Z180⟩,⟨Z1103,Z6156,Z1103,Z1103⟩,⟨Z2053,(R Z7041 u10 10),Z2053,Z2053⟩,⟨Z2776,(R (R Z7611 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z352 u87 87),Z4044,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1208 23),(R (R Z6532 u64 64) u128 128),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2244 43),(R Z7216 u10 10),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,(R Z7754 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R Z4862 u32 32) u96 96),(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z6792 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),(R Z7327 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z983 u87 87),(R (R Z5760 u32 32) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1856,(R Z6919 u16 16),Z1856,Z1856⟩,⟨Z2648,Z7448,Z2648,Z2648⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R (R Z5780 u32 32) u96 96),Z1004,Z1004⟩,⟨(R u109 Z1925 109),Z6952,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,(R (R Z7487 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z6258 u16 16),Z1129,Z1129⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7108,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2818,(R (R Z7651 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z382,(R Z4484 u27 27),Z382,Z382⟩,⟨(R u26 Z1308 26),(R (R Z6698 u64 64) u128 128),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u45 Z2311 45),(R Z7250 u10 10),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2997 u90 90),(R (R Z7795 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z748 u16 16),Z5300,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1554 93),Z6825,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2513 113),(R Z7365 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1026,Z5818,Z1026,Z1026⟩,⟨Z1986,Z6978,Z1986,Z1986⟩,⟨(R u113 Z2714 113),Z7534,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z3832,Z283,Z283⟩,⟨Z1145,(R Z6326 u104 104),Z1145,Z1145⟩,⟨Z2206,Z7147,Z2206,Z2206⟩,⟨Z2847,Z7680,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4578 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z6730 u64 64) u128 128),Z1390,Z1390⟩,⟨(R u109 Z2328 109),(R (R Z7278 u10 10) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3056,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z5408,(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1754,(R Z6869 u104 104),Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z7393 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨(R Z1067 u29 29),Z6054,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2021,Z7018,Z2021,Z2021⟩,⟨Z2760,Z7574,Z2760,Z2760⟩⟩,⟨⟨Z328,Z3879,Z328,Z328⟩,⟨(R u23 Z1162 23),(R (R Z6446 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2232 107),(R (R Z7184 u10 10) u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2888 u128 128),(R (R (R Z7722 u64 64) u104 104) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4704,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z6767 u16 16),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u109 Z2361 109),(R Z7307 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3102⟩,⟨⟨Z921,(R (R (R Z5668 u27 27) u32 32) u96 96),Z921,Z921⟩,⟨(R u107 Z1815 107),(R (R Z6901 u10 10) u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3359⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3716,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1107,(R Z6194 u10 10),Z1107,Z1107⟩,⟨Z2057,(R Z7054 u16 16),Z2057,Z2057⟩,⟨Z2780,(R Z7618 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z357,Z4220,Z357,Z357⟩,⟨(R Z1227 u32 32),(R Z6580 u104 104),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u43 Z2248 43),(R Z7224 u10 10),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2958,(R (R Z7762 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4866 u32 32) u96 96),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u93 Z1501 93),Z6801,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2474,(R Z7332 u16 16),Z2474,Z2474⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z988 u87 87),(R (R Z5764 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1862,(R Z6924 u16 16),Z1862,Z1862⟩,⟨Z2653,Z7454,Z2653,Z2653⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R (R Z5769 u32 32) u96 96),Z993,Z993⟩,⟨Z1883,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1883,Z1883⟩,⟨Z2662,Z7459,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1112,(R Z6218 u10 10),Z1112,Z1112⟩,⟨Z2062,(R Z7064 u16 16),Z2062,Z2062⟩,⟨Z2785,Z7625,Z2785,Z2785⟩⟩,⟨⟨Z366,Z4248,Z366,Z366⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R Z6598 u64 64) u128 128),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u107 Z2269 107),(R Z7229 u10 10),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,Z7778,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5212 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1513 93),(R Z6812 u104 104),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7339 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R (R Z5785 u32 32) u96 96),Z1009,Z1009⟩,⟨Z1950,Z6962,Z1950,Z1950⟩,⟨Z2678,Z7502,Z2678,Z2678⟩⟩,⟨⟨(R u14 Z256 14),Z3800,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1134,(R Z6288 u16 16),Z1134,Z1134⟩,⟨Z2176,Z7115,Z2176,Z2176⟩,⟨Z2834,Z7657,Z2834,Z2834⟩⟩,⟨⟨Z391,(R (R Z4556 u32 32) u96 96),Z391,Z391⟩,⟨(R u26 Z1316 26),Z6713,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 Z2316 109),(R (R Z7259 u10 10) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3028 107),(R (R Z7816 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z755,(R (R (R Z5353 u27 27) u32 32) u96 96),Z755,Z755⟩,⟨(R u93 Z1611 93),Z6843,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2519 113),(R (R Z7377 u16 16) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R Z5962 u10 10),Z1031,Z1031⟩,⟨(R Z1991 u104 104),(R Z6995 u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2726 113),(R Z7552 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3861,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1151 23),Z6340,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2217 43),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2859,(R (R Z7687 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4584 u32 32) u96 96),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1395,Z6739,Z1395,Z1395⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z7289 u10 10) u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3077 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5467 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,(R (R Z6880 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z7401,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3684,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1096,(R Z6078 u104 104),Z1096,Z1096⟩,⟨(R Z2043 u104 104),Z7027,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2769,(R (R Z7596 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z341,Z3884,Z341,Z341⟩,⟨(R u23 Z1167 23),Z6476,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2237 107),(R Z7193 u10 10),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2893,(R (R Z7732 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4789 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1461 u90 90) u96 96),Z6779,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7318 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z933 u90 90),(R (R Z5753 u32 32) u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1833,(R Z6908 u10 10),Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z7430,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,(R (R Z5773 u32 32) u96 96),Z997,Z997⟩,⟨Z1887,Z6937,Z1887,Z1887⟩,⟨Z2666,(R (R Z7473 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,(R (R (R Z6230 u10 10) u64 64) u128 128),Z1122,Z1122⟩,⟨Z2066,Z7078,Z2066,Z2066⟩,⟨(R u23 Z2796 23),(R (R Z7632 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4330 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z6661 u104 104),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R u107 Z2274 107),(R (R (R Z7237 u10 10) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2984,(R Z7784 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R (R u14 (R Z694 u10 10) 14) u16 16),(R (R Z5270 u32 32) u96 96),(R (R u14 (R Z694 u10 10) 14) u16 16),(R (R u14 (R Z694 u10 10) 14) u16 16)⟩,⟨(R u93 Z1517 93),(R (R Z6817 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2506 113),(R Z7348 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,Z5789,Z1019,Z1019⟩,⟨Z1962,Z6967,Z1962,Z1962⟩,⟨(R u49 Z2686 49),Z7517,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z263,Z3816,Z263,Z263⟩,⟨Z1138,Z6298,Z1138,Z1138⟩,⟨Z2197,(R (R Z7136 u64 64) u128 128),Z2197,Z2197⟩,⟨(R Z2838 u87 87),Z7668,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4566 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1325 26),Z6720,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2321 109),(R Z7263 u10 10),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3037 107),Z7823,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z767,(R (R Z5376 u32 32) u96 96),Z767,Z767⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6851,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7384 u16 16) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,Z6012,Z1035,Z1035⟩,⟨(R Z1995 u104 104),(R Z7003 u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2746,(R (R Z7560 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1155 23),Z6364,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2224 43),(R (R Z7174 u10 10) u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2865 u64 64),(R (R Z7696 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4596,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1407,(R Z6752 u10 10),Z1407,Z1407⟩,⟨(R u45 Z2337 45),(R Z7294 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3092⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5471 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,Z6886,Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3327⟩⟩,⟨⟨⟨Z173,Z3691,Z173,Z173⟩,⟨Z1100,(R (R Z6100 u64 64) u128 128),Z1100,Z1100⟩,⟨Z2050,(R (R Z7036 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2773,Z7601,Z2773,Z2773⟩⟩,⟨⟨(R Z349 u87 87),(R Z4004 u27 27),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1204 23),(R (R Z6492 u64 64) u128 128),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u107 Z2241 107),(R (R (R Z7201 u10 10) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R Z4859 u32 32) u96 96),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u93 Z1493 93),Z6786,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7323 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z971,(R (R Z5757 u32 32) u96 96),Z971,Z971⟩,⟨Z1849,(R (R (R Z6916 u10 10) u64 64) u128 128),Z1849,Z1849⟩,⟨Z2645,Z7442,Z2645,Z2645⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,(R (R Z5777 u32 32) u96 96),Z1001,Z1001⟩,⟨(R u45 Z1892 45),Z6942,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,Z7479,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1126,(R Z6246 u16 16),Z1126,Z1126⟩,⟨Z2072,(R Z7101 u104 104),Z2072,Z2072⟩,⟨(R u23 Z2807 23),Z7647,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4475 u27 27) u32 32) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1293 93),Z6684,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2301 45),(R Z7246 u10 10),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2994 u90 90),(R (R Z7790 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z724,(R (R Z5274 u32 32) u96 96),Z724,Z724⟩,⟨(R u26 Z1537 26),Z6822,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2510 113),(R Z7358 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5797,Z1023,Z1023⟩,⟨Z1975,Z6975,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z7529,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z3829,Z270,Z270⟩,⟨Z1142,Z6312,Z1142,Z1142⟩,⟨Z2202,Z7141,Z2202,Z2202⟩,⟨Z2843,(R Z7675 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4574 u32 32) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1387,(R Z6725 u104 104),Z1387,Z1387⟩,⟨(R u109 Z2325 109),(R (R Z7272 u10 10) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3045 107),(R (R Z7832 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z775,(R (R Z5380 u32 32) u96 96),Z775,Z775⟩,⟨Z1731,Z6860,Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z7388 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,Z6042,Z1039,Z1039⟩,⟨Z2017,(R (R Z7008 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2754,Z7569,Z2754,Z2754⟩⟩,⟨⟨Z309,Z3876,Z309,Z309⟩,⟨(R u23 Z1159 23),Z6416,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2228 107),(R (R Z7178 u10 10) u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2873,Z7713,Z2873,Z2873⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4648,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1411,(R Z6764 u16 16),Z1411,Z1411⟩,⟨(R u109 Z2357 109),(R Z7302 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z883,(R (R (R Z5665 u27 27) u32 32) u96 96),Z883,Z883⟩,⟨Z1782,(R Z6895 u104 104),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z7417 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3352⟩⟩,⟨⟨⟨Z183,Z3712,Z183,Z183⟩,⟨Z1104,(R (R Z6172 u10 10) u16 16),Z1104,Z1104⟩,⟨Z2054,(R Z7044 u10 10),Z2054,Z2054⟩,⟨Z2777,(R Z7612 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z353,Z4196,Z353,Z353⟩,⟨(R u23 Z1211 23),Z6552,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u43 Z2245 43),(R Z7217 u10 10),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,(R Z7755 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z618,(R (R Z4863 u32 32) u96 96),Z618,Z618⟩,⟨(R u93 Z1498 93),Z6794,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2457 u16 16),(R Z7328 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z984 u87 87),(R (R Z5761 u32 32) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1858,(R Z6920 u16 16),Z1858,Z1858⟩,⟨Z2650,Z7449,Z2650,Z2650⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3491,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R (R Z5781 u32 32) u96 96),Z1005,Z1005⟩,⟨(R u109 Z1930 109),Z6954,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,(R (R Z7488 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z244,Z3793,Z244,Z244⟩,⟨Z1130,(R Z6260 u16 16),Z1130,Z1130⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7109,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2819,Z7653,Z2819,Z2819⟩⟩,⟨⟨Z384,(R Z4492 u27 27),Z384,Z384⟩,⟨(R u26 Z1309 26),(R (R Z6700 u64 64) u128 128),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 Z2312 45),(R (R Z7251 u10 10) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2998 u90 90),(R (R Z7796 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R Z749 u16 16),Z5301,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z6826,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2515 113),(R Z7366 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,Z5819,Z1027,Z1027⟩,⟨Z1987,(R (R Z6981 u64 64) u128 128),Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨Z1146,(R Z6328 u104 104),Z1146,Z1146⟩,⟨(R u43 Z2212 43),(R Z7152 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2850,(R (R Z7681 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4580 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1391,(R Z6732 u16 16),Z1391,Z1391⟩,⟨Z2329,(R (R Z7280 u10 10) u104 104),Z2329,Z2329⟩,⟨Z3067,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z5444 u27 27) u32 32) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1755,(R Z6870 u104 104),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z141,Z3677,Z141,Z141⟩,⟨(R u93 Z1076 93),Z6066,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2022,(R (R Z7021 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2762,(R (R Z7577 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z330,Z3880,Z330,Z330⟩,⟨(R u23 Z1163 23),(R (R Z6448 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2233 107),(R (R Z7186 u10 10) u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2889 u104 104),Z7725,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u107 Z551 107),Z4708,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 (R u12 Z1429 12) 26),(R Z6770 u16 16),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u109 Z2363 109),(R Z7308 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z922,(R (R (R Z5669 u27 27) u32 32) u96 96),Z922,Z922⟩,⟨(R u107 Z1818 107),(R Z6904 u10 10),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z7424,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3372⟩⟩,⟨⟨⟨Z190,Z3724,Z190,Z190⟩,⟨Z1108,(R Z6198 u10 10),Z1108,Z1108⟩,⟨Z2058,(R Z7055 u16 16),Z2058,Z2058⟩,⟨Z2781,(R Z7619 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z359,Z4224,Z359,Z359⟩,⟨Z1239,Z6586,Z1239,Z1239⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7225 u10 10),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u26 Z2959 26),(R (R Z7765 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4867 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1503 93),Z6806,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7333 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3158⟩,⟨⟨Z989,(R (R Z5765 u32 32) u96 96),Z989,Z989⟩,⟨Z1866,(R (R Z6926 u16 16) u104 104),Z1866,Z1866⟩,⟨Z2654,(R Z7455 u104 104),Z2654,Z2654⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33978 ok33978)
