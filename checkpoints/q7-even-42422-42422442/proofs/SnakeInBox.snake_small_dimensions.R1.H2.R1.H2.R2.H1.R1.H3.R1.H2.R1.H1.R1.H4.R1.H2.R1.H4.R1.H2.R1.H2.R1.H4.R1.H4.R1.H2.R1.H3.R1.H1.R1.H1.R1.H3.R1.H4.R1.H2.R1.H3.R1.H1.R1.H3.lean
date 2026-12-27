import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s29617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 7449485355) (lf 1135012667535654952) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644900102929432590) (lf 8560081958509419560968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 12349341752) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476787339) (lf 1008913530995081268) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 9372026976508780085344) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038938879508502) (lf 6494001588452941152268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461493) (lf 8707709969688055742500) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422740499) (lf 8855446040869469945872) (lf 3422740499) (lf 3422740499)) (node (lf 12819259563) (lf 950352990869733412) (lf 12819259563) (lf 12819259563)) (node (lf 15101305045) (lf 936836692953399310) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703804) (lf 9003074050948594499626) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1400995) (lf 1144050653250650140) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 14161510460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 8707709960891962720276) (lf 15638257831) (lf 15638257831)) (node (lf 3424585) (lf 9003074060844199149628) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7158066364012550996100) (lf 107214463729692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567661961254) (lf 7600923348458071916596) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 53331750412305) (lf 129751499767816) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 15570567272) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973575) (lf 1117002671837872200) (lf 1140973575) (lf 1140973575)) (node (lf 99517816152213) (lf 950356287794053132) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 6567833600744187363340) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 6936741474914936373286) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283269) (lf 16643981340) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723839311901) (lf 11006533668) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709622460577) (lf 8707800029585975410702) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162371) (lf 9002857881465015205936) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663461) (lf 123157382692916) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 16376389748) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487591464) (lf 855774099891798052) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490133) (lf 134154378182736) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 548904) (lf 13221666949) (lf 13221666949)) (node (lf 4362477585) (lf 8265069192104676802624) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573265) (lf 6567707499954620760076) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367650955440) (lf 6936741473815424745508) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 44531361882121) (lf 1008885487810871312) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 122606285078542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 8707691942095406694412) (lf 761931) (lf 761931)) (node (lf 9187586568371679461560) (lf 114360350015526) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139169) (lf 1080962874132037660) (lf 14564139169) (lf 14564139169)) (node (lf 17047224511) (lf 14161362986) (lf 17047224511) (lf 17047224511)) (node (lf 1990887) (lf 6272631656766815633428) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 6936804531906789441586) (lf 3293461) (lf 3293461))) (node (node (lf 31339370061833) (lf 138551887888456) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035269) (lf 720657313366704136) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 11141382182) (lf 15906726091) (lf 15906726091)) (lf 3342691))) (node (node (node (lf 9740205152082650513412) (lf 16107044899) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 8855365006862502707272) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 1062937482385784844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434528969722038816768052) (lf 6789203550022498926628) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 114908697043081) (lf 864770297587630096) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023605) (lf 122606553661476) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728667) (lf 8560226075896518934540) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 7231970447087142141994) (lf 2056427) (lf 2056427))) (node (node (lf 10478164980977407000588) (lf 954876376337989660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 14161428530) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906709733) (lf 6567833605142233874452) (lf 15906709733) (lf 15906709733)) (node (lf 3506485) (lf 7674728341350577111096) (lf 3506485) (lf 3506485))) (node (node (lf 7315365931) (lf 139653010145376) (lf 7315365931) (lf 7315365931)) (node (lf 7315480645) (lf 7010501413119470108680) (lf 7315480645) (lf 7315480645)) (node (lf 1135039063399416036) (lf 1044931881311469616) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 107212047613968) (lf 1204357) (lf 1204357)) (node (lf 4228259855) (lf 1135017065582231592) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092566125297862) (lf 8560117987306438590472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 1062952876890751036) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1946296333) (lf 954868685058244672) (lf 1946296333) (lf 1946296333)) (node (lf 64325255864341) (lf 950360685572194312) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023641) (lf 91268860657676) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618513076) (lf 8707718976887310499876) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46731190509587) (lf 9298239956233342550032) (lf 46731190509587) (lf 46731190509587)) (node (lf 16845791403) (lf 950362886474530852) (lf 16845791403) (lf 16845791403)) (node (lf 794719) (lf 6936714440123032567822) (lf 794719) (lf 794719)) (node (lf 1139544861982818492) (lf 8707664940288851722288) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88255274414891845003001860) (lf 13422362664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 14966833214) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 107762072190996) (lf 16577781927) (lf 16577781927)) (node (lf 3440973) (lf 107764890763326) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409392645) (lf 116559171977244) (lf 1409392645) (lf 1409392645)) (node (lf 532529) (lf 8855337974269622157364) (lf 532529) (lf 532529)) (node (lf 5436416017) (lf 6124958620587021942796) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107217) (lf 6272640672762163413028) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 927820697673220230) (lf 1080987068958376032) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916265447573) (lf 950362884863918092) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967257) (lf 7674638245168773726220) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 8560081975002093977638) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237127) (lf 105557411561500) (lf 1237127) (lf 1237127)) (node (lf 8389107741) (lf 1004399485067329574) (lf 8389107741) (lf 8389107741)) (node (lf 1013431976714698912) (lf 134149948997646) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 7674728336952530599984) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061863) (lf 139650057355316) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 6124949611188743929864) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 1062939682751217700) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391835) (lf 130857722298476) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446953) (lf 9298113881832055013440) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178546321) (lf 9002677717688710758412) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443662515) (lf 8707628904894762926116) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605750796) (lf 1143993478645252112) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4228276263) (lf 950362884998135822) (lf 4228276263) (lf 4228276263)) (node (lf 1007691) (lf 7231970430594467725324) (lf 1007691) (lf 1007691)) (node (lf 8389615731) (lf 6567833617236861780010) (lf 8389615731) (lf 8389615731))) (node (node (lf 972878685320429716) (lf 900825483422728220) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11806208975238779568176) (lf 950362887279837232) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 6936714443421567451156) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 101167015591986) (lf 3490077) (lf 3490077))) (node (node (lf 89464347826477860678582308) (lf 131955220676686) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128107132035209) (lf 765699906710355976) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 846770199171924010) (lf 16040943787) (lf 16040943787)) (lf 3285391))) (node (node (node (lf 13490004103) (lf 16644333688) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 8855392031758801862734) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 6125057699778824273932) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641320661) (lf 9002812838871671652388) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 97317584773257) (lf 1080943082922639376) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953526453) (lf 122607493185586) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 127552744914956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347516) (lf 9002857878166480322602) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478164998020038557708) (lf 1135020364117164060) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 7121298999747529801888) (lf 1044951124375568440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16443613413) (lf 9002803822876323872788) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 134152767569976) (lf 3350935) (lf 3350935))) (node (node (lf 7315267621) (lf 138555109113976) (lf 7315267621) (lf 7315267621)) (node (lf 7315431437) (lf 6494001586253917896712) (lf 7315431437) (lf 7315431437)) (node (lf 138554573168868) (lf 11812470832) (lf 138554573168868) (lf 138554573168868)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (node (lf 7449436199) (lf 1080987063388209192) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092016033906830) (lf 8560136001704948105224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 12751994942) (lf 1974385) (lf 1974385))) (node (node (lf 79174300680324) (lf 1080969474624847936) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987297813) (lf 950340894631034892) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 6936741460621285212172) (lf 1728663) (lf 1728663)) (node (lf 9298276040562678857908) (lf 8707800041680603316260) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981059645083369476) (lf 327708) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126004373065121946) (lf 950367284521107492) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827023) (lf 7674638246268285353998) (lf 1827023) (lf 1827023)) (node (lf 14093884496544365527102) (lf 8560118009296671146032) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026919682161262724) (lf 16107044904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 14161674320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 130851816718356) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408207) (lf 8707800059272789360708) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9463472261) (lf 131954482479132) (lf 9463472261) (lf 9463472261)) (node (lf 3288670225) (lf 8855392017465150701620) (lf 3288670225) (lf 3288670225)) (node (lf 62128917192777) (lf 6936615359831718608908) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 7010510435711887654948) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 1135039060579942512) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 950367282910494732) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711885013) (lf 96766418878476) (lf 16711885013) (lf 16711885013)) (node (lf 13872496542763149099064) (lf 7010591501604692099110) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805764233) (lf 131948911853596) (lf 10805764233) (lf 10805764233)) (node (lf 139101174472885) (lf 1071979318001647654) (lf 139101174472885) (lf 139101174472885)) (node (lf 942183) (lf 792721505279934484) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 8560226095687728234544) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999399) (lf 123158187999296) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 8559919828922833928200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052579048063176) (lf 828753601639153702) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (node (lf 12886352016) (lf 9298167925027583557696) (lf 12886352016) (lf 12886352016)) (node (lf 1080987069898621072) (lf 765699906978791436) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007157) (lf 6789194542823244169252) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015053) (lf 109960827043856) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437512784544570589206) (lf 950349691261059092) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1827037) (lf 8781496932788888633356) (lf 1827037) (lf 1827037)) (node (lf 17114833147) (lf 8560081977201117233194) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269787) (lf 1116998268757737500) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 1062965522348212272) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 9002749779680795328532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424553) (lf 9003074055346641010738) (lf 3424553) (lf 3424553))) (node (node (lf 3288686629) (lf 123159530176596) (lf 3288686629) (lf 3288686629)) (node (lf 8560262138234951729288) (lf 936836692550746120) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 1062942981286101034) (lf 1941613) (lf 1941613)) (lf 3457393))) (node (node (node (lf 13490069641) (lf 16912449603) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864371) (lf 8855446078252865290324) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 6789140486433576091660) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706483601589) (lf 7674674287159932289060) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6493974569610265067656) (lf 8855301925681393827856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 136352328261812) (lf 122608164274236) (lf 136352328261812) (lf 136352328261812)) (node (lf 8389402717) (lf 134149814779916) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245805) (lf 7674728333653995716650) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 123708011454609) (lf 1117009263874179100) (lf 123708011454609) (lf 123708011454609)) (node (lf 869298094524989600) (lf 14966784056) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16443547813) (lf 8707664924895688933396) (lf 16443547813) (lf 16443547813)) (node (lf 3473729) (lf 8560172059089269456956) (lf 3473729) (lf 3473729))) (node (node (lf 4093943821) (lf 927840484519739432) (lf 4093943821) (lf 4093943821)) (node (lf 12249124504285802479628) (lf 91268592222216) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584211023) (lf 1062947379332612146) (lf 7584211023) (lf 7584211023)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 1335324) (lf 1335435) (lf 1335435)) (node (lf 4228177935) (lf 1135039055815114792) (lf 4228177935) (lf 4228177935)) (node (lf 7583965263) (lf 107761266884616) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 1062963872007028816) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9463480452) (lf 1135012670153392192) (lf 9463480452) (lf 9463480452)) (node (lf 101716973740181) (lf 1004392886252634124) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023623) (lf 8560054939110678544396) (lf 2023623) (lf 2023623)) (node (lf 1040503) (lf 9003074047650059616292) (lf 1040503) (lf 1040503))) (node (node (lf 14295408787) (lf 13825064988) (lf 14295408787) (lf 14295408787)) (node (lf 35738221977629) (lf 1062965521542905892) (lf 35738221977629) (lf 35738221977629)) (node (lf 12986944728738600517712) (lf 103363622961166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 7010609521500759752752) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11208507526) (lf 105565196386356) (lf 11208507526) (lf 11208507526)) (node (lf 13893181639) (lf 1099008065611399276) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 792723705108496420) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375445) (lf 127557308317776) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 138551552344092) (lf 10000375941) (lf 10000375941)) (node (lf 7583703057) (lf 9298239976024551850036) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573321) (lf 720657313635139596) (lf 123709085573321) (lf 123709085573321)) (node (lf 132506789224625) (lf 91270471270436) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 26939175854089) (lf 810727101253779472) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 1071979316256817164) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843417) (lf 97865930522636) (lf 1843417) (lf 1843417)) (node (lf 136905641238713) (lf 103365233573926) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416458901) (lf 864790088797028380) (lf 12416458901) (lf 12416458901)) (node (lf 8523358271) (lf 1004407181917274154) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 1062937482922655764) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 9003074054247129382960) (lf 3490065) (lf 3490065))) (node (node (lf 57727649128485) (lf 139650862661696) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 720654014831771656) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465800) (lf 1044926383753330726) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 14227767363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281685136) (lf 9298276011418640646208) (lf 131954281685136) (lf 131954281685136)) (node (lf 1990867) (lf 855771899526365196) (lf 1990867) (lf 1990867)) (node (lf 66528306045013) (lf 8560081973902582349860) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 114909770817679) (lf 131951059927056) (lf 114909770817679) (lf 114909770817679)) (node (lf 8120639541) (lf 1062965520469164052) (lf 8120639541) (lf 8120639541)) (node (lf 1810587) (lf 104463000387596) (lf 1810587) (lf 1810587)) (node (lf 17114816755) (lf 8707664936990316838954) (lf 17114816755) (lf 17114816755))) (node (node (lf 33537051025429) (lf 1080973869248479260) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115691421857) (lf 14966718512) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 6936741465019331723284) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 9002857885863061717048) (lf 3162419) (lf 3162419))) (node (node (lf 4093992997) (lf 139652204838996) (lf 4093992997) (lf 4093992997)) (node (lf 647243) (lf 10738532360) (lf 647243) (lf 647243)) (node (lf 1024109) (lf 828759099197292592) (lf 1024109) (lf 1024109)) (lf 3277173))) (node (node (node (lf 10403029131) (lf 17046683715) (lf 10403029131) (lf 10403029131)) (node (lf 29140480991253) (lf 9298239993616737894484) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 8560027917512914272268) (lf 729111) (lf 729111)) (node (lf 136905641205973) (lf 101166076067876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674638256168252850312) (lf 8855337954478412857360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685041835) (lf 127558315409512) (lf 12685041835) (lf 12685041835)) (node (lf 6241820701) (lf 747685508603494414) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527037) (lf 8707800044979138199594) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352291) (lf 1117024657037197340) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1062965523153518652) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 7674674278363839266836) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 8707800054874742849596) (lf 3260741) (lf 3260741))) (node (node (lf 11068532865974057336844) (lf 927847081589604392) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 61028331806735) (lf 93467615510536) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090831) (lf 855785095008075832) (lf 132507192090831) (lf 132507192090831)) (lf 3539325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259879) (lf 1144019866924613672) (lf 4228259879) (lf 4228259879)) (node (lf 131405666967755) (lf 8707655911099364409352) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 882808891795603516) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476885643) (lf 1116999922052169780) (lf 11476885643) (lf 11476885643)) (node (lf 64325524332597) (lf 9372081019704308629600) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777875) (lf 6936723446222775697420) (lf 1777875) (lf 1777875)) (node (lf 139104664330421) (lf 9002857874867945439268) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013707411) (lf 9150593946049359642640) (lf 12013707411) (lf 12013707411)) (node (lf 12819194011) (lf 1004396186398179364) (lf 12819194011) (lf 12819194011)) (node (lf 16980386013) (lf 1071944681774759950) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 129753781469226) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1466531) (lf 1144052852273938460) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 14966816828) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 9002857866071852417044) (lf 16577847527) (lf 16577847527)) (node (lf 3457353) (lf 129754989428796) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 107215269134364) (lf 872488965) (lf 872488965)) (node (lf 11142328850567661928462) (lf 8855301945472603127860) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 62127843434513) (lf 134149546344456) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488242360368) (lf 1099008062188847212) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5301739535) (lf 1080980471888609364) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573477) (lf 1004399483322499084) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 6789194529629104635916) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 93469628776486) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087049461892) (lf 16912449564) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074909) (lf 14161313828) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714764496) (lf 114358739402766) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195139) (lf 103365904662576) (lf 3195139) (lf 3195139))) (node (node (lf 31338833174565) (lf 131953475846196) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 5239505895649074839560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 882795697656070180) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3539285) (lf 129757942218856) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 1597480) (lf 13221798021) (lf 13221798021)) (node (lf 7583834161) (lf 8855365002464456196160) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595473) (lf 6789068428839538032652) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085497268139327664) (lf 7010528450110397169700) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 44533509398541) (lf 1080943082922541072) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228325427) (lf 950349690858405902) (lf 4228325427) (lf 4228325427)) (node (lf 1007709) (lf 9002839847275296391180) (lf 1007709) (lf 1007709)) (node (lf 1121531562716496056) (lf 129753513033766) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139145) (lf 1116991671687872540) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 14966669354) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 6493992585651732906004) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 7674674294856513683506) (lf 3391773) (lf 3391773))) (node (node (lf 57728186064937) (lf 139651399532616) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455598217) (lf 81372987424776) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 792727003643379754) (lf 15906726059) (lf 15906726059)) (lf 3211625))) (node (node (node (lf 9740205152083120300038) (lf 16107462768) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16308936883) (lf 8855446071655795523656) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 1071944681640542220) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676543674628493180980) (lf 6936777502612443775012) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 97317584773261) (lf 900799095143464976) (lf 97317584773261) (lf 97317584773261)) (node (lf 66524279119913) (lf 122606956314666) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056395) (lf 8707800028486463782924) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 7674692304856976687146) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020038606868) (lf 1008919572671741980) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557171361) (lf 14966734898) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443580645) (lf 6789194534027151147028) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 127555697705016) (lf 3359031) (lf 3359031))) (node (node (lf 7315218445) (lf 136355548954736) (lf 7315218445) (lf 7315218445)) (node (lf 7315529797) (lf 8560027915313891016712) (lf 7315529797) (lf 7315529797)) (node (lf 131957302051044) (lf 1062946279820984368) (lf 131957302051044) (lf 131957302051044)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 9663963152) (lf 1335429) (lf 1335429)) (node (lf 7449485327) (lf 1008922871206674472) (lf 7449485327) (lf 7449485327)) (node (lf 8191291231262545068174) (lf 101164197019656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374734) (lf 1098981673909780540) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1946296333) (lf 954870336271843392) (lf 1946296333) (lf 1946296333)) (node (lf 33538661720085) (lf 950362884595482632) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777815) (lf 6494019602851450667020) (lf 1777815) (lf 1777815)) (node (lf 9298276040563618382004) (lf 104464611000356) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 46731190509573) (lf 9372026932528314974224) (lf 46731190509573) (lf 46731190509573)) (node (lf 855787295240175770) (lf 1004406082002976804) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778319) (lf 90169483231246) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 9002812845468741419056) (lf 2089087) (lf 2089087))) (node (node (lf 98967120789636) (lf 13825065000) (lf 98967120789636) (lf 98967120789636)) (node (lf 1026937276696404162) (lf 1062965523690389572) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 8707800032884510294036) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 114361960628286) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 116561319460892) (lf 4630618117) (lf 4630618117)) (node (lf 401425) (lf 9150485879449511854132) (lf 401425) (lf 401425)) (node (lf 7584096337) (lf 6272532573176966791180) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 6494001601647080685604) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113259362508938) (lf 1117015865977405536) (lf 113259362508938) (lf 113259362508938)) (node (lf 134702859493557) (lf 1004406080392364044) (lf 134702859493557) (lf 134702859493557)) (node (lf 8120901705) (lf 8560081960708442816524) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 8707655927592038826022) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805764245) (lf 109955994943516) (lf 10805764245) (lf 10805764245)) (node (lf 12953559221) (lf 950362886608748582) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976446263456) (lf 738678309751390228) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3514795) (lf 8560172052492199690288) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663433) (lf 109964048269376) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 6272523563778688778248) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 1098968479770247204) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 134156257230956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 62125695639569) (lf 9371900858127027437632) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353681) (lf 81373255860236) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880243) (lf 9002776810074652622884) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605734408) (lf 9664004112) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228177943) (lf 950363984509779982) (lf 4228177943) (lf 4228177943)) (node (lf 614427) (lf 7674692288364302270476) (lf 614427) (lf 614427)) (node (lf 8389615723) (lf 6789194546121779052586) (lf 8389615723) (lf 8389615723))) (node (node (lf 972878684649324680) (lf 927847081589604380) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11806208975238779568176) (lf 1004406082808283184) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 7010501419716539875348) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 9002857882564526833714) (lf 3522845) (lf 3522845))) (node (node (lf 1400875) (lf 136353267253326) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 792721504474628104) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250155) (lf 882798996190953514) (lf 16846250155) (lf 16846250155)) (lf 3375473))) (node (node (node (lf 9731907717) (lf 16644595832) (lf 9731907717) (lf 9731907717)) (node (lf 33538930286643) (lf 9371900865823608832078) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002018649834406084) (lf 6272631652368769122316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641320629) (lf 97867541135396) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 114909770817673) (lf 9150395787665754980368) (lf 114909770817673) (lf 114909770817673)) (node (lf 136902151184565) (lf 116010826072120) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 9003074034455920082956) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 103365502009386) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12953329809) (lf 1144027563506122780) (lf 12953329809) (lf 12953329809)) (node (lf 869299194305118384) (lf 1062965522885083192) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 96766955749396) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 7674701321951836094524) (lf 3375425) (lf 3375425))) (node (node (lf 4094042125) (lf 139654620758136) (lf 4094042125) (lf 4094042125)) (node (lf 12249124504285802479684) (lf 6789149491433807593480) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1957999) (lf 828760198708920370) (lf 1957999) (lf 1957999)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 878307490117713936) (lf 1335431) (lf 1335431)) (node (lf 4228210703) (lf 1117015860944044072) (lf 4228210703) (lf 4228210703)) (node (lf 1712209) (lf 103363220307976) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 1062957274937262148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174300680324) (lf 1080971125838446656) (lf 79174300680324) (lf 79174300680324)) (node (lf 93089501971846011145191444) (lf 116009215295500) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827015) (lf 7010528436916257636364) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 114360215797796) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 12080021532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126003272882405530) (lf 950373881590972452) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2089183) (lf 96766553096206) (lf 2089183) (lf 2089183)) (node (lf 14093884494345342271550) (lf 8707691961886615994416) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1026919682161262724) (lf 16643981352) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276495052932) (lf 1062977069569114216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642313) (lf 134150351650836) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440975) (lf 114362363281476) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000343173) (lf 136350381572124) (lf 10000343173) (lf 10000343173)) (node (lf 7583703081) (lf 9298113875234985246772) (lf 7583703081) (lf 7583703081)) (node (lf 53331750363153) (lf 7674485122781442850828) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057856721) (lf 7674593222366639472676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9346855575561) (lf 1135043458626453624) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 1062965519932293132) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777877) (lf 6789203536828359393292) (lf 1777877) (lf 1777877)) (node (lf 136905775554793) (lf 8560118003799113007142) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416458903) (lf 136347495235612) (lf 12416458903) (lf 12416458903)) (node (lf 138551351550132) (lf 14161330214) (lf 138551351550132) (lf 138551351550132)) (node (lf 106994141370981130044981282) (lf 801728704534691860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 114361021104176) (lf 3375377) (lf 3375377))) (node (node (lf 57727112241161) (lf 131954281152576) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 8707493781512778776584) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117024664621465828) (lf 846768000148668454) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (node (lf 16107700401) (lf 9150666030031676768320) (lf 16107700401) (lf 16107700401)) (node (lf 696403) (lf 792721504743063564) (lf 696403) (lf 696403)) (node (lf 66528306159701) (lf 6936768495413189017636) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88520417992841) (lf 113259361976336) (lf 88520417992841) (lf 88520417992841)) (node (lf 1515577) (lf 1004392886789505044) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 9002857861673805905932) (lf 1810643) (lf 1810643)) (node (lf 16980599027) (lf 8707655929791062081578) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269907) (lf 1135012667535654940) (lf 1269907) (lf 1269907)) (node (lf 1441187618913452080) (lf 1062972119417978928) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876069) (lf 90169885884436) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 129754318340146) (lf 3457325) (lf 3457325))) (node (node (lf 4094042155) (lf 131955623329876) (lf 4094042155) (lf 4094042155)) (node (lf 8560262142083443769480) (lf 1044923083607834632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389533805) (lf 1071950180540858410) (lf 8389533805) (lf 8389533805)) (lf 3482023))) (node (node (node (lf 900799099506311300) (lf 16913031292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661834789) (lf 9150593983432754987092) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002017000365523092) (lf 6936714439023520940044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028069) (lf 8560118002699601379364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674566190327676371080) (lf 9150449830861283524624) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819341491) (lf 116011228725310) (lf 12819341491) (lf 12819341491)) (node (lf 6510321693) (lf 720657313769357326) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245757) (lf 8560172049193664806954) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 123158188531856) (lf 1135023662652096540) (lf 123158188531856) (lf 123158188531856)) (node (lf 565315) (lf 950367286131720252) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 9002812830075578630164) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 8707746011679214305340) (lf 3506497) (lf 3506497))) (node (node (lf 7315365925) (lf 1008905279020367912) (lf 7315365925) (lf 7315365925)) (node (lf 12249124504285399777292) (lf 7231889363602151653384) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8523735143) (lf 1098976176351641650) (lf 8523735143) (lf 8523735143)) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 1597468) (lf 1597579) (lf 1597579)) (node (lf 7449600039) (lf 1135043453861691432) (lf 7449600039) (lf 7449600039)) (node (lf 5436465169) (lf 8560226073697495678984) (lf 5436465169) (lf 5436465169)) (node (lf 13577312605488510992464) (lf 13959954512) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9664831620) (lf 1135014321366990912) (lf 9664831620) (lf 9664831620)) (node (lf 103915996995749) (lf 950350790235832332) (lf 103915996995749) (lf 103915996995749)) (node (lf 1630359) (lf 8707628891700623392780) (lf 1630359) (lf 1630359)) (node (lf 16712130803) (lf 129753378816036) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925125) (lf 14227767324) (lf 12147925125) (lf 12147925125)) (node (lf 68723839311925) (lf 1062972118612672548) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585320401457348696) (lf 7674701296663068655630) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555359906676926) (lf 7231970450385677025328) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15436406946) (lf 109963242962996) (lf 15436406946) (lf 15436406946)) (node (lf 15503794375) (lf 15839420524) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820872) (lf 801730904363253796) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391829) (lf 9003074071839315427408) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 139651063988252) (lf 11074117765) (lf 11074117765)) (node (lf 4362477609) (lf 9298276004821570879540) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595529) (lf 6051198665889813790732) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587536) (lf 6494019616045590200356) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44531361898505) (lf 864770297587531792) (lf 44531361898505) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 1098994316951322636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885001) (lf 6936804511016068513804) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 8560145025396877279270) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416360585) (lf 900818886352863260) (lf 12416360585) (lf 12416360585)) (node (lf 8523358271) (lf 1062965521945559082) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1098966279941685268) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 129754184122416) (lf 3522833) (lf 3522833))) (node (node (lf 31338833158153) (lf 116561655005256) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 6051171642093026263048) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621449416) (lf 1062940782262845478) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3195235))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (node (lf 131954281685136) (lf 9372062987713613070400) (lf 131954281685136) (lf 131954281685136)) (node (lf 1728659) (lf 882793497290637324) (lf 1728659) (lf 1728659)) (node (lf 66528305913909) (lf 8707655926492527198244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114910844559503) (lf 136349106503696) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362543145) (lf 1098994317488193556) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 7674728317161321299980) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 97867943788586) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537051025421) (lf 1117002666804314140) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115691389105) (lf 950363986925699122) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693637) (lf 8707628896098669903892) (lf 7315693637) (lf 7315693637)) (node (lf 3326259) (lf 103366441533496) (lf 3326259) (lf 3326259))) (node (node (lf 2885984269) (lf 131956428636256) (lf 2885984269) (lf 2885984269)) (node (lf 15772278987) (lf 6125057697579801018376) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091627) (lf 846773497706807344) (lf 139104396091627) (lf 139104396091627)) (lf 3309941))) (node (node (node (lf 11476770955) (lf 17047249022) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 9372026969911710318676) (lf 64324987412517) (lf 64324987412517)) (node (lf 974931) (lf 8707601870102859120652) (lf 974931) (lf 974931)) (node (lf 136905641205941) (lf 7231970443788607258660) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7674638256168252833928) (lf 8265069165716397735952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685041819) (lf 129756533358700) (lf 12685041819) (lf 12685041819)) (node (lf 1024093) (lf 765699907113009166) (lf 1024093) (lf 1024093)) (node (lf 139104664395965) (lf 114360618450986) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 417827) (lf 1135039055815114780) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1062972120223285308) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8707691946493453205524) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 114361826410556) (lf 3293509) (lf 3293509))) (node (node (lf 3288686631) (lf 1008911876090232872) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929465414) (lf 6789194527430081380360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 1044936279357980728) (lf 140203907735783) (lf 140203907735783)) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 3288653839) (lf 954873077803057192) (lf 3288653839) (lf 3288653839)) (node (lf 131405666967751) (lf 96766150443016) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017742) (lf 936852087324147772) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13624500363) (lf 1135014320561684532) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 9298276037806919712880) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827033) (lf 8560036924712169029644) (lf 1827033) (lf 1827033)) (node (lf 134705544077493) (lf 103365099356196) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7748434236364146507923) (lf 9298167898639304491024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845889707) (lf 950356289404665892) (lf 16845889707) (lf 16845889707)) (node (lf 16980353237) (lf 10738581518) (lf 16980353237) (lf 16980353237)) (node (lf 1139548160517701820) (lf 134151828045866) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351717) (lf 12080021544) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 1062972120357503038) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 103364025614356) (lf 16040911047) (lf 16040911047)) (node (lf 3375437) (lf 130854501072956) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483101701) (lf 109962102112284) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 9150449850652492824628) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 720654015100207116) (lf 6510223433) (lf 6510223433)) (node (lf 13577312604388730732592) (lf 15839002732) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113809185431691) (lf 1117009268907638868) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573461) (lf 950357387305697292) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 6936768482219049484300) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 6789194543922755797030) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 17046683676) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 11006631972) (lf 8389107765) (lf 8389107765)) (node (lf 8302034753247350751392) (lf 129751902421006) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 7674701315354766327856) (lf 3285391) (lf 3285391))) (node (node (lf 22542605918217) (lf 136351522422836) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 720652915320127496) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 936838893184614436) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359063) (lf 130857453863016) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006706695) (lf 12080930868) (lf 1006706695) (lf 1006706695)) (node (lf 7583703057) (lf 9150512907644345892928) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353737) (lf 6936642381429482881036) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852679219) (lf 7674611236765148987428) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398537) (lf 1116971880478375952) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825623079) (lf 1004392886386851854) (lf 3825623079) (lf 3825623079)) (node (lf 761883) (lf 101164465455116) (lf 761883) (lf 761883)) (node (lf 1121530463204868280) (lf 130853024677926) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 828750302433935496) (lf 1135006070465789980) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738356228145) (lf 1004400585250062384) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892515) (lf 6567779561946705330196) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 8707691962986127622194) (lf 3440925) (lf 3440925))) (node (node (lf 57727649128457) (lf 116562057658446) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 738678308946083848) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 801734202898137130) (lf 16846282987) (lf 16846282987)) (lf 3309929))) (node (node (node (lf 9740205152083120300036) (lf 16107044931) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308920467) (lf 9298276015816687157320) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 1098966279404814348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187076642734132) (lf 7674647265562168016932) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 114909770817677) (lf 927820693310341136) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524816023593) (lf 116010289201200) (lf 66524816023593) (lf 66524816023593)) (node (lf 1663131) (lf 114358605185036) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 8560136020396645777450) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164998020038606860) (lf 1080977167783411740) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557105825) (lf 950363987328352312) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241477) (lf 6936768486617095995412) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 9003074058645175894072) (lf 3424567) (lf 3424567))) (node (node (lf 4094042149) (lf 138554572243056) (lf 4094042149) (lf 4094042149)) (node (lf 5436383245) (lf 8707601867903835865096) (lf 5436383245) (lf 5436383245)) (node (lf 138554573168874) (lf 1071953479075741744) (lf 138554573168874) (lf 138554573168874)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1597573) (lf 1597573)) (node (lf 4228210727) (lf 1117009263874179112) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125297806) (lf 7231970428395444469768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788341966) (lf 12617777212) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 139277) (lf 1008911880586788928) (lf 139277) (lf 139277)) (node (lf 64325524299813) (lf 1044951121154342920) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728711) (lf 6567806579146423091212) (lf 1728711) (lf 1728711)) (node (lf 9150688575524852891828) (lf 107763145932836) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801187861) (lf 9298275985030361579536) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065187498) (lf 950363985986175012) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1040479) (lf 6936741461720796839950) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 97868346441776) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125356406513826) (lf 14227767336) (lf 125356406513826) (lf 125356406513826)) (node (lf 954873085387358340) (lf 1098994320709419076) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 9003074038853966594068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 129755123646526) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 123158389325852) (lf 2483200005) (lf 2483200005)) (node (lf 925745) (lf 9150512901047276126260) (lf 925745) (lf 925745)) (node (lf 6510223377) (lf 6493893502061884063756) (lf 6510223377) (lf 6510223377)) (node (lf 132507192074449) (lf 6789149506826970382372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113259362508934) (lf 1135030264486920288) (lf 113259362508934) (lf 113259362508934)) (node (lf 101716973625493) (lf 950363984375562252) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272277) (lf 8707655913298387664908) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466033208) (lf 96768163708966) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10134659209) (lf 113254932480028) (lf 10134659209) (lf 10134659209)) (node (lf 16980123837) (lf 1044957720237375526) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 747685509006147604) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 8707746005082144538672) (lf 3211529) (lf 3211529))) (node (node (lf 57727649128487) (lf 113262583201856) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 6493884492663606050824) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 11007164452) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375457) (lf 134156391448686) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 13423108168) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446929) (lf 8855446067257749012544) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008921229322158224) (lf 738678309214519308) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846315699) (lf 93469494558756) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 98965710602256) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437260579666500304918) (lf 1004407180038225934) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1007643) (lf 8560136003903971360780) (lf 1007643) (lf 1007643)) (node (lf 8523833459) (lf 6936768498711723900970) (lf 8523833459) (lf 8523833459))) (node (node (lf 972878685320429704) (lf 954868679756480540) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1441187619047702584) (lf 950367285326413872) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 7674584206371291693076) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 103366038880306) (lf 3195173) (lf 3195173))) (node (node (lf 15771984011) (lf 138552290541646) (lf 15771984011) (lf 15771984011)) (node (lf 7969930299079227113608) (lf 828750301493657608) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 936842191719497770) (lf 15772246187) (lf 15772246187)) (lf 3408241))) (node (node (node (lf 110510650499205) (lf 16912449571) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339638579237) (lf 8855446074954330406990) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 6493992581253686394892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 6936804524210208047140) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114910844559497) (lf 9297969740255699828752) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622837) (lf 122607895838776) (lf 16711622837) (lf 16711622837)) (node (lf 6510321749) (lf 129751768203276) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050138345532) (lf 8707718980185845383210) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15100813457) (lf 1008922871206674460) (lf 15100813457) (lf 15100813457)) (node (lf 869299194305118368) (lf 1062972119954849848) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676901) (lf 6789203541226405904404) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 104466221613116) (lf 3408193) (lf 3408193))) (node (node (lf 7315365937) (lf 139654889193596) (lf 7315365937) (lf 7315365937)) (node (lf 12249052440094292082700) (lf 7010510420318724866056) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 69826572574799) (lf 846774597218435122) (lf 69826572574799) (lf 69826572574799)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 1008913528579162128) (lf 1597575) (lf 1597575)) (node (lf 7449600043) (lf 1135030259721961512) (lf 7449600043) (lf 7449600043)) (node (lf 5436465225) (lf 8560145008904202862600) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946225) (lf 13154648132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79174300680324) (lf 1116998271643877440) (lf 79174300680324) (lf 79174300680324)) (node (lf 93091568025198314593222676) (lf 122606285062156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2023647) (lf 7231889365801174908940) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 8707908128071660404772) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981059645553156100) (lf 12885426204) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1126004372394033306) (lf 1044951123033391140) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843297) (lf 101164599672846) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 9002839867066505691184) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368103) (lf 16912449576) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 15571083368) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 747687708834709540) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457359) (lf 129755526299716) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 136352529055772) (lf 11074084997) (lf 11074084997)) (node (lf 4362477585) (lf 9298167918430513791028) (lf 4362477585) (lf 4362477585)) (node (lf 62127843385361) (lf 8781289767206029213708) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856689) (lf 8560036937906308562980) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175854093) (lf 9663905808) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859460773) (lf 1062972117002059788) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272265) (lf 8707664920497642422284) (lf 15101272265) (lf 15101272265)) (node (lf 136905775456441) (lf 101166210285606) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376969) (lf 138546786926620) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 1004399485335765034) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 828750302298963988) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 8707908134668730171440) (lf 3408145) (lf 3408145))) (node (node (lf 31339370061861) (lf 136352327729216) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485861384) (lf 76974940848136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 855775199403425830) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 14227767331) (lf 11208417415) (lf 11208417415)) (node (lf 16107577488) (lf 9298239982621621616704) (lf 16107577488) (lf 16107577488)) (node (lf 1745107) (lf 801728703997820940) (lf 1745107) (lf 1745107)) (node (lf 68727597867093) (lf 7010555471708161441828) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316511015049) (lf 116557896908816) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362543157) (lf 950356288330924052) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 103363488743436) (lf 1810635) (lf 1810635)) (node (lf 16980599019) (lf 9002803834970951778346) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269899) (lf 927851479636181020) (lf 1269899) (lf 1269899)) (node (lf 106115691421881) (lf 1098994319367241776) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315726437) (lf 6494019607249497178132) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 134152364916786) (lf 3359023) (lf 3359023))) (node (node (lf 3288686605) (lf 136353669906516) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443753096) (lf 1062937482117349384) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389533805) (lf 1098971778305130538) (lf 8389533805) (lf 8389533805)) (lf 3506545))) (node (node (node (lf 2885804043) (lf 17046683683) (lf 2885804043) (lf 2885804043)) (node (lf 33538661834773) (lf 9298167936022699835476) (lf 33538661834773) (lf 33538661834773)) (node (lf 729159) (lf 7010501415318493364236) (lf 729159) (lf 729159)) (node (lf 139104933028053) (lf 8707691955289546227748) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638247921714299016) (lf 9298023783451228373008) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12819341483) (lf 122608298491966) (lf 12819341483) (lf 12819341483)) (node (lf 761941) (lf 81373390077966) (lf 761941) (lf 761941)) (node (lf 139105067180221) (lf 107763548586026) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 303139) (lf 1144030862041055260) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 950373883201585212) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 97866467393556) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522881) (lf 107764756545596) (lf 3522881) (lf 3522881))) (node (node (lf 7315169293) (lf 1080962874132037672) (lf 7315169293) (lf 7315169293)) (node (lf 12249124504285802430476) (lf 7674611221371986198536) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8523735119) (lf 11946688562) (lf 8523735119) (lf 8523735119)) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 10939072540) (lf 1335443) (lf 1335443)) (node (lf 7449403407) (lf 1144052852273938472) (lf 7449403407) (lf 7449403407)) (node (lf 53331750412361) (lf 114358336749576) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992432) (lf 1062977066146562152) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171471) (lf 927851487487967304) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 1004393985764278284) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023575) (lf 9002776796880513089548) (lf 2023575) (lf 2023575)) (node (lf 17114800375) (lf 134151425392676) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408773) (lf 15033171996) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 1071972720797663268) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 104463134605326) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148553160883421374) (lf 8560136023695180660784) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 126455045701766) (lf 113261777895476) (lf 126455045701766) (lf 126455045701766)) (node (lf 13490512007) (lf 15839518828) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 828752502127525924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424597) (lf 129756331606096) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 327715) (lf 13221601413) (lf 13221601413)) (node (lf 3288670225) (lf 9150485886046581620800) (lf 3288670225) (lf 3288670225)) (node (lf 114912858284177) (lf 6272559594774731063308) (lf 114912858284177) (lf 114912858284177)) (node (lf 1085498367919587504) (lf 6567806592340562624548) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 44533509398543) (lf 900799095143366672) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759972) (lf 14161117196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777865) (lf 7231952416195958210572) (lf 1777865) (lf 1777865)) (node (lf 1121531563521933496) (lf 104464745218086) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416458889) (lf 927840484519739420) (lf 12416458889) (lf 12416458889)) (node (lf 1040447) (lf 1062972119015325738) (lf 1040447) (lf 1040447)) (node (lf 1876131) (lf 10738630676) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 130853695766576) (lf 3178773) (lf 3178773))) (node (node (lf 57728185999397) (lf 131954818023496) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 6493893499862860808200) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 1071947981517602854) (lf 16040960235) (lf 16040960235)) (lf 3260771))) (node (node (node (lf 40134926016521) (lf 15033720928) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 9372081002112122585152) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 936836692819181580) (lf 1744981) (lf 1744981)) (node (lf 68727329300565) (lf 9002803831672416895012) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88520417976457) (lf 138548129792016) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705081) (lf 14161182740) (lf 8120705081) (lf 8120705081)) (node (lf 1826971) (lf 8707745985290935238668) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 8707691958588081111082) (lf 2089211) (lf 2089211))) (node (node (lf 33537050976269) (lf 1135017065582231580) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691389089) (lf 1062965522482430002) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852564549) (lf 9002776801278559600660) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 7674701319752812838968) (lf 3375413) (lf 3375413))) (node (node (lf 7315218469) (lf 136354475212896) (lf 7315218469) (lf 7315218469)) (node (lf 13893197963) (lf 6272631650169745866760) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 882802294725836848) (lf 139104396091621) (lf 139104396091621)) (lf 3375481))) (node (node (node (lf 13624254603) (lf 98966985670696) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 9298276022413756923988) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 9002749775282748817420) (lf 974919) (lf 974919)) (node (lf 136905641074869) (lf 7674692301558441803812) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1204243) (lf 8855364976076177129488) (lf 1204243) (lf 1204243)) (node (lf 12684976283) (lf 1826976) (lf 12684976283) (lf 12684976283)) (node (lf 761885) (lf 792721504877281294) (lf 761885) (lf 761885)) (node (lf 139104127525053) (lf 8707908131370195288106) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351843) (lf 1144046255204073500) (lf 1351843) (lf 1351843)) (node (lf 5704851525) (lf 1071979319478042684) (lf 5704851525) (lf 5704851525)) (node (lf 16577798375) (lf 9002839851673342902292) (lf 16577798375) (lf 16577798375)) (node (lf 3375433) (lf 8707908141265799938108) (lf 3375433) (lf 3375433))) (node (node (lf 4228259883) (lf 1080969471201902632) (lf 4228259883) (lf 4228259883)) (node (lf 100948774286038799349235726) (lf 7231916385199915925512) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058063) (lf 1062950677867495480) (lf 132507192058063) (lf 132507192058063)) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 7449485351) (lf 1008916274136809512) (lf 7449485351) (lf 7449485351)) (node (lf 131405666967695) (lf 7674674271766769500168) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374758) (lf 1044938478381236284) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1155085) (lf 900825489529700416) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 950349690455752712) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777863) (lf 8781397853597086302220) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513108) (lf 8560145024297365651492) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 9371954874934276915216) (lf 1220629) (lf 1220629)) (node (lf 12013887643) (lf 1004399484933111844) (lf 12013887643) (lf 12013887643)) (node (lf 138553499295956) (lf 6493992582353198022670) (lf 138553499295956) (lf 138553499295956)) (node (lf 9335178535360133824700) (lf 6789203556619568693296) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3557105701) (lf 12885426216) (lf 3557105701) (lf 3557105701)) (node (lf 125907571875973) (lf 14161526846) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 104463537258516) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 134153036005436) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 109964249595932) (lf 4630585349) (lf 4630585349)) (node (lf 401449) (lf 9371810779537410097204) (lf 401449) (lf 401449)) (node (lf 7583965257) (lf 6051171644292049518604) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 16375873652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79174434898054) (lf 1135023667417153620) (lf 79174434898054) (lf 79174434898054)) (node (lf 103916265447589) (lf 950360685840629772) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288969) (lf 7231916387398939181068) (lf 6510288969) (lf 6510288969)) (node (lf 66528306077753) (lf 6936768496512700645414) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237139) (lf 98959536488476) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 14966620196) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714764448) (lf 130851414065166) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3318163) (lf 104465416306736) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241189) (lf 138550545711156) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 6051162634893771505672) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1044925284241702948) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424599) (lf 134155988795496) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (node (lf 35737416572945) (lf 9371873836529263165504) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 8707529812508821061644) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 8560054952304818077732) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389073414974177288) (lf 1134986279256293392) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228325415) (lf 1004393985898496014) (lf 4228325415) (lf 4228325415)) (node (lf 1007699) (lf 7010609501709550452748) (lf 1007699) (lf 1007699)) (node (lf 8523849851) (lf 134151559610406) (lf 8523849851) (lf 8523849851))) (node (node (lf 972865490509791368) (lf 1144013269854748700) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738222010417) (lf 1004403883784994864) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 6789140490831622602772) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 9002839868166017318962) (lf 3473693) (lf 3473693))) (node (node (lf 57728185999369) (lf 123159127523406) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 747685508200841224) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 828755800662409258) (lf 16040943819) (lf 16040943819)) (lf 3342697))) (node (node (node (lf 9731907719) (lf 16107724912) (lf 9731907719) (lf 9731907719)) (node (lf 1089970077883973778) (lf 8265096221399022469198) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726246480931749908) (lf 10738565132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028083) (lf 8707664933691781955620) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114910844559501) (lf 1008885487810969616) (lf 114910844559501) (lf 114910844559501)) (node (lf 11511308769138242388008) (lf 122607358967856) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 2056347) (lf 8707908114877520871436) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 8707709972986590625834) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 85837127663780156267462668) (lf 1117005965339246620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288670369) (lf 1004407182856798264) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638241445) (lf 8707655917696434176020) (lf 15638241445) (lf 15638241445)) (node (lf 3277113) (lf 129754720993336) (lf 3277113) (lf 3277113))) (node (node (lf 3288637453) (lf 139654083887216) (lf 3288637453) (lf 3288637453)) (node (lf 7315529741) (lf 90169080578056) (lf 7315529741) (lf 7315529741)) (node (lf 138554371817700) (lf 1098975076840013872) (lf 138554371817700) (lf 138554371817700)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1138823) (lf 1138823)) (node (lf 2886000655) (lf 1135023662652096552) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125265038) (lf 7674692286165279014920) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696983758) (lf 936853186835775550) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 237581) (lf 1008913531800387648) (lf 237581) (lf 237581)) (node (lf 64325524299797) (lf 1004380791624548364) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 6789167508031340363788) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 8560226089090658467876) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10182981046450943836164) (lf 9372080975723843518480) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004373065187482) (lf 1004407181514620964) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1843423) (lf 93468018163726) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 6936804530807277813808) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125355399856260) (lf 15033172008) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026930679425286276) (lf 14161576004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 129752305074196) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 134153170223166) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630683653) (lf 131952334995484) (lf 4630683653) (lf 4630683653)) (node (lf 4362477609) (lf 8265096207105371308084) (lf 4362477609) (lf 4362477609)) (node (lf 7583965201) (lf 6789041407241773760524) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074417) (lf 6936723459416915230756) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113259295359110) (lf 1117024662070427760) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702591025317) (lf 1004407179904008204) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368585) (lf 9002803818478277361676) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543862660726840) (lf 6936804525309719674918) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416376981) (lf 123151745089564) (lf 12416376981) (lf 12416376981)) (node (lf 16980091061) (lf 1062965521677123622) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 765699907515662356) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 107763951239216) (lf 3293449) (lf 3293449))) (node (node (lf 31338833174537) (lf 116561118134336) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 6936606350433440595976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803273) (lf 792724804620124198) (lf 136905372803273) (lf 136905372803273)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 13423370312) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607889) (lf 9150593972437638709312) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898670224) (lf 747685508469276684) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056519836713138) (lf 6567833613938326896676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417992845) (lf 105562780467216) (lf 88520417992845) (lf 88520417992845)) (node (lf 11437512784544570687526) (lf 1071979316391034894) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 104576584825608356753915930) (lf 8707709956493916209164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833451) (lf 7231916403891613597738) (lf 8523833451) (lf 8523833451))) (node (node (lf 972878685320413320) (lf 1080969471201902620) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1441187619047702576) (lf 1044957720908464176) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 8707601874500905631764) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 104465550524466) (lf 3260709) (lf 3260709))) (node (node (lf 128654337392778) (lf 139651802185806) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560226109437932765320) (lf 846764700003172360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 1044928582776586282) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441009))) (node (node (node (lf 13490004101) (lf 16912769148) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579221) (lf 9298276019115222040654) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 6567779557548658819084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 7010591500505180471332) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114910844690577) (lf 7379562399781945344016) (lf 114910844690577) (lf 114910844690577)) (node (lf 16711688377) (lf 116011094507580) (lf 16711688377) (lf 16711688377)) (node (lf 794717) (lf 130851279847436) (lf 794717) (lf 794717)) (node (lf 14020088509751603462204) (lf 104465013653546) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15101075617) (lf 1080980466318344220) (lf 15101075617) (lf 15101075617)) (node (lf 869299194036617376) (lf 14161477688) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443547845) (lf 7674647256766074994708) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 7674728343549600366652) (lf 3440961) (lf 3440961))) (node (node (lf 7315267597) (lf 900818886352863272) (lf 7315267597) (lf 7315267597)) (node (lf 12249124497688330010636) (lf 8560036922513145774088) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 8523751535) (lf 855781796473192498) (lf 8523751535) (lf 8523751535)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 1080971122617221136) (lf 1204363) (lf 1204363)) (node (lf 7449436175) (lf 1144037459110920232) (lf 7449436175) (lf 7449436175)) (node (lf 6510223439) (lf 8707745983091911983112) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913457) (lf 1044949473497514064) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9664831626) (lf 1116999922857476160) (lf 9664831626) (lf 9664831626)) (node (lf 101716973740197) (lf 950349690724188172) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826967) (lf 7674611223571009454092) (lf 1826967) (lf 1826967)) (node (lf 991351) (lf 127554355527716) (lf 991351) (lf 991351))) (node (node (lf 12147925139) (lf 13422362652) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 1044957720103157796) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 7231970431693979353102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 101166881374256) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 335911) (lf 17046683688) (lf 335911) (lf 335911)) (node (lf 5302198343) (lf 1071986468652433516) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 765702107344224292) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490127) (lf 134153572876356) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221568645) (lf 138549404860444) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 9150666023434607001652) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192721) (lf 78074720927756) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 8707610890496253411364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44531361898509) (lf 79167521783824) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460757) (lf 1071972719187050508) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950553) (lf 9002812825677532119052) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 7010609516003201613862) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805747849) (lf 139646432772124) (lf 10805747849) (lf 10805747849)) (node (lf 532543) (lf 1004406082405629994) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 846764700808478740) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 127555160834096) (lf 3457297) (lf 3457297))) (node (node (lf 26940786647049) (lf 138551351017536) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 5460875831733246869512) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 936839992696242214) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 14228414548) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685136) (lf 9372026958916594040896) (lf 131954281685136) (lf 131954281685136)) (node (lf 1728707) (lf 846764700271607820) (lf 1728707) (lf 1728707)) (node (lf 68727597867061) (lf 7231916400593078714404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97317584773263) (lf 123154966773776) (lf 97317584773263) (lf 97317584773263)) (node (lf 3825639465) (lf 950362885400789012) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 8707718963693170966540) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 96768432144426) (lf 2072827) (lf 2072827))) (node (node (lf 15944730714125) (lf 954873077803057180) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 14161412144) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 6789167512429386874900) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 8707709980683172020280) (lf 3457327) (lf 3457327))) (node (node (lf 7315267627) (lf 138552693194836) (lf 7315267627) (lf 7315267627)) (node (lf 1663051) (lf 1098966279136378888) (lf 1663051) (lf 1663051)) (node (lf 925805) (lf 11409817642) (lf 925805) (lf 925805)) (lf 3539313))) (node (node (node (lf 9597722763) (lf 17046986878) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299827) (lf 9150666041026793046100) (lf 64325524299827) (lf 64325524299827)) (node (lf 974937) (lf 7674584201973245181964) (lf 974937) (lf 974937)) (node (lf 139104933028021) (lf 9002839860469435924516) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 8265042144118633463824) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819341467) (lf 116011631378500) (lf 12819341467) (lf 12819341467)) (node (lf 8389369941) (lf 738678309348737038) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 8560226092389193351210) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 1135030259721961500) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1044951124644003900) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 6936804515414115024916) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 8560226102284798001212) (lf 3547567) (lf 3547567))) (node (node (lf 7315365901) (lf 1116991671687872552) (lf 7315365901) (lf 7315365901)) (node (lf 1695823) (lf 8560054936911655288840) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 846777895753318456) (lf 140203907735787) (lf 140203907735787)) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 13086556188) (lf 1597587) (lf 1597587)) (node (lf 7449600015) (lf 7379562419573154644020) (lf 7449600015) (lf 7449600015)) (node (lf 62128917192783) (lf 127552476479496) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225344864161882050265136) (lf 1099005863165591656) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1140973579) (lf 1008916280780783688) (lf 1140973579) (lf 1140973579)) (node (lf 134702859460787) (lf 1004396184787566604) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002143725928598) (lf 93467883945996) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130791) (lf 6494019617145101828134) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295670933) (lf 16107044892) (lf 14295670933) (lf 14295670933)) (node (lf 8389140541) (lf 1071979317867429924) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457315920) (lf 107761669537806) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 8707709976285125509168) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 126455045701766) (lf 116560312827956) (lf 126455045701766) (lf 126455045701766)) (node (lf 15503843527) (lf 16376291444) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 846766900637040676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473749) (lf 130855843250256) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 1335336) (lf 11074183301) (lf 11074183301)) (node (lf 7583703081) (lf 9371846814931498893376) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353743) (lf 6493920523659648335884) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919390896) (lf 6789167521225479897124) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 26939175837705) (lf 927820693310242832) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424759956) (lf 14966423564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2040025) (lf 7674674273965792755724) (lf 2040025) (lf 2040025)) (node (lf 1121531563521802424) (lf 8560226090190170095654) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563942537) (lf 1008905279020367900) (lf 14563942537) (lf 14563942537)) (node (lf 17114341567) (lf 1071979318270083114) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 6125057704176870785044) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 134152230699056) (lf 3277077) (lf 3277077))) (node (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 6567680476157833232392) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 1098969579281874982) (lf 16846266603) (lf 16846266603)) (lf 3309923))) (node (node (node (lf 79791760605864921497911300) (lf 15033983072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11289920812058490978322) (lf 8265069196502723313736) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 64327135043605) (lf 1044923083876270092) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 96768029491236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97316510998665) (lf 139647641436176) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 14966489108) (lf 8120639529) (lf 8120639529)) (node (lf 2056403) (lf 107761535320076) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 101166478721066) (lf 2056435) (lf 2056435))) (node (node (lf 10478020865789331144716) (lf 1144024264971190300) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691323553) (lf 1062972119552196658) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852564517) (lf 93468420816916) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 104465953177656) (lf 3424565) (lf 3424565))) (node (node (lf 4093992973) (lf 138553498501216) (lf 4093992973) (lf 4093992973)) (node (lf 1053955576127045770) (lf 6493992579054663139336) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 936845490254381104) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408249))) (node (node (node (lf 10403045515) (lf 954870335466537012) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 9298240000213807661152) (lf 33538930286629) (lf 33538930286629)) (node (lf 974871) (lf 90169349013516) (lf 974871) (lf 974871)) (node (lf 139104664461525) (lf 8560136017098110894116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422724115) (lf 9150539902853831098384) (lf 3422724115) (lf 3422724115)) (node (lf 16845873323) (lf 1004393987374891044) (lf 16845873323) (lf 16845873323)) (node (lf 8389369885) (lf 801728704132038670) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703836) (lf 127554758180906) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368227) (lf 1135043453861691420) (lf 1368227) (lf 1368227)) (node (lf 6778691653) (lf 1098994320172548156) (lf 6778691653) (lf 6778691653)) (node (lf 15638257863) (lf 101165002326036) (lf 15638257863) (lf 15638257863)) (node (lf 3408201) (lf 127555966140476) (lf 3408201) (lf 3408201))) (node (node (lf 3288686607) (lf 1116998268757737512) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644900102929465358) (lf 7674638242969750470664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 1098979474886524984) (lf 140203907735759) (lf 140203907735759)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p29617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c3e85033891640ca86ac69f0b4a1aea235c50921a90e0e1c1846aa21b0bb433b91098e02442435f50a78cea429a885c76b06a142de22a8505216d441623c84772209182e75481c70c1544262ee85db2131441e1178352a2030b948805105832e0b42881c43b02f1435686a90bea20308bc1a850ff90061d5e3e98756a1fb115485b50f38d5a1fbe87987eea1f7415c3b650e3a1c61ab2831c50d20c543e63368550a1ef0c641a650bd8a1213c436390bca1eb043427c865b208143ce3f887dea1e31d243db87f6a1df12cc0a450cd8a264332876c4d709b20c3a875c4530caa1192874c50f0972149a873d02f069d43960388fd0a177143c85d50e38b421f7a870c06b00ce008286fc24f06e1412e34a904aa1bb114c1be8460a1b700c404a47638ffa1d8a86cd06d0fb91e963fe87a50901435e35086a30aa14356839835088df12cc23750d38a1e111425a8522a1a309cc6ce47758eee1dd2867c8030f2b1f4c3ca50cd8da21c62865c6830a0a1c0a864c3370699431e0458c60a18b0ba40a250c38cae1ab2860c33105d20dc285fc4a909e6146a85ec70f20de146a85dc44b0a51040616782d10202097a85cc5930ba63df285bc11f08dd42d625590b38b261aba28bc4a70862145a858c5810b6942be7da8020a15b110c20750938b5642ac2a847bd865a424a3b3c7670a661f243de509f8a1a1a6484f50ab8bb61b5437f50a98ace0632853c50508dd419e3fe87fb20cd42962f78622a023115480850a39bee382c1438d9ea14301c42da509f867a1c3a84ec4e70e05426e1468e6a8ecb1f8c3b250998d3e1a6c2a850978d8e0c8483050958a06424e36b8702a0c30ce48309066a05f40bc3fd50918bfe1022847c6db0db21542846c4590db2193a845c45508dd422622a846a8f6b1edc3da50878b7a189c81050858a061c0a841c235069d40f62d5903c8d8b15ec2b086c4a10319ac33d8550a0ff08dc1a8507d8d3a144c33386730da241f2820c453208141f638b907b8bee17ec2a85079897e052282fc50d20bd41962879064a0ef3ee483ac34d20e71ed43db8772a0e312ec2d786c2a0df1eb4836c7fd0ff541ae190902aa0d31b1c833c50d0d320ce438750658962140429350638e1e41863fd87fd0ed60d3282fc4f12056412c3f784770fe21ebc28d505d8d320ce4825505b8d32412a821c50f208541661cc83d2a0af1fc43f750558fe61e7423250538f421edc3fb86ea876b0ed4828c79b0eff1fc43bf479d8fc61e72827c08b02d1413622984a108ca168c7dc504b8a1a1b1c815870f20931fbc3f887fea08f1b7434e90458a260cfc38c5043896e40d2820c4650f3a1f8c3a28162a07f15ec38b4fcb9f961fba81ec69d0a2616942a886db0bee1c5a81dc5c50aa140e632886eaa06f199c33985508e871fc43a150358a06149a819c49d0d7d40c63da87b70fc940be3fe876aa05b144c34e8718a0571b1c37545e98a1e17a2814c69d0cfa12c435f458b80f624322c4c58b0b12127a813c5c90c0d067e0bf858b033d409601c8098a04715842d950218ac2178a80fc0d10121407637c901b8ad2179a04dc24f012f025c003809a9fc3161c2e48fe0a03312740a550178ade1a2280ac5811fe1148624384890a41404e2bd8606a0231404237500f8102073a37ac03901321bd4199500d9f6a02623bdc7ab0ef5402e1cd83d2a0131be4199500786b60962802c39d0041400e1b9845f070140062b185b48d8b189c2da419f80ae067a35ec6bd09121b12390c15502a60082001c72100051c8e39180029fff15b42f046f58dfa1bd47da419382fa00fc15981928eb31fa43ac4ffd8cc6044c7fdc7270fb51c0638084d70e110e4e1ba83929ff315ec2da4ff78af616ca7fac7790fb31f243ec472581fe1de4392873f02213fce0be803b03153fc6028819c8f8305f4021857303211ca629987290f813fbe2df85c109d13fb60be85710c92064c00482669fd705f47f4818f0a6a14dc7f04fe9800a001c0ce853f039d3f9e2e181ce9fcb0dd40218573071d1d061ba80430ae60e42393c7270e813f8e2e185e29fc3067400781ce9fbf05f40218573031d24362e481ce8bd3140425685248bcb179429b85e8815b15ac37f40ab8156003c05648ff8c920a8c34648eb91d623fc32f890c9f5b3e9c7d586131f593f761a88fdb8fc21f8c3b745218a1e148438b84e3081116ee2dd8989137e16544de47838fa61e0a7ecc50f096a111c29245bb8b76264c2c989908b77165c2cc89e28b7316ec29a85b897c706b40d08be29f8b143c25b852682f314447e2417782ee05d40bc8e289faf01ec04843c5878a0ee424f4aaf8b921822556caad155e127a2e5c5cb039d3f5618983d58dc21b7c2a843cf87aa121c1e745c58b8e17142744fd3897a052a7e8c4bd0299168e3d785a18fe21e6a296c5a30a5a16827e7c79d0fc61d120b0c4f302c214647e6c7431f971fc43d7479787b20fb2395c72b0f2d3f260b789149f8f143c21c8fc58732103a7e1c3990a1e10e42054fc18dba1c6a7dfc5010a06275a306c2ef1325182e5f48bfb03623002186c60d0a7e182a0a7c5cd09d105160a7848b02890c2e18684e706153ef62b185b09f770934217808b01913ee628484a109da146a7dbc4ef085a0fb27dac07900fa13a27d9c54b0a6e00fc0c94fb18206099a7d7c0390125) (ReplayFast.packedGroup 6 0x1284212837d234d46be8d784649bfb1a9c6fe51278b32449a908c69d0d85483e368920d8d3a1c5a905c37d08c5336e0458cdaa4131a648d052078ae60e4a70bce171b6e069c6d25205893a0532901c7950f65480620b9182a3ff0e6422751fd86f6118a8fdc5bd0bc547e632f8faaa0d712b483551f7896a111429551f586f6194484451f38af618221dac37d09ea0ed423150e3a1c611928f8c03d071d47be3268fb0a3db0fec867870ca3d701dc04a51e987e2479e26486e6a3cb0dec083846ca3c70fc48f0c78b0e8d477e36b86fea3ab1b1c34a91d4a3bb1b7438c51db8dae13a28ecc6c70e19475e8b983d0a3ab17b438651d38a06148a8e8c4cb07d9473e88b865b21c54736264870ca3970f6c2fc8408a3931b1c8e3c6950e19471618484e8a0a3414423051c3810224328e0c6950e1d46fe2fa8712a37b0e6420551bba1aa454438151b98d2a42f28dbc39707f946d601b838ca36701dc04c51b1896e148a8d7c5a10f5e457a8d6d0cf07f546ae1be846307d646a63c5879ea34f118c2d087af0a31458e27a837d22c6118a8d2c72b0fa91dfe1d7877f07d5468e34a91a18d8e1c3a8cfc5d30c411a462b7838e8d171a4429c868aa33b12dc295519b89da195428c85a308c946662c3819c8b8b171430451978ba21c028cac6d10e35464e2f78712a32315941c7518f80f602628c3d1870d51463628084ad0a45462e1ec83fc8007000c39e5189a062097a8c3c47d075d46163688716a2ef45dc38b518387b20fea090d089211604841c7517389321b0a8b8c041071d45962f7833d0e2542fe2f683faa15b15941c547238e461cb2848c399079541ae2808526a09b00dc7f4c56b071d3f86019803708d92f8e027849e8ffb041c23847f1807e11c23f5c4190ba61fa61f583fb0f1e1e123f1c4b322e11f8625f91648e4b09c439241618a1205823e9c4ed20991f2614791728f8f10ec84847bf8a2242b23ddc4ff20d51ede28490be8f5706047f0471583562f8a28fc1811fd1097e284851e82f705ec12f438186e60e021fec50b07f91196229846488c3114c230446788a6119a28ec5090a391c3e286870e8e231434388470d8a1a1c32200c50d0e290ffe285840087f7142c1fd41898a160ffa0bac17503111ce63db87388e931edc3a447a78fd61e9a391c7eb0e451d363f5874c8f171f4c3c547538fa61d4a39bc7d30e6d12063f184808ea31f8c3a847a98fc61f823afc7e30ebd133e3f884ce8f0f1fc43c347558ffa1d523b4c7690f8d1cbe3d5872e8e7f1f2439f40038fd2000a299c7bf0a651e9e3dd8532899f1ea426744818f4e120228bc5090a2d146628485188e27143438943838a0a0e0a81fc513207d40d62899034a01f06048074ff182fe3fc22c5c1810b1523fe2b888fe9fdb0a8c7f645cb8302172a7e0c5131f8106460be819087170dd41c5439186ea0e42327c4590c9d041622d8104831b05f40c6418f82fa063a0c5c17d031514a628785288a4f143c29345258a1e1492291c50f0a4506760bf819c833705fc0cd419982fe0662239c45508e511b622a846c88e3115423843df86f20f7a1c6c37507190e3e1ba838e88171444205452b8a1e14aa1d1c3770745073e0c081ce881b144420644098a221022207c511081d104628884108e3f144c38f47178a261c5a38dc5130e35099e0c182669f63060c7d847198a261c6238ec5130e394606368902ca11b1a84846501582fe4052849c6bf0d7a435434d9092a2ff0e6421e83d2a2fb0f641f5517b897645e62d786ba8707115433f8382a07f1a8c81f51778cfe19b483d51758bb6435a384c5dd0d021c228b9c289052239b28b8c149029a046487043bf877e127a8b7c45f16a9415632f9054a2db143c25d84450a55410632f9040a2d71fdc3c6c7b70f19415622984ff064e41528b4c7a10fed459e1cb879707621dfe3bf87868a37128c28d479b8ace16d228dc5090a361ebc3f8879b21b94156375810d20a9459634e82ed0d7e1b0c335903ca2c741441d751618b2a449a820c4ff064e41028afc5090a35457624d83d2a2b70b7c8acc6970d59455e19e90bca2ab1aec37f858f0ba2187a854c17d2151454e33b86bea2a31b5436985508f031f8c3c0512da25a1af23bbc5dd22a11d2e3bb874aa2a3176c2a8514f866e0d428a6c50321a5452e35787dd0ff71ff428687fb0e1d45262879034a20f0b6c8835147a0621aba8a2c67722870bb435e51418462065c6d750b7896642da3bec78f0ef9118e2298462a27f022c0b2513d87b20fc289dc7430ed9032e04580ca8e671e3c39947cf8fc21f8c3e7513982da3f6223cc4b108f144de16d824906a141060869040a26344c435d51358d3a1afa899c37d075d44c631382f30e0144a615e9129057d44be16d8350a16f1a0c85b490d83022432237c4550a0a11ba896c6270e0144ae0e38be6a25300fc0c751278d2e0b7c357509187324242892c4bd00e203ec07c8077013200f401c83cd2247126c0a351219ad604e478b504f89fa413a3d0c7b70f411cee3bb873a8f1f1ff43c7511f8dae0cbc33b8702a23b143434a911c9fcf06047f3511d8bde188c389911ba0da1f2a88cc6bb211a40f2853c4cd0986058a23cc455214d0b4623c847705a1445e22984a5021a196c27c8464a22b022c20d80c8a2271ee4888c77506a5443e19b83488fa3)) (q (ReplayFast.packedGroup 6 0x4cec0e981e51c8d4cee72c81d91da14ce699c8e7f199a079c78e5339a67232ac0f28c78a67307c40f58e58a66f022c0cb8c88a66b073c96c532f97a636e40d28da6a6474cac29b832d219a1a8c24c86d10e364cbc8ba85690e06135499a9323012d4cd6196932f0ad214dc2b69335262b4c547268c9f03e23baa98ad31503be076463f5315a62a3a12771cee31cfa076c6654ee383be076463b4c979dc6325c0f88e44a66b1b44196870309aa433435184990e36403c0e7860900f6102c12a80ef1c1a4cce633933183e236b2997c537065a433435086d10e0a1c0434092baa6474c8c304532b865a4334368871b2656435a986d32f261a32440ee8c72a61b078c986532f999e3a040ed8ee6a65b4cb40ef81f11c914cb664d81d918f54cae2de85c925b21c12994d2d90e054c9e091814aa64b15b4380532381a2039c20553219dfe076474b531f834e06b4729407f80fe029a98ec01b001a0262455d0ed0e09227e4558593113d4c6e01a93198ada063a98bc73b0f71451e16f9146a62b33540ed8eeaa62705bc8a453118ae20632987cc5103b23132986c1f51c814c2e7da8faea6133c3478b827104de09b479f8d6b252a397a056c5050cfe02b48444e999c963a640eb8e5ca60f31f474c81ef1cb94c1613d8d92a607397c63f81ef1d354c0671281e31bad4bfe1368daca5fb3bbc79381d103ae07547458f8d25923362941d2830d5d4bee0d98e2aa28f12a42ca914722bd3b6616b81971b6137e66fc826d1b4138f67868e6b03d23d4a646cc8d1c7a07740ed8cb49c7b399c0f18c6e991b3b6471e81f5191935ce6b992fb1e12074473352fb83ae07747274ec9802e048a6b9ced91d9207a471e4d6d9ada35cc73482891a8935ce14382851ae535b67a38d6d05223982650d2fb18de074465050f5894a43d297dc1db03aa393a97ccc8d1d92079c71e52f78ada063297ac0390245131627e808f02cd05a62c38ff082bf057c2628168a5e7010401052f18a0a177433f86fea5df13bc2158518a5db00fc23952eb8d2e2692974c03f008611b2973c5430a921822972c5370c111c7e35185870e3d45de38291770e05462679980e5196142ce2548431231242ca971c32902c94b862788518a5bf060c0c0830aa5bb13241fd448187b217b41f884810e194b6e2b48688a5b3135c26c8310a5af16240ce47858f0a1e3c95a4d1b8836346a96ac3dd00414b4e25783d2a5a3073c2e485c30c7d4b3e1028dbca59b14fc2d852cb807200f423651ad8bea0e5c1ec91ad080145de368917522ed47be18891ef06154b2601d928ca58f1b9c0469220a08b1b74822448b8916126c1e852c5882e2672961c65b1c4d4b062a3868ca57f197c3e951af89da46ba95ec44901f51fbe35687ef0ddd4aee26c90ed0622099c00b81ce82c3128427c842d011614640b087af09961e1c2d083f1232e119295cc59d00be4ade39787c4a56b0f640c452b384ce0c3a8e7c4a5239d331e1918cc6a5631b5c18752af82a6099a85fc42707b20e5c85f4529888214a2535c5f114d54ab625a84470a554aae32a8e26a553151c2f151a989ea0df48d45053a0a61192953ccaf03b63b52952c5d90dd94a8e32b8655145d4a7694e92a525463b340f88c8aa54b07440f381e519214a8e0ec81db19494a7694e8e5318da077c71d529da53a31ac0f58e40a54307440f481e51dcd4a7e0ec81dd1e3d4a760ea81d318e54a6e0e881e719394a662a0868ca52f3c8465781df1da94a5601f92938ae20642948c59322394a3e261915ea4fb1c4c837d06f0a3115fe27a84648afb15fc2be849ea4f713b4232525f8ac6497a93ac1d903ca3b5a84dd27524f6426c7a6527b84ee09ec74252759d3a49d47c35277a4ee49f23fdc7fb0a3149de93b827724f54a362b68190a4fb382c93e8df2a517196c27a90e2a5132e743728ba0a50f45a481548ed8cb623b2942c6ad250740c428c5281800e073a93fc37d244949f61398daaa4f70a346cd5277a4ee37b293cc43f0a5149de13d8d9ea4eb09cc7aa5273984a2ee405f8cfca4e310dc28e526f8e321c6c350917520f649b63408700a4d70df466f47fb8ff61eb22d1c5a3222d4976216925ca4d319543565267897616bc1e552658d4e33a28cbc651232d46ae25191aaa4c7028c88a50a584724292930c6770d79497e2b08700a4bb022c0b0525b8d8e41527ffc5c31ffd496626a8522a4af01ec0e752558c6a1af2929c037072549468188fb8a49f13b428c524d8bfe10228abc69922ad492e2c78622a49315ec847509f8d8e427a923c57b0ac61542922c5cd010a073a921c569248316f42a8523f831e00140ce523d836e3c5a8b1cf2f08be35aa301c6030c0215423c9d08b21121bfc08e8fe8898f04348b141258b2612ac34a850d07b20e5c2f683fb0f261e540928803098e1c3291dc3a3093d46a623091a907e9489627a879723521182240c78d10090ece1be8c5a824b1ea43c084810d5e0ecc09282d3244948e67da8090a46f140c88f52358a821a22919c37d19be48c62b7838aa45f1f94916c7b522bd48ae0948072a45317741c7522789320f4a912c05b0299488e1cc8408a2b30b648ac522189920fc290fc7a90f02461a8f3c5d323ce0faa90ec7b50a3945d62ee9174a437122424e8146a43300f41c65217893a052290ac3972305484e08391a789da) (ReplayFast.packedGroup 6 0xed625183b4a2cb1a648b24a6188562982167c289059d4a7e0e8929ea6b7144c9ad537b86624d6299ac07b26694dd601a818aa6cf12dc89a47c78a261f1a377c4ad0ddd4c4e25c9312a52b0ae494a53618a0646c21c1c4af0705423619790ca84c7098c846535d894a410296ec5ed25ba1c4296ac40f081a0e8496a46258a2e10c43d987d10c4943ce0b7906a8e371a8c350908f20f61c6a1ddc69521e640aa027c04f07760e8a3f4c3d90fd11fae1ec84fb0fd5410682084cd20a94d6e22b8377097e1a7424f53598cee1c02442c5d90bae22c243fd35910fe195444253598cb6195c45350538cbe414a98cc7ff20ae1b9a240c4190901499e25685012111466e1bc854906ee150c220919aa49b0dd41bb85430a7612d422385b3079548fe1ba854d0a7612cc2369089023e1a228cdc607081142466b68d7d04da35425edc49702992d4e303841089cf139c382489f913e22a259fc44916a51c565ed8b3f0e2a38d40db8bee9dc712f41e8448b89163f4264bcee3192d2e760c2930d03e64cb2181c30309d12e5e5ca8edd03d23b2a5cac1d103ba3c4a5bec6d70e092dee259846c913b105c212889c96a70dd41bb8071097a0f325a5c44316870de41bb924c967f2f6c6008e59034a3aa259cc37506ee499a59bc4b108d92cd617790789663043418c8d36963f34cc13d8d2a87bb19dc25f82ed2269029605283dd08152c5e9aa85df0b7e1c5a57ac42f233d2bc621d90908ddf140423646e98dd2130c3774ae3897240d2567c4a923352b360b58096958f2b1c5668b3703ca2c0a566c1d327192b1e5a58b0703b22cd2562c21b09b52b065bd8ac103ca07cc5a94ac1960e07b458d4ab9807a2a3e2b5839289a3086c2688aa3151e2d2c58381d903e62cd49ca8b52951f086c2688aa3151e2c2c0e981ed16064e5458d4a8f8436134455181e503a22dec9ca8b3689b72c9c5c181e516b11346268829726cd1346944821b09a2063c01f803526f5134626d84d10ada15c42b38703162e2e54500421b89ba136c10d9359151d2a760028007015d2a3e10d8ab9151e2a749b0835f158a4d6c5604ac5952a077c5784a9d8a222b3405580d715e92a3e10d8a9d151e085c55ccb3915c64d8254ec21b26ba2d0a547cb3f16fa077c0ec81e115722c7c9c58b96843f16042b3923e8437086c5c185c3039e001c98c807b27022afa10dcb83173a087c9ba81f703e6086a10fc5110102403c057935b0a6e00140c78aaa8437087c5628a8f1fd6162c563821b159d087e10f82191662162c54e4b31963e3fac59853759712144c57e835f06812ad605189cc95574dd45558a9903e62ad29adc51126b54e660e78312a72f060c0c08312a72b01ec7f353938c9e15429c8c53f039d4e3e1a8902f0e254e360e88b0a96f72dec5a581e916152d0e5c18b4303c22e729c5c03b2631444e2b38b858076063a59ed1131f712ab65568b0e81e701340794aad8926125424b8485170a2ab254fcb3d153e077455a4b3d83b607d459e538995322c0c0f18b1aa70f2d0c0ed8abea7072d1c0f78b6c95474e0c5518aab03ca2a629c1d383160e07ac5855385801e073a9c1c1e703e22d2a944c34326c24a229c0c1f1164d4dfe0fa8b9ca5132e241a19288972b2e545ac537d8ace4de29bdc497090a052a9bcc035031d4dd69ba81f503e22dea9bbc53f0bc54dd658581f716352e160fa8b84a6e718d412d534d87b21b1c9a64b9596e2070c5ca5371935e0df44d5536f8b0e066a571c35f15c54db6131864ea6d716040cd405180a20662944c33d0a260cdc4dc4b4f809a0672596c04d03312ca6026858103392c5e9448b8295ff2ca458b8aff03722cb258bc1ad03422c5a594cb07169e069c594536985d6454a9b3c4dd09b6144c1a0830e9ce302c40554a9d9ce22a724c5c0a313154d9630b93638aee16729b0c51306814d7e19e8996a6bb1444289862b06194d6e06880aa9ce3144428985c91ce14d6619a8310a6af1b0c35f85a52101493e250924e9e871a6425090bc9ce3161c30749f993f6105c4fc447f897e1b0a167c281050a3a0a166c2cf08fe0b32732c5c3201d35e632482669a9b35346bc8e7104f23d0a6b7c28504de393a6a6cd4d1ade0a147324d4d84da09bc6a64a61882e109453053558b7a177a9a9c4b10a0a19d484445fd86fa109c7c843c78bfa0e7c2044391878e159401b8390a353128c8d453518ac215a435d52e1894e4b829a7c4a704bd4d3620f85ed26961c3423b847d0a32480c1fd534b900620143ca87b507f611d428c5349894e10c43fd5347994a394c0fa8f1ea68b00dc2b283c7071d4d0e2e1856d0bc54cd601d8098a65720c42c988269d63065c19e8eb0a5770cb49a1932b25761b44382854900364cd29a1d32b25764d0c29d85490bc54d0e99592bb001a152400d853b065a1b4438d862b039e02640c7929ca68318ac2f1533f8fa21eca99dc00b00320262995c181065a060c18553238ad615bc38052fb92b216544954be99262164c49549f593ea164c4f74bdb97d206e40d681c517b52fa697d81bf034e2fa295dc6d1065a4cac29b932306d64cec38182e925754cf699e933f1e454bee97d8bdea67f397c0f88cb0a67b4cf474281e719a94cf60f281eb18fd4cee368832d0a6e15a4340870525770cb486686a10da24aea772d33b1dca39fc0e88f1ca677))) (q (q (ReplayFast.packedGroup 6 0x175437654a18b5e0f3aa4fd21d1009527600a801b06ee029c205549b8b561af2a0bc417282d1f7625487dca93310f49d7549780763f5aa4ac1df1dad5226a448804a7eb4fd43d654939c9a3a6c0f18c7ea92314ec2a6868ca91f13c481553a983064ea27e5cfcb0dd952362768460a91717547c150c385c2430aa44c7b504bd521e1228ed49d7f039407186429d1f1c1438185dd0d19353620e8d4c9837306c74781a51d7d52162c98624a9070b64a40c697239d51fe32d9186a15f124409490aea8fb0c8c26245a38b463ee2945c4a5021a0b64945534b89de4d2aa3dc1871cf148162449204a8f3049c08b8146a8ef13cc8a35475a11611cc2578fe48e371c6c38c547383ba3722a38cdad03423702a37d06328c60d32a36c03f02453ef681f94051f7a1bfaa35c32f1c194a3e0fa8de28fbb1f7494787e48d2311b4348908aa69f0e5c9a787ad0f1e4802917d22d0ee5452e34a914b0d5e130c917514b8d2a452aa34c03f0315519e3b68352a8cb2f646d681a51b81041608b8104a51f41b43da928ea8c71db43a190a6a8c34cfc31150bb8a0642eaa2fc65114714e7e18e944685c70b8c3ef9057273d0ec61cb84150761517638b826320f5516e193939ea8b315ac2b49088a8af195c8ac545589fe0ca42ec944721e343c437654538ca211c2a28c7e50f6a50da829c4f720a5513e19292faa4d31294934544d8caa461a8f3c4fb23cd449e2559126a897129432a915aa2770d3c89d8164a89325cc1be895ca51f4a3c8e0410582a60412a23c4fd011e0592a18c4b928615116126834ea88708ec120824311d151060558d04a87f255c20a8960a7670df49d99438a87b4b2c049543b8a4217fc21f84d509ae102424c8716a743174c27f808b085e05943fcc7470e961e2c3fc93a0a873105490a51e187b247841f65437895250d2875c4f721d503ee03b80faa86b13c48af528589524a12888d1110fcd1016202849ea02f11b480b908aa86713ec37684c907d542d66f48bd9036e36b2358c59309561ea4358847d21691cae3958772a863112c2955187884e461a961d2c3128950be04591e3227d506e1bd83ce85c70b8ca0d4a058b2628129d9d3ff276550b61be93b2a30f13d41be8593230d50ae18d939ea767129427a846087af0f5c9d954298ad60e2a8c3c4ab230d509e9d3834aa84b1a5c3f7539b873210f49cd54239e9e361c13c8e8a8d031a043378550a84310fc8c6541f84863b52899c4272265507625a84390a45461e230879f0b421e0c3ef9186a83716543554fdd9fba1ab2a0cc5cd07bd4fe6126835287e745ac1f950118a6a182251cc4ad20211b9e9fc86e71471505e23e9182a82b12d41cc8439079940161bb9004a3d31e1c82b91e8a827023467651f5899a471a358c7a90f021ac48fa83aea74b4e943ef5279885e02342eb83f08a4317fc21f92790a42148aa08d07b0e2d503e2f88d26a81b0f5c04e8fc2a81711042f4540983a23a12a03c69705ba1ab2a02c5610b61500e32a86eaa803089c78b53ff8f2a1e7a3e7c6ab0f9e186a203c0fb080e03c29fec03b252548d629a9234a7f73d641458e76a7f31b9c32d8a78a7ef14ec2a185b2a7b314d49ec4b538a860ddc2a4837916a5438e25290e28097012c05352bd80e24af256fcb2715be09e45b153f5a0da1c4a903c043240d4fce3148716a7e34c8c1c553ef8a6e14fc2d953ed855a4fae01f8190a7d315a47f153e7807e4a329f2c53d0a96178a88ec593223901560cc819b00aa16229f1c3c31fc20e3a9f0c5d7048a023465653df8fba4f768369164a55314e495443f583ca3a6a1f7c3ef09820fd29d8c33f2762149a88ec239223928162ca8a04a7b718442ca89f4a3230f048c8429982060a6413350eb894a43aa9ecc53f0bbd4f5e29b85470d114c663639318a7ab14dc2a38686a7a715c45c253d1847e3cd21c9c56f007a0e4a98cd31923454f3e24284e8a75b19249d653cd8ad215ac239534b87b2105c2fa934b0e254f2e0cb8ec0a793105c12f53c7849e0dba9e2ceeb1dae079472653c38da21c129e0c33f1f814efe0518d28a77b0cfc1b653bb9ef63bec0f08f9ca77317fc368871722ea1c129dbc5d9011a0fc29dac33f06d547fe1e891ff079d4ece04e8410a76312248ee53af873202921f0d0570b4213ec252865508c20f8422953ad8ae21a22518c40d08220e6422846e78caa195c51843e187c21b9a963d0570f0e13ec2ec92c6a757061c6d652c18a6e4b029d4c17d057523e621288f8a74f1f443b853a5a0ae4e8e18d86570dd54e3e11b86950bde0cec9c751a5885e17c49d191a515e94e8e2f892b4a1f743ec1a74f9b800a001c0534d8b9f36362c22f8f90a7431bb4910c4c324414e7e32b92fb8ba61ba2811c78d0fa93c0672d929f1da53b562eb862097d34bec2cc8be884c3408c2b09376820b09840824e999d323b540f481d11e013b5679c81dd1da930fe657845f187d4e7629b853f0b6d04160938104a42f122490b4f21a5ee06342b886fe9acb3c6c790845f1ac9448e2439122a7370f4c1e6856507254e36025803100e523ee217842b083223ea229c45309ea133a828c82910560082032c6110b264bea031d051075d0006031800100c91aae35584770d61433e38990cf25694e064378873004146f621e91bca41713d490551478d2e451a89fc4fd227d) (ReplayFast.packedGroup 6 0x1af4a6a858f076949fe255865524fd552633e8e82aa8f043493d415386160c440a98d78aa8b4c5c28e554382de0ba419593bca5c70224971554186764d2aa47c651291d171e2e383de8e731ce43b9553f8aca1aeaa69c5350af61a3c35d50fd89760f4a719c57121fa0c2c96c82a30c921f04a69461f8ba6187a60dd53f1c6606cc60d553f830a06fc60d473387b21ccc1fe553d9a4618c46934ef18d2a1c4a5facef107562fd2760cec1043a348a38fc71f033554ee7c28eeb04223ae2825c4f70caa412aa9cd06b027228e2111c2310445545609381172a290ed690b9205020e016c1da5095865e4252a9bc2dd20c1443e16a910ea53f09b47a84883a53e220aa9ac18303020c52a99c99b06fa267a1d7c3eb0c260ebaa21d4432a5f54bc4fe9531848a2382a97c23d047e23c2395c72b06952a1694f89a491072a144d3487f90fe220a94fd29f13d2197c4ea529f8cae196c4eb4be398a602cc5e54a858caa267a53bc12917c523b632f8a1a916722cc6cc48eb83c638ea459cdc303b6314a452c8eb11da2352441c8a51106197c45946e78dce2a1451b865f14ed42be09390ae91db19544764709865e1c22740ce8125424a7c7664e819ca63a040eb8e40a1d745a4875552d9eb63a140d18eb8aa5718bc36c53fb857254aa6bbcf870d4e3dfa3e4cd770f924fea7a0c28d1cc139b613b8e689cc739b413882871cc539b6736827b1e814aee19f92baaa574de40a2526d8bba49b22fcc5f9244554a60338071026a48ea9f9c62d0db105060a08133093d460e28193f28e131b44281810f0e0a1c243379175282111f63c7906d230611f438655278d2a4faaa51c4ff0652528aa92d51b22bd548e215851caa430ca4a23551f811e0ca42ec8cceaa3b45d43159184970f2e1c02a8ebc9e4f3c9c1ab83551e2d3c9e7af83611e4d443625f910ca1ef0b5487b551ba7ba1eb28dcc4a9237148be917834ea45b11dc91647bb8ca21eea9f9d3f326c1432616e90c8aa330b7483f5291846e4a42a8bc699067251ba02bc05703394fce368869d27e641f437f503d8d3a527a36cd03d0db24832a8ac2ed20f1544e7a68e8504da0bbc7ad4069825201a47e855119f063a140ee8eeaaa1f023c66a550d8f6a1edaa85cfe10d21542633d95078ac21af2a82c69d0e394f369e68473211612bc8f84ff58aba3fd2a81c3c10715540625c852a9feb117c8018ff50cc94cb622f90031fea1982986c0e7012d4b3e13c827d1b5547b6153818c9ff73094628821718c537967fd8de5259e340a7fdcffb041608746d74ffb99fa081c67c4c5598723fec62a50e9801e001c039455fa61a4cb40fb81e118d5044607f8110805b157c148802d02e942fe2ac8174a00b383470883571bd114360b690e8899f12f4802802100d20f3223dc10724f5056e2e983d909fe17b4363850d072e42fc8f6879108f61e1c82b84cf07e2056c37654ff82de43a28f0c4fd1472499c083837b23c2057a915c149245605127fdc0ff08be19140888ffb0cc553f6a7e828504f23d22a7ecd7f04da35d2a7dc1a5036e3ab2a7ccd3d04f237d2a7bd4ed23fe1142a7ad4f529ee354c13a8e6aa9ef0a2c1398d74a9eb3a146c282791e9953ce60983ab1ee953c600d800d012953be1528fb0a9db12ec25b8450a9d7185c30c8fa8a9d326548b089e4a9cf1c5441f54e590e6211c43582d929c94a0e2549282a9cb12a427885190f621ea435786ab0cae4baaa71c32705c7195c17147cf8b2a1f3a862c16b00e24312a70c3fb262f4c5c06454dfa07228e2a32c13b28c94fae25485930a2e40c43545347806a28a62b3819093eb116c22a81228b334f6c4fa859914514bc679b86a71e7d453e11a914ea1f3141497890f90dfd43f615c93ea808b011401180b300bd3d2e21094ba9e8f445c08687a30e96057a6d1d3471b453a0e25990fc9cd33a0c7348f4b04fe3d1a741d4df1d0609b47ac54df84d609cc73b54dda94a2d821ffc78f20da0ffaa2fc10728bd088e0cb8222a9371a7c34d8551206e526aa6dc5ff241d505e836878f0bea505c38654d98b8616fc18854d7881210341d080a6a9ab12fc35f54d38d1e2cdc34454ab855e4a4a739ce511ce606b47164d479a8e09f473b5347a9564d1c0f281e7199d4d1ea558cad03e24d1aa55c1f303ea07a46524da39b4652ac63681f7268d52ae0f694aa9b47396c63d81eb1d011f566d58d2b08be368a087c6d12109000e001810e87f713bc216851c84bf1f2c3ea878f0f6a147412f84c108ea0fea0c4c3d90836028c0c487338e664452a68c5050da21bfa6c9cd931ed20a1474e54cf88aa116434751cd8676464a83fc33720fd0ffe1ff818908fa4732a66c69d1f8a467426b86310e2d532e2b085b6a93f1b7438b4d7da93e45926bbcd771afa0a346a354c9821a0c8c62254c785de11faa62c5050cea1ef2a61c33921ce41a2a60c44b2339431e04b90c6a97f0b541a454bd8b5a16a484754bb89e2147293dc4a124f55236250948ca417128c905538d819a4e32a5cc41902491e4e2828792a61309a498451ad882a46b290fc4ab243d131e25184c6a2cf10548b354b7854652d6324868ea2e7121c8b954b3921a0c52a58c6c7063652be16a9060a95b165c31254ab83de31caa54c7ad0a39529e36386ec9a2330cc05f8d10a94b116c22c8266a5bb1c4c23e92dca947)) (q (ReplayFast.packedGroup 6 0x36b40798fdf1c2903ce2b981e30ed2166c079829b1b5a0a9c8548ff318bd0a6e3b48dad0a6203cc2cd857303c60a6c62f958d05663fca14dc531004e166c2ad857303c6159c0c99113215209a415a829b0fb63192298c0f30ae6078c0eb86630a622e948898bd28a634df46f0866518bd03ce2cd857303c6075c3b480f3074a0eac1d387d90a6219141538ff3031600d45d246459b3231341b0864504a11f663ec8d99189a2f1432280391bf91f663ec8c531796377c5e0c0e1012d1f6615987d88b0f12cc844453181e60eac1d2859b0ae6078c0eb87690a6234ac5e08d35187234c401a937501be01cc14d804d1a660b1469645318ed236b407983a7075615cc0f181d70ba2161c29887d9a6ea1f645d2458781e60eac1d2859b0ae6078c0eb82b50b0e379c5eb8c65179300d471145878b360a6c134802f01e60e9c1d5855b0ae6078c2c387d90fb7176462a47d9812e191606f80e717a1161e07983a7075615cc0f181d70ba214c66298bcb203e377a079c59b0ae6078c0eb876901e63664629803b1fe655b413482b3054e379c69885311bb103ce2cd857301e6198a298c6a70a6103ce0f187d90fb631641ab825104a603cc6278579041e309406a8ba5004e06cc32240f380a2309410b8c630b0e18c4079819c8fb7083410a8213189e318c0b48c248fb3025c01d818f0a6a03440738099001e06741f18db7041e3402332c0df012d198e3b48dac8c8b011cac5855b0fb5166e32285728a6300bc2ad87251fea4cb43bd85d50a621f142cd464583c238322b9c7690ba2365c2b983a50cca372c3318dc70fb21c9c01d864503160ab469747d98cc6371c3328dcb0ed2365c1538ff31fd9198e3328dcb0ab615cc1d287691b2e0b4c3ec86630316063401a856709151f662e886651b961c9c6e481ed1b860f8c9868dcc8c8b444c6e7802f0c891c9601790028cc7198c159802f1a5d19963b48fdf1b2d198e15982b51a5e375433190028ae71da46cb8fdf1b9615cc6e791131fd915ce2b98bc90ed2365c7ef8dcb0ba20eac332803f252a062c6ea82b3055a37246e386e5038e1c0450446658ae62f243b48d971fbe372c1d580271a5e19147f64663856a375422f87248c8b3f7c6e5855b00764f4c0c58dd504d2117c80187790fb21c946e486e50cca198c35386451b8e0a5c6e2472585360a9c6e287251b8d15ce3b48d970ba24df46e785550ae6370c0f68dc9006a55b46ea956b2ad24df46e78fdf0316372c134829b05660a9c6e28d2f1b8e191401786a7265a0e9c6e6901f81c255ba2b9c7691b2e00d49bc85731b96388c7f6c3e918a1388e06f8dfda1d202426f8c6f30df648e269cc077203d1da60ee8dd68e6315e402380610e621da43edc5d70b391c9eac18c5718a2078463046619b2e36a40f08d9e8aa7117c70a4113822607cca3941139ba2076470440438c6a4082015cffd00861984ac18727006a4df49ba93792ada3f7c13482b305360a9c2a9802b03c63fb2015ce131c4634e46f88dfd0056044a393cbd503c62f22330c0430ada4de45ec411388be191407f86610fb6023c39381128087010c7fecdd703b636b2198c3311b2e07c46e4433183be076c6cf40438662560c2b695870086481c7fe81df0662380cac1805b1a6e5644ac743319ffa4c0402195792b0a55cc2b691ed2b2a1af431a90a926e60cc42f255958ada1be415a85e72b27151c3475573aafa55caac5d2b700c155ce0f18d39240e384cab98e229ffb3ff4ac28ffd0086481c6e58d2f2afa55cc6ea4ffd8086481c6e593012b0637242b6958b1baa1574ac992f727da0a5c1758d2f1b8a057422f8ffd063e2532ac9d5830ada561cac6c05b0289562eac1805b2b254c0602d93012b1656346ea9593a52a5646aca8144ab1b562c0219301240e372c2b6958d1b8e4fb4ab98d2eab1b55e4980958b2b22373c353957eab174c042b68043240e016c0ef958b2b26380c0c9958cab2b0abc97b5593a60215b402195872b1e34f2ac8c63504c1563e0ef856d00b655cc705958da3da05127f6c3e91b95010e0218fed2602562e2b8958b056a5622ac5cdd703be38327f6c5712af219f425886750322002497484d709b2562c7f68312ab170ccc1ab8d790629562637c93d70bcd55fe046957eab0f00fc0c75585807e0acc0c54043aaf2010c9804dfd9c4637f470e5583ab0637440ef8e08ab0707dc0f18dc8ab03389c71086a71c01010e2b6818f1fbe010c28285e50c6e38541f28e1aaaff023c462557d856a4c42abdd57b18a20744626557b83ce07546cb5579812e55de6338de903aa375aabac5470bcd55ce22f9571811a2352ab7d56b012e55a2ab6c2b525253ff622f802f01fe191413e8ffcaad755ac0f781e31b8555ae6e881d51bc555a66298c6103ae3142ab3c247225d55967ef8470aac73f6ca03555d846a3f728ebc4bb23ad4bb6aae920a8087010c9765561811a17641f753b787b24eda88cc69d223113062548695099213043fd47658eca0b42952c4ff06524a92aafc22b019546be32a91aeaabb1e643c79438aab71a748ee41218a0212b433e92672a7e0482aacc17120d545ae8b586ecaaaf003c04944018bea1002a0bc6c7282d555628284e8aaa712e428185230cea4d4c23c811d2a72464435e555182da410aaa7c4bf05da052aaa6c69329a9552e0b69500876b) (ReplayFast.packedGroup 6 0x195425286e30a9a1a9429d86870036150c00a94070fce1dd4057819d1a520cdc76382050695055e285815710b6031c35286e32121055e22e881b018e1a94429800d0a92153400d853b08a61814427815710ce4934408809301164c4c43985df2b661a1c32a8cea8c0b4ecc32a850ba62621ca229c5eb2782336a0abc16f23ed031e429886b018e2e74823887b10361814acf8f4b109e4c4c43986c721e6216c2fa94390f221e1c27e83d90a160df4976845302ae0fb2302c0c710d62e74823887b10a615242a188670c0a17b443385490a764c4c9734b9d90d6031c42985490a86492c5ce860510f6206c92588670bda0dd4006801f269e4fd443995a726a648dc423812327ed4fd64258811049a1b1c19083390e214d3e43385ed10ce152429d955125cf177cad98fa8a49734b440d959f1022022c006801b0126492a82ec32120b9492e408884f001a0054421807300ba2ed2901c1712981476e0b892ac9e97104c0b7919c9a8f143c1bc84570a06476a5cec86b0a92150c34e8609293d2ce627b8b38818f031c42f4b398636568244ec339064241a4403877521050ffe0798de284bf0ffca5440c790d6031c44e885310ce097c823887b269a563c439425f90ce214c59c887b0be2097a59cc867082e4d349fa425f90a6219c97395b3082e0dd41bb934f04be213c30d84bb0b1e01c41e8489d818e21ac4299473113a2e7459c903d19b717d443d4b39a8e62ce25ced473113a214c2f58b39a69e213a226c4a728721e3c5ce40c790d6214c40880c7014611342f58853084221cc95a92031e9511364399417207a21ea1d7c62919ca02d479940c7875e204428a885306ea0ddc59c844d097616bc1e8805b01461b8c21095a709de128440d851901161ee439d80c69673108459c86e306ea003400d95a7109e0df40498cdb10350ebe4298811084214541ba8377089e351cada86e310ce212cad392e7049a0ebc927887b109e1ecc2f684bb07961f4492555b58a2a113c00a801b0152214c40884210a9214ec2ef80a3110a3482ad9c5d310e5351e28a88531022108482388671a8e21eaad8c235031156be0b0808b062e057aad6c3e919c956ae25d83d0a82f1084278851d282e1eb29a6c4ef269946fe19c91bea7eb1a6442588672b4e0ce42f693f5249d4fde0868d9099f712f41ba837727ee0f2a67cc65502de389a458ccf919f6084468148a391461954458478185ba0d421d7c41f249e1ec43c087af0f0e13b4253839707b20df41d7934ea88f3a6c67681db1e05478e1ec841509fa511c04791e2a7933bac79181d71f05222e32a888a9adb1bbc94a92669a8f214c2a485430c2217b4302844f1f3d19863308d6d04e209ec6a352e7a5ce483a5cec7ad2791157e5ce855e9e8339a4ad58f411cc556ae73482831cc556a61428deaab4f0dd4006801f0036005442d93532701563e0b582ef06ea00342a485430a764d4c2f1937b2b1e485c0a290a1298d56962f687eaab47091c1a455a18cbe4172124c2db04920d2aacfc445167151ce2248b38a47f19f473b51af895246ba848c501247d39de25994728cc335b4848826f04f239da089c1130cc1323e6388c8f03ba330298bd3170a31139e26c84e691571b5c455559d8be2291aacdc1871ca1173624a848f0b9a0bf427455998a0a4222acbc32d0bc945762b485509fa33f4425e915cab2b12dc35d47eb872e0df43f54d899eea36240ae8cdea96f15c4a5b4ba5816a2e92ac8d4ab0d7550d66518c7103a2323a877c2e9023e43ba62fcc5f06ea4d4a8d0d43508ee468262fc4b118bd4c961579325031d563e00f8122a8f70b5ca3d558d836a3ab2ac5c2df25054f7e9ef916088fb17b423e5583846e1c429d3c69926970cf49a5479590061e54a1c510ba74e1882211c24d0672108c8855573812e55be12b8cb0aa8312e48a443b39a620eca7dec6d11f79131e1cb84c6aa0b068c78854ef814630da948c33b252117a622585e8a1a343441fd4fcd81160fec7e6815ea8e7047c23853d38d3255029b9c7b507f54b763b68743209d108e836878f0bda108c96e4df98d8e54da6f7cdf91bdd4d0620c85d30d8e529c996c5ed08fa1fb2980c6511d054bce252865528491c468738710a4a710fc29552498d8e46b634c833d235946ee25b90d3088a16bc83885010d7a12648dd4d319a6246d40a252438882552a808c5bd202247ea91cd2e9252546ee1e590fd0ade494a031c4a306fa10541cb8062a18f02c48635191a31a28e49338041232145de2d784bf08fe126435e83cb07a619d43399252a1a33f3489f501f8d3653520a7c14f0629400e32494ee8b9f135c2e74fed9b7206f46ca4e238d3e16943614e158d3e1a6c32192430c8137f60cb8bcd1b9f2cb46d84dcd9bd643446fb4dc982d6437a6e3c07121ca01a40a2812725e5371675981b91d49370e0b593c69b6f1a74a8292490e311b6634e86d908fd365e289936f00aa137c9064d3180820e32696c16d2981318e06587390691317e9a986750a0a4c8c8dd4c5983364dbc351918498ab10ec9114c4f8a8216da5ebd2f726221c02294c1710a512f461a49073249d1f6e28286d122ed1f66222918c8e6708d405183970e651da633c866920f5198e05187328a4314842ff864589ae48322cdc5610c4e17822b9c5bd268114c6a6b80aa853715948f840f38ed2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c747328ac287230e445438ac903aa2d04246848f08ae07ac0f78b7887232a1c0ea8b41056a0a9c0f783910a3e170c2b68a8a8a3f2a245c9439183de120c54382b5091e0a9c36081d516820e445648455091a3f7c5068acb08af15b422b818f0a3e1632565cad91732117c5c54a8b865e179a544cb990d4e2daa543ca87260a4a7c5c74a878ace07545a085c3150e18cc7ef81eb0bce0cbc5b983e516e92a1e0f581d516823ffc1978b8087232b2c0d481eb03de0e448ea8b79054e2daa1c8c1eb159606ac0d081a903aa2d0422a8a8915162a1c1c88b1316212a2698d8a8895972b2c5994ac384162b0a589c3e507d22c4c58c86330b864082565cacb033616045968a8d962a06e40db8a8c962b2a1c0e28b1495972b2c5a781eb03aa2d0456584570922120c5b482a702952da65bc930516570fa45b944578302116422b85c30ada1542565c581159607040e28b69054e07ac5bb4acb8b022b2c54681c303d62a22565c53526f12a2e0d08a8a959307545a085c903d6470c56581cf05ea003c5649199040a2caa565c1d51682470c56587ab16652b2e10182051595491e22c8457248d4c1622a9206806f11542468483151e50a401b83d2951706b458a4a8995120a9c54552e78922120c0a552d384022d0294fc3e917352cbe1628b2ea497115422d849109064c9a8f1c57b23c549060778522a3c7116422b856124812cee01c89f496032cec58c81e116012cee0f981d916753c7e24193ce9d9b074c6674c7b98f63b3464581e119493b360fb81e31d9931ee6568ed303be3c7a635cc6b03ce07bc0ea8e4898d731ac63d81d1193531ae0eb81e918d547560f381ef163147267f29295211146ae143929ea1bb17bc3884e6d8a6a14dc3034e69802a006c0534d83894643726a8c42f085623da6a4cd4919be3e4c1f38f949a9335247ce83e519d935261f195ac997f02040534cbda8760d023e4ccbf197a3302167c7c91aa20b3c6a482871b05398e7368e631cd13d061a98172997b0f8c65e4e6d9cda3d026a8c7c9059e09fc1418d5086070c1418151a5846a08dc4804c3f987e329a8cdd435233639440ea8e3ea337079c0ed8eca916755ec4595163871648c4a9f514b8c06483a837c4f1095241bc8e4513d8caa50b2449c37d19b9204e89e88930472204a89ec237046a205a7fac02f1fe93d2e254914a990f08e47a5472589f6321a031c4f500c5146e277851a8bf31a74aca459b8b7a166a1edc3db0bf115762ae87249d4b0de47524b5396a602a2878d19b0151438e01a94aaa12b0214a0c4b43968602a25a5cb4b015142467f8853f201d412e36e945c9e97028c8d2479389661e4a788c42f290d3aa627a91aa9d4b52740544e738c464cfc9274e35885a53823fac4fd0fea132c26490f1227d1fd627e808b07e250bc3c584cd0fea1bb26f8c7730f6a49c26e2c03d15724b4c7f44c0983d207bc6264bfb84f209f474e4befa2c63cfa5f5ce7503de31c2305cbfb17d6182c0e181c117dd2fae5fd8beb1d4a07147594bfb9b8a2fec0d581ad18112fee6e28bfb03663c426e2c1a9036206bc6004d479b8a351c73981a9036239626e2cdf11b8a06d40de8ea89be338b471581c31c69351e0d081a72a0934a61648e6099b7170c80e4c498a6e564a621d3051aa523f620b88fc9883310c62482711881321e20d93b6986b3ccc67281ef1f392e766728f9d03ea3a4a59fcb3f040e081461a4b3f990e082c614485384f256a2421c197124d20ae4e889df0caa27723f1c9b70f2326bc32a89b48c0b090418e834e88db05b4a18446b8246008409487e2883b0dd432886570caa208473b882a86a712e48e943458a0614320abc4892309031e31b852a816b422415c846c815f117c62540a98152217c1a2887b018e02bc43992bb1096206c16e8337045211aa057c8530152217c05a8353068a21ec00a801b018e12a427885190f621ea4a2b884702ae212c057841c82af515c423869706ea0b74a0392690ca2055a20ec33f278217ac174832b1b860dac40880a32a790d4e210841d10222cfc4274345818e1a5c054885f2696214a05ac8530152217c433841f018e12a405a835310f617b41a2887309e241bc8ea43458d2a12a440d84f30a324a0c3d687b10f6641b43d487d10e261aa430d8623068a19442e8884b08a70cb4380435390ce02d42548697103613cc28c87b10f524a0c1a982dd2576212a1a9c87309521a941ba94e50d52194432a81579cee216a05ac595108502a6063815710960b74229887301520cbc6a3815110361b5c28181571096214c05a914d109e1c142e8831d23c502d605a887b02ae212c063938f10cd02a6287845310e6206c0ab884b108e0c6428180c70d4a0dd40068457003600543c894910dde41ac09c81370a1a3d6c6058811015237c468a80b3198902d622988730a06055c42580c710a60dd400d801509722b8c28691d3102202a420980b50dde04e40518d14816b21cc3c886050d2e351c0a8881b0dae140c352854d0a76216c34684a509f20cbca0390e30e0a1f7c3f385d10e861e1c3ba80b502ba44f205acd1902ca02d41a947919a8e054440d86d70a060dd49338703212a216c18b90f5108d18161ba865124ce425442d865b108d114e06386a50dc64244063815710960b74229450b8676412a229c1571096216c063881b0642) (ReplayFast.packedGroup 6 0x9c49834e439c863d2473582871ea9399e61d94351a8531be6378e4f03de399a627c539189d5026a048d72a5f305ac1278fce9ed3389c1488d3c9c87390c73c827b1ed1328665092f8a8132d7c1379418a543466c950929ea78b17749a99099008245ec7f452b980a22cb407852a184da09c45b65275833a48f6002800f01313d5e023857925713c4e6d68e21037237a2787c72106253c060da8f23292a32c2648c4d9062506d66488eeb03d6327a0d1cf01036a2ca40d18f1703423ad20d1c1a32b193c0673c8e5f038206a45f38b291c713a060da8e791cbe07045f341b59d02302c0da8c049d0306ec91e4e5ba78a396ca048f229cb749d40e98e5e88130ddc1bc8409015139267408f011cb6074c0f68e489cb7396c0f08e3a9e033a0495081f31e0132ee65d8f0f194607b46604f0f83ee07ac7894cbb9e1e32ec0f78f56a9370ddc1bc80a908863ba294bc5410b4a1a32930c07b29353ba62048ee7a38649142054ecd85d64982750d281031d11362f589bb089a27126c1c4f51b0518fe31f857b0c8519b628286d30cda1c0a74fce291c56074c7174c9d993a3a840e88ea6993b07940ec8e9e990b14145bec32d16f92ec694b8bb119a607547744bb183d6074c64e4ba9975206b40d58bb097532ea40e28c8499372eb464081b3195532460ea81d319a931ee63d8c91193607547664c9b99223b9c0f58c9a992307b40f781d719212da600b8b68a833356ca0c8b45968a350aa4dc031013150bea178e98a9131154aaa5471a8e237a2a3ecff3031600d407853839dae07a478151259c9a322c72f401d801600740914fcf889244925cac10d222e3f3ca3e4b5f96be2e52947c4bf1c4640dca4d94d4a47300440028122a11331ac03d8c089cc33c1c73081e91e892e565ca8e50a02712cc71f4ed3831656149fa43ef884e0df41f74c6b81e637446358de29c9718f4224939c9ba303cc6e84c6b83a236a2604cc6b181236a40f38c6098d736649478c5291d731ac4754e3f8a0a1f0491c959888e714142394d4fa4724222645c1d103ae3a6a63ec1d103ce327a636d4891cbd2e5e2de8627202523ae7698b9703ea23aa5cbcc6d03ba322a5afcb9716bd2db663e81d51c952da6004809896bf38fc0eb8e74968b356c0eb8d4e95334e0c5a28a98968f53f45b48d52968b2d140f48b5f04da2db25a2cb4704da2d129c1d38329522c6c0f78b06a95309b40fa8b5ea93b07a46c74d6f9ade52746b182791e0d5276142826d1ac135be7288d6f1a85524600b80090121522676b81db1961521e79d947383ea32c24f8c42113e13b260038ec8a8bb01ec812545798fe397c0ea8e4ca833072c0e89418a8a307bc73a543583aa3502a16c2911ac607446ab4d939b2650b4a17c2870512354aa16cd7f052239e2a0ccb95050a3554765c1dd1acd2e565ca8eca9ab7356c6aa81e91a813d1e0448f46a65f089406280b91a21428e112930303d2079c6764e139c3a384c1d38e189fdb38941b28f3a9f3f0abc988471da08e0cfc2d98ff70d461c72760cec11fda36c2760cec11bf6068c6d34ec1834e06c46ce4dd3a65e069c0d98bc482af055c8a44dbd8bde285a681c11f028922c6681821d1161340e6e98dbd041e340a6fbc5f1031137b650c8593141137367608f9e9b5710aca444281801235e213bc2771b5637b4140827f0506366c94a8df29b5709b4138826b04de382c6cf92951a6d09de6fb8deb1b9a09d413b8d35252a37fa140cdeb1bda0a04699428b851637dc6cf82851a6d0a2e6d58d9d051634d26d5c27f050234aa146d0a31b560a341418d9c9b5737fc13f8daaa82f10b421588e8a7ef197c713521ba5b243b455782671f6210e4008800900e6486a9fac16b00d605129edc6dd207d4f3e052892c8e371b7438d53b78cae4f6c7d15393897a45fa9bbc42f0ba62e4a9a7d07d22f14766216924f021a1ebc3a195aea23705cc0a2461ba3b2446c30d51d18dba0c52769cc6b1cb63b4c0ed8cac8f1b022c3a4878d227f474489f51a1869e1dac3b9906d0f6a4682776c2350676439c8d14e8989fe10bc04585d3172644fa721c26d04e23a726d0c1cf248a05542744cd7aad655a2649cd951b420b246cd4c7599ae324c72181e318e9324e0fa81dd1925335e66b8e8903b63bb29a5cc8f03c607d471f53279f6a409294fd29f264e3c2c1368e5ca64f0a1c1388e4ea53f3c54728827b1e0d45e625d869d22f148b693391711471454e21f919c9bbf3f3c9054d01897e0bb48a94cfd86c637a25dccbb9183a340405c8dde977333f405e80c5177133f65e580bb19f9475619d89c2a33314d49bb516b9cda15ca87dcb41157a078c0ed8b188c9f199c327502183020c049c9501781e631846e881db1b513d3e2b385b29e4f12ec1e64df18ada064a5c9c4cb099a45ac1f84b8b8d0a422a5bbcf271d1609b47a74b759e4634641028eb896d339e41378e6a941b36cc5068e06963b12c458e4b3786ee02a45a58e690bfe104258ecb1d0cf21aea599c4a90cae51448ac4b1d8aca158c844412b86ea4d6c0958b36962b00240394b139be2420a588d0fb0dd92b2634e84b726ce158c3614ac38b0a0e8a545c4b3202d2a260b48eb8950f00fc5144a0d8b1e06cc0d386bb179e438c6cf451f869a418c916877288af1594a8143c3878646d21c8c1e7072207545a091d51592)) (q (ReplayFast.packedGroup 6 0x486a850c2a507ba2c4634e949f0bd6556c19a88dd064208dc58842a58d3a12fc17686c315924d9c0b6954b0a1a110426b84d90e2e40fc8508145221a0a945578312a11f423c9065213a1ee23328eed2131381443e3b6910ea0770d0c8d28259068605cc6f44fa985b60b544f94df79bee40ec8ee84a109f23ea48c08335260f457c3dc877521ee268a7d4c4a11f514afe19b9076a3bb0f7425084f922be1ee43ba89e50642441c4c8503b93b637de81d84a109f2457c3d987d10f721dd425f869d23ba527c19a85eb046e0d4416986c30b1e37da81dc2370dba48341a1936f131e065c1298eac96df483434e85130d7e1b0c7ad8b6f0cce19cc81f86fb05ee40ea951c32113bd49e60868844a4df263c4ca89852493043495f521b86422c428aad3610826483c2f59181066a140c36884b70d3a4d9c8aa82d3284d474697285b4a21b0adc1549366a217151c30450df866e0c84811946314f9431e2cb8622a08312848af90398f721dd4811c237066e0d3a7d4c9e52082268a7acc3190642269a788c319064228d2744c503241e1b4433b85f90d8a1bfa6fbc2370856188a663c10d1ad53296215862096230d3c30ec5d30eda1dc482b87d125f652a430e4a7d846e174c5884a7b865e49ba064c739019129e64e9885593aa215416e83372a321dac3b787630f5229cc4c64a75a2160d2a539c19705a2458242cc4a914d1215607d89ae8ef73c4481192788c3708e46fb45338eda1d0c74440fb81f6246a1c0c16b286103ee1c0861b14e60cb407d885b10ae44344cf860f11aa022c04b822b0646329462b43818c3629cc19680fb2576276442b885b067a44344cf860f11aa022c04b8cc681f703ec30d8a730c1e235495d89d9065a216442a89d50f6e1ee439d87b10f521ebc3c387ad20da1a54254842d01160cf48e084c10e26133436786cd24423edc2f9925d0ba2156c01785330e021dec32883810d520eacaaf4a738c3603ec27e89d714e629d446a8a2f945e0fea53ad04713b20bbc0b590df062e40e2539c9d701f62754538d437145f54843d7461b81f613f430d92bb145d29a6a8d92ee945f274cada89d8940b01c49cd471982d60ba438c461b81f6186c46a842d09fa28144e98d7d13b1281607d84fd208e274c4ea91471319186e07d84fd13a6275c2e9842b140a27649a686c72aaa1a6419e89c52692186c4dd8a0f8b1e4e4a502d04713aa1a5c4c685952b1503ee50280fb13a205bc8fb9501087e112c92488d501164f04318898d012e08c46584a0b85ae089cacd40fb81f6281698989d08e3312fc9bd9369228a4664a8490a1240903ee4eb80fb2b7627444e985d30e32235404595b88e334674823844114d20c342f28fa881f71c64add8a0513a103e607d80f8940b281446a808b0bca025cadc8a7b19d92816a8092ad0882492238cd5bb2a863d6450593b10dba0cfc38c93c10d421a8ca808a0524362354acb90c6940b54049568441140a2abc96c4a05ab2e0d8451785b914f229f45078a05260d28be1b095970b721a2c2ec8fab1e761b9c9db823f0c19282e5388a7514e628bca718a0a9eb356ecaa186dd067e3d649d884d90e324f0435092171d923ec448691d09eb31a2c5388a7514e628bc95185d3064e0b647b295971eb1550eaa189d0ab7705bc4e850c7ab76431a9b9d373100956fe08d93f4a493275c4ec89bb24922712aabccb1186e02f46724a6b800a555a534ca6b0bea17bc53455bd887214aaaddc5d914f7175c53c4a6b94d629ea0adc41902b52c5e34e9351162d56e62f280972b6f176467655b5885635f271ac08b1c6928c6518844eab6703bc0718ce4a13f41b484f47f58ba610bc3fa54bb885652eaad7c4e309ca0c3aa90d0570e86548426692a4994b0d7c65255ad882256a626a84e30e05569e19582eb21bd56862bd86c2ab3f022463355999e460d7c7b6511d886a4472938c4f324e1565604482412275564e3b182d0a06340c4a03558f83ba3ceaac6c85710b61f82ab5c337032e0b6cab59566aaf70cdc16a90f7032e55ae3b587730ec61ed4168915eaad327644cf94b113ad55562f789d2a43b48743b9553f8ace15c43604a3386320c84519553da3564cf2a94c4110151541619f8dc2a0731b1c8ab833d094e48244dd87ff0b5e415c81c86bcaa070bbc6e454fda5c61334a5154e5886e35f2a70c22b196153067f68e08a957025c0448cd4a95319442c785f8a72701c49c951c9865e443205ac0b5239137b66f68a1aa92b17642eb8a18a86b425418140b59fca02d2a0cc11d27e94f4617f934b85fa4ba684a84e8a3934ba48e4929328e94c1e2eb93d0945300ec514509398263a140df8f7e9e2b33547c181e31dd53c1e07c803101ed3b7681b90929ceb068c6a347bfa6de067c3df4d639ac63c5413e8f06991f4d2c76e8c8f03b639d297ccb6925e94a5e36b8c910f79183e94b860f065a093c0b590c125ee4cf294bc60f065a093c0b590c125ee46ae9ca8e5a851f350c1478e5c990b12cc36ac45525964032307c32d0e02093c0b590c11b920bbc36a8505258246ac3218443190a18f495d860e8dab093c0b590c1065a372417791ab0c86110c642863d0e0a4f0c36a860ea4bf050ca944c858e0214d42a08c850d1946ae19687011b920bbc0b5824f25f2430492f85b7190a4a5a7a4cf4918de07a48d54f4984da) (ReplayFast.packedGroup 6 0x26a4540c187132d241612684f9121d227691b889d063226a244ed2371352043480d484d91be410446645898252019c0a644238b1227941ef884d120a16244f688dd0d320ce41268995210644dc211876b0ee2273483687370e2617ac2178fbb0196027402e8fc7138116262c483df109a236444e89e6943b08d4a6145899a6e287202bc49f0b12015a50ec3df109a237c299c3210a65243e19c831d069e5654485c76b099a419a483c31d209d24161ef884d120e242c4828a7f12123ee419c87b90eea559c50c4905909a0f7c483890b120a243c50e843709f235f250ed0411469243e176890b07be21344838905121e3ee421b87ad0f6641b43e891cd214a1a4c2c7847e921f0ce49ee876b226e2852482c9052a363ee2485c3df109a241c1ef884d121e2a0c27c956b1439241e190890720d2530c40287b51f724692483c321120e2a044858fb90f721dd46fb49078642385c19089070a6714cc811508385b62652263c597098d41f616d9060a0031afc80086c2a0974a1c2325041821a3d0e18c9040909b3d0c4264d378d8e0c8469b4f4387be05b41a18341066e3842426c3df109a0c844f689df1f721eb483691651e85410616a9516909b13e47a19041067221344ef82290d8e4372820d04113c13d0e4ed89e71e86279281cc5ef06761b1cac14f4386723d0a70bd0391f7134de2f7833b2b0521362508237245d0f7e70b8d37109a0f7c825943b0e730c6446d89cb05aa0cdc11a80a306921ce488a504b9c2e0c640868d3707be278c46d901b849a022c0af8743221d34de22e8d3707be21340b68ae30d162a147134e179a6e0f7c4d24e0b872e10543c7918a9bef0cdc8414b13866e2c4a6e9c63704ad34de4268d370972474c571816d07be0c743688503065e1c146e989e30c6e08a47914dd3865e0d0c30888db049a095c7914d4d864227a269bc84d07be34dca1d846d012e02ac46d89cb011253ba69bc3df13c60c744f490232a421db25b7c37d137d2cc611d910c909b0f7c27c884d0942457c53dc7b90eea264c428c337045e44ba426c3df13b9098e33782628eab1d545b791948eab1b7453d45b59a6e380c22f8e0a8a4306d479143df88ba16d41ef846d109a1b7490685210a7a153c3aa85f90d1e4d843188dd28a4316d41ef86dd241a17dc29080a9230635342fc901b0b6a0d0c1ef846d04a20f7c1a185b5109a1484054918306662142506cdaf1bc206cc5e5485187be16d46a68643088a213436e920d26de1a7423f85f90a4202a48c185fb097e144c42892930ae24fb400294cf07460504598869d130a3d64506485187be16d41a1884d0a4202a48c1846d012e21426a6c52101520d0c42686dd241a54ac32285ab23064e6a426c521015211b434e82ed0fc211fc3aac019001605f40c08645207a18bc6fb43df8b6a1d5422e934d0a9e14f442686dd241a17dc2ff955b066a12fc2898d4d0d1e374c3158e1705ee1bec11282d3063a0d243b6874307be021c93c815e87bf06040be801907be43ec2744e1789ce4e5a6e9c18102fa002c00c92dd0df2026494e4d4d830205f436e920d0d3a1aec313862f209521461998da28eab16d49a686dd241a17fc05484bf0d3a213442886bb20fa556c9b785fb0bd6144c6a68631262208949378f59097e1aec32882d3066a0d0c6e981731c2e0d243b5876d0eaa168496289c711ae088e0518222a58b551c9624dd39eb20d0c19993b11ba62bbc92f4dd39ba636ca9d8c34306663d6409e90929a9b16d49a6869d0dba48342ff80a9097e213442886bb20fa4dbc9378f5906860ccc9888715027a08bc6ed48518dba4834aad85ff015216ac35c86270c5e44641798301031a3922426d34d08ba1b74906869d08fe18b483885ff0bee4ec40c1817d10ba0074422884d1a9a21429d8c47f0c5e189c2d580a906864a3c9cd523b8022049c91d539b866606349b4ce490b16368a915c17324554d3634e82ed08fe40f4313862f166e1f8496ec17d0302412e99d88ea9bef024c47546458c66189c32291b0966f0de459b4b6f8bfe02a23ebd03d0bfe02a436e869d065e19dc88f926d09b24e5c82545b59bee16d45b7955b066a1f5c4d1810d0632428611a92dd297d2dbe176936715921f5c43388630cd61a74a4f8b118bd6180c11a818913911f5e34e87d70dba1c5c2f588d902da490c95689a3139226f408692ec8faf0a9446c45b58b6a37da302d351162116d62da824d01621a741a190a10dba1c5c2f5955b066a12fc9a686c30b1e2dbc9b084130c461f5c3ba860496df0934aad83350d3a1b7438b8f59069e1dc43e88b6ea69b0b4c9b782591bd23ab4890810d032e26125b7c5eb0d3a1b0c2c7934c9623140c33986fe8b6b1a741a190a10dba1c5c22e936927362c4411b8b6f11ba16d49218cc78a82442a5b7d5512086233412c8139198d16d625f869d11ba1a3ca69816d0bf24ab42da4b11aab61a7436e871726d212fc588955110222334406831905aa2dba9cdd55b0d3a1b7438b93690bd60cd4371832116220b4c11b861d06952c4634e86dd0e2e12fc9b386c30d1e4f6c2a3860924862c429b4c3430a6a14dc304936f046e490c12c88cb032e3ab2886c2db069142861ee82ed15924d9c335910d21414d362178622a21b093434e949f0bd6556c19a910d10de21cc301921b83122732886c24d0bd6))) (q (q (ReplayFast.packedGroup 6 0x1eee1669181066a27443b4c4f313a6267c215851c859b42dc1ee82cd09e6274c4ec898d08560ce428fd21d226d0b3685b89d084bb147c0fc87690ffa3d6412e8d0109e63d6416689051eb213cc16687bb134e27b416a8339205d1eee27982cd097e2c4c3dd89a8859b40f4aad85f70bf60cd459b82cc84bb274442f9029207a556c19a825c8ffb07e428f87690ffa28ca482c8df11ba52c446647fda0763d643fe84f3120a2c4e16a8337205d241658989a28ffb40ec7ac84bf11b21ff446e47698686147c0b981f9120a1da446a8ca513ae27449b99068994b56344ec49058686147c0b981f9212e1da617684bf0cfa047c91f8145242e41023a3c4b10cf216ac35d451fa13a41cc3a38769205213cc7ac90bd21a2147c8418ca51329147e27989050d8e0b5428f50d1867642f627989a92af6265a814c9a113be52c44f04fa9882a46da1f9c5d9011e515495284cb07e52f462d78bd08ed340a4aad8335207a17ec2fb8b4b1eb2097427982cd859a0b541a6876b0ee61d8c3da915f094e1da48bc86690cf21544882883e8ed344144c442cd930a0b6c652425d8962263c42e8fa9220e065c3b58763059a09743b49118a0530bb48144c078bfe40f23a3d09d0e8e301a483c9a313ce52c44f24905920e26a23fec4f30ff91d1e48289a309e60b5419b930721ee1dac3b182d1032e264228ec7470a393c4618592af0621301e84e89db13be268478882d520460cdc3b5876d0ec6415c4c78197059a13fc86f827d180d24167ac84f31209427683990678cfa0bb48199066a0e707e484e907313a23406279899f2ad240f4aad85ff066a34044e2507383f24274519ca3320e542760fc9097213a2d2c42b87e0a1430c844eb509d93ae27643af898ca12f275c190907393a60cdc11b834f0ee61ed44eb94bb13a1417604b8cb0a0371cdc18c901a9f9b13fc82e47bb86420fec8398fcd0f5e0dec08390570f7611c2111c5f5044541f611a890aa0eb0fec7e690d120e61ebc08384cd06f6415ca2986eaa0e7022c1fd90d10f5e132c3c38fb6a0cf19f408f923f05da553c9a286bca0bf17fc9065041a68a1b02817d07507f5406e3b894be9ec30c34051940e9bbf022c9bb93a09a0343dc20b921c994b0d340cb822f0ed6564c91747fd885614743d786ed8e861e1c82b92fb0ca2174c3fe86ec980f0c8497d4b39881602a23f8c7c10fe11ff6a1990a706f61ff253dc23b121f5484a33490588564874811484d8ba632923a3d07321ed0f7e083815e83f307e41ef84f9084708a448741f983f21d1c46d8423064207e40b684b910991d1e0fc88db084605b41ef81f909f21d1c85d89e90ebe264a3a3c16d09721d1c426d14913d11d1e4f193412486272a340c4d92139108e21181f914f63ee21e3c43b07b60f1c340442383f227721efc1f907be27aa0fcc42303f221344828d2d180e2ce48a68319021a1d1c44ec8d1011e227259ccc0706320434696833916722374045815f0e861db4a5f82471329301e69684f908ba23340458c07229a4d844cd9533087e128c4ce916700ba2612603c9a7120f1d7c4c2490583f221344838904966316bc8bd849917a1241e48389a10672043418c8ddf1661241e7dc89070f712f46038844921f9241682089848e6b0bb425f8e230cee1cd48a2484d83f2108c48282ed237634b43a284f908ba213419088dd1382022c251837d0e8a34b446e82ed237627042148995210601748b389cd087e301c8da8f60909b0bb48dd8d2d0e8a13e442688dd13820ce4214837d0f1a1dcc4ca90832b45213617691bb1a5a13e422e905d212e194416d86bd119626242d5808b06fa0e2c4264905884607e43a289050642277c7dc87b90eea2f42482c33b0e8a24144ef908320ed241617689050942417c85e86512a992f464288994920b1d144ef909705b6263a0fcc42307be07e239ad3610a0610fc3198639215602a496e8edc83f31cd436b8745120a2784aa888df063a09040fc49058942241416987350e8a13e44d48997021a0c6419b9107045e1db45e887430b42057c1f28462920b1cd43a28d01229a0c7404789a9120a270a680c9e10e6a1d144d4810d234e47644e188df089245da3a2c6d70cee0bb46809145065e447c2d5912d0e0213642ed8633272e102484c47358e6a0bb480d8d2d11be13e44f68f591352043432f808b02be22743a289c30f3a45b422285af08ce04f4a0d501b93c227b492489a89c2f42649ab473593da0c8427c8e171a5a46ec46f89c3011610a41be8997048e2bc439a87430f0e44fa70bce1705b6265a70bc9e106424afa6fbc08b1139377e3b68743011e057a6bec1f518ad34de08683372141242e19c913b12160d3a296c23506721a6487391be800314b495b800095e310a402e80ca950716bc5784905821a22766ef815e909b025c66f475f86421b1c83e442387be108c3af884d246e279c82089a2909b108c3af83df246e2274482955110992276aa8889d11bd1d7e541875f1f721ee43ba885113212a0e3af89da95030d2c81791be8ebf1d7c7dc87ad20da0f7c8b28fb90f721dd442889968ebf0f7c3af49078eea21423afc9e122ca201c3ba8851131d1d4e8b2902f20451d1e18c890704821d0c3b68339297d07e64d4810d05aa241c3a2875f03f21944540829483f3140c37f85d10112241c3a3875303f2) (ReplayFast.packedGroup 6 0x26ec209843f0e662712166c31903f23d1c134816300ba1a2c05881f914f2147c4ec943b01564efc4e24163859a058c85b85010b9a0c6428688cc8b9b0b340fc82dd0b9a12b428085230a1a104c811876f0ee21ac43e888d1283a234c2f8941e859b0c74256850103f20b7416640c9814603222e6c163216e17348a689a30632140489c88d903f20b7425682cd846a148c19b8413059917360b186d70f26194444190b7066e1732441c1630dae42dc256850108aa143ca108793063a38fc642808f10c71b5c66a8c7f0df233b40ee934b193d17360fc89a3137a43dc25595628b97172c2e642a7854e062a42bc4fb26811ff628f8a848ff3102496a47f586c233f23f3c2e92b7d1b7e36f936c8c9f1a6c32747d985464eb23ebc0fb12990f6e21d83da8f771edc0fc405d8d4a01723cac5fb0bee17fc05485508edb483c2fb85fb29b602a481b47698ae24fea3afcb89170d1d4e27d87f8875f18ac1d745cd8b9a073a153c2a726491d1e27b92f28e730dd46e346f5892e42ba376cb3b0de919c695487008cc715a4ac4461d80b6306a2f4c41524fd147e352888282c7058c83544c38b2a37b2126d27317c602e45d24163849a058c2f488dd0672147c12689ec8847192454543499f6a50f2126c1630bd2147c126834903f10ce619c81f905ba1a5418e84230986418a28fc51f02c6463422584130fb250ec46e89cd0e66270228fc1630a3e14047418685287602a433884ad0fb2047c348800b20f6542c30e832108aa0014a1d850f286a527c24e86a302960674155953a8c3b50ec05487d9095a14045c5869100161c6a28fc1630fb2463422581f9064212b428f82dd0826140411a83370599147e0fc88cd11a2195c25594070fce1dd419b9212869f34641028f2282c7058c4f281f902c605b446c8349864213fc11a83372192022c1a742dba80e1f9c3ba90c8849b0c840fc8df911bd058e0b6816305b62374126811f0dde0dec2808e830ca207e434b82dd0692270427e842f01160cdc83f8fdd0eda1dc423a87870e6e198c1f68fbb281a27321a4c2dd0d2e093432884ab066e3f7216dc16d03f2237428084ad1eb20b743764247a71e07e612381f8859b022c27e861d06910a7e05189ca848f0b3402e90b7048e0c644d2424785b602c4123805d053e508439c89a4853f0b6c1238501095a01744f189a505aa1bb214ec29d053e28e2166c05d1a9a0b6c3a3805d13c6091c02e851f28761f6411a918d13960b3420986628e8f01743fa89e88a3f091c280805d13d227ac28f93011f991cd62fa8795237d0b6e12385010a1a0b6a0b1c3370642058a2f4c16d0bd10aa615482ab14711bb6045842f09fa4fe430ec76d0ee61d0c3c691e502bd0f7e2368a78869f0f7c89d4163846e13fc53e834f099a1db43a1905702c6517c97d43df8eda133427f874320ae0f7ca6f425f884217d412f451f934a52c44f442db80ba236a123c24705b601744d2833705aa017427990f70ed61dcc3b187b522be147c168453387b23ea216dc2db03f1147e0cb899285b742dc18e805d13d20b6c4c941f980ba07e44ea42db85b629ea226d51d0c6e2d0a166c9cb072e26fa12ec37706f254a2123c05d13b904ae90286c0816b1a743a38669059901760fc825d0256113405a851f0cf219a433a8651231a10fc05484130a02434c8338d2d1eb214cc19c8fcd210627044ca805d048e318a05ac51f0cea463421f80a908261404869906720d6115469684b70a1e02d428f80550cd219e429986ed0d3a1b74906861d282218c4316813d29cd1bb64e18733139d187636e920d0c5a4842299c905101a0b3228fd1912a721af2226c44d131a0ce469688d50ebe091c7df89d721a61cd44dd899f20362bc2226cd2d11aa2764a1d86dd241a27142f595b0859b41ec81e42a5845e26320c4c3d5029e1542095c25d03121404aa4812b054a554c48342a58a02219c431869d0dba0a9458e850d0e2e19a458888d8825704ac16695530a0255244f68f590ea50d360b6940a859b04ac28095490dc614cc286890482570a94334869d0a021b7438b85eb078a143458e8fc502560b3443788dd0c06093490d42cda31a104c28095492ab60cd41e28f590a1a12dc27f86ed0eda511490942a5aa724d9a0c4c25d054a07e4aa888d513a609340c489d9067248dc4cf8319295e1334261808b22750626aa888d5049a215c42d84b70d3a483c36883dd0c0a17ac4cf831922aa199c301818913890a9612e81f913a6275c19082a50ea62762152c9d306421a74152899f0dba556c16a8717066a0d342f5832105990a964e984ff06420a946ef88d4859b08dc30e425d84ba0b342268479020e42dc1e2851f06320b5428e951710ed14769a9867506ea12c486a85052156147423c451f878a11e408389a9108a261419c8c5f0d320b6c18b946e8a3b4f1436b90f8889b097416681f90a3a27444cf82d5063211344ec906106720d34266876d0e864e7a226c85710b6483ca6d934f089914764e887d7011e13cc18e898d0476242c4ec42cd84ba07e416687690f7611e4083851d0a3e3d0c4d1451f89e611e408383391e8610ac28f89848a3b13cc1e289a913ce10ac19b851c8f770f1423c810713423d0c4f043c5a6a611e433a84b108aa144c34e920f29a244d435d812f078a1b123b4c2cd0f7627444ec83390ed1)) (q (ReplayFast.packedGroup 6 0x91e0f3945080df091c03789a084b74dd40c5803f0289092698887f10315091e12d8249048e12040b582ef097e0a14095d31126ea42a4095428585de544c7ad8e85050e0a147c390031b091206123824904b601bc1778ed328f6263a123c24900de1d4c123848120261312240c481098b03ec3b789dc890312cc28286d7065a263c0c3808f16161b5463944778a7255d2123c06f0ea6091c4ef44679f62544a1d9d5991c19096e1d98249012e023c12d4423896603ea1d9c06f13be1d4c190c6c7254a427c3f64247848e277218ec7c11a9d092618e806f8ea601bc989824884b70cb466a4249a1e603ec27c824904b618442eb85e5134e1a64363808f090233b44ce9243012d096e0b7825b05de268c90191f7011e54cc04b82a59a62337a12dc68b0ffa096c4d14249a1e603ec08682490c22179404785d719da4be46c74249a1e603ec0b78249054a0bbc4f2920323ee023c04b83b313810a9634587fd13ca096e1c0808f012e33c2124d0f301f6043427c816f24b60c8415284a30fee1d24124919d0826023c2ec84c4849305bc4f191f7137d05968b4913c82a3170491140ad82064bd2037c75300ba02b40a8806f2aa2233c4cc89af011204340b289b3048a55ca0b2c05d229a37dc4d5406f82a201741998999136e26bc27f86c724b6197c190810d08ee128c3f687f7135641b43d0870d08ce17ac1bd8165136617b44d694151f8e01bc038937504b646cc2f28da282cb34b404b950e82a3554c199906500ba05b4a5588ce815b1d4c0a880ad2a8201740b6815f933226d44678f47135d0546056805d133226d44db935d135d02b6835805d02da233c04481510696017425c8e3f119e02244cc850108aa143c36b80ad012e1efc4d985d719da1be42f195391c860bec7f7415180ba26d44cc8501066626dc27f86c70492195c37583350fee1d240af8165020e05442118a8b1472191c18747bf895a1b5c05684550a06143c8a6942110c648b23a9c9a913c21eec98989ed09fe1efc87980fb021a05bc8ce8413011e17643a984c5972613123dfc7bb262627b43df80fb021a27ac2529053099a2e523dfd0f30f7701744dc477182d60dc2211c4b30846422a1a4c45506911dbe34a928a8e6f1ce41e6473583fe3462329c5ef0bea290a28fc3671c190d460cb89fa867317d420d80a3219d0c8632f84ff20550c7602e89b085a3174c52942b182de3832124c4ff0cae416a123c4ff0cae0cf482d41f99f0a2a2468c40c98ca219547418a7880bb0c7412382490562017485b80c903f20cec4c789d1094a0b444ed8197045e0b74385834306821a54197831d06423c6475b89c704a20b6e02887be85a31a548c990d922c10176064898f03f20b74124870b06860d0419d869500ba268417891cf1d622d9c5b28338856303244c7819704921c2c1a183410676277c16d84b30ebd092618e835105a203244f088d703f2032428f90b713a2129419b82dd131e08bc0cb824913b6316442e8263065e49b47578ea70f2a113404791850e02320c244849d0562051e07180df028d173678682791cbd147e06489a100ba0d0c17880c9131e065c0fc82dd0d2e144c8e789d108aa12cc02a8eb486a30d44064822f131d0d4606489df03f20b7448742d1863a0b440648343016205cca35835085a3032495180c9046a0d0c058817303f2017416e898f25120cdc86481970ed61dbc3b187a905a2501c4158455096601541288dae86a303241a180b102e607e402e82dd05e2263c4d08aed15d634dc76c833993a212cc02a432184522a02166c6c72945091e3dd87b90eea43240fc4163887e0d4a064c1f905ba03241238320819312e419081f90d2a03242818163059a44e40b689bd0a4a110439a89c8859b0c840b1833911b1058e06482cd02c611b418e8351229a54cc8a685030dae025c0478cdf2462147a190c0c90a061434190451fa8521bfa190c229066e0c74064835101920c840fc84a50dae140c166834313522b8c7a088cd0a3e0224328905d1ba61bfa28fc69705ba3f721a8c08f065e0d2e04b8cd4864303240b1851f11a90a96252865520950326190816d054a03240fc834b2a964ab420989c1252227921a5c46d0643032419d82a503f21a54166816313ae23744368871094a08d416e83511fba1dac32986590ec641b48e08ef10d9e17cc394875b02020c660cb8994854b032419081f902c60a9216dc32103f20a96285833b2346201c3ba82dd054a0d2a124d1611fb60922064c2db019207e446e846d066e0b744f295190ed61dbc3b187a914e6265216dc32105b5032606485cd063208d40fc84a505ba0cdc1a8876f0ee21ea439b94e92876498c4e6431986320322399c69705ba0f7a358c7df280d17362e6832113d917364f682db81920b6c0fc43dfa2221ab216dc655094a0b6a18cc1f9094a195434b82dd066e5572064c16300ba29e4064846d11a903260b183192142058c02e8a792876022c4e2841b02c6017453c943b138a07e411a80c921910c660b189d8859b07e4170816300ba0b34a408854859b173428184b9059a0c640b1805d07be14348e9810d11b2111444e45cd859a0c640b181f900ba0f7c27c911721ea1e7426687f32746237423689e487bf0f7c46a42cd859a022c27e831920f90b36166831903f23d1c28fc4b902c6017453c914d23a6) (q (ReplayFast.packedGroup 6 0x1460da80511e4606d410581ff0f563baa0dac0771d72081c0fc862b0369081e75c807703f2081c0dac1b51f09081e1128077040e39941d98eea840f346403b82191eda0cfc8b541f99d723c8c1038eb903f20d3a5cac5610ae52d1621688e2920f241c5a24b898a6a2e225c9c8fd12012e2629f85e6970f170c2b68ea096df34340ed8d0896cf294c02e897894c32984531841514d90c0e2898302968b3ddc60783ab1edd274621589d096730ddc1bc8b389627170c58946df8ac2170c0c085a521324bdc2a890810dbd2d0e5848b4903ce2aa2589c6d71b412c4636b9488961716bc039438387062d22578cc451992117c6694aeb8cce19c253fd175230929f62b4950694ef0cc462b46b7a6de3e121dfc5350a6e4e140ce43b3841a0eca103c2071f0907e679181f923863baa158c0352525011e35986b7077e0ac2011c047004529ce1b3825894bf4de49be8a438ae21af22c2d245061a409c8e18584946706340c58537250113162ec84c493b30d6c17592b29253162c9e045858b0a102a487c4351aa1242e1af8112920f241c7b883ad1819241e1d383a9182123c6214842d140d23a60cd81990a6a00140c748bf8332066c0079390913b3de473e81f5199521c62e491f290bb0bbc1b84131827e04c424f474d88824742117c74d046a08bc45b474d925208c445d472da226062c0c782eb0cf61af22bbc577045e08c4478457791d208d44fe45218a82534a228d5910d85113e0be908127f9017e24784df0e2d008e011805e877b195407d438387222aa2158c073097e29da108cb7f16e6117c56b420183d23df20fdc5c91d4106d610e8d191cca54ea028c0511a3101161e4890e805b01dc016931b008a01dc016866519aa3a140da8f7b03f6076c7758e651a3202dc1f28f750ad615cc7c2817907f2242c45f41fb805a0114332889d19a906d67428077005a01143328cd5044a0ac428a84130c6e03b4539844f077a17940da88c303b63bac7328fe30ad20e0c46a924f0f661f4476a85eb2b5906d6022802d0cca241a022c02d00ee4c6c52f402d80ee00b49c58cd503f601dc0da802d0ada18dc2f285e30b7e04d42908044826b481c86587c0808b06d403b8637005a15b42b982b10a2a08042f29199008a3e148ff8489230a04d442e88c2826b01dc016938b120d0116371879b21523d3c0c78fdf074a09a43528677007e3dd47c38ff51b0900b60da8077005a3dec0228cd504223dfc09a8a7f10e10846609802d1ef6011466a81b500ee0eb41f28f750ad615da09ac6350ac242c47f18eb91dd608445754045805a06d403b809701a234640228451079e00f42b580990ae601ec09a44519a323dec03b82b10c6a421c7c2817907f210ac4b2404580ee06d40168f7b18260ac44ec842b12b218d4849892a805b304c7428025036a01dc31b930d19aa08041d281db0aee4aa477585690ac239947c38f7f21263464022872d0e9a42fc016826921363ec46c24201836a01dc31b82b10a2a148422841b5836a297c5218cd503f729f451941b598263c8c52f8a4319aa07ec7bf80770ada27140da8f850b8608042f38f75240e42dc3e041fb80ee3c8c319934303f52bae3628f8494bf4cf48d5807694873c8c03b939514bd277e66a81f51f0501de7c189df00ee33541f48a339fbe3dd24efc07719aa28cc7c1490f8c5a29ea06cc0d91c1901de7c18077012e039c7bd890f1fbe277a487ce8503ba3bac03d8a4301311cd621688b680ef3c8c39a933500763bac487807701251cd67918f8303d23a1203bc0770e692a2699f92ee950b16f432049c58c5247ea09ac9c51f09013609a804d02864b5a47cc42d11f12a06309936294ff33542b583a50aef3a1460981db0ae63bac7c285c31cca3f8c0218d190c223dfc84985590aee011495b859c83f73bac0fd8eb903fe16047f88d1894fb0f947bd4a7b8af61e6a100c1c504023bac2e183ab0aae4d943e2872f008a403c68c48f9885623e2539c0ed08a128e62b591f093b30eb41d48f7f05363dd2487c1ff1a32033c706490b81d23832105c20b1f0922761f383e51f0641347ba42b185622472438c3e51ee90ac6158846d10e1085e10b8f8490e30ac41a2889c8a4303bc70642b1921e0ac47918871012e33544858521267a07bc01a8f83251a4d0c2e1856d0bce453491490b7147121c61588f231826025c66a80bf0a424cf40f78f830ada4d0c2e185e7229a22f44388fe513b1297e0fc8eea948700f44ef4a399eea22f41be88d48563243c1588250946707d474249e1a02a3ae2438d18d10e23dea4efc3e31ee921c61f383e510e127760d98f7e93b318cc4ebd4f31efd275628193c293a712d4ade49d18832109c52f49c9919e028c4d649c792be10544b549c5842e3baa4ddc91706fa246a032c91f00ca24824cfcb6f13a926361be895e929b076c66a41f983f607fc10081f8921f2304485c097120f023466a4905990e246246bc9510caa1f5a42bc85712cd22762f288551f05220e4e0837d13ad21c67c194291ee921b627d94a690c7174c4db485d8bde232242ac5d70bb225ea415c5d90bae29fa403cc3918b6117c63242b3856a0acca3a47f1968a356c0e88eca8f7f0b7c4c3476f80ba022c467475381e638223a4c1e71b3d1c367048d7d1b3d191e0e780f2898b023c667448185f24c22142c1ab1c71) (ReplayFast.packedGroup 6 0x1ba0b4c79f0f461e2c3a583ed0996059a0b2c15b00ba01dc4f0816502d205b492192ad0ef626ca0b4c07702b6059427e831700ba26dc4678ddf1365059627e805d136e017469688cf05da46ec470842913c24dc418b878d0fee1b1c952415b80ee056caa8815b02da11b42f288551c49056e492816902b601dc0b293612aa61f5c27a894f1176025c04685d7183633b421c942924d625220b4c16911c505d65c78b9b07d22af20b4c15b012e0234120956e82b72494471807702ca410c7e4807702ca4d8421f815a82cb24940b28923122a0c5c81c891e82cb238c48a807702ca10fc8c6816912ea05d44af898d08523e4c90390ad236a3a4c7cc8c1d037e24da0b4c169124505d621f9153096e46ec2d7813d20b105a618b8a1c82cb24940adc3170a5a246207fc4fb041503ae04695b680ef03ac5d2807681d703ac03b805d01fe23cc1a2807700ba03ac07f88f314b6296402e816d08da490c9568b67148a056c51e40eb80ee145418b806f065e145418b807700de0cac0b2816900ee017452e80eb149605b423692ad14ae513451f40eb8a2a0c5c03b806f00ba4634835850105660aa407580ef1d02280a0b2c515062e01dc037832b02d20c5c03b816502da11b48358a7882cb017422e816d255a05920b4c515062e01dc037832b01fe238a03bc31701fe05a403b8174853b0e5c3f44175918a0d144bf84fb128626040ba91db2ab2256c4b8820b86fa128c32f928708c105d64bf829d130101de105832d041643cc105816901fe0c5c07d807723b605d44c1895f289a11b44be4175a3b603ec0ba85ed08da25ea03bc8c900ee231a105c0ff116a0d1407f8169116a082c5d543c182da41aa105c4fb122a24940b692ad041505a60b48920853b11b4921885716cd05a6195816882eb0d0c3eb8655094a13ec81587f70f4226ec230416981fe05a4280850d116905a60b480ff116a552c236844713fa247a0b4c32f175503fe07f90f302ea0a74371816901fe05bc07d832b12861a2c9fb42a59a7a154c713429d82d203fc98989e882d303fc989829d0d1603ec67c816880ef0c5c35b8076853b0cac07f417b8ffa220c91289cc82d303fc0bd816f016205a20bdc0ff02de03ec989817b0d164b0a0bdc0b105d2025c046816f262605ec8fb9449054905ee2f2885519d905d65d280fe82d3025cacf40ff81fe26d407f811180ba248207fc16901fe044428a8317216e01bc25c8fc92291044607f81690222145418b806f0fae24e432d87d70162025c0468cf10df233b42eb894f229a48cc4a44111865e03fe0b48317078241ac07f851500de3f2207fc3c120d64634280845d02d212e415982a9053a047c3778b8b27c609a405880971f92023c63f8c4b176a331465c802501fe06ec088873d0e7e1d643a7817b0a5e05d21e0c16907be02c40478097136e1e441e043df8162025c4a9808d11ae0f062ec8cf119da4f5480e42e180ba24920b4c05d124a05a417083c1216e140422a84b90a1e1b5c3c986d51c7e1be40468c7f19da07742eb8c9f188a0bf4a1083b2878314048c684b90a1e111436b86d5011a31142eb8ced0df254e49338cf1198a0f0493242e196ea2eaa105c05d122e244c255820a82d301740b482e112ea257c4c683df085212941978947011a196c8d492250bae25ac0b1897c87bf01744af8975094a260c32a913d0b421ac2170c1690a1602c418b832f012e2394120869500ba02341708cf10cb6244a170c4a500ba194491883df19be0b841be893a8a17142c47245ed92ba51fc4a2450b862e142c103416980ba24940b48503229a507447284f500ba31142f68918982321546084c4580ba247a0b4c31702d130e602e89189837253c2f6894a98231794a094c0f82723d8a606c97f00ba29625f1ca5500ba25ea5d5c207136d0aae34e84b70bf20aac3614ba7862e14540374ba58a2a0c5c195806e96eb1b1c18b95368ef726e44d589ad135e56944db45ed87b217b43bd413184ae4f82027c04f026127f6470944d11c92786280954891cb26bc02e891a91c7233c02e88b491c326ac02e89168777025c1dd957f195921b64d589b5289a26ba3d5c10721d61ba2064c6a501911ade16c89128d574b3c6f982911b35194e29b92cc89ef194cace43f9979637840df8d988777091446240658ba60174489865728561d1c3f9891b0f521404355913900ba01921d9c2ff25d10d3e32b94248433174c4364165936e26ac4d786c702c9085e5e58ddd07563782105c6c70d2a4e94861416582ca06d2103c05d124507e605e80c3174503060608c2c836b13dca01416980ba3bb449140d9974e2ecc0ee8baa80ef13dc32a84a5077500b6016805104a500b60288f23005a02c4a21402d9e460144609802d00ba01dc06c8eb902d23e140da8f7f038a185c4fe41b580ee278406cc051005a01746098f23035627ec4fe807701b210ac7bd40d9805a017406c88e080ef3c8c0288c13005a01745ba80771efe07144fe86170d6d01de9b58b7480a3304c03b81b500a207e4127862b0c6e18d47bd8f7f075a082c1038e6511d23bac74281db0695081e7c28d1901760fe4103420b80a201dc0fc8635036a23a4849420791c6440c47241f980a206d403b81ff1dd607e44748e8504aa03444a641f980ee06d40ff81f91dd507fe1df8fe283f3346410b936f0369)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f042f591f914560864516424b82f6092c4f2824b02f604c40af91db0b72055caac868b09861ff47d3424b82be04c40ab95590d1604c4aac80fb02e24aaa0afc131065a055c098806321e605bc0bd85e5012e057c345808f0496229467585d90bae2422125c08f0d164f843738c6482bf01dc09890450d424f0419f816f29fe136426b90f306c2485c7648fb12965055e195813182ae04c4aa8807702f6092c0ab8131096e1b7434e860526c24834aad850305ea025c12b89c51e4223aa098c4b900c6143c0ab85030a1a01dc12586dd062e05ec8e9815f069201744da89b30ede04c44d684391f7a23842c98ce88263018c125831702ae140c28684b923a6057c3b7841323c21be4125806300ba055c281850d11c605ec4d984b90a1e01dc36e831702be0d24098415f80ba057a0abc06300ee1b740bd805d053a055c90685eb0a1a490c105850113662eac47289ad0fd623820abc05d0a1a082c280815684970cbc125817b00c601dc14e816d0a1a490c105954b20d6135c20982d105560bb49068ac91ff10b4627e805d14a630341688a45147a29e41ec839706fa128c3bf859713fd0a76031805d119e0a745d5806309fa0c5c6ef429d82f6018c02e89b284971a940bd806300ba0c5c14e8a790a0226cc27e850d216e092c471429d8d4a05ec031805d00ee117414e820b02da2b8c0abc15717550a76031817b00ba0c5c4d988e3065e13e4125cddf175505ee03b824b208e092c03b829d00c60b8c9e085eb287605ec4d289cb21e605bc07d91f7021a4bb44df42e3865a092a0bdc063011e01dc125829d28764f04879816f08da03ec34587fd23ee540404b84a5082618a40bd85d919d50a76195824b80c6023c03b943b00ba11b404b81658156272461b415b97762edc13c8bbe82af21b44d940658bae3d9a031c06300ee1b740ad806502e255640b285030c1e055c821852920221bfc96086090a6a4a620b2c15b00ca55640b8806300ee1b7418b8165096e1a74901955b241a46741aa844115924d9c361868f207e442a0b2d55901f6476ca7f846d09d60594125891f12465134490424b92ba256c4ac865f094a0b6434b85d30fdd05964a18945127651344a0406582b60d140ad806300ee1b7418b846d00ca12dcaad920d162e0cd42f5816504960a744a7850d2486082c280894b12921fac3eb429d8bd60b54286954b2486082c2808413053a174c11b8a74853b25bc4b289590cbe50e49ff8d82849725042e98d9710863b0a0b2cbe30a1a490c105850102ca25742cb893480cb11b448a892312421adc032891e82b701dc0ad829d04964aecacb904710aa25e41dd82a986ca38920adc8b500c60ccc03b829d04961b740468097122a248448f815b096e1a7490685d70c0a095c8fd8cac853b018c03b829d0496025c18b92bb0552231c46188b905c622da154c0772576304214ec8b500c60ccc1258097011a0a744a78939048a0b6412b8ca327c21be4a9c8caf0cb61f5a14ec08d0496025c0ad956e8497092c03b943b053a411c95d93c1118a259c4bf85eb0836028c1f6429d80ee092c0318333287602a440c91831241092e45a807704964114244943b01564f0495d833f0d4a02a404b80630dba0a7483585270a561a2c26c862d0c6218a4a9a824d0e360f0c9ba8574853b0234055809700c60d8c48c86b7014630ba125c91500ee50ec031831706860ccc8a682dd06a6104c45a83430482238448c839707b20cdc051872b07f908661be84f5053905964b9897b12ba25a4251839728721df4899415b848609044614063865e056c835807700c61a747e282ab233a135c38b85eb0c5a059495684411236248c48f89170fd624620b2c063096e01dc0ad919d05561a747e284d70e2e18b458b85eb20d6115c2758923123e22d42e9816513763e520b2c5d3233a104c2c789d30792246448883d90496187c3e587cd0f1e1e1c95a83f101662f52031c15b20d6018c0b292ad1236248c490891f289a245a0b2c06302b641ac48d89231242247c45a944d122e274c482406382b641ac03b943b23ee246c49189211232245c4dd84f5094a19541ec8415227a17a403193b30f321e7c2c785eb0f1e1e0c3c5853307620fac05985d1116a112c31d415b82da0cbc03b86dd012e056c155920d0b36248c07588b482b73f2404b80ff06560c5c45a89210bb2023416e8747198a0aa447240ff86562eaa03bc165124a059423e807702b60c5c1da84cb07de4674835904301f6086428580ff00ee056c23e83b509960fbc18b919d2086086483580fb06fa0bac1ef85e510aa3e5210cc413117a25744ac84410d8e0864996895481ff13ec22080ff1282569449e44fb81fe22e21f7c3b502b605c445a43b588fa01dc0ad84fb233a41ac20980fb07de245c1be82ef076a19446c1879f0f1655821f7c4cb02b601dc27d906b208611f4a2482ef1a6202c404b85e510aa0fba265c07709f611f428586c722a6245c8d6891888fb059403b83170a5a1b1c27d919d13a6104c26582190fda11f448c44cb8996247a296c07709f6142e821892289f705bc0ad44cb82b601dc8fb836323750fbe0468cdc87db1e1439241658a2a0c5c0b2806e87bf48c485686bc82cb0cac0adc15b00ee059491b8ba68567022c2e983ee82cb056c02e81651371082e223954a82cb056c28a831702ca) (ReplayFast.packedGroup 6 0x202c40788df0d2a0cf48af87ad0f5e1d8c83685a123821c4c1bf86cf0d9a17cc394875b11960b7c0cb810081430284173824f01fe03e417493b4820b1b1c0ac40f98c1e093c07f80fb0a2e0ba43f3816b020a153c1b4833501f227b432a84a1132e49448ad40f9894213cc34a91b910e61594010859101f2016c4ca82df1bf91646209844324fa17d44e6456580ce01a48ee81448a2f27ac12b89e8899f0b7c93440a185ce028446c88db28ee232a08dc11b0cba0512050c2e70b2203fc17480a113c6279c19f86dd257627944c8871f05be065c1948eae814304140b587e705d203fc07d84a109e61b2434b86cb0aca4aec43b887b132e458416f85950fca4a0c05087b50826270c28b8739099d159634b886f13da26544398197067e1b7416f859504661c7c94180a105a23acc20989c1139a1c742b293af099d1b2e34b84f30caa4fac8a386551312431419485d50f551b260b593bd13d5197601a80330581164617380fb094213cc17485910cba26440b582df032e1b2403481991d691b262dd85b91ec5197625085910d321894250870b26be1c8a312c4a127bd164634c877d13c50c86194802c85cf03ec17383210942411c408880d11be455c8e488dc86430b9c07f950285cf03ec17390470942236453488de85cf411c07d84a109e60b9c190952507d627b2190c3eb13c90b9e175816b097e1624a8a87e701fe411c3528269094213cc28a805d0642279c43c887710ea21ec01085170f5e415c19485d5294608b47ad86e90d921b2c32e877f138652b431282e70b221d9a3bfc0710059145e28b85191386107ca4c89ce8efb17bc19e842b24f91dce1748dc88ed3520c4d3447b8f4211ec0a2475981be05123a7d4831335196607f8e0c86ff0dfc32c948c8e7b104c4229349083e266c4ce80710732526439b4733820e0582396d3eb232e52120dac10d03691cae2a185490c0e1022392c33d23811c8e21585ef24f91c6e2c78f4a8e3313cc83a4717894e455a210d057291d097e051825e844710840518231262d027e11190ff013d1bfe32891088ddb060c0be82bc8dcf145c218859728c11b5600f837526a6048a35bc7f50a3d1ace97f8df48d630b7c70046719c0237d41628dc088d70014008846a8cc72ed466281c719d1153e0c1853d02fa153c34382bc8803099c6bc8670836b0c8c82741598f6e1ebc82b81590369095e12b80fa814310c42c99282813f1a6419e840080c308e471a80cb0142027c39180608c9f4dbc9b5863c8c770d9c99e462d858e322230fcce9198a1a9c67845099aee3d6a1f0c0a3084213cc044822b2a890566a1b87af0a1246bc0ac83e0819710b4065451f8a3e3c8a302c2dd0f7d13de30884f68bdb00ec396459b81fe40222bac0ff0dd915564e88a608aa702c4487453381fe01ba297c555150114b607f86628a5303ec4724527a16e404a285c0ff24d90afe07f82be858303fc16042bd81fe0af215dc0ff05750cce07f833289ff1b4c32744fb81fe2cea087c063021d13d607f93a889a303fc7f944cb81fe2b12263c0ff09a1086e07f821a8987172481044a3844a3d2223ec6b31c29115e07f912888970abc3b4441588b648ea1fec1b31ead0fce07f947c87df03fc769414f8dc2053a1f6c2872859088e19e822287d7183c38c43df9752326a1e4cc9d1d3d0f0e1969296865f4a6c5b6432b89fe4b8a15bc2c71d7105ee82482cc81ff0cbc07f817b06560ada10cc82d00ba223a0bdc21902f60cac1a9c7bb124905ee18b835306561b1c2788317078605ec4da43c38656245436384f10786095c47243c3a47e0dec1f9435386760d4a1ddc19b1ce90ed698190a328e63fb21d8d0a3290e4c0a1cbcc6d18fa515a1a9c22923410d4664f81f51c990ade03182b593620aae02e891c853b31144d942578942455a10cc21900ba0a7412b869d043201741a18063097e0bb415a82ab29aa41c415b922b169620643f042b584320174491805d062e247c81187730f6a52ea10cc32b0432018c12b84bf05da1a74a6a9071056e0aac9158b4b10921f82155c00b001a1f8210cc2ab00c6086452789fb06a21a74289825305690d46031821913f6293411f8a510baa0d441a943459ace3cb422f8f388433086452a8a01047e095c34e851304a60ad40cb936b1d59086612b869d0a26086215ac4bf05da1b0415a83450762351a10cc25309e20bb425f89b3122a261c11f85d5043252b44708071072e182c1a283b1892201521cbc987136608fc0cb835384a64dac2f28eaa868b0bb425f86c1056e0ad4aa78b2d1a8d0b8e927933f233d0b4620f85f11ce50aae35282aa84af0cac12b8c0d05570aac12b822905a212a402e831705ba1ccc19b90770ca248bc4b984eb1d050b4612b82ab00ba018c4bb42ab84ae0cac4db42578556095c49042ab855650dc3dc877504ae0cac18b90c9122905ee2ec817a8557095c14ec0631239095e195805d136a29c4195824b80ba018c4d8421980ba26cc471807789fe01da109c2df280108260e181a91b7105ee7e5943682bf03cc71241578412084c76b413183aa3c0a03bd2710f5e1d0c82b94fc80c704c403b904702620cb4098806302be556407d91db02f6055c12592432a96104c4f182191476299453784c71435086603b817b0262057c0ab85d323b6552c20992430496556434580fb0bca)) (q (ReplayFast.packedGroup 6 0xce619e833883773ad45f881bb1c710e7e1f1931886ff2e7c5c7845f15b90cae160810305790c6616f82d713490b9e74b8f630376307a15bc06306d90ace16f819722ca0cf49ef8765100104ae25f812a850b17bc40187d110990a0e018898e84bf06c46d74257890e126c0a6423999de05746c8416787f2059c5e281c51b4d08c6205840d073e409a109cb2d216906860d0821329f60a12111c19b26d6015429a869f299e1aea110cc231832117c5e141a184262f9c0d08bf084273014a7d8e5e840714e413341c9833606642a0801104cd06e667686e519e106de509801d126506d60d68bc682cf0fe40dc81b717a505864f99483125d056659989a2821739a45a9410984ce398a080c59913ee28dc2cb8a2a81f30b0415f82a12ac9022e6cd826f1b3901de07f8772803b01dc07d84a109e602848af87af0b421e1c3d6906d0062018400e92bb01f2445c34b89a904be0cf4216808b133a470438984c1244217ac7db85d12a662df426a8c5481f347644d24077820200c495d80fb014201dc174806101fe0584083808b085a02c404b8ce507c203e421d89ce82030284058808b012e319c19e822b19b20d7c65840f9811602c404b80fb27e236241be8101131101de018801d257627ac018806101fe03ec25084f30142457c3d787870f5a41b400e886910d6097c34c833d085a022c4e5870f099248847db85d1133e2df438084d5078d018627980fb0942028400e80312576457c3d6906d00c201dc4f189e724ba13343924077814203ec27984a122be018400e803125761ec43d480f922c201dc4cb410185be3312030c4f301f61284050801d00624aec8af87af0b421ec43d487870f5a41b403089e310c221944f38697067a10b4045837f23821c4c26086cf0d9a17cc7db87a708be0df43e186a922b61672030c031257603ec25084f30142457c00e810902161ecc3e887b90e761ec43d480f922c2265c420883d00c103e6a7289ea80ef13cc8af87ad20da17bc8fa925c80c310dc85285950b26018200ec03101f601dc1968745097e0bbc07c810d003903e603b803105de12fc71187450142066c0588097266e261200ec0f90fa6007408086fe820b004458a4101801a1b5203bc03101f602848ec807681f31f4c6bf82831b0901de0508031065a4aec07d84f300ee1ccc07c407780ee268a07cc2ef097e19dc76682c120664df40a5403181f600c405084a109e6457c3d78743036900c601889a701f61284279915f0f621ea4018825713520cfc823868b134a1ff49759045235e49a47c78489093a1a8c08382d3058e052c5a78ec680ef53944d44031814203ec25084f3006201dc07c93c10bfe02244ca8223139903e603b9047006213cc4f289e9228e265203bc0a1006201dc4f6833d01f20ba44f48101132a084c1af86b082033d7c16f899481f3028417484bf1c4603e44ca8231132a066c0cb8ead06be370207cc3190ebd01de27980f880630ba407f8031067e1b749de93b50e3e08941948100806301dc07d84a109e6457c3d887a90062455c4f5865522b6265a018c0fb094213cc050915f0f5e415c3a180ff01620224194832b00a233542668a6b00621bac5858651228504067ad82b72b3101de07d84a109e60404823915f0f621ea403b89e30caa456c4c8407780ee0282080c4f301f61284050915f0f5e1ecc3e88787020208e40b3810529ca07241cc8158839302c40558f61139d059e05080fb094213cc8af87af02021e1c1594159886e13cc04585d3109a38d41f885eb07ad04164e194e5137904068ab89e681f32794a7289ec814303ec05080f9020223342d188da820303e407d80a1119a411c46f924911ba0404086880d1022469c17788d1251e0f6c9d388d2820303ec05080f9119a043482388df101a204425084f311b2496c46e832d097e0bbc34c81010fa6194438086810d7e536453e90988203128419a872281f3028407d84a109e603e4080860f0d161ff40ac8105021a0c9c82a8465099a1e8c2d0879d0e961ebc3f981670a320f9c37441058c1e0564127810513520cfc7c793c11e7e4dbc1018ec6820b04144d2410181f203ec0808221290613cc25089e3257627ac173860d05a6061c11f86990bde0cf48b281970dce49f440089bf083e1d444e58a0f03910b9e34c886902d617bc19e927d0826107c21889cb137e52641cc8071097a1cda110c0fb0202043405080f9094213cc3fe84650b421e743ef87f302b24564a2789e282b31da44f4410181f6028407c89a51346040495d89a90c4a2612080d2eb134a03ec0b584f30ffa1da49f5874f00e20ca42ea87470dd20b4c23d87f681f3028407d84a1208e03e4127860f2a0612fc1778e2303360fbc73a8985132e496c4ca40f9a08e028407d80f9065a05ac25f82ef06da0dc42c48aeb066a08940cc825b0202043419184671b0904064d489a3130a17bc8b281972a5a200c71c875703b2088207cd047014203ec25084f301f2279c4d489ed021a197c23285a10f5e4bba07cc2ef097e13cc07c89a713ca043434c84a10bde0cf48b2927d0ffe104c20f84310b4227344e0846300e20e641bd8f2681f305ac25084f324b61b1c4d186990bde0cf439e927c8143028417380fb094213cc07c92bb208a1a4c8af87b10f52236c46e84cf119503e607d82e7014209a425084f311b6) (ReplayFast.packedGroup 6 0x42c06d8091015214441bc82fd1621042e00d8549039e003400d809306ee042c7804377801a006c06d80930122149c2af40db8e16212c06d85490a76179c98e8377115a20b41cfc5d9011e33b21bbc09106ea018c6b686ce81b7003400f801b002a4e0436a84a90a9214ec1bb931d0bce036c41892ef0f621ea48b0881e81b713c436a84a90152036c20984430a3220243d7841d258d0dde98e8329001a152429d85e706ee064407f84c486ef1b3c12ec3b506ca11ea10cc0910a0a0dd437c8586821714ec2b984328123097410c805d0a9a01cc29d80910d0e150c3038835021616c49958fa682170974039810b015210e467d42198122086444d810b00c602a400685490a760ddc2208171167210248d991c30bce1c9a1bbc0910216018c054800d06f215241bb853b073e10fc77485e729e2063c2af439f8122152429d85e1110a0ffa10cc219073e09741de84110baa152429d80910bc2042c03980a906ea150c1ff8441249a05c42d88e1311410ffea7883fe873f0864039888b112d097608580a92486042c054843f1d49086610c853b012215242ef854d00e61a1c2ec8faa843302a4085843f0a9a01cc29d80910d0e0dd42a48f971f420f8c2f38faa82171bac425805d012220e436a805d0216181c10c86590952102420990310a31042e08580a90bfe024403985eb0daa017410c86590a9a14ec34383750c0e20ec7cb906f06760e7a085c2190daa12a402e825d0bd6042c418823715122132085c05d0215097602e80911072102403980910a7615242ef86d50a9a1a1c054854304ba10f42d888671f5a195442d425d80e6024437582190cb21b5429d85490bbe01742a68687001a007c00d8015102641441ba86551f2e3eac12e809d0812104c2e983e92a8a205a36ac07310d5196604884ed09e2229a303c09100e6003400f801b002a20e441a865520a108663758218886718dc2044411812201cc45188ae87ff1534039853b01221a1c2a4801b19da3eac43f80ff1f06077c0e78f028217024441c40db86ea3522048c81b00ba212c40d841107fe0074048860f0e5622a403980a90a92150c29d843d0bc64c742d8889f0bae023c6734091801a152400d809101b6042a208c3ff082243c4085441182c602a21ffc41107fe20b400f8015001a006c82892bb10463ee43dc877500e620d459b951910611046054943b00e60914087865107fe003400f801b002a20c441a9051230e209a1ffd2bb0dcd0916281941c81b7073c054837906ee1042039c01b048a152429d85e3263a0ffc03990470dd101ce122872b048a01cc06d8b52848b1c2c039884b049e183ca4d85490a764c742f38244884307cc72f44119d4a39a420886290c6209121ffc1cf048b003429d8c7b11d603fc0c8411b87fe1d4a039d4f10c0e1ba403982ef015215242a1853b00c6454c82185e713a61b3c52f879b240a11fa039c6e900e60bbc30385490036091418b81cf02364aec08542458c0e1964374807305de181c006854d003e099c36a9217028a531c594867080e7003400f801b002a4e0403983290c0e383430394f1001a152400d853b01fe06440e785e7202d01ce37486070a9214ec404842100e620c42f085d5048a5302210c6e9064a1bfc4104073901220b405484bf06ea2a0c41384330dd20bbc0068015084203fc0398050884302a4006854d003e14ec13388210322301c41d92e11c8610843d7470b80ba206a374c81b0dcf017442546078c0e05bca788375001a1b9c9a9832d01f61c2c36a86e9102a20b4440808929911c2e2a4853b26f61d142f146e78c0e05bca7886e70dff0dd491f86eb90be1ba600e881a8dcf14ec2a485e7001a064436783650769181e30381728d9f152400d81cf0abd181e25f80a906f215241bb801b0a8600540538ea508223f0c21f860726b61a7409990008d9b12fc80c847e8d471a8c9e48ed703c23cea365c44929411b26a7c8dac8d63065c0dd42dd85ba453a351d3c903a607b4781469faa221a7c74d81e11c991a7e0ec81f31e051a06448805d105d049650f8a23144e28840928a248cbf261c02e89108c3b187460e465d976a31fc0df8ce88cb714143824625953e4e222f9d387164d16ee593937f157d112e22581f303e23182225cc4d03ee36a208dc60f0be617742dd802b18a20764626825b031e112c08d45f38e02044c225825a8b77183c04b45a383a630f422f8c948b3b07ac0ef8d5508be3b3a1ffc3ff03a637422cccdad200a07446eb43dfa6ea062c97b90a900760f7a2cac59503ca07cc6f145959b3207b46d4459182022be22b2c1f71e750f7e63d80f1212228341ef81eb03de38222a9c323030e367a267d2f7099d089e6298c5703ca3132106c2271caa38ec1068e2a8a9f37640e28bcc8a2f078c76b44cf89a2335a266c6b70652383426684af0b7216ec71044cd849236b40f484c9ab2e3892198c331261e29da260ce971efe07c4674446781be096c233847b25b6389a23dcdad1c4a07d463344678b72380412d8e211b5a0a1c0804461894213c432a84670d8e1a548d193190ff61ffc2d083e308c1119e28d895e88cb196c4764463908a211c01044379cea2cb47404431885624c21fcc233218d0fc611994ac87af0f5c47c88f7084e24021f3c69f2b410f86051891887b7231400e890287af10b42a9842914c5))) (q (q (ReplayFast.packedGroup 6 0xfbc21b407780ee03341bf80f7049e396a066c37f049e0ecc2678143019a06820a1c00d06fe093c1dd83b307be03dc307816b1f9e133c0a181cb16d2313c133829b247a06ec31f8f070a9a1c842db83150ac6135c74c85870ff918fe07081a08a9b0eec07b837f0766133c0a1824f0c1e05ac7e7863f03972e24a65414382d6093c7e783810c1e351c38a813b028601ac07086431fd214b423880fb0a0e072c2a644cfa47a06621efc24f06aa10da1d9c37f01ee196a1bfc0f7049e05ac267801e81ef093c0b580f707be03dc1dd837e851f0a3c729437f849e19b4127933c81ef093c0b582f506de0eec45f824f02d619b495e8a3305fa0e0430786871fce001c04080f701e2110c319813b0286336c7f48aff08e203ec283837f07651a1e51983b08cdb495c03d93950b16392c968465b82d6093c45943bb849e05ac17795a7025612fc71183ba821709a40854659921a157a323c5470a7219b42f3460792163922045c60710a6022a303cd331a6a09b469545e18ad252d22d9c7d3125d12062408b708b633ec4721459982e638040b986b289932dc4593826d16c51206593828717410ef625f86c0865f466c19783bd05120a1c7d884c90902350a299c3170a6516465a6916f15a914ce00e85328b0b2c9c55f81e716b1072e0e58397279a03ec5f781d11d3a3a3422f8d52815f33c40578cde8a9b3c146af845f1de915267d88d928a873a740ed8cf08a770d9419c452599d23a5c0ed8efe89933ec41338d571aba0024143928d1a81131624284950d7d128e8ea89aa87db23ac8cd86f9065e0fb41448e668903075461d446b801a4f642f0854b0b7a423a225c44b03b22532225ce8503be31fa208c4111d0a31fc0fb8e9a8823277c0f98410886716646d681d91bad10460f88cec86b33a440f88ce28327112c386413184fa37fa032c13101fe01940c58007031a14dc3238192855310441548f4504fa3d92154c411051209bc7a84193899204c615480652b2e03fc1b183591fda3d9c0988d8f252a064c7d5853904e23ec47a9413181fe0a241378fab1ea64ff417c813119d90d661b2836306b20aa42408acd08d610ca240c1e303de120476b446b996233640eb82c3193e0be465c4433998a07bc78b44119b1a35c41388d7a855303fc4d19597045a175c7f6425d98de3c240f38cb480cb565c12e80ff1346019415485d71d363cec0e88f0305f20bd471e82c31f190aa612e80ff1346175cacb82a880cb0974acb80ff1346019412e80ff1346175cacb83631c490976acb825d0866104473c832d01fe0d5417783b11d16449491e82f928ba38f46a98bfb059248d40ce8e38882311ac0ee81e90762104476b446b9d360ec479d81d11e06104617c945d082238f2219c25d2b2e0b4c219809702d631aca2e926102890976acb846b06ca09749d5935f1252057a235c357044a3e345bb8e8b03ba0be4777446388d2141a219d59704b910765818b1b03ae2c1a208c279293a35aa204cc6f1aa609bc5f5440186c630221ffc3611c85091e94f84a31cc2091c661827b18e10ef69508ca0876b23ec1da841b11f62e4a1daca6d085a23f21bcc06321090dde76f8f6703c63312197c32f254e39721bac1db1cf10ce66eb8dad03b6319a13fcdad1bea09ec713426b80ba20ca10cc1b317b906ee00a884900ba2062049c0930abd05fe5fd8c4282a706040be929c802b00540dd801502a605f40bf887d04320d8ca38421982a621f40be817f1ce9054e00a817d02fe060c10c883f030e054c1b18c928433086400a8355107e05f4505420d830e083210cc01503770d841b2817f030619c20a9c17d02fe060c0c382d71cde34a47164015a5be21140c0817d030606ec1ad8153002a09fc1358e6a837706040be8e5a82a706040be81831d0a3d3472d826d06b63d6a092c699067101ce29a92e4801f0cb4039800f0123396c00fd2f7031600ec63d401b833248f495c401380e24dd408085b91dc9003e36b8073065a003c96c81530f79003e196801f00e6003c0b5835b04b6004c048801b0d6221f2048c0df0661006e006825b0dae0cb40a2801b003a19b408e8fb11e1d006e49388430375004e009806700360512007c00d02d605fc0cc8b2d0392003c185835b08d60512039c01f0c1e05ac039809100e2019c03580ed001a1b5c45f924503024aec390858504320074a6294890b721642048c6d700e6007c45f860f065a05ac0488125121a4aec10c865b003908664a08947108617bc762412582d60cb4307801f00e6024436b8a33248a01ec0418aab2912036e00e8912812349147f3801701061b5c04881451d9212cc5ed948881231b5c1ad8401061d01ce519860f065a05ac42e80730122368c054ce6501e1024645f8a3300f6073c29b853f0b661c544c2407382d60cb442e8a330c1e01c42dc810124c24ce200fc9a10a064c4caa884b902da2b8c85d85252272104c220812500ba251c4a1893b127a52e44a0401b801a003c23540159cf23d6c0ec8ede801b206c04880db0a0a0dd42c38651216e086427986e9257602a436a8073001a007c00d801510f6219c231869505b2549c942884f082633ea10cc09101b642dc06d86e925764c4c440810b864601ba054c0a901b6183c37440a986ee042c07f80db0432003400d809301520244a10853b03220cb40b9901686ef) (ReplayFast.packedGroup 6 0xc44d389ef134601dc4fb403186461194a4a8f80802b004c17480032626003c49792bb0215004e0099313002a006e001898e802b0034024801500c2000c0099313103a006c00783eb036e1a5c49887e7065a03ec27684a102d64304112872d125612f403890c500d2095ca3c810700425264033892d249e0b443d7858f0b4247f4245401b80260cb40b5826904b609dc146900305150056009816b216e003c00a83231c1a0cb4009401580264aec0018013262624bc0248931126e531442c8932802701240b5801b006212cc00a94190b1205ac03285e500260da2018c01b009a05ac03a82b70092018400180311422285416687ed20da4d7c90440758006244200dc0030036556407d891123b655640b58d310092179403187712a96039c03a401b866a013402480030142006c0188061142228540bd9208803701242f29419002a05ac25985890092019400d4015802a047c27a40a1926224d44978937045a0a148b24077865242e2026c049208e0cfc026816b06da411407f849d240a1a848728466809b05ac19f836e806324dc0188a16809301dc17782e9009a0e04307800301f606dc024803102c101de0b593c7066a0134001950500ee14cc4884077809a183c07d816b049e3f3c1c080032a0606dc141893508c224ba035c2f505e65022026c04d049e01dc03584b302d6096c3f3811f01f21a140c7406b82d64224604806b204a4fd203bc04d02d6093c7e784b30c1e2e2403b93f5028a05243488fe9169e049c26b84d908e215a49bc85e70b8616f405080ff253a46cc6f240a18ad2179c2e1847704ce0c5419a843280ef013408f946902d6370c19a8433049e0bd43b8404d82d6093c7e784b30c1e0ba41778249009a01dc7f480a108ee4b6c238858702760a6426b84d9062a463c05440a1849e0d54a9e4077809a12cc174824905de183c1278007023a01dc7f38e5a80ef14b42388389007a179c2e1839680d7422404c8c08809b183c001816b1c4a17644ca404985a624d44978927126613c42ec8325005f12a41a7401b8ee2004e006816b0026006c01780e701be051412b8107022e0084aa5806a805f003400d80fb0026093c001816b005e041c08b8021009a095c03591db1a6201d402488551256104c2208ea907b224b203ac24f000601d4a8f8a1880eb476c00180751412175c047889280eb0ca4a45406b849e0894001806b00c20c8450a406b81f6000c49a8931125e019c1718acf0bde06dc823893680cf104c20f93ce809b03b403880fb049e000c8da8049049e000c0b5949500e9012649a89311256174c2fe402f81f6093c001816b0162051490b90c501da01343a0818f26fa15c41de8067036e0124050802f17d201ac6c54049809220ac6c5406782d60514076954a809b05ac0c94049940e109c508401b801a004c127816b2ab2340c259811f21de01c407680df01f2126c093868500424de405285550099004e006816b04b6004c06f814500360464010872100f6181c8f7401b82d6037c0a2801b020e096c00180fb024602b4093814d097e1a2c0db8e63134e46bc4f9402f814210c2009c16b04b6064a001c02f00060bbc0b584bf028a4814024953f2b0d000e0b5800305d200bc0248145054223a43384003805e004c03b8003005a304c5c08b830972082c02a85b913ba3ae200dd55925f1000e001810101ce03f4017801302d6006c25e83cf1fa20f4c1ad9123073a003401e81bb0e4251748f7401b81fa019c03b801a820303f4033802f002601dc0b581011fbe51a48918ee30035040632e844b082207c45f38e4d036607fc71c40fd802601dc85480fd04c2104207ec07727de42a4009826124ae1a7a033c06701fa3fcc74b40fd830a07cc99093951f4503369ca8bf680cf33a40fb81f11f464bdc74b402f8026000c03b816b01be01c403382e905de4dd401785b9098101d60478c60809b013444e406b9eee07dc670406780060354035807100ce03b406f801300ee05ac1b6954b00ea064c7ef937926ea15c410d8e770e02141c393800d03024914390833f060a08c42748555172101d6006801300ee4f9495485e5233201d42e0915d2b5101d600180770bca4c6c076954b02d6004c1b680d500e2037c03a8569019a0c0415e8e63001d0336009800301da552c0b5836d01aa01c406f8077192e1554206833f1cd901d62b98fe3081a155464b404d86b207cc0fb8c7680931ac49b582e7009206f40df8c0a809344ac73c40038006004e03b80648007033417780770026098400180cd05d2004c8548da300f601dc17793ef039d004e00180cd05d228cc0068003019a0ba40dd82ef00ee012403d8013158201d403890e108b6013407e8101030e006c98f8e2e81fb03f473f82011e3903f607e81e503e63cd207ece9503da396203ac16b02cd006e08083230035012600180cd05de0ba403b816b267200bc38a909101e100be03881010aa6006e5f489790b2e256a009c00d0006033417481bb00ee01ec0098b6921c1004e38a919924e9000e001816b0035000e06682e9003e01dc1778e4904c23b941e481ad019a0ba400f83c902ee392494e82ef00ee3b9438a81a7263e01c409d8013271a38ec1918a391a860a3c6838e5704ea00bc2b4804900ea0dcc7278d790c9203f4346845d000503de79a8f1d03ee32aa066c16b06e2)) (q (ReplayFast.packedGroup 6 0x562103c29f11b507e626b8c9083bb14f40be854b0bce39220b1cb4102c6074c0f08b5082c72d240eb8b788183069c5f640bd96022d045bc81dd161102ee24d8129197e102a029c053087e018c9228097231a3ba424383a10732474c65f840d0b922434003838d017618ac6a440bb812e190c2f3856d2679014e21f8053248a3ba4243816f24a5014e21f80530c5e103c230808109aa14c2029c16300a610dc227405382c6014c21f943b00c6525c922937d1dd20e841cc8fe51ada32fc20680bb172e23d445d83d90bb20ca47b940bb817630740fc80bc80a70304040843f040e029c02991cb039d081e21f954a81830304103843f248a1034170943b068617ac363831f04521c42170d43b05c102f605e8bbc88c312e429143438686117619d8352818310fc8e9840f090e3b9a05dc0bb0181089e22e822703d61d2222ec2271bb607c46cc444f80c6025c6d144378b8615842f3420185da0802207c40f081a121c92c41f983f24cbc60e4431997209bc625441f993e075c676440598ce38940f78de883f34cbc0fc42578af6095a1f6c0e901ba0fb21f7c3ef264d100e20185c6864b0bf419243ef8a0a4be21f5ce0518ba07c46d243df96b62d941368b0c83fb2b84576826d15d1055e0ab8d0f03fa344a1edc4bf0d750f6646a837d11dd0f5609c8dac878f0f1c6a343c99c860d3a1e3c13b0e290cfe46a842d0836299a0adcb47069d031606280bb183a02f605e80b7175902ee05d833e818b056c060cd11018a03021e1c7150cbd0ef61a786f902fd0eee07f82f087671aac58f8d3a84f70d3c07f94dd164609ec5cf43898a2210121c0c5cd1ad50dce09c827e82ff05fc73583731ea90a467c78e8b0522361a1bfc34f1ed236b21b9c2911ae90da648a948313690d661ac8e4703ea32621acc1dd03c631e21aacb0d161e015471843518f8e138c82f434f81fe018c4d0834f065a269c4898003145e23321a7c0ff069726641a2c05d12250cfe9978d11016632a2192c14f1b410c8655e81eb16ad0c562ab83ab07f90b9e65c8c4b04fa33c2168cd6b1e1a09f479f429da8b2179a00ec91f053a03ac00e82d106460ca44d190b713c90b8e258867d01f10b4614e80eb003a000c25988d901121c644f2832d06950b3603193230cfe499a075c9db059a4c4c001897b1186179404b80ea859b276c166931313c90b364ed832900060b3400188d8859b0224031834a856f000c04b429988e20a62153c3370f010a6e5a0829b03a60744584429b96920764582428f83da339a0ffc23903fe0a3c2b89311170a4de4341867711fe0a9c19680510536077c6eb8edf1db60d7c1618eee8537319c6628cb906be0b0c66c4239865a0a3c98886830cee23fc2b8937900a207fc0c78007170a3f9c455835f18ce07dc71241ff854e0cb41478571031e001c5c2937926221a0c33b88ff252a4aec474829b09ce2df463d82b70a06172402881ff27de182c488801d047236f450841ff851e15c49bc832d05362df42818051170a31ec0c7800726221a0c33b88ff09ce0adc2e484d5054e32ec474800502fa183c31e80a7273a07fc16882cd03d62cfa168c3db116a007416f88e6859b02345d68c81185a06bc4c5429b851e0cb42b8818f000e2e147f38f00851f0a6c7ef84530ada063c01f8473000e4e2c19680fb1fce0a3a14dcfdf08a615b40c7803f08e64e2c19686d701f60b3414d835f26510b365c38452851b0b341468f34859b074c0f68efc853303ec145c28b053207ac0f68cdd19d6117c62342b78dae4e62153c32d1f3e0a9c97b8700854f0a9c7cf832d000e1c047f382971f3e0f0a14dc5b5100e077c6e58d2f08be3752147cbb1051e359457881d51ab2117c7704299868a07dc61f428f8b3a168c61f428d83c23b42079c0f31b510a2e6b28af103de36047b9845f1f010a16519801e850716547048d9f03d2376a12dcd4b1a8a0b2469f42578b92006a006c00d0dbd09260068a7e845b0034227421b801a423a100c00d1c2d06260068188816b003405a41ff801a0f1a0e5c00d1db90616006928e82f7003484c4177801a130a0b5c00d08f90586006914a82b300343bb4149801a36da0a1c00d0fb5046600686d8822f003488c410b801a54aa080c00d0de903f60069182815b00349f940a9801a1c22052c00d2979028600693b880ef00343904075801a180a034c00d0fc1019e006915080c30034840404d801a4382024c00d206d00c600690d6805f00341ea4021801a3f5200dc00d0aa1005600680208027511ca4981dd06a1003e194806e80070124001801b001e24c495d893722ca003c001801305de24cc00a8049095236ac498400f8092000c4c880030092006c00a801305d2018400792bb0646183434b84a905a61edc35b87ad0f5e1ec483687430f521ab435786510c2e11bc08390a7238e265a00dc01500260bbc1748049000605ac00d8061005e286c19484cc805f000c024801305d200540178159143100be00a80490006004c17482ef00360b4c01789a706461a5c8598a0900e20194028402f80920054001801305d20bbc00d89850cae513ca8687f680370b4c4988935124e24cc19285d509e200ba00ac01305de012400180150036476caac80fb006224c449a8933289a24aa018c01305d20054177801b2ab21a2c07d80490bca476c2dc80630006) (q (ReplayFast.packedGroup 6 0x2061b280808107020c0b7802a8107170c01582b701060d8c1968cdb06ca07242f340838106170c2b682390bcd020e04d802b036e170c0c082b703ca0d9c3158e650c6a18dc1af92451fce3f042068083031a061436b827719d2336463f8cc5037a4d7a13bd57f04ee1bdc13f81f117022e0c274427f96462c9c274418d856e179c2b4818d04ee081cabf8c3683cb0adc99e41799542079454b409b836e0adc9a1933d0b86179495d85e30ad215849a1919900560adc1b38e650136063413b957f204e28c40bc8ce484ef142430f81f11cf23a74118c6a71d2d06de2e1802b056e0a942b685610ad215ac13f81b704ee0cb495d860f267a0d9c73280e901de026c284861f04620f3c0f885551d2509de2e18277054909fe2e182a50ada00ac15b82bd0bca093c13f8a7c857b15b4196863b14f90a962f1860f0bcd06de13b860f257600ac196856b0ad215842b682b701364cf473280e901de0efc1e782310f7a1554282861d036d09de2b6802b056e1794127827704ff0d8c99e4277849e15a40e4c56d267a0d3c17c8e428207001c7f3404b85160cac0818e63001d00ae01585c30096179c2b4856d03920d3c17c827e839300ac2e1804b0bce15b415b82270056170c02585e70ad215842b685e508ee0adc112824f0c56399431b92451fce103400b80830392135c15e82a504ed0af61ec8a7c854b560463393310a3d07260e4802b0096170c2f3856b0ad2161a13bd57f07ad0726015804b0b86179c15b8fe7077e08942b585690ac215b40e48a7d1d8256044c941c981f6005c003851f03920ba4091418d85de29f2025c02b031a01949a182b700964cf20c6c18d05d200ac2e181cf010a020c19680070bba063c00782bd054a09dc1849276854b0af401585c3039e001c07d8a8f1d920a9215ec02b0b86073c0428083031a0cb400385dd031e005c15b86f104ee4cf437b86f106b64ac432483d91d1d09de0c082b70c8e52240ac849509262a8c3158635117e16320c6c32d0056170c0e78083010a0adc1b8836d047218d41808305117e3b0413b800f09960af448886f7011e2a4c274402b80560d2c15b818c859f10b421288bc80570d2c15b83310ada063c15b834b08ee0ed41b8830f059e0adc1278f9b00563fea1ebc20718490ed61da856d031e002414b8266876b0c2c1ad8f0086970d2c18c82b70a750d2e18c82b711650c6607f92f6861f16f415b82cf0c5622cc2b685e70c1e55e2167c0650bca0adc14cc1ff2629047e08f8b7a85170b04167800e850b2ad446e417988260ed40bc83d684cb505c4ed842f11cd07263ea81f1100d06860ff8ffe832b369470c81f31c09064e0c981e103e639120c9cef903b23a420c6c1ff0661031e5b780c6822715b4ac340db811e023446340c79856309c0ec8c30813717942e095a90ad2178a04ac55f01363922044c1e119d902062258c9e809f0d1449c404b80060952007c34f0096003c97b818b031a3fcc0038537039e1c9a007c4670162025c1a7804b08ce003c8fb80810326003c025804e810302c41a78f011b463f9c04090e90499013e25c80c680970d2c0b7800f850a022423380b1069e0a2c18581c904060254326831109ca055400781130c6e18ac29881951b81003e044834f05160c2c04a864d0622055426e84670696192c822864904ca150410181c9294a4b6405881bb06ce1c0c4c2869f001e1ac431b862b0342036c09f8fe100961fe4027409585320d3c044828b0616080c78886d70dc202542f3855e812b0d3c044828b0616099c004801708ce02c404a4299869e0224145830b08ce02c429c8267002e002404a834b0a720a641b3808905160d3c78886d70dba0c2c10192d90abe29f496d856b0342003a14cc34f01120a2c18582670406119c05894910661080e0c5818d0012080a145c34b01120d3c1af828b25ee3fcc393428b86960d7c19a808908650a161a78089012106862c380da81130684044834b05320bbc23380b1069e0a1492b8fd71252151c004803904ce43b44558a8b08450a161a58299050a28cc1b38089069e064a142c08906960a641a782850f823e7c7f9946905150a16044834f08ae368a0d0c4670696261411e808905320d3c1ae835b1e460a142ca4089930a22fc1a5829925ee022409e836703410226233823d05324bdc9ca834b069e147c0448c6685330d2c1a78299117e0fac23e85c31fce18ac00b815527820c3c4c289a906323ac223ec45714660d3c20843eb86960a641af8457053228cc45f9245069e064c7328467069e18dc3158635081a3b041f589f113e5115e22b84668847036c0074299946611f2145c28b08460a62243cfe7000e4a3223ec4670162025c1a7933c81b7036c1a5430f8c6a18ac0dd925514fa45cc6bc817b061e163401744719e461594658408988ce02240f888431b29119e1a28467133111be20b917c88cf000c466400f927e003c51a418585de0612232ce0d1c4a07cc6d644578162025a024d20f226a0f9c3008048889f13bca914195832a22c221bc34312290c56013831484af060412b440f8dda06ea0c1c1830c92006a205c6d1205a1db408b920d0d3a44c21ecc36113b10e862c18520871b1bb422b42e18156106c6914229896e018c8e9867704521c0404b863702a50a7e4b08957287e4852114c4b700c60de438090d50da6) (ReplayFast.packedGroup 6 0x2c05293670b5a05241ae82590b52086c25b810f162e1a7403181771c920bb40c2400b80c212dc031817d030206ec00c8093162e157c724800b01c64ab2049c677021d00660dd818102fa018425b80631d12006458b8e48803306ec7448061096e018c062800b830205f40058019162e024a062c063096e01840dd8e89018a050444380fd0d0206040be800b0a7a1a7458b838f0242157c0ba8888828306ec7448063096e018406280fd0d0206040be800b0a7a1a7402e882502822c5c1c781210abe20a40bac5d3084e0df40738f90828312dc03080c504b103f641b805d113103160dd85450d3a0bac8004095850a0c6c4e44061a08e11b447180b1012a031407e86e3063601841a240fd812a017434e8179096e05d48b180b128760f840558d1f289203f491b81ba818b025402e869d02f212dc0ba9163016250ec03183e1015626ec68b4095812a1b8c05880c500c340f403185fb0bee0504030862f00d206040ee4061896e018c2fc8061242105062fb869d096e4d442f340c5812a1b8c0bc80b128761a7425b80630a26003c36e903d015617ec2fb818d0c4e18ac31493510bf248448d8919d299e060c26c8139027a0504561831314d62e1c062418d816250ec82389c901560254371869d02f212dc0ba9163031a0644a4b8d1f186e0fa46924191812a1b8c0c680b1001e556c03181911b4601ec1808faf29e9064681e85fb2876003c0dd81790d3a12dc0318513299a042c2fc9211082a35e409c94f4831b40f42fd81bb02f202c4a1d869d096e018c289818d0abe392453594cd021618c41d192112362134c0a0418da07a1b740dd817902ea018c0c28c7b021618c42fc91b1296e32420c2d3fd145217e204ac4b7012a06ec20590471755025605884b700c608a41768069242205f40c088990c8a02520bcc69d22f2434c26b920d0bf617dc8b690710b5e111403182ed027204f400783cf0f8215bc0c194f480c30abc03080190016060404941758d3a140458e8121245a06ec05a416382c6238c19688dc82c7238c45a802b012e0e7a08ac5c90c79016601481631792058c01d811525ce492c150805882c7058c01484550e8205d20b1c113022a4c6c9734059807605f427084df08b6123424884fb0626058c7f5807b0a6e00549bc8d3900b1045608a84d11fe60a5c01d818f0a6e058e27084df24ae0c4a08ac16325ee04541a7957d28d205e40c6834f08b2116c133818482f3116422d826702f1063608a81630316001c8f6853703c6073c5a0411582c64bdc22a845b010251b408a408189be134c2b88080822b058c97b811482c7138426f80ff055a0a5c1578115170e0c4a08ac45500521d040c84029a60a063401482a105720ab4246848303ca0f4498d818d01fe06f408a81f7165504560c6816301fe2de40e481151fd62d020f2c567071907260c68029055a2dac1508b2f16b906f60c6802901fe058c15082ad15522a94553811516823fac1628a9a82c71234241911307a22f041e5411583c2077c5594029831a00a415784911fa600a42b89378810718cc9a14029810600a42468483222619941e8408380524cd40c680ff2716058a014c18d01fe0e940be848d0906081c1e883cd022a020c0148aa1037a478c319934325a62ada014c23907222b540ae80288107120c246820707a2159c1e6818d01fe18e40418b8d15762dfc1f482151731020e08a8455031a03fc07d8483091a081c1e683d10c7209a41d281e50106159c2f282150dc6098456b81c916e507965488ab1037a1794371826103931a947fa41bd88aa134c07d84df0e0e2acc0f2897300ba292208ac483091a081c1e88567079a063408a85910c7206f40e4818d0906123410383d10ace0f3408a85910c7203fc1088215032106f607f8211157608540de8aca842b3f8c0ef8b40822b089410a8391157500a61348aa116aa2b545a6855d00521de439f8114840f4c6c103423981fe0e0a10ac59107220722103c18d01fe06420f2c1e507d22e343728b7283cb2aa43728aba837b2e341f48aba8323137c2698707032206f41088acb03ca07dc55d41bd88aa25cc3eb85d9063e2de20c8c4df09a61c1c22a819103ca03ec0de41e584222b2c0fb81c99522117c55841bd88aa01740478a4906522aa20c6d375031906de87186c283232b6c55d815d16fd0636241848d21520f420c2ca91157609f4552417995b22e6413e8b5c8107020c077825881072a4c57d83e915ed020638294ce80ff05e45a1402b805605bc0c6802b01020d9c1b2807f01060adc0c281df0322026c0db8b890bca18d431b819b1dbe3bfc77d8ea303621cd20dbc02b01020adc041836505310646015808106ca020c15b824f053217920c6c08f00fd0616028931b2629020604092f70309026e047808d1181020615b808301fe3c0203fc083056e026c0c6807f0c5616f42f3832d1e0101fe01582b700fe0d8c6628081013601fc07f819100120cb423b8df1069e0adc133843080ff0adc0418f01056e020c040818d00560d941b3835f049e026c0ff85e7031e001400381b70b8218d431b830b0fb2187ca6c807f29ae081c61b41b79c6649520c6c065010600ac15b818d06be3c020c6c09b23f6020c15b8c9f19de085466c4081810600ac15b8081030b0adc0418396813715b404182b7072e15b4041802b056e))))) (q (q (q (ReplayFast.packedGroup 6 0x7f41a7409f8126005c25f80ff03760d3c031876d2422042c08c80ad0bfe411c4718173015604ac045809f1771056688d92950b320d3a097c0ff002e0ac41a780630b31027e019812d002e03fc289869d08fe158ca67804681270d3c032825128864c2203fc34f1ade0ccc37c8228802f03fc00b82ef0d7a42a4a6a869b069e152407f86bd21520f22030c3731c85017e363809e802f0ccc07f8017040628cc268834f01fe4bdca3481f8802f0184196834f01fe1b5c13d807f030e2c9c00b82f305ea05fc12983ef072d005e1a7807f030e0cb4031955b1d1611744d8891502b20cb41a7807f030e03fcaad8e8b164e2c94590827b002e0b4c25f83170a520d4c250810d0d32354c097813b2472017c0ce80931c721ad416482cb093e0a4c1ca87a50eb905661a7807f030e005c1ea847880ff0cb432f405f897e03fc29a853f0afa017a030c06101fe06ec25f840b21aa01fc2ed85dd02b2017c27f804305f20bcc97e8397247a06740db935e80ff03fc0dd851d00c212fc205832d069e01fc04b92f9166205fc179829102d310dc0b484a280ff018425f90d5002e0cb41a7801305f205fc0cd865f02725192030c34f01fe134497b820328d201fc519806082d313f4125808f084a14a41a78317021a0df40b4920a836f08341a74017897e03fc1a794d50d7a40cc34d8017150e16c200bc32d069e03fc90b814b268e198417c826707da005c0db8251065e086a13ec6fd1fdd09de0f58bb284e307b40fb8bac84df2a4c57281eb15dd09760f58ae684af06bc715424f806a4a32098c131049e34ec1378df2849f09c41448d3283c7155c0f14045830e01120ebcb1903ae2c1211cc0ff1f6608da098cdeb026234d211bc1cf0a4e3b220aac0e302bd02160aa8fb509d202140094229981242247d7421ba85e2d7a10cc25101c61d6210ac42b0569084616a82d912a1081e154820703de08446b141e783ce35ba103c207188107560a580e920f1062e851821500eb07bc0f581d51f063c0c1a7957d1f56062c01f82f900e9062e0f781eb1f0603fc0c54215a146107c67681ed19aa55f41a7958505f20b9a0f3c40903ce07a4660826d04b90846108828904de3c2a108cd6904e23582103c207196e09bc6614207851209f4659420180ca0cca0fcc07f00c1078e1d585790046167a0eec3ab1f31072636b81bf85ea0be4192417185da553c9be82c0818303040b841bd8a863c120dbc49d0912436c7d7814a806316f4018419191e2064421288e6830b023c0c241a5807647aa049c187012506465a28a06831b341405b8c66830b023445d41799d2607c467241098096042400741779ece07dc66240c181823aec0d28c14818306fc060417585da1b320b8ce871c6206cc5f041418b5e475a090c4d50b9d04065c2807b1f5e0a2a07ec4bf04010366003818e814b0b5416b82d913fd024e74b8e3903662f9a03fc2e703c63eac03acf5304fa363a030cedb1abe09f4782405f837605ec1ed404580be01141ac81e3043238a202fce371d2a06cc5f2404598f231a40d980d880470eac3e2872f011a008a010c1df1bad00667d586a71f45002e823800b0042018412c400b804200640058061096e018c03f80c5008a135c26c8501205a483402f866b0cf601d40498da31c9201ec1808faf05da0aea049c69d296e0abc36188710625017e00c931100bd02069a381b680bf01fc062804509ae483428084b7074240b48238021003201840318da31c9201ec1c990db1f5e29ac1808aaf282a067402f85631ff1017e38a898729ea0d12022c07f096e018c291805f008a368c724807b207a100c0524045a07a12dc34e80450d86017c2918fc5010204cc1c44081896e1a7402286c300320abc03f806300c20084062805f010231ec2b88513198e1a3c36e8348810342540524045808a4c4400c404580321ae400585710cd6018c25b807f0a460ae402293db0035011629f86db0436011412b8c7b007604040a5405f8032002c030806300be02049238093005229ea040c07f00321a7425b80630d8603f4157808081fb2d5c25b80210d3a1b0c823806101fa2a342bb82372a6103f609e8fc4818b018c4ea40a58606556a03fc4b70d3a4d44030846b23f6483a039c07f168607ac0f88b0480430f0492184b700c2554458b80a50032002c34e80630a1a1364a4f8cc700e61a3c17686c307ce095c72494b70041029625b8061014a2c5c82180ef26c1029603189d500c202948ce817104a50296030869d096e018c07380ef088e11047e284d7241a331c03980a50d860f9c12b879b0abd029622080ef1f8a135c906906b00320184663807305da1a3a00cc061096e17e400c80c509ae483481f80a50a564ab43a640a5818a135c90680a5205a17e481f850100c6006425b8061021e2c5c34e80ef01c603f42d681770abe481c6a440fda15a3522062c0a5003212dc9208fc4814b1a74a4f80630bf24d9c00c84b700c2043c58b80a51c9231ec53d818522720a5c0fc40a58bf2018400c85c90af6490c30440938b9216f47244019812600642fc806100c61b7490686c514f64da2049d36700c2024c26b8a731f89024e803902c80334d9c2fc800b00c216b40a490070d3a01842fc85ad0b52002c0528149043605dc9b384b7021e2c5c0318e4918f6061400c829703f23f1200cc0610bf2) (ReplayFast.packedGroup 6 0x104201fc5ab031e00fc8548043206605c2021c2ed2151006600c8f0303ee327a00cc1df0111005e004804c802730847ca8fa319da3b0c00c81e28013005c1a780ff01e60ccc0458049010a018c00986f927ce027c2f980931c860a1c17d8b2318fe09f400480430462023c49040138092022c00b8012810b012404580170026012409c808b002e03fc9f38338802756140094063802e03fc1bb8cc51dbe4f9c1ba40498092033c07f92f70092022c00b8338809303cc19980490df20d3c18c80631b2501260458049002e03fc00980850f82026a067c01702bd022e26880cf0092005c04540cf81e60ccc1a780ff25921be40678575090204e457e40cf81e60ccc37c80ff2592012400b834f077a0bcc148810d019e038c0ab410d81e60ccc07f92c90df20dfa045c155011503ce0018049812e03cc024836500560212024c04901e504160e38fa281e7025c00b80ff02be4bdc19c408b802e449404593828183375c6d681d11bd1027e00b83968127005c0de408b802e4494645958e810b005c03ac18b1e76145c658406597de088405f80ae80c703fc00482f080c3027c7d28fa30c2a3cda00bc01700c6166c03040638056005e031834f05f20194030801707fd019617f82fd01fe4914032956d0ae2001c0e7854700121a2434686fb1e3e0c72032d24505fe0bf407f80650df6002478f807500f6495c96092cb013101d603280090df6491417f82fd05f203fc2dd94892582073c764834f15be024c0424065866603fc19682f900c60d841b2957d00121a2c22a82ff069e07f40458469037d018e03a80630b3601d4abe8065076101d6031806080cb018c030806501fe0024960925680cb115403286fb231e4b2c24281c880cb0ccc031c02b0012018cabe83b100c603fc19693d724ad018e00b82f9069e018c200824680c7005c17c834f28ba19841b183b2802f018407f801721520d8403291c300c5019631e806480c7018400b836306c20fcca4b8404802f03fc030832d05f20bd41a7806306de080400b9469040d005e00b949680c7018417c834f06ca561409840618012018c17c834f077604c403082390665018e07f806100c63ecc11b833280c7018407f84870182021c3e082f9069e01d41688063013703bc6a4406380c203fc24380c100ea1f04199808f069e018c18b8473030a55c404d82111679030603082f9069e4cd4173406185f20d3c030817e813f53ac79d86130c323cf2049c34f16c22c8c13c8adc80ff122491340778dae0de2035c11518f501360c58470808b07ac67440339e5e07ac66f401781fe4b245148ebe8023113438040098066005c25f834f01fe400c6bc94a505f20bcc0088009024e556c949804d0df20cb4035807703aa1ae40a38c750c4a117496b8987030e011407480f280ef2da4475404d809a005c07f80331af20024949812705f2400c1998b3529220d941cb406b865a1be407f8d7905f20944a4888ea8093018c0b94047a93e03c42038a9c8067011c01982ef0665011e07f81bb002e011c3b680330cea0bbc25f931100d601241a7818700ee01fc02e810d135d01fe1a08437032e0d5203bc34115a22b4c02a825a80d703fc00b931103761db435c867505de0b4c328834f062e041c09d9239033201240c382950ec21e840318341018211744d8927b0a510126177865e808f005c37c867500660bbc07f8047003a4c440248ec9204a01da024c34f0682094ca118381047e4d7a023c0170cce19cc01982ef01fe06ec289920f2302058437986f90df603fc17b82f52622094c4758d73008e13a47da85c6808f23ac1a78b4109f61fc413c81d68067005c25f80ff03760d3c0198003008e144c34e847f0ac6052436e949f05ee0bd481f807f0cea1bec37c80490eda1714988825308b623ac97a806a80ff00cc026c0030665011e0198003002e12fc1a780ff26220ccc33a86fb0df201fc023804d25f20864a04404d81fe06ec92b81c9039a124422d84fb009a052a023c01701fe4c44023407f802e00cc00183330cce19cc37c86fb0cea03fc98884bf037601dc71181cb00fe0bf417a81cd013e06242e580931559027e1a7848f07be024e838816880ff00cc00180ff002e4c4419986f9191e32341a082c318e901de12983b0808f13241a740338126005c07f8033008e0cb49888077189201fc0ad83651d9248147d781cf08fe18d480b407f897e024c71180ff008e01dc0cd8017262200cc04f865100fe056a03bc0ff002e011c9888033097e024c71181bb0cd219e400d802f005601dc0a28365020901de22a80ff03760474234811906ca0d5c0a68497025201dc0a74119869e04640e681bf1f5e2a6208cc8eb1ae62d7c985826d0839041607f8017008e4c441a78097020901fe083834f00c603ec29981630b6608f40c38e5104ae2f7a023c01700c60564019c0ff002e0ac404f834f00fe056c09b812f06ae00cc9af8dee806703fc00b82b1097e024c7118b4f02b604dc76080ff002e0ac40ad803313ea04dc096834f03fa011a082c02b03cd01fe07f801705620d3c082832d02c608ac6b7813700fd041607f801705620d3c5a3809301fe005c0dd8063026e00cc4fa810520e212540b5843b08c64f44abc410581fe00cc4fa8137097e024c7118017056206ec08290e9024619e4234802f02323ebc0df88b28233)) (q (ReplayFast.packedGroup 6 0x4bd41d8400580061afc543822d2526020454e80f522350006aad903d00ea12fc34e81bb00021aec08b86270602007c0cc4001808e02c435c8005029a01d40808181037612fc20580b5207a17ec603869d0a261844352822301fa497c0d68109062a00040eb83a52461011e001800b0d7200140a68075020206ec25f840b207a301c28980ff0c52053c111822f01fa01740d689f8800b000c0dd84bf0816003c0058c0700ea556c05a808900c2144c11186b9008e04cc09e83c3207a301c0dd84bf08161a7428984510f8215c400286cb299e2b0c24f4047801e002c0dd84bf0816301c03a955b016a0224030903d0bee17ec34e809108a208b404080468123000c0dd84bf0816003c03a955b016a022428982230d920f1c32f4061800605cc0304089860252dc2f0819880eb06ec25f869d02161aec361903d0c563e7c0444061800602ac04a8cff04ea09cc679929519ed017e001825280b3000c00782f1014a39e201fc0e3007d0146190818080930bb423f4007800606ec1ee81048007000c003402b804e004e0098015802a04bc0794015824e0fd2009c101024e3cea003c02b009a07fc7ef80eb00ea004c17580f9000e0d7c7f58a5f0bda04fc02c8051208e2e1c1158061028200542b892951d42063c0e68005014e12fc0ba814b0c7202ec0248329116a0f8404880d9059e271c02f896281b330cc0fb8d20812306449af8f8a8093012414280db032230ca030c0f9002617b4048400780c2159c0c780f9000e3f9c035d113002d018607c814700ea004c1758137005601ac03088bf0c1501ae03a82eb00d61af409d857101b101860158147026e03e403a801305d63f7c0be81490a2a12dc35e86c30ae205ec2e48060829353dc1328c34828f01d400982eb14864de209bd33501f300ac00985ed003102460d08255002d01d67f98090802700ac07581ff002615c45c280f900ea0d7c10d40f9802615c49888b8503fe1f640758fdf1d424f5408f81ef06be005a009c01300c6525c00b4013827e025c075835f06ce3f7c04880f9057e07940ac8feb026e004a09fc16f01d504ee0e7807481d7025c075812a8027004c0284123a71601ea075cc6703ee077c7128b871bad018603080ea81f7062c65840f981220a8c07c802b08a503e6048829700560064180815705460a84091813f1fbe03e407d80af0276052422f8fab03ee051a0a4c1d703ee3e5209dc18303ee363a091c003005600641808feb0276024414b8051024605dc06d862c827704ec048829705462e1c7f5820300b2092c9be81b9029208dc0a680fd0362264a125c0510373048c0bb81b903ee0b1c7614203860204ee015801880b30244151829705421314171813b00b200ac00c8507060e49148e2413b82760c040fc409184064bdc9ba805121521f0404880191fd6004a048c09106b628cc0ac40098012241a008c0090021091e004826e80d7002403540c78012031a11fc00926b101ce0048072832b00240ca42278012089a11ec00913ad08e60048658803f002400f40f7801203da0a9c00902a508de0048508826b002409a423180121d4a115c0092b5d08a600493c2844300245eb41438012050a10dc0091c65086600494f4842300249f8420d80124eea050c0090141081e00484da840b0024991420180123b920fec009192d07e60048f0083df002487641e98012320a0f3c0091c5d078e0048ccc83b3002466441d780123dd20eac0091dc107460048f1a8397002470141c980121c120dfc00919a106f60048f84836f002472041af801239ea0ccc0091c9106260048f6a830b00245c14183801236120c0c009170105fe004831082e300245d7416b8012315a0b4c0091b65058e0048dda82c300245e7415f801234220adc00918610566004830a82af00241b64155801233520a7c0091ef505360048f7e829300247ad414780123e1a0a2c0091a3104ee004836a8123002400b928d000e3f9c048413183d607bc054412f83d202a2096c009012104ae0048e0c825309c4601412783da108200cc00900323c52091cf8d03ee3362090cefb03be339208ec4bb0b52402a016c0090059046e0049314820b09ac44a4027801254f2009c1770026198c0fb81051841004e01381f71d86004c98882a3058a3d4a013ccdf19da33a45da8c890ab60eac01387308233337c0ef8ef4821b043408a83a917f2074c60241159e5e074c77a410d9e66074c77d405180120142084c009182504060048f2281ff002479180ff1a320024102864f1d7103fe2ff80aa81fb002475c40f380123a12067c563030500d601a8b4f0a6a063a054c0091f05027e004850327861b441bc809f00ba061404b8153299202a400740bd80124cf204fc009252a027c99e401b8012116414d81810b86006a04fc009252a46aa04dc0090a0a522478f84c7063a2b1a049c0091d263dec0ec8efa8117002472d408980121a7c2c58410810b0024703407b8012046a031c0090d45013604b804280970024380403f8012119200ac0150d7900e6004869e805f00241414015801200fc88980151c9201ec812828a802b002401f9113051600e4025840f0b4a16ac317804d005e01ec00a8009097e04040718588809b002480f8108805f002405e84c50516103c07e8121005e4c9a024c0db050a1f245d181af185100fe01f80438012) (ReplayFast.packedGroup 6 0x305c0f08bf2800f011c0118025000e003c1108001030e0162003c01900ba2064236801900ba008c0128091000e00e402382e50a16089400887550ca219bc19a8795230a1a4c7ee4039895212944b6402580320d0c07c805d08da011c0c0817727a6065c48c82db1d79006604a808f003203e40bb833d00490066236818100320254191800f004642dc29484a10a16023c09d844d0022098c06786510f2a146c8c280750912126422480710f8e0f34061841706f64892003c0b5000e113411f40259c22038c66c40238032008c00fc01f0129008e00c831f02e9007e19480fe8033000c074812a80133ca41d58f30800b03d473281f8800700140018019003e444c004401f80060064002801f00134c34004401f800604cc00c8003003e008c01f401f8006006407380e3022e00b200cc019008600940af801f036e00e410781e68073001401c936b001100e60128019003e0104084804302be02cc0ac80570005009603b801f803e00e40124077808204240218019018e02cc0ac81db000a075400183e503fa015e0778ffc8087007c0018e65008200e400c825501ae3ff2020c0030082056c01c825501ae05aa020c0390006010405882548083000c0ac8043000a007c001800926d607a45ca821d037d007e00280190152010400f83e31739007e00c80390006007c12a404381de05aa020c1d903ea06ba01cc0190086008e00280390005006600280030032008c01cc6370c6a0022011c05f00050066011802d0046001400c8009000600e403a844704a900e60118019000609540028009000603bc0b04023800a006400480030c6202a401c810901e6049c0eb814d02aa03f40de80230a5d006600c80390006159c09981fb01fa06f410e8123028900e60018feb026600e402080ef04610106002821f001100e6001800500be087c31b8008804b00b42f293e900ed00160028fdf004a00f48c78038804b3f7c0028042803f03bc23d400580fe15ac00f85e300fa01e40128005003a015c020838508f201d432980b50b26149202bc01f00ae01f40cc81711fd101fe03e856b003e4f948cc8067026901f600f85e480f315ac00f8fe2804b15ac1c5801f0bca06640b8802480af007c012c2550005007e00280030c6e18d401b801f0206481c08d401f8c6e18d4012814d030a053c08483ad00ea01fc257805707a500160018a39000a007c31b86351b89007e2f2819902e2025a002cab908aa28e401e856b0006124c1ce839b07720edc00285e527ca0664033900c800b06740124003803e0694002803d147215ac55c84af267602648c7807900fa000c05c81b309260e6c1dc810129120642001c5e52332019c00141b3803e069400280b91b8a444c01340b9803e06940028a39089202e20d8c3d100e9001600281b1005904462158419022201744b141b1800a06942f28005034a46640d89361034a00140cc8009036644e4a0241b1836206cc002801d034a007c07284470bca410c8cc8075016a50142c99395040106c600f938b034900160d981a5003e001403a8449036200aa0d9c097003d06c68898008834b007c01581a1a66a018a00fc01f002d0666281802c83232a142f3410189ae16fc033829c803f07e400f93430179007e080801f0322112403a802b1fca00120c8c0f5238619020b8d139005904062b085c3003e399407a86330bc5007e0ac801f011a05c205cc1590202042401580b9034a05120b0c161010a0eac0e54025804a01d40a68109075a053a079c14d021206cc07e4025874a0024308813301623f7c0a680f30212009407e410382062a3a093c3a51fca08f2012c559004a0ff2091c0d7025503c6078824d02b1030609180c0800b001411e4009879e002403a4117a33a4ab42dc407383f216140398b1281b30e6403a40c58baa0362052c4270149030e61c8116806303140878569219a00c48ca40b7aaae049c05b80c31a25049e1d78d22813725ac02e81268007000c04d418f800608520c1c0031331013e001804e8303000c15a417f80060da20bbc00306a505d60018baa82e7000c3bd416f800618120b2c00309ed056600188e282af000ca97414b8006218a0a4c0030edd051e00189c88287000c9b8414180061f8a09fc003098d04f600181728277000c424413780062232099c00304a104be0018258824f000c5234117800626b2088c0031481042e00189b0820b000c4d940ff800626da07cc0030681014e0018cbd08da03e426c84d700a605fa07cc43f08c100860108c6680af126c02b40eb85da02d206dc07100e9036618f80a8819f135427181c880db0d3422084b900da281205fc7d107f2011a05dc3fb0f721dd44288046816b044400189b480db12d41cc806d079a0e1c8bf84d51fee488a053c0a7015b56cc8c440a79bd2386c0738c66814b488c03a409f8dae0722040c003012a144ca1d8081095a1404236876f0dba0d240b24081812a01d423680032876002c42489b50ede26b44d780810bd226da04ac00312290246368908d0376050a044c2cd2459020600185030452113404f407580062382034d165100a1ed4227406180d20002023c0030cbd00163198004803f040405f8154800b075c08483a9029d000603a81bb097e1a740058513001e301c81e85fb0bee000483892110d7e02b431380b50d7e033c20a8005168e))) (q (q (ReplayFast.packedGroup 6 0x345409c8cf48027186c06140118566011a001c00500ba007c0014009830213cc00485130c22017422787b90e7600440ac813d02ae032c71a805b013a011c09791471772450457280b529da0152008c181031e13cc0048013002a17ac00b920f0021005e0c0805d00ea13cc0a583f1008d005603a844f017e1eca009c181031e13cc00480710026030c00a8011802202d200ac5f10302017422787ad0f1e480423a83950f5e16843c3818f09e6184400a858f2b560dec3cb846f0ba2052c1e2804b005a14a4328815d0afd005622787b30fa2188c1198046802701c421e8013016a0474023819b2795004e2798011a28e011a004c18100d205da002c01300120104008800500e500260208009090e04b2002c005012d00260028097027e0082002c01300820014021802a800b004c0028a3900ea005406e80e500824e540868002800b004c00280090b52169c13040098082004c00285610036005c004813f2592081a00dc0290035002602080270011005e00980050ac20104033817d00550026008900c800b004c00a800501ca03740048a39157200f42b58dc5006e124c1cd933b095e0044080900c8013005400280dd00060104072800903a60f3c03a8013002e00bc01983a9272a3bda019d3951de500be06e800303a6033200bc0dd0006074c07283cf00ea005c1d383ad272a2fca00bc0dd01ca4e545fa4009879e01d400b802f00122ffa017c3a7075a2ff200bc3cf007201d2002c041000a00440398012800b004c2b69379002e004c02081f9000a11249a1400580260104002401780ea004c2b680410a4e4de43a08003005e00cc1d5801680733cc460083a91e5500be79b80450299005e60281eb17690056020801700f6005c00a8041266a00ba00bc015272a005a013c03b0055005e020808b271600560208405002a010400880172aee091c5894021808200440288b1303f1005e020813f049e000c12e8a94802b01041134013813e004600b8039004214140099207002a009c026801100ea015c1d3803f009204c40e8405781ee04c414781e2802300540098505240e00840138011002e1354281804d080a034c20991bd0222190c00e404d804200540098505240e009c0088017266a037403d40118826000c1e78075009a4cd4008828c809b000c02483a9025209c413b4049807e04c40fb8f2c804f004c010806a802f008404b8133002d00862828013002a140c26a86f70042056404b842900ea04cc0ac9207082607e49a180270c8231549be811300ca0cfa013c1f9238602da010c5030026008426a80150ada009c021cb8703f1009e20980070ae60074052811080434e2c009c0150a0613540248013027a008407180268043046c05e8e65000e007408891bd0041004e00a850309aa010c009404980560054209850309aa01240268007003a04440109223237a15cc84380d5040a0f3a026c159012e046c732818c8093005428184d5008701342098007003a04440109223237a526406882388043109c03a401580860054024802101de02340ac4021802a010c0248057000607dc0108e2480af03b40994049802a008404380168043010c00a80870092008498d80bd0c6e03b412a4049808600540438505240e081405e811b0c6e3f8a010c015000607c40218087004202f408d8be71cca342c059815901de4cca010c0150006077c0f586f70086021c3718049004218cc04191991e0a3d3c3cd90a90d4a0e9408982691fea357a024c1191e5e18dc9a14021802a000c0f586f70086021c282802103f23cfc6028f3726860eac0068075016a1124978957108be44846f440218ada00540018043010e18dc7f1813301de0082021c015010e010c0a781eb02f20484799856d1fd639942b98dcc808700540438c35008304cc01cc00700bd005601c8097002a141402080752432010c98680e100924cd401540498006141490c81430229010e7c980430092024c889931b03ba3072024d3950087053c7ce820d03e64cd474940418072010401593352716018a020c0970a0a001c07380df00822ae41e791130ac23f8c0494041812e037c07380e300820f3c88981948083025c06f800301ce481c01e918f032500e601c8133008200e601c80fa807f329c66e81ed03b100e601c850519ca07e405e8083240e4d0c2b68ce919be112403a83ab26f22ed201cd4e102b1005600a8159012e09046588133002b00540218007005600e499a86f700c500e6003802b2716012a00ac043000e054c00a80590dee005a00ac50309d6141402e8043001a02d401c80770a321eb43c7801518ba001c02e85050892110c03a803f12ea0a7c2fa8960807f469c28d81070ca200fa00ac04300ee0054024810700ad01de28182aa80b3012c67286290491015e02b91a700e9015e0038449008e08ec65440498a0a14a200ac505002a14a2021c01d0486029a00ac015007e010611280a6807f141405e9207015d005637b80ad044a00540d0818a80031a74000806100920bb40be81a3008d00960b68158801b00fc0068677004a00ac9fe8016807f003433b803f004a00ac24381f8807f4e2c0138025800e04ca006c025012e0094099804b005607e40069143090d0096025800700564e2c0fc804b0bb617740be817b001a0f6a011c4bd00e90066256850f0a020d22008c3ad074e) (ReplayFast.packedGroup 5 0x5640518011010211141704011801e0fdc004800308da056405581770026004422291ad00e900562228074802703e4051801b1a35000e023800f07ee017400181470025000e0c084f3002a02d4254915f0f621ea4893807500e2000a00ac009000e06040078001274e05da009c13d28810026004801c801f002400e801500ea004c00780c3008e144425e805d032e042c07c81770036005c05a82df00321c6c9c94019827a36d45798054802f0e6421d85af17a243f409e8b2d1b69003e009801500ea030c1a887c709aa011c05a805d021604ec25487b70142005c3d88175001e1ea4a25915b260214a200ac009002a006400f801d00a6026a00fc019074a002402e80810039006600a800900ba05dc00c84ab094e02d409b806113b5006602e810b09e600540bb800900ba457c3d887a9020a04ec03080190169005e05a805d02fe2ccc294809102e9005600a8009003a060419e84a7002e003405a87dd0033449c02340178302455c0ba401580120074009c05301850046363800502e9002600b80b5002a184453c8009002600440ba865500ba05b40a5944d00ea3f6403680c30be21064023816f0f9d004605a816d15c60042009c159002e02d400a861114f213e4004805d003201d400f8245002500460088176803f05d40a08149029610bc8f487df2896011a00cc00902b2005c05a80150c2229e40108019003e006a010c017016a00543088a79001203e400fd44d230e05d4328810e803302d488e861114f2017409d8177006251340ba4017802a002400580f90016006c0bb916510061f4400b80750416002c0bb916510061f442f7861100ba05640ab812515ea030c1228174802f002c02e83a5002e05b4aa881730882109c7074017874a002c0bb85ef0c2201740ac8157086a18840a5814304223e2200ac01500ea002425685010c22017400c80b50d2e164c255801724ce1bbc08f865103061aa416c87a90042007c81a8fbd181d008605a807509561a5c2c986510d521f7c82b945b02e9006628a805d0016554c4f0806f02ea0c9c0c140178012140400b850d02b1005e00a8fe506f601d4004805d085e005c0ba90b703060b340449171071e0a0410c40178b26184400b921f0f121fcc8f340178a0201740648657030500560048017002a140436e913900ba052c0ba84ad0a0218440ac81490032321c21780c30872338ca2c935502a2177a00bc0090a02017400b40158012140402e8015002d007e400916502ed006e19e8176802f184489c941d0156051c0b2830d1a4d0056256850100ba002c08786d1206a44e4a0e80b50d06006405581470306051461b82d902ba)) (q (ReplayFast.packedGroup 4 0x600c800d02ea1a940038001003603e400e80210136007c00484251e4a06241a3831b002a3d72010c019001a05d40038001003a030c38b8008803b4f4c0bb40098042002200cc02503010026004801c8003000400e400d801a007200bc611002d00560758018800f001c00e4011802a0072001c00307c1003e00180948013003c00880088047014c00e40198006013a009c01317b200646e081ab1bd1004e009801928e1004e9be80128033004c59480130b023fc400980f12226084a009cf130026008c9c5856d003242449bc80f08047006499a84048027004c011802d0052438c0158027006206b40178dba80633874017c6e5009605d2016d31b005100ae6df81ad1c3d00a601481c5036900a66dc81ab17a5009e0b481ad0109008e0098de1004628346d781a71b3200645c3933518a6438c6f381631bc61b940ba91df0a0a481c1f48ddc803f007c00e4023965a059c0cf80351fbe085c01181b08027009c0098de11bb2071c5968bca804f009c1048dfb035a36c2013cde104be3762009c0130386153c0d68dce802737ec0e081a917a62cb46dc400980120364009402181b6056200fc44302b1001e003815880330304abb4017800a1792009c3d300e9004621d8074801f16bc03a4009897601d2001c05d001e0fdc004800308da) (q (ReplayFast.packedGroup 2 0x5dc19d80230002001c0018e7101f23472004c047001202d4006817509e255ac000400980020fec3dc877505ba0002003c001000e003c05d8180800f002c05a80230186003c00080231ce2000c20d8235054e348c3b58e0b0021000602380070026003c00c8001016a12a4277915f0f721dd419b9101008d) (ReplayFast.packedGroup 0 0x1e00140ba8001002e0312000c00f000200240c04001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29617 : (runProg 6 (evenMask 217) (s29617,get4 s29617 0) p29617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h22 h23 h27 h38 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1152 23),(R Z5380 u84 84),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2021,Z6824,Z2021,Z2021⟩,⟨Z2827,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z232 65),Z4452,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1319,Z5865,Z1319,Z1319⟩,⟨(R u43 Z2225 43),Z6947,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2990,Z7457,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z420 1),Z4894,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1503 93),Z6298,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2356 109),(R Z7062 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3206 u128 128),Z7628,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5191 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R (R Z6598 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z7261,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3654,Z7792,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4140 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1170 23),Z5610,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2058,(R (R Z6880 u64 64) u128 128),Z2058,Z2058⟩,⟨(R Z2864 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u23 Z306 23),Z4612,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1341,Z6054,Z1341,Z1341⟩,⟨(R u43 Z2243 43),Z6971,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),Z7492,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z505,(R (R (R Z5070 u15 15) u78 78) u79 79),Z505,Z505⟩,⟨Z1535,(R (R Z6345 u64 64) u128 128),Z1535,Z1535⟩,⟨Z2479,Z7159,Z2479,Z2479⟩,⟨Z3317,Z7658,Z3317,Z3317⟩⟩,⟨⟨Z990,(R (R Z5242 u15 15) u79 79),Z990,Z990⟩,⟨(R u107 Z1828 107),(R (R Z6712 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2653,(R Z7299 u16 16),Z2653,Z2653⟩,⟨Z3713,(R (R Z7842 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4191 u15 15) u79 79) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1215 22),Z5769,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2084,Z6906,Z2084,Z2084⟩,⟨(R Z2891 u128 128),Z7414,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z366,(R Z4763 u78 78),Z366,Z366⟩,⟨Z1359,(R Z6108 u16 16),Z1359,Z1359⟩,⟨(R u45 Z2299 45),Z6997,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3102,(R (R Z7556 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z610 76),(R Z5123 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R Z6446 u64 64) u128 128),(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R u113 Z2512 113),Z7189,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3418,Z7688,Z3418,Z3418⟩⟩,⟨⟨Z1006,(R (R Z5283 u15 15) u79 79),Z1006,Z1006⟩,⟨Z1875,(R Z6748 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4237 u15 15) u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1286 93),Z5798,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,(R Z6928 u16 16),Z2176,Z2176⟩,⟨Z2970,Z7434,Z2970,Z2970⟩⟩,⟨⟨Z392,(R Z4789 u84 84),Z392,Z392⟩,⟨Z1426,(R Z6236 u16 16),Z1426,Z1426⟩,⟨(R u109 Z2324 109),Z7022,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7598,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z5172 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1662,(R (R Z6530 u64 64) u128 128),Z1662,Z1662⟩,⟨(R u113 Z2549 113),Z7227,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3569,Z7748,Z3569,Z3569⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z5306 u15 15) u79 79),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u38 Z1949 38),Z6785,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2782 u86 86),(R Z7338 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3980 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1156 23),(R Z5388 u84 84),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2043,Z6843,Z2043,Z2043⟩,⟨(R Z2836 u87 87),(R Z7366 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u22 Z261 22),Z4566,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1323,Z5990,Z1323,Z1323⟩,⟨(R u107 Z2229 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2994,Z7464,Z2994,Z2994⟩⟩,⟨⟨Z466,Z4899,Z466,Z466⟩,⟨(R u93 Z1510 93),Z6314,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7073,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3210 u128 128),Z7639,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z907,(R (R (R Z5199 u15 15) u79 79) u84 84),Z907,Z907⟩,⟨Z1777,(R (R Z6628 u64 64) u128 128),Z1777,Z1777⟩,⟨(R u113 Z2616 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3674,(R (R Z7802 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 (R u22 Z1203 22) 23),Z5621,(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨(R u38 Z2062 38),Z6887,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2869,Z7398,Z2869,Z2869⟩⟩,⟨⟨(R Z348 u79 79),Z4696,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1345,Z6066,Z1345,Z1345⟩,⟨(R u43 Z2248 43),Z6976,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3073 u64 64),Z7507,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5078 u78 78) u84 84),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u22 Z1539 22),Z6356,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R Z2485 u128 128),(R (R Z7172 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3328,Z7667,Z3328,Z3328⟩⟩,⟨⟨Z994,(R (R Z5246 u15 15) u79 79),Z994,Z994⟩,⟨Z1850,Z6717,Z1850,Z1850⟩,⟨Z2662,(R Z7303 u16 16),Z2662,Z2662⟩,⟨Z3735,(R (R Z7850 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4214 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1219,Z5777,Z1219,Z1219⟩,⟨Z2094,Z6915,Z2094,Z2094⟩,⟨(R u113 Z2928 113),Z7419,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4767 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1371 27),Z6134,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2309 45),Z7002,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3111 45),Z7567,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u76 Z614 76),(R Z5148 u78 78),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1646 u16 16),Z6458,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2516 113),Z7193,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,(R (R Z7696 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z1011,(R (R Z5294 u15 15) u79 79),Z1011,Z1011⟩,⟨Z1882,(R Z6766 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2720 113),(R Z7323 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4242 u15 15) u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1307,Z5839,Z1307,Z1307⟩,⟨Z2200,Z6932,Z2200,Z2200⟩,⟨Z2975,Z7442,Z2975,Z2975⟩⟩,⟨⟨Z396,(R Z4795 u84 84),Z396,Z396⟩,⟨(R u76 Z1451 76),(R Z6252 u16 16),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2328 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3180 u64 64),Z7603,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z697 u16 16),(R Z5176 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1672,Z6550,Z1672,Z1672⟩,⟨(R u113 Z2553 113),Z7236,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R (R Z7768 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u22 Z1108 22),(R (R Z5310 u15 15) u79 79),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u38 Z1962 38),Z6794,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R (R Z2786 u86 86) u102 102),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3984 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1161 23),(R Z5408 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2048,Z6851,Z2048,Z2048⟩,⟨Z2840,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4574,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1327,Z6034,Z1327,Z1327⟩,⟨(R u107 Z2234 107),Z6962,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2998,Z7475,Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z5057 u15 15) u78 78) u79 79) u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1516 93),Z6322,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7112,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3235 u64 64),Z7647,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5204 u15 15) u79 79) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1781,(R (R Z6670 u64 64) u128 128),Z1781,Z1781⟩,⟨Z2634,(R (R Z7291 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3682,Z7819,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4176 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1207 23),Z5639,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2066,Z6892,Z2066,Z2066⟩,⟨Z2876,Z7403,Z2876,Z2876⟩⟩,⟨⟨Z353,Z4716,Z353,Z353⟩,⟨Z1349,Z6074,Z1349,Z1349⟩,⟨(R u107 Z2271 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3078 u64 64),Z7523,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5084 u78 78) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1558,Z6392,Z1558,Z1558⟩,⟨(R u49 Z2496 49),(R Z7176 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3359,Z7673,Z3359,Z3359⟩⟩,⟨⟨Z998,(R (R Z5272 u15 15) u79 79),Z998,Z998⟩,⟨Z1859,Z6726,Z1859,Z1859⟩,⟨Z2675,(R Z7310 u16 16),Z2675,Z2675⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4226 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1248 u84 84) u86 86) u87 87),Z5781,(R (R (R Z1248 u84 84) u86 86) u87 87),(R (R (R Z1248 u84 84) u86 86) u87 87)⟩,⟨(R Z2101 u102 102),(R Z6919 u16 16),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2946,Z7424,Z2946,Z2946⟩⟩,⟨⟨Z382,(R (R Z4775 u15 15) u79 79),Z382,Z382⟩,⟨(R u27 Z1385 27),Z6174,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2313 109),Z7006,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3134 109),Z7573,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z618,(R Z5154 u78 78),Z618,Z618⟩,⟨(R (R Z1650 u16 16) u64 64),Z6478,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z7200,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3510,Z7728,Z3510,Z3510⟩⟩,⟨⟨(R u22 Z1096 22),(R (R Z5298 u15 15) u79 79),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1887,(R Z6773 u16 16),Z1887,Z1887⟩,⟨Z2734,(R Z7328 u16 16),Z2734,Z2734⟩,Z3829⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4247 u15 15) u79 79),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1311,Z5853,Z1311,Z1311⟩,⟨Z2205,Z6936,Z2205,Z2205⟩,⟨Z2982,Z7447,Z2982,Z2982⟩⟩,⟨⟨Z400,Z4864,Z400,Z400⟩,⟨(R (R Z1461 u84 84) u91 91),(R Z6260 u16 16),(R (R Z1461 u84 84) u91 91),(R (R Z1461 u84 84) u91 91)⟩,⟨(R u45 Z2332 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3189,Z7612,Z3189,Z3189⟩⟩,⟨⟨Z823,(R Z5180 u78 78),Z823,Z823⟩,⟨(R Z1677 u128 128),(R (R Z6568 u64 64) u128 128),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2557 113),Z7244,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3617,Z7777,Z3617,Z3617⟩⟩,⟨⟨(R u22 Z1112 22),(R Z5345 u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u38 Z1967 38),(R (R Z6805 u64 64) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u23 Z2797 23),(R Z7349 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4122 u15 15) u78 78) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1165 23),(R Z5413 u84 84),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u38 Z2052 38),(R (R Z6868 u64 64) u128 128),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2853,(R Z7384 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4582,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1336,Z6044,Z1336,Z1336⟩,⟨(R u107 Z2238 107),Z6966,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7484,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z5066 u15 15) u78 78) u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1531,Z6334,Z1531,Z1531⟩,⟨(R Z2457 u16 16),(R (R Z7144 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3260 u128 128),Z7652,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R (R Z5237 u15 15) u79 79),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R u107 Z1815 107),Z6694,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R Z7295 u16 16),Z2648,Z2648⟩,⟨Z3707,(R (R Z7836 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4184 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1211 23),Z5648,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2080,(R Z6901 u16 16),Z2080,Z2080⟩,⟨Z2885,(R (R Z7410 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z359,(R Z4755 u78 78),Z359,Z359⟩,⟨Z1353,Z6092,Z1353,Z1353⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6991 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3093,(R (R Z7538 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z603 76),(R Z5117 u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u27 Z1579 27),Z6420,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2508 113),(R Z7184 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3397,Z7683,Z3397,Z3397⟩⟩,⟨⟨Z1002,(R (R Z5276 u15 15) u79 79),Z1002,Z1002⟩,⟨Z1866,(R Z6732 u16 16),Z1866,Z1866⟩,⟨(R Z2679 u84 84),(R Z7315 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3764⟩⟩,⟨⟨⟨Z139,(R (R Z4231 u15 15) u79 79),Z139,Z139⟩,⟨(R (R Z1252 u84 84) u87 87),Z5786,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6924 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2960,Z7429,Z2960,Z2960⟩⟩,⟨⟨Z388,(R (R Z4780 u15 15) u79 79),Z388,Z388⟩,⟨(R u27 Z1417 27),Z6218,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2317 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3143 109),Z7584,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z677,(R Z5161 u78 78),Z677,Z677⟩,⟨Z1654,(R (R Z6492 u64 64) u128 128),Z1654,Z1654⟩,⟨(R u49 Z2526 49),Z7218,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3553,Z7739,Z3553,Z3553⟩⟩,⟨⟨(R u22 Z1100 22),(R (R Z5302 u15 15) u79 79),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u38 (R u22 Z2754 22) 38),(R Z7333 u16 16),(R u38 (R u22 Z2754 22) 38),(R u38 (R u22 Z2754 22) 38)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4251 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1315,Z5858,Z1315,Z1315⟩,⟨(R u43 Z2214 43),Z6941,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2986,(R (R Z7452 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z404,Z4872,Z404,Z404⟩,⟨(R u93 Z1497 93),(R Z6276 u16 16),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R Z7054 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3202,Z7619,Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5187 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6586,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),Z7251,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3637,Z7783,Z3637,Z3637⟩⟩,⟨⟨(R u22 Z1121 22),(R Z5375 u84 84),(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z2006,(R (R Z6817 u64 64) u128 128),Z2006,Z2006⟩,⟨Z2816,(R Z7354 u16 16),Z2816,Z2816⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1153 23),(R Z5381 u84 84),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2025,Z6825,Z2025,Z2025⟩,⟨Z2830,(R Z7363 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z237 65),Z4460,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1320,Z5868,Z1320,Z1320⟩,⟨(R u107 Z2226 107),Z6950,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2991,Z7459,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z440 65),Z4895,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1506 93),Z6300,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2358 109),(R Z7065 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R (R Z6600 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2612 113),Z7263,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3656,(R (R Z7793 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4152 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1173 23),Z5613,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2059,(R (R Z6883 u64 64) u128 128),Z2059,Z2059⟩,⟨(R Z2865 u64 64),(R Z7393 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u23 Z310 23),Z4680,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1342,Z6056,Z1342,Z1342⟩,⟨(R u43 Z2244 43),Z6972,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R (R Z7500 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5071 u15 15) u78 78) u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u22 Z1536 22),(R (R Z6346 u64 64) u128 128),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R Z2482 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3319,(R (R Z7659 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z991,(R (R Z5243 u15 15) u79 79),Z991,Z991⟩,⟨Z1833,Z6713,Z1833,Z1833⟩,⟨Z2654,(R Z7300 u16 16),Z2654,Z2654⟩,⟨Z3715,(R (R Z7845 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4192 u15 15) u79 79) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1216 22),Z5770,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2085,Z6907,Z2085,Z2085⟩,⟨(R Z2892 u128 128),Z7415,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z369,(R Z4764 u78 78),Z369,Z369⟩,⟨(R u27 Z1361 27),Z6110,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2300 45),Z6999,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3103 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u76 Z611 76),(R Z5124 u78 78),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1625,(R (R Z6448 u64 64) u128 128),Z1625,Z1625⟩,⟨(R u113 Z2513 113),Z7190,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3452,Z7691,Z3452,Z3452⟩⟩,⟨⟨Z1007,(R (R Z5284 u15 15) u79 79),Z1007,Z1007⟩,⟨Z1876,(R (R Z6763 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R Z7320 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3794⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4238 u15 15) u79 79),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1287 93),Z5807,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,(R Z6929 u16 16),Z2177,Z2177⟩,⟨Z2971,Z7435,Z2971,Z2971⟩⟩,⟨⟨Z393,(R Z4790 u84 84),Z393,Z393⟩,⟨Z1428,(R Z6244 u16 16),Z1428,Z1428⟩,⟨(R u109 Z2325 109),Z7023,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,Z7599,Z3158,Z3158⟩⟩,⟨⟨(R Z694 u16 16),(R Z5173 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1663,(R (R Z6532 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u113 Z2550 113),Z7228,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R (R Z7762 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u22 Z1105 22),(R (R Z5307 u15 15) u79 79),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u38 Z1955 38),Z6788,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z7339 u16 16),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3981 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1158 23),(R Z5403 u84 84),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2044,(R (R Z6847 u64 64) u128 128),Z2044,Z2044⟩,⟨(R Z2837 u87 87),(R Z7368 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u38 Z262 38),Z4568,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1324,Z5994,Z1324,Z1324⟩,⟨(R u107 Z2230 107),Z6959,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2995,(R (R Z7467 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z477,Z4900,Z477,Z477⟩,⟨(R u93 Z1513 93),Z6316,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7081 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,Z7641,Z3211,Z3211⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R (R Z5201 u15 15) u79 79) u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R Z1778 u102 102),Z6638,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2617 113),Z7279,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,(R (R Z7807 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4168 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 (R u22 Z1204 22) 23),Z5622,(R u23 (R u22 Z1204 22) 23),(R u23 (R u22 Z1204 22) 23)⟩,⟨(R u38 Z2063 38),Z6888,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2870,Z7399,Z2870,Z2870⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4700,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1346,Z6068,Z1346,Z1346⟩,⟨(R u43 Z2250 43),Z6977,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3074 u64 64),Z7508,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5079 u78 78) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1546 93),Z6366,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2486 u128 128),(R Z7173 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3337,Z7668,Z3337,Z3337⟩⟩,⟨⟨Z995,(R (R Z5268 u15 15) u79 79),Z995,Z995⟩,⟨Z1853,Z6718,Z1853,Z1853⟩,⟨Z2665,(R Z7305 u16 16),Z2665,Z2665⟩,⟨Z3756,(R (R Z7851 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4216 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1220,Z5778,Z1220,Z1220⟩,⟨Z2095,(R (R Z6916 u64 64) u128 128),Z2095,Z2095⟩,⟨(R u113 Z2934 113),Z7421,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4768 u15 15) u79 79) u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1377 27),Z6138,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2310 45),Z7003,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3113 45),Z7568,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u76 Z615 76),(R Z5150 u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1647 u64 64),Z6460,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2517 113),Z7194,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3458,Z7703,Z3458,Z3458⟩⟩,⟨⟨Z1042,(R (R Z5295 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1884,(R Z6767 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2725 113),(R Z7325 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4244 u15 15) u79 79),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1308,Z5842,Z1308,Z1308⟩,⟨Z2202,Z6933,Z2202,Z2202⟩,⟨Z2976,(R (R Z7443 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z397,Z4835,Z397,Z397⟩,⟨Z1452,(R Z6254 u16 16),Z1452,Z1452⟩,⟨Z2329,Z7032,Z2329,Z2329⟩,⟨(R Z3181 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z820 76),(R Z5177 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R Z1673 u128 128),Z6554,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,Z7770,Z3614,Z3614⟩⟩,⟨⟨(R u22 Z1109 22),(R (R Z5311 u15 15) u79 79),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u38 Z1964 38),Z6796,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2787,(R Z7343 u16 16),Z2787,Z2787⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1162 23),(R Z5409 u84 84),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2049,(R (R Z6855 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2841,(R Z7379 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4576,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1328,(R Z6038 u16 16),Z1328,Z1328⟩,⟨(R u107 Z2235 107),Z6963,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,(R (R Z7478 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z484,(R (R (R Z5060 u15 15) u78 78) u79 79),Z484,Z484⟩,⟨(R u93 Z1517 93),Z6326,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7117 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3236 u64 64),Z7648,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z934 u86 86),(R (R (R Z5205 u15 15) u79 79) u84 84),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1782 u102 102),Z6674,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2645,(R (R Z7292 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3683,(R (R Z7822 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4178 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1208 23),Z5641,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2067,Z6895,Z2067,Z2067⟩,⟨Z2878,Z7405,Z2878,Z2878⟩⟩,⟨⟨Z354,Z4724,Z354,Z354⟩,⟨Z1350,Z6086,Z1350,Z1350⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6982,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3080,Z7526,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5085 u78 78) u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z6398 u64 64) u128 128),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u49 Z2505 49),(R Z7177 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,(R (R Z7677 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z999,(R (R Z5273 u15 15) u79 79),Z999,Z999⟩,⟨Z1862,Z6727,Z1862,Z1862⟩,⟨(R Z2676 u84 84),(R Z7311 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4228 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u87 87),Z5783,(R (R (R Z1249 u84 84) u86 86) u87 87),(R (R (R Z1249 u84 84) u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6920 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2949,Z7425,Z2949,Z2949⟩⟩,⟨⟨Z384,(R (R Z4777 u15 15) u79 79),Z384,Z384⟩,⟨Z1413,Z6176,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z7007,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3137 109),Z7574,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5155 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6480,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2522,(R (R Z7201 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3531,(R (R Z7729 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u22 Z1097 22),(R (R Z5299 u15 15) u79 79),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1888,(R Z6774 u16 16),Z1888,Z1888⟩,⟨(R u38 Z2748 38),(R Z7329 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3830⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4248 u15 15) u79 79),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1312,Z5854,Z1312,Z1312⟩,⟨Z2206,Z6937,Z2206,Z2206⟩,⟨Z2983,Z7448,Z2983,Z2983⟩⟩,⟨⟨Z401,Z4865,Z401,Z401⟩,⟨(R u93 Z1493 93),(R Z6262 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R Z7037 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3191,Z7613,Z3191,Z3191⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z5181 u78 78),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6574,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),Z7246,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3618,Z7778,Z3618,Z3618⟩⟩,⟨⟨(R u22 Z1113 22),(R Z5347 u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u38 Z1968 38),Z6811,(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u23 Z2805 23),(R Z7351 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4124 u15 15) u78 78) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1166 23),(R Z5415 u84 84),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u38 Z2053 38),Z6869,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R Z2861 u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4584,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1338,Z6046,Z1338,Z1338⟩,⟨(R u107 Z2239 107),Z6967,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3028 107),(R (R Z7485 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5067 u15 15) u78 78) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1532,Z6336,Z1532,Z1532⟩,⟨(R (R Z2458 u16 16) u64 64),Z7146,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),Z7653,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R Z5238 u15 15) u79 79),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u107 Z1818 107),(R (R Z6698 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2649,(R Z7296 u16 16),Z2649,Z2649⟩,⟨Z3708,Z7838,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4188 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1212 22),Z5650,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2081,Z6902,Z2081,Z2081⟩,⟨(R Z2887 u128 128),Z7411,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z360,(R Z4758 u78 78),Z360,Z360⟩,⟨Z1354,Z6094,Z1354,Z1354⟩,⟨(R u107 Z2276 107),Z6992,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3099 u128 128),Z7541,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5118 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u23 Z1581 23),Z6434,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2509 113),(R Z7186 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,(R (R Z7684 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z1003,(R (R Z5279 u15 15) u79 79),Z1003,Z1003⟩,⟨Z1867,Z6733,Z1867,Z1867⟩,⟨(R Z2680 u84 84),(R Z7316 u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3767⟩⟩,⟨⟨⟨Z141,(R (R Z4232 u15 15) u79 79),Z141,Z141⟩,⟨(R (R Z1253 u84 84) u86 86),Z5787,(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6925 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2962,Z7430,Z2962,Z2962⟩⟩,⟨⟨Z389,(R (R Z4781 u15 15) u79 79),Z389,Z389⟩,⟨(R u27 Z1418 27),Z6226,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2320 109),Z7016,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),(R (R Z7587 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z679,(R Z5162 u78 78),Z679,Z679⟩,⟨Z1656,Z6502,Z1656,Z1656⟩,⟨(R u49 Z2528 49),Z7223,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3561,(R (R Z7740 u64 64) u128 128),Z3561,Z3561⟩⟩,⟨⟨(R u22 Z1101 22),(R (R Z5303 u15 15) u79 79),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 Z1930 109),Z6779,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2762,(R Z7334 u16 16),Z2762,Z2762⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4252 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,Z5859,Z1316,Z1316⟩,⟨(R u43 Z2217 43),Z6942,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2987,Z7454,Z2987,Z2987⟩⟩,⟨⟨Z405,Z4884,Z405,Z405⟩,⟨(R u93 Z1498 93),(R Z6278 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7055 u16 16),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3203,(R (R Z7622 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5188 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,Z6588,Z1731,Z1731⟩,⟨(R u113 Z2602 113),Z7253,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3639,(R (R Z7786 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R u23 Z1149 23),(R Z5377 u84 84),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2017,Z6819,Z2017,Z2017⟩,⟨Z2818,(R Z7357 u16 16),Z2818,Z2818⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1154 23),(R Z5384 u84 84),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2028,(R (R Z6828 u64 64) u128 128),Z2028,Z2028⟩,⟨Z2834,(R Z7364 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z239 65),Z4464,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z5869,Z1321,Z1321⟩,⟨(R u107 Z2227 107),Z6954,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2992,(R (R Z7460 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z455,Z4896,Z455,Z455⟩,⟨(R u93 Z1507 93),Z6302,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3208 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z883,(R (R (R Z5195 u15 15) u79 79) u84 84),Z883,Z883⟩,⟨Z1772,Z6616,Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3671,(R (R Z7795 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4154 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,Z5614,Z1201,Z1201⟩,⟨(R u38 Z2060 38),(R Z6885 u16 16),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R Z2866 u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z330,Z4684,Z330,Z330⟩,⟨Z1343,Z6058,Z1343,Z1343⟩,⟨(R u43 Z2245 43),Z6973,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3052,Z7502,Z3052,Z3052⟩⟩,⟨⟨Z512,(R (R (R Z5072 u15 15) u78 78) u79 79),Z512,Z512⟩,⟨(R u22 Z1537 22),(R (R Z6347 u64 64) u128 128),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨Z2483,(R (R Z7169 u64 64) u128 128),Z2483,Z2483⟩,⟨Z3324,Z7661,Z3324,Z3324⟩⟩,⟨⟨Z992,(R (R Z5244 u15 15) u79 79),Z992,Z992⟩,⟨Z1837,(R Z6715 u16 16),Z1837,Z1837⟩,⟨Z2659,(R Z7301 u16 16),Z2659,Z2659⟩,⟨Z3716,(R (R Z7847 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4202 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1217 22),Z5771,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2092,Z6908,Z2092,Z2092⟩,⟨(R u49 Z2902 49),Z7417,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z372,(R Z4765 u78 78),Z372,Z372⟩,⟨(R u27 Z1362 27),Z6112,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2301 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3104 u128 128),(R (R Z7565 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u76 Z612 76),(R Z5125 u78 78),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1630,Z6452,Z1630,Z1630⟩,⟨(R u113 Z2514 113),Z7191,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3454,Z7693,Z3454,Z3454⟩⟩,⟨⟨Z1008,(R (R Z5292 u15 15) u79 79),Z1008,Z1008⟩,⟨Z1877,(R Z6764 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R Z7321 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3799⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4239 u15 15) u79 79),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1299 93),Z5814,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2178,(R Z6930 u16 16),Z2178,Z2178⟩,⟨Z2972,Z7438,Z2972,Z2972⟩⟩,⟨⟨Z394,(R Z4792 u84 84),Z394,Z394⟩,⟨Z1431,(R Z6246 u16 16),Z1431,Z1431⟩,⟨(R u109 Z2326 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,Z7600,Z3176,Z3176⟩⟩,⟨⟨(R Z695 u16 16),(R Z5174 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1665,Z6538,Z1665,Z1665⟩,⟨(R u113 Z2551 113),Z7229,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,Z7764,Z3575,Z3575⟩⟩,⟨⟨(R u22 Z1106 22),(R (R Z5308 u15 15) u79 79),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u38 Z1956 38),Z6789,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R (R Z2784 u86 86) u102 102),(R Z7340 u16 16),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3982 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1159 23),(R Z5405 u84 84),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2046,Z6849,Z2046,Z2046⟩,⟨(R Z2838 u87 87),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z4570,(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1325,Z6010,Z1325,Z1325⟩,⟨(R u107 Z2232 107),Z6960,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2996,(R (R Z7473 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z478,Z4901,Z478,Z478⟩,⟨(R u93 Z1514 93),Z6318,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7098,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R (R Z5202 u15 15) u79 79) u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R Z1779 u102 102),Z6646,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2626,Z7288,Z2626,Z2626⟩,⟨Z3677,(R (R Z7814 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4172 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 (R u22 Z1205 22) 23),Z5635,(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨(R u38 Z2064 38),Z6889,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨Z2872,Z7401,Z2872,Z2872⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4704,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1347,Z6070,Z1347,Z1347⟩,⟨(R u107 Z2269 107),Z6978,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3075 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5081 u78 78) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1549 93),Z6384,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u49 Z2490 49),(R Z7174 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,Z7669,Z3352,Z3352⟩⟩,⟨⟨Z996,(R (R Z5270 u15 15) u79 79),Z996,Z996⟩,⟨Z1856,Z6719,Z1856,Z1856⟩,⟨Z2668,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2668,Z2668⟩,⟨Z3758,(R (R Z7852 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4218 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1221,Z5779,Z1221,Z1221⟩,⟨(R Z2097 u102 102),(R Z6917 u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u113 Z2937 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z380,(R (R Z4771 u15 15) u79 79),Z380,Z380⟩,⟨(R u27 Z1381 27),Z6140,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2311 45),Z7004,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3117 45),Z7569,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u76 Z616 76),(R Z5151 u78 78),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6466,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z7196,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,(R (R Z7704 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1885,(R Z6769 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2726 113),(R Z7326 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3827⟩⟩,⟨⟨⟨Z180,(R (R Z4245 u15 15) u79 79),Z180,Z180⟩,⟨Z1309,Z5843,Z1309,Z1309⟩,⟨Z2203,Z6934,Z2203,Z2203⟩,⟨Z2978,Z7444,Z2978,Z2978⟩⟩,⟨⟨Z398,Z4836,Z398,Z398⟩,⟨(R u76 Z1455 76),(R Z6256 u16 16),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2330 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3182 u64 64),Z7608,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z821 76),(R Z5178 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R Z1674 u128 128),Z6556,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2555 113),Z7238,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,(R (R Z7775 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨(R u22 Z1110 22),(R (R Z5312 u15 15) u79 79),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u38 Z1965 38),Z6798,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2795,(R Z7344 u16 16),Z2795,Z2795⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1163 23),(R Z5410 u84 84),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u38 Z2050 38),Z6858,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2844,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4578,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1333,(R Z6040 u16 16),Z1333,Z1333⟩,⟨(R u107 Z2236 107),Z6964,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),Z7479,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z485 u12 12),(R (R (R Z5063 u15 15) u78 78) u79 79),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1518 93),Z6330,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2435,(R (R Z7136 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3237,Z7650,Z3237,Z3237⟩⟩,⟨⟨Z936,(R (R (R Z5206 u15 15) u79 79) u84 84),Z936,Z936⟩,⟨Z1784,(R (R Z6688 u64 64) u128 128),Z1784,Z1784⟩,⟨Z2646,(R Z7293 u16 16),Z2646,Z2646⟩,⟨Z3684,(R (R Z7829 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4180 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1209 23),Z5645,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2068,Z6898,Z2068,Z2068⟩,⟨Z2879,Z7406,Z2879,Z2879⟩⟩,⟨⟨Z356,(R (R (R Z4751 u15 15) u78 78) u79 79),Z356,Z356⟩,⟨Z1351,Z6088,Z1351,Z1351⟩,⟨(R u107 Z2273 107),Z6988,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3087,(R (R Z7530 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5086 u78 78) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1572,Z6404,Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R Z7178 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,Z7678,Z3393,Z3393⟩⟩,⟨⟨Z1000,(R (R Z5274 u15 15) u79 79),Z1000,Z1000⟩,⟨Z1863,(R (R Z6730 u64 64) u128 128),Z1863,Z1863⟩,⟨(R Z2677 u84 84),(R Z7312 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4229 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1250 u84 84) u86 86) u87 87),Z5784,(R (R (R Z1250 u84 84) u86 86) u87 87),(R (R (R Z1250 u84 84) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6921 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2958,Z7426,Z2958,Z2958⟩⟩,⟨⟨Z385,(R (R Z4778 u15 15) u79 79),Z385,Z385⟩,⟨(R u27 Z1414 27),Z6186,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2315 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3139 109),Z7576,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5158 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1652,Z6486,Z1652,Z1652⟩,⟨(R u49 Z2523 49),Z7215,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,(R (R Z7732 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u22 Z1098 22),(R (R Z5300 u15 15) u79 79),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1889,(R Z6775 u16 16),Z1889,Z1889⟩,⟨(R u22 Z2749 22),(R Z7330 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4249 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1313,Z5855,Z1313,Z1313⟩,⟨(R u43 Z2212 43),Z6938,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2984,Z7449,Z2984,Z2984⟩⟩,⟨⟨Z402,Z4866,Z402,Z402⟩,⟨(R u93 Z1494 93),(R Z6264 u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7052 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3193,(R (R Z7617 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6578,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2574,(R (R Z7247 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3619,(R (R Z7781 u64 64) u128 128),Z3619,Z3619⟩⟩,⟨⟨(R u22 Z1114 22),(R Z5348 u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u38 Z1969 38),Z6812,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u23 Z2807 23),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4126 u78 78) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1167 23),(R Z5417 u84 84),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2054,(R (R Z6873 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2862 u64 64),(R Z7388 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z300,Z4596,Z300,Z300⟩,⟨Z1339,Z6048,Z1339,Z1339⟩,⟨(R u107 Z2240 107),Z6969,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3031 107),(R (R Z7488 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5068 u15 15) u78 78) u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u22 Z1533 22),Z6338,(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3262 u128 128),Z7655,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5240 u15 15) u79 79),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z6700 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R Z7297 u16 16),Z2651,Z2651⟩,⟨Z3710,(R (R Z7839 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4189 u15 15) u79 79) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1213 22),Z5758,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2082,Z6904,Z2082,Z2082⟩,⟨(R Z2888 u128 128),Z7412,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z363,(R Z4759 u78 78),Z363,Z363⟩,⟨Z1355,(R (R Z6098 u64 64) u128 128),Z1355,Z1355⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6994,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3100 u128 128),(R (R Z7545 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u76 Z608 76),(R Z5120 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6436,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2510 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3412,(R (R Z7686 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z1004,(R (R Z5281 u15 15) u79 79),Z1004,Z1004⟩,⟨Z1870,Z6736,Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z7317 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3771⟩⟩,⟨⟨⟨Z160,(R (R Z4234 u15 15) u79 79),Z160,Z160⟩,⟨Z1254,Z5788,Z1254,Z1254⟩,⟨Z2155,(R Z6926 u16 16),Z2155,Z2155⟩,⟨Z2963,Z7432,Z2963,Z2963⟩⟩,⟨⟨Z390,(R (R Z4782 u15 15) u79 79),Z390,Z390⟩,⟨(R u27 Z1420 27),(R (R Z6230 u64 64) u128 128),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2321 109),Z7018,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7593,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z688,(R Z5163 u78 78),Z688,Z688⟩,⟨Z1657,Z6518,Z1657,Z1657⟩,⟨(R u49 Z2530 49),Z7225,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3563,Z7742,Z3563,Z3563⟩⟩,⟨⟨(R u22 Z1102 22),(R (R Z5304 u15 15) u79 79),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1931 109),Z6780,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2771,(R Z7336 u16 16),Z2771,Z2771⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4262 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,Z5860,Z1317,Z1317⟩,⟨(R u43 Z2222 43),Z6944,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2988,Z7455,Z2988,Z2988⟩⟩,⟨⟨Z406,Z4885,Z406,Z406⟩,⟨(R u93 Z1500 93),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7056 u16 16),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3204,Z7623,Z3204,Z3204⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5189 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u38 Z1742 38),Z6592,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2603 113),Z7255,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3652,Z7787,Z3652,Z3652⟩⟩,⟨⟨(R u23 Z1150 23),(R Z5378 u84 84),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2018,Z6822,Z2018,Z2018⟩,⟨Z2819,(R Z7358 u16 16),Z2819,Z2819⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1155 23),(R Z5385 u84 84),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2032,Z6842,Z2032,Z2032⟩,⟨(R Z2835 u87 87),(R Z7365 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z247,Z4554,Z247,Z247⟩,⟨Z1322,Z5970,Z1322,Z1322⟩,⟨(R u107 Z2228 107),Z6956,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2993,Z7463,Z2993,Z2993⟩⟩,⟨⟨Z459,Z4897,Z459,Z459⟩,⟨(R u93 Z1509 93),Z6304,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z7070,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3209,Z7633,Z3209,Z3209⟩⟩,⟨⟨(R u22 Z894 22),(R (R (R Z5198 u15 15) u79 79) u84 84),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1773,(R (R Z6626 u64 64) u128 128),Z1773,Z1773⟩,⟨(R u113 Z2614 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3672,(R (R Z7796 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4156 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u22 Z1202 22) 23),Z5616,(R u23 (R u22 Z1202 22) 23),(R u23 (R u22 Z1202 22) 23)⟩,⟨(R u38 Z2061 38),Z6886,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2867,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4688,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1344,Z6062,Z1344,Z1344⟩,⟨(R u43 Z2247 43),Z6975,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3067,Z7503,Z3067,Z3067⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5075 u78 78) u84 84),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1538,(R (R Z6348 u64 64) u128 128),Z1538,Z1538⟩,⟨(R Z2484 u128 128),(R (R Z7171 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3326,(R (R Z7666 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z993,(R (R Z5245 u15 15) u79 79),Z993,Z993⟩,⟨Z1849,Z6716,Z1849,Z1849⟩,⟨Z2660,(R Z7302 u16 16),Z2660,Z2660⟩,⟨Z3719,(R (R Z7848 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4204 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1218,Z5773,Z1218,Z1218⟩,⟨Z2093,Z6913,Z2093,Z2093⟩,⟨(R u113 Z2924 113),Z7418,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4766 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1365 27),Z6116,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2307 45),Z7001,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3108 45),(R (R Z7566 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z613 76),(R Z5126 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1636,Z6456,Z1636,Z1636⟩,⟨(R u113 Z2515 113),Z7192,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,Z7695,Z3455,Z3455⟩⟩,⟨⟨Z1009,(R (R Z5293 u15 15) u79 79),Z1009,Z1009⟩,⟨Z1879,(R Z6765 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2719 113),(R Z7322 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4240 u15 15) u79 79),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1304 u91 91),Z5838,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2180,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2180,Z2180⟩,⟨Z2973,Z7440,Z2973,Z2973⟩⟩,⟨⟨Z395,(R Z4794 u84 84),Z395,Z395⟩,⟨(R Z1439 u12 12),(R Z6248 u16 16),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2327 109),Z7027,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3179 u64 64),Z7601,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z696,(R Z5175 u78 78),Z696,Z696⟩,⟨Z1668,Z6540,Z1668,Z1668⟩,⟨(R u113 Z2552 113),Z7234,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3585,(R (R Z7765 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u22 Z1107 22),(R (R Z5309 u15 15) u79 79),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u38 Z1959 38),(R (R Z6792 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R (R Z2785 u86 86) u102 102),(R Z7341 u16 16),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3983 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1160 23),(R Z5406 u84 84),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2047,Z6850,Z2047,Z2047⟩,⟨(R Z2839 u87 87),(R Z7371 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z4572,(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨Z1326,Z6032,Z1326,Z1326⟩,⟨(R u107 Z2233 107),Z6961,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,Z7474,Z2997,Z2997⟩⟩,⟨⟨(R Z481 u12 12),Z4903,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1515 93),Z6320,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7106 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3234 u64 64),Z7643,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (R Z5203 u15 15) u79 79) u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z1780 u102 102),(R (R Z6650 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2628,(R (R Z7289 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3680,(R (R Z7817 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4174 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1206 23),Z5638,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u38 Z2065 38),Z6891,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨Z2873,Z7402,Z2873,Z2873⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4712,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1348,Z6072,Z1348,Z1348⟩,⟨(R u107 Z2270 107),Z6980,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3077 u64 64),Z7522,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5083 u78 78) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1552 93),Z6386,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2492 49),(R Z7175 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3357,(R (R Z7672 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z997,(R (R Z5271 u15 15) u79 79),Z997,Z997⟩,⟨Z1858,Z6722,Z1858,Z1858⟩,⟨Z2671,(R Z7308 u16 16),Z2671,Z2671⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4220 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1247,Z5780,Z1247,Z1247⟩,⟨(R Z2099 u102 102),(R Z6918 u16 16),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2942,Z7423,Z2942,Z2942⟩⟩,⟨⟨Z381,(R (R Z4774 u15 15) u79 79),Z381,Z381⟩,⟨(R u27 Z1382 27),Z6160,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2312 45),Z7005,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3119 45),Z7571,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 Z617 76),(R Z5153 u78 78),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6476,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z7198,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R (R Z7711 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z5297 u15 15) u79 79),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1886,(R Z6770 u16 16),Z1886,Z1886⟩,⟨Z2731,(R Z7327 u16 16),Z2731,Z2731⟩,Z3828⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4246 u15 15) u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1310,Z5850,Z1310,Z1310⟩,⟨Z2204,Z6935,Z2204,Z2204⟩,⟨Z2979,Z7445,Z2979,Z2979⟩⟩,⟨⟨Z399,Z4859,Z399,Z399⟩,⟨(R u76 Z1458 76),(R Z6258 u16 16),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7035 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R Z3184 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u76 Z822 76),(R Z5179 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1676 u128 128),(R (R Z6566 u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2556 113),Z7242,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,Z7776,Z3616,Z3616⟩⟩,⟨⟨(R u22 Z1111 22),(R Z5343 u84 84),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u38 Z1966 38),Z6801,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u23 Z2796 23),(R Z7345 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1164 23),(R Z5411 u84 84),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u38 Z2051 38),Z6865,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2847,(R Z7383 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4580,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1335,Z6042,Z1335,Z1335⟩,⟨(R u107 Z2237 107),Z6965,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7482 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z5064 u15 15) u78 78) u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1519,Z6332,Z1519,Z1519⟩,⟨(R Z2456 u64 64),Z7138,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R (R Z5207 u15 15) u79 79) u84 84),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u43 Z1789 43),Z6692,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,(R Z7294 u16 16),Z2647,Z2647⟩,⟨Z3686,(R (R Z7832 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4182 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1210 23),Z5647,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2069,(R (R Z6900 u64 64) u128 128),Z2069,Z2069⟩,⟨Z2882,Z7407,Z2882,Z2882⟩⟩,⟨⟨Z357,(R (R Z4752 u78 78) u84 84),Z357,Z357⟩,⟨Z1352,Z6090,Z1352,Z1352⟩,⟨(R u107 Z2274 107),Z6990,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3092,Z7531,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5087 u78 78) u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6416,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2507 113),(R Z7179 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,(R (R Z7681 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z1001,(R (R Z5275 u15 15) u79 79),Z1001,Z1001⟩,⟨Z1864,Z6731,Z1864,Z1864⟩,⟨(R Z2678 u84 84),(R Z7314 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4230 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1251 u86 86) u87 87),Z5785,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6923 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2959,Z7427,Z2959,Z2959⟩⟩,⟨⟨Z387,(R (R Z4779 u15 15) u79 79),Z387,Z387⟩,⟨(R u27 Z1415 27),Z6198,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2316 109),Z7012,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7577 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z676,(R Z5159 u78 78),Z676,Z676⟩,⟨Z1653,(R (R Z6490 u64 64) u128 128),Z1653,Z1653⟩,⟨(R u49 Z2525 49),Z7217,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,Z7737,Z3540,Z3540⟩⟩,⟨⟨(R u22 Z1099 22),(R (R Z5301 u15 15) u79 79),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1890,(R Z6777 u16 16),Z1890,Z1890⟩,⟨(R u38 (R u22 Z2750 22) 38),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u38 (R u22 Z2750 22) 38),(R u38 (R u22 Z2750 22) 38)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4250 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1314,Z5857,Z1314,Z1314⟩,⟨(R u43 Z2213 43),Z6940,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2985,Z7451,Z2985,Z2985⟩⟩,⟨⟨Z403,Z4871,Z403,Z403⟩,⟨(R u93 Z1495 93),(R Z6266 u16 16),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R Z7053 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3201,Z7618,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5185 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6582,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z7248,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,Z7782,Z3620,Z3620⟩⟩,⟨⟨(R u22 Z1115 22),(R Z5349 u84 84),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1996,Z6813,Z1996,Z1996⟩,⟨Z2815,(R Z7353 u16 16),Z2815,Z2815⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4128 u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1168 23),Z5608,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2057,(R (R Z6877 u64 64) u128 128),Z2057,Z2057⟩,⟨Z2863,(R Z7390 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u23 Z303 23),Z4604,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1340,Z6052,Z1340,Z1340⟩,⟨(R u107 Z2241 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3033 107),Z7489,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5069 u15 15) u78 78) u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u22 Z1534 22),Z6340,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7157 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,Z7656,Z3263,Z3263⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5241 u15 15) u79 79),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u107 Z1827 107),(R (R Z6710 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R Z7298 u16 16),Z2652,Z2652⟩,⟨Z3712,(R (R Z7841 u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4190 u15 15) u79 79) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1214 22),Z5760,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2083,Z6905,Z2083,Z2083⟩,⟨(R Z2890 u128 128),Z7413,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z365,(R Z4761 u78 78),Z365,Z365⟩,⟨Z1356,(R (R Z6100 u64 64) u128 128),Z1356,Z1356⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6995,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z3101 u128 128),Z7552,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u76 Z609 76),(R Z5122 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u93 Z1602 93),Z6440,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2511 113),Z7188,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,(R (R Z7687 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z1005,(R (R Z5282 u15 15) u79 79),Z1005,Z1005⟩,⟨Z1873,Z6737,Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R Z7318 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3773⟩⟩,⟨⟨⟨Z164,(R (R Z4236 u15 15) u79 79),Z164,Z164⟩,⟨(R Z1279 u29 29),Z5797,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2175,(R Z6927 u16 16),Z2175,Z2175⟩,⟨Z2965,(R (R Z7433 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z391,(R (R Z4783 u15 15) u79 79),Z391,Z391⟩,⟨(R u27 Z1422 27),(R (R Z6232 u64 64) u128 128),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2323 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7596 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R Z5164 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1659,Z6520,Z1659,Z1659⟩,⟨(R u49 Z2531 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3566,(R (R Z7747 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R u22 Z1103 22),(R (R Z5305 u15 15) u79 79),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z1939 u102 102),Z6781,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2781 u102 102),(R Z7337 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4448,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1318,Z5864,Z1318,Z1318⟩,⟨(R u43 Z2224 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2989,Z7456,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),Z4891,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1501 93),Z6296,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2339 45),(R Z7057 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3205 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5190 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u38 Z1748 38),Z6594,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u113 Z2604 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3653,(R (R Z7790 u64 64) u128 128),Z3653,Z3653⟩⟩,⟨⟨(R u23 Z1151 23),(R Z5379 u84 84),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2020,Z6823,Z2020,Z2020⟩,⟨Z2821,(R Z7360 u16 16),Z2821,Z2821⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29617 ok29617)
