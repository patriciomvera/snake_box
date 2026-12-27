import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s42175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 140751447654456) (lf 57349)) (node (lf 97318390292645) (lf 1144021519950659638) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 1135039059036438640) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 127558314950712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004101) (lf 3178821) (lf 13490004101) (lf 13490004101)) (node (lf 16376021156) (lf 1117004870861127756) (lf 16376021156) (lf 16376021156)) (node (lf 1827033) (lf 138552156323916) (lf 1827033) (lf 1827033)) (node (lf 132507192107185) (lf 1044909887320457224) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 139648178307096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818512) (lf 9298276018015710412876) (lf 193520556818512) (lf 193520556818512)) (node (lf 8523800631) (lf 129749620293652) (lf 8523800631) (lf 8523800631))) (node (node (lf 123708011454623) (lf 94568603738142) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874249) (lf 9371864810638310735902) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 140752454795278) (lf 16040911047) (lf 16040911047)) (node (lf 141304358985975) (lf 1062939679261130788) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1044949469739221052) (lf 1335435)) (node (lf 12819243179) (lf 13826023502) (lf 12819243179) (lf 12819243179)) (node (lf 62127843418185) (lf 7600923349557583544374) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 140751649882174) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 1117015865977405536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 139653010145376) (lf 16711885013) (lf 16711885013)) (node (lf 9445818463007429755056) (lf 1153051256106614792) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6715326495144419672198) (lf 3342709) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 614467) (lf 9150539907251877609496) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 9372081013107238862932) (lf 1990885) (lf 1990885)) (node (lf 1693419988264583224) (lf 96767761154096) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1315106069256880132) (lf 1080953531370700830) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262142083443753096) (lf 900819992575541302) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196226605860028488) (lf 107762877620292) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 141304358904033) (lf 140748628918310) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 9002947961154144174142) (lf 11074117765)) (node (lf 16040583335) (lf 16644595832) (lf 16040583335) (lf 16040583335)) (node (lf 132505178579145) (lf 8265096208204882935862) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194347) (lf 7674476113383164837896) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961593097067773902854) (lf 3408215) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 66524279136281) (lf 7822131139562495524888) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007691) (lf 8855446067257749012544) (lf 1007691) (lf 1007691)) (node (lf 68727597867109) (lf 1062926485121630220) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2080595987) (lf 3506557) (lf 2080595987) (lf 2080595987)) (node (lf 125907840344261) (lf 1135001674701570078) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 950373879711924232) (lf 7852597349) (lf 7852597349)) (node (lf 8389615723) (lf 127554087092284) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282290311) (lf 109962706092099) (lf 12282290311) (lf 12282290311)) (node (lf 59928551661581) (lf 16644407416) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016073) (lf 1099000915631702052) (lf 16712016073) (lf 16712016073)) (node (lf 9482770506746634698944) (lf 1098975073886732336) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10134610055) (lf 3178813) (lf 1153055660864077932) (lf 10134610055)) (node (lf 16174817457) (lf 1008913531800387648) (lf 16174817457) (lf 16174817457)) (node (lf 64327672045589) (lf 136352327729216) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856946281) (lf 738665109706276872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5436219405) (lf 3228003) (lf 5436219405) (lf 5436219405)) (node (lf 12953575607) (lf 100065759117336) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 8855446071655795523656) (lf 6241820749) (lf 6241820749)) (node (lf 136905641205973) (lf 792711603769704462) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 34636696870927) (lf 878301993096364056) (lf 34636696870927) (lf 34636696870927)) (node (lf 6912794631) (lf 131951999451166) (lf 6912794631) (lf 6912794631)) (node (lf 16443547845) (lf 1004417075508805644) (lf 16443547845) (lf 16443547845)) (node (lf 141304224768245) (lf 1098992669026058320) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 96768164659336) (lf 136352529481848) (lf 96768164659336) (lf 96768164659336)) (node (lf 1062963875027697804) (lf 1117004869317623884) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15772246187) (lf 1004417077522071594) (lf 15772246187) (lf 15772246187)) (node (lf 3514795) (lf 1153035865627951152) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 1071986461069115448) (lf 155659)) (node (lf 130303739125925) (lf 13087801408) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1144052855360962684) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 116012436029500) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 1080977171206242382) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 131955220676686) (lf 1728711) (lf 1728711)) (node (lf 141303419347177) (lf 7231979435594699227144) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080563207) (lf 3441009) (lf 2080563207) (lf 2080563207)) (node (lf 141300197744817) (lf 8855337958876459368472) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564909264) (lf 9371954909019137376334) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 16712130791) (lf 90170691387428) (lf 16712130791) (lf 16712130791))) (node (node (lf 123708011454617) (lf 819741998096760862) (lf 123708011454617) (lf 123708011454617)) (node (lf 12101532530700077006856) (lf 8855392005370522796062) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9076870068535266164902) (lf 122608700391444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445881521099734106334) (lf 1071946878650122276) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1062977062656868412) (lf 1089541)) (node (lf 11879637135) (lf 14228676692) (lf 11879637135) (lf 11879637135)) (node (lf 7583965261) (lf 9298059833138968330294) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574823) (lf 1062965524495695952) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11610988683) (lf 3408207) (lf 11610988683) (lf 11610988683)) (node (lf 105015642841239) (lf 1117024659922944112) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272217) (lf 138555109113976) (lf 15101272217) (lf 15101272217)) (node (lf 7986896947) (lf 855760899175251980) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 3424633) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 9298275989428408090648) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 9298276037806919712880) (lf 1990887) (lf 1990887)) (node (lf 141303956283625) (lf 140749300826160) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351813) (lf 1144003926154002462) (lf 1351813) (lf 1351813)) (node (lf 7181295691) (lf 1008906383632629814) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 1004393987374891044) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304224751841) (lf 8707800042780114944038) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1105927) (lf 3326257) (lf 8560226106682844512324) (lf 1105927)) (node (lf 1071961176731369638) (lf 16913031292) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1008921229322191048) (lf 9298167919530025418806) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735759) (lf 7674485120582419595272) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 3359067) (lf 10671480967) (lf 10671480967)) (node (lf 11511308769138242404376) (lf 9371657641756916432920) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 2056415) (lf 7600977402648716738632) (lf 2056415) (lf 2056415)) (node (lf 13724936103172250681444) (lf 8560145011103226118156) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269907) (lf 3441023) (lf 1269907) (lf 1269907)) (node (lf 117111747289221) (lf 7379517371482252951582) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1062972116733624328) (lf 7315693637) (lf 7315693637)) (node (lf 16980599027) (lf 1044939577892864062) (lf 16980599027) (lf 16980599027))) (node (node (lf 15503515783) (lf 113262785298510) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114947084) (lf 1080969475228827712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 122606687027238) (lf 7315742763) (lf 7315742763)) (node (lf 3187075) (lf 1062946276330930224) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3326269) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817457) (lf 1144021520621748288) (lf 16174817457) (lf 16174817457)) (node (lf 12544308438262509879316) (lf 113263120072776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856716849) (lf 7674593206973476683784) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1225023082331226120) (lf 3211625) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 17114341567) (lf 9150404799263056248856) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 9372026963314640552008) (lf 794719) (lf 794719)) (node (lf 16980549861) (lf 1062927584633257998) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777367054) (lf 13087473688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 7527136360068471586846) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 140752454778892) (lf 7449944167) (lf 7449944167)) (node (lf 140754468946164) (lf 1071986464424575084) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 127555161342088) (lf 12214255651) (lf 127555161342088) (lf 127555161342088)) (node (lf 61028331806735) (lf 1080977171810222158) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478797) (lf 122607358115888) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244301) (lf 1153052358302613552) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 1044939574134423612) (lf 1204357)) (node (lf 130304007577741) (lf 13423370312) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465229) (lf 113261912113206) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 130856849883196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930775) (lf 1144027568137027662) (lf 34638441930775) (lf 34638441930775)) (node (lf 2023647) (lf 123159530176596) (lf 2023647) (lf 2023647)) (node (lf 141303419347121) (lf 7674728314962298044424) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671562903) (lf 3359091) (lf 10671562903) (lf 10671562903)) (node (lf 140750441922736) (lf 8855355973274968883224) (lf 140750441922736) (lf 140750441922736)) (node (lf 843877) (lf 8855446078252865290324) (lf 843877) (lf 843877)) (node (lf 17114783975) (lf 91270203015206) (lf 17114783975) (lf 17114783975))) (node (node (lf 352291) (lf 10603749406) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 9298167906335885885470) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642341) (lf 122606553661476) (lf 66528037642341) (lf 66528037642341)) (node (lf 9408965512754617893054) (lf 792724797909237798) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 140753326932028) (lf 2483134469)) (node (lf 16040468623) (lf 15033983072) (lf 16040468623) (lf 16040468623)) (node (lf 7584096337) (lf 8855355989767643299894) (lf 7584096337) (lf 7584096337)) (node (lf 69826438291535) (lf 1098994321514725456) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 3539279) (lf 112711552835717) (lf 112711552835717)) (node (lf 855784546461073558) (lf 1135043458626453624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9150593986187708924056) (lf 8855337980866691924032) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16443662515) (lf 7010501415318493364236) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683667202056) (lf 3539321) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 55531042054213) (lf 11544018974) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 122607358337072) (lf 1925315) (lf 1925315)) (node (lf 1153058410315284712) (lf 114359947362360) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1368103) (lf 100067101401142) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1144014372453990454) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 122606552842276) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304224555201) (lf 936842186350624810) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617368583) (lf 3309875) (lf 1153055658179723332) (lf 2617368583)) (node (lf 1450033) (lf 17047249022) (lf 1450033) (lf 1450033)) (node (lf 1080987069898653896) (lf 9372062982216054931510) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718443) (lf 87970057486344) (lf 17114718443) (lf 17114718443))) (node (node (lf 927828394254614662) (lf 3408225) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 21207416893) (lf 918828892184739864) (lf 21207416893) (lf 21207416893)) (node (lf 1728667) (lf 9298077857433082495048) (lf 1728667) (lf 1728667)) (node (lf 136905641320661) (lf 792721504877281294) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10805797005) (lf 1597475) (lf 10805797005) (lf 10805797005)) (node (lf 8412634141899923931268) (lf 9297978755151535980574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1004392886252634124) (lf 6778560549) (lf 6778560549)) (node (lf 1144052860663513322) (lf 936856485370658884) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 15637733541) (lf 123156846370912) (lf 15637733541) (lf 15637733541)) (node (lf 112713566560397) (lf 1008916279237279816) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 1044957720237375526) (lf 16040960235) (lf 16040960235)) (node (lf 3252619) (lf 7674701315354766327856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899020805) (lf 3350935) (lf 4899020805) (lf 4899020805)) (node (lf 11289920813158002606098) (lf 1080973874818842696) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134154714497220) (lf 136352864600136) (lf 134154714497220) (lf 134154714497220)) (node (lf 62129454063665) (lf 7231916385199915925512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422740499) (lf 3195245) (lf 3422740499) (lf 3422740499)) (node (lf 140200551833759) (lf 109961363914776) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 8855365009061525962828) (lf 1843423) (lf 1843423)) (node (lf 2023543) (lf 8707800029585975410702) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104918) (lf 927831143637172248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 9150485867354883948574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 1004396184921784334) (lf 7449927751) (lf 7449927751)) (node (lf 2089087) (lf 140753461575790) (lf 2089087) (lf 2089087))) (node (node (lf 163834346430498) (lf 878307492667850806) (lf 163834346430498) (lf 163834346430498)) (node (lf 100949364644900102929465358) (lf 1008922876307046484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 936845485892304944) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375377) (lf 129749620326456) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 936856480001851452) (lf 1204359)) (node (lf 1062946280693907596) (lf 13691805772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 136351656640566) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 936853182473699390) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403045515) (lf 3457353) (lf 10403045515) (lf 10403045515)) (node (lf 34638307680295) (lf 1135023667417153620) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 139652204838996) (lf 2023575) (lf 2023575)) (node (lf 9445818464107210014896) (lf 8781587002582412951560) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282159251) (lf 3195253) (lf 12282159251) (lf 12282159251)) (node (lf 140750441808032) (lf 8855364980474223640600) (lf 140750441808032) (lf 140750441808032)) (node (lf 942187) (lf 9150666041026793046100) (lf 942187) (lf 942187)) (node (lf 2039929) (lf 936842191719497770) (lf 2039929) (lf 2039929))) (node (node (lf 1400995) (lf 918841536971112478) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 9372026940224896368670) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196226605860044900) (lf 122607358967856) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 141304359002305) (lf 936839987327369254) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 8707746012778725933118) (lf 4630814725)) (node (lf 12819193999) (lf 16107724912) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573321) (lf 7822347328837284118582) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541540430) (lf 1071984269629177960) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 2080497675) (lf 3473749) (lf 2080497675) (lf 2080497675)) (node (lf 1107989974220062870) (lf 86871619387416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778315) (lf 9150503900445091135552) (lf 778315) (lf 778315)) (node (lf 2007157) (lf 7010555458514021908492) (lf 2007157) (lf 2007157))) (node (node (lf 118757994471574) (lf 3391869) (lf 118757994471574) (lf 118757994471574)) (node (lf 97926681079912863791333380) (lf 954857689606422558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 1004396184519131144) (lf 1597603) (lf 1597603)) (node (lf 1153058410180968664) (lf 134151156957240) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10847144912192639614982) (lf 1409091) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 13825835086) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1004417077119418404) (lf 15638241481) (lf 15638241481)) (node (lf 141303419248833) (lf 8707800044979138199594) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 1153055658985029712) (lf 9597689991)) (node (lf 12953460909) (lf 927847087293972544) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 936836692550746120) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435940873) (lf 3514795) (lf 5435940873) (lf 5435940873)) (node (lf 69823350956087) (lf 1080958478770372632) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126021966727823514) (lf 8855365006862502707272) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16443662549) (lf 140748226936846) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261708) (lf 94568939978776) (lf 1261708) (lf 1261708)) (node (lf 5302198343) (lf 112160789856286) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 122604942229516) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050675347516) (lf 140750643003460) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879620745) (lf 131954482970736) (lf 11879620745) (lf 11879620745)) (node (lf 130306155323533) (lf 1144024268058640456) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 1004399485335765034) (lf 16846282987) (lf 16846282987)) (node (lf 3318163) (lf 1153025970023153712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370119) (lf 3473729) (lf 110511187370119) (lf 110511187370119)) (node (lf 16308920467) (lf 1144024269602144328) (lf 16308920467) (lf 16308920467)) (node (lf 581655) (lf 116561923440716) (lf 581655) (lf 581655)) (node (lf 13577312604388730732592) (lf 936823494652919816) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46730922074117) (lf 3162479) (lf 46730922074117) (lf 46730922074117)) (node (lf 35738356260921) (lf 123155503644696) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 9298167931624653324364) (lf 1843297) (lf 1843297)) (node (lf 8121147447) (lf 936839987327189012) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829785) (lf 1116999920173121560) (lf 10805829785) (lf 10805829785)) (node (lf 57729259986953) (lf 8265060166213724373022) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1004417075643023374) (lf 16577798375) (lf 16577798375)) (node (lf 14093884496544902398014) (lf 765702100633337892) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11611234443) (lf 1008906383028650038) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967695) (lf 1117015864433901664) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873101) (lf 14965768248) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522833) (lf 936856480001851448) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 1062977062656868408) (lf 90117)) (node (lf 97318390292621) (lf 12885426211) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297806) (lf 1144046258291196016) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 130856849883192) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490135177) (lf 3195205) (lf 13490135177) (lf 13490135177)) (node (lf 1999026) (lf 1135019269370642508) (lf 1999026) (lf 1999026)) (node (lf 1777863) (lf 139651667968076) (lf 1777863) (lf 1777863)) (node (lf 141303419363561) (lf 1062924286098374664) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (node (lf 1441187619047702576) (lf 8855301930079440338968) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709622460577) (lf 9372081008709192351820) (lf 123709622460577) (lf 123709622460577)) (node (lf 7986798647) (lf 107756703416340) (lf 7986798647) (lf 7986798647))) (node (node (lf 12953329817) (lf 107213927727134) (lf 12953329817) (lf 12953329817)) (node (lf 12101532530700077023300) (lf 9298086841542593069086) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911015) (lf 122606955347988) (lf 16040911015) (lf 16040911015)) (node (lf 141304358985967) (lf 882795691481989156) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597579) (lf 3227941) (lf 1062963868517138492) (lf 1597579)) (node (lf 11879669903) (lf 14227767331) (lf 11879669903) (lf 11879669903)) (node (lf 5436448841) (lf 7822320307239519846454) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 140752455188542) (lf 1957999) (lf 1957999))) (node (node (lf 5167489035) (lf 3440973) (lf 5167489035) (lf 5167489035)) (node (lf 93696104703966975552176150) (lf 1135030264486920288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368537) (lf 136355548954736) (lf 14564368537) (lf 14564368537)) (node (lf 1990771) (lf 1153055654153191432) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 9371954879332323426328) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 9298240000213807661152) (lf 1876163) (lf 1876163)) (node (lf 13872496543863466164280) (lf 855780696961564720) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1315106069256880132) (lf 1080971123556745246) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 918834391085056054) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 17181179987) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304358904001) (lf 7674701309857208188966) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 1153035866567475262) (lf 13221601413)) (node (lf 16040386703) (lf 16912449571) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353741) (lf 8855392018564662329398) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 1152998479547695112) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 3424599) (lf 10671480971) (lf 10671480971)) (node (lf 66524816023577) (lf 8264852997332330070040) (lf 66524816023577) (lf 66524816023577)) (node (lf 614427) (lf 9298167925027583557696) (lf 614427) (lf 614427)) (node (lf 68727597867093) (lf 1071933684510588940) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080595979) (lf 3359103) (lf 2080595979) (lf 2080595979)) (node (lf 112713432342661) (lf 1144008873956327454) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 936823495659749384) (lf 7047258181) (lf 7047258181)) (node (lf 8523833459) (lf 129753110380604) (lf 8523833459) (lf 8523833459))) (node (node (lf 15503646887) (lf 109964250415176) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947140) (lf 16912842876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063176) (lf 140752454975524) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 9482770504547611443392) (lf 140749299974192) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 11208351879) (lf 3195197) (lf 11208351879) (lf 11208351879)) (node (lf 12953460909) (lf 1080971125838446656) (lf 12953460909) (lf 12953460909)) (node (lf 64327135043605) (lf 138551351017536) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 7674584199774221926408) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5436219401) (lf 3309923) (lf 5436219401) (lf 5436219401)) (node (lf 106115691372703) (lf 7379517368183718068248) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369941) (lf 9298167929425630068808) (lf 8389369941) (lf 8389369941)) (node (lf 16712114405) (lf 1153018271159943182) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960965571011592206) (lf 10200834072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217785703672605851654) (lf 136350046027806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 1044957718492545036) (lf 16443547813) (lf 16443547813)) (node (lf 141304224768237) (lf 140751448309840) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 127555161342116) (lf 139649520484387) (lf 127555161342116) (lf 127555161342116)) (node (lf 1062962225558880396) (lf 1135019267827138636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 1044957720505810986) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 8707908134668730171440) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 1099008059235991608) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 13422362659) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 105565330604086) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091565) (lf 122609505796156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1812045835) (lf 3342661) (lf 1812045835) (lf 1812045835)) (node (lf 34638441930803) (lf 1080977173353726030) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 136353267253326) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 7674701293364533772296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691241495) (lf 3457393) (lf 3691241495) (lf 3691241495)) (node (lf 141300197744801) (lf 9150485864056349065240) (lf 141300197744801) (lf 141300197744801)) (node (lf 1013431976446263456) (lf 9150666037728258162766) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 16712130743) (lf 936838893184614436) (lf 16712130743) (lf 16712130743))) (node (node (lf 1008911880453079192) (lf 878301993499017246) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595147913) (lf 9298113863140357341214) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 122609505796116) (lf 1908841) (lf 1908841)) (node (lf 9445881521099733975230) (lf 7674701308757696561188) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1071984262045827132) (lf 1409359877)) (node (lf 16040468647) (lf 15033172003) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192777) (lf 9371846809433940754486) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897103) (lf 1062972121565462608) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13758472331) (lf 3440975) (lf 13758472331) (lf 13758472331)) (node (lf 135802505322675) (lf 1117024662070427760) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711885001) (lf 139654620758136) (lf 16711885001) (lf 16711885001)) (node (lf 111830139851395719213236274) (lf 87970325954572) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1261021641035644936) (lf 3449251) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 46734412161093) (lf 9372062965723380514840) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 9372063014101892137072) (lf 1892547) (lf 1892547)) (node (lf 141303956283609) (lf 10737909816) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1876133) (lf 1144021518340046878) (lf 1876133) (lf 1876133)) (node (lf 99740291179273090748661770) (lf 1080963977670688822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 1004396186398179364) (lf 16712016103) (lf 16712016103)) (node (lf 141304224751809) (lf 792726996932493354) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 1153035866970128452) (lf 1006706695)) (node (lf 1071953479747289230) (lf 17046683683) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1080978823360118984) (lf 9371954895824997842998) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114734831) (lf 1152999579059339272) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124955783) (lf 3391835) (lf 113810124955783) (lf 113810124955783)) (node (lf 21206925373) (lf 819749700382408728) (lf 21206925373) (lf 21206925373)) (node (lf 1826971) (lf 8265060189303468556360) (lf 1826971) (lf 1826971)) (node (lf 13724936101522781798484) (lf 8781505939988143390732) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269899) (lf 3473791) (lf 1269899) (lf 1269899)) (node (lf 125908377182341) (lf 7527091324072197799966) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 1071979315988381704) (lf 7315693605) (lf 7315693605)) (node (lf 16980599019) (lf 1062953976402378814) (lf 16980599019) (lf 16980599019))) (node (node (lf 127005875298439) (lf 116559776604244) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827939109294114897932) (lf 918844286689706056) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255299691) (lf 122606687060006) (lf 8255299691) (lf 8255299691)) (node (lf 3195139) (lf 1071953475719888944) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3162431) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 918844288233209928) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 116561655005256) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 62129722695761) (lf 765686707470549000) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023082331209736) (lf 3228009) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 140200686117023) (lf 9297978751853001097240) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 9298276015816687157320) (lf 778319) (lf 778319)) (node (lf 16980549845) (lf 1071934784022216718) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572064459407374) (lf 878307490654584856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503843527) (lf 8855301933377975222302) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 122606285078542) (lf 7047274567) (lf 7047274567)) (node (lf 140754468946156) (lf 1099008062188847212) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 127555161325704) (lf 12215148598) (lf 127555161325704) (lf 127555161325704)) (node (lf 61028197523471) (lf 1117005968829251662) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930661) (lf 122607358148656) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293453) (lf 1153055656837546032) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1062953972912341052) (lf 1335429)) (node (lf 130303739076749) (lf 13690830883) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 116560447045686) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 17181696060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403029131) (lf 3375433) (lf 10403029131) (lf 10403029131)) (node (lf 65425170178103) (lf 1008922875703066708) (lf 65425170178103) (lf 65425170178103)) (node (lf 1826967) (lf 131955623329876) (lf 1826967) (lf 1826967)) (node (lf 141303419314385) (lf 1153029265873731592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268893319) (lf 3391859) (lf 10268893319) (lf 10268893319)) (node (lf 140750441922720) (lf 9150503878454858579992) (lf 140750441922720) (lf 140750441922720)) (node (lf 876645) (lf 9150593983432754987092) (lf 876645) (lf 876645)) (node (lf 17114783927) (lf 936839992696242214) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 13087522846) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 9371954882630858309662) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738633) (lf 122606687879206) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304359002361) (lf 7674638259462424887334) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 140753461166140) (lf 4630618117)) (node (lf 12819194023) (lf 16107044899) (lf 12819194023) (lf 12819194023)) (node (lf 114912858317001) (lf 9150503894947532996662) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584177088541573222) (lf 140751650029648) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13758734477) (lf 3375445) (lf 13758734477) (lf 13758734477)) (node (lf 1107989974220161190) (lf 1144052856904466556) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 9298059838636526469184) (lf 761931) (lf 761931)) (node (lf 16846348531) (lf 747674507984289804) (lf 16846348531) (lf 16846348531))) (node (node (lf 88520954929289) (lf 3187075) (lf 88520954929289) (lf 88520954929289)) (node (lf 46734143692805) (lf 900814494077878302) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925283) (lf 1004380791356112904) (lf 1925283) (lf 1925283)) (node (lf 1153058410315284696) (lf 127554087092280) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1324087979878400006) (lf 107214598930486) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15772278987) (lf 12886310976) (lf 15772278987) (lf 15772278987)) (node (lf 16175145189) (lf 1004407181514620964) (lf 16175145189) (lf 16175145189)) (node (lf 141303956250849) (lf 1044928579018129450) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4764852231) (lf 3326259) (lf 1153049061915164752) (lf 4764852231)) (node (lf 7583834161) (lf 900825489529700416) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 9372080996614564446262) (lf 696403) (lf 696403)) (node (lf 16040943823) (lf 87970057519112) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739465) (lf 3440993) (lf 1006739465) (lf 1006739465)) (node (lf 173731159212093) (lf 927836091439497240) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056395) (lf 9371864833728054919240) (lf 2056395) (lf 2056395)) (node (lf 16712114419) (lf 87970460139534) (lf 16712114419) (lf 16712114419))) (node (node (lf 10738679948) (lf 138551552344099) (lf 10738679948) (lf 10738679948)) (node (lf 8412670170696942895236) (lf 9371765731446508404766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1004393985764278284) (lf 15906709733) (lf 15906709733)) (node (lf 2072701) (lf 1044942876427747396) (lf 2072701) (lf 2072701))) (node (node (lf 11879637129) (lf 123156845822019) (lf 11879637129) (lf 11879637129)) (node (lf 130305886871693) (lf 1080973873275338824) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 1062972118746890278) (lf 16846266603) (lf 16846266603)) (node (lf 3260675) (lf 8560145030894435418160) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852209157) (lf 3375425) (lf 40133852209157) (lf 40133852209157)) (node (lf 1378164161560985618) (lf 1117002671837872200) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 679959) (lf 138551887888456) (lf 679959) (lf 679959)) (node (lf 13577312605488510992464) (lf 7674638242969750470664) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 3244397) (lf 12013723795) (lf 12013723795)) (node (lf 17114325151) (lf 112160387203096) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 9150512914241415659596) (lf 1827023) (lf 1827023)) (node (lf 8121147507) (lf 8781587005880947834894) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627843104910) (lf 927848735823216664) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 9298059819944828796958) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1004399483456716814) (lf 7449927719) (lf 7449927719)) (node (lf 69827243663423) (lf 140753864228980) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1342130965958639626) (lf 900827140072210486) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929432590) (lf 1117009267364134996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144652) (lf 1062972119417978928) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3440913) (lf 130849266171960) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1044942872669356092) (lf 1335431)) (node (lf 1062944631225090188) (lf 13825064995) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223439) (lf 138550679928886) (lf 6510223439) (lf 6510223439)) (node (lf 8855504637150434525356) (lf 1004417078864248894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476787339) (lf 3490121) (lf 11476787339) (lf 11476787339)) (node (lf 65425170161715) (lf 1144030866671910996) (lf 65425170161715) (lf 65425170161715)) (node (lf 9076798002143725928598) (lf 131956428636256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8892402629997261095088) (lf 9002947931467330224136) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546503) (lf 3228021) (lf 10671546503) (lf 10671546503)) (node (lf 1597507) (lf 9150512885654113337368) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 9298239993616737894484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440295481) (lf 1062942981286101034) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1466531) (lf 954870333990141982) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 9298275992726942973982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 14966587448) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 141304358969585) (lf 1044926379994873894) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 1153029269497610302) (lf 9463472261)) (node (lf 16040583339) (lf 16643981347) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595529) (lf 8265069186607118663734) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584176538450182222) (lf 1071986468652433516) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080497671) (lf 3490133) (lf 2080497671) (lf 2080497671)) (node (lf 9076653868811560468630) (lf 7379409281792660979736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 9298077853035035983936) (lf 680011) (lf 680011)) (node (lf 68727597867123) (lf 1153018271025725452) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118757524684936) (lf 3416479) (lf 118757524684936) (lf 118757524684936)) (node (lf 97926681115941660810297348) (lf 1008900885134966814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 122604673794056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056315) (lf 17181179960) (lf 2056315) (lf 2056315))) (node (node (lf 1499303) (lf 1597612) (lf 1499303) (lf 1499303)) (node (lf 59928551710789) (lf 14228488276) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803273) (lf 1044957720103157796) (lf 136905372803273) (lf 136905372803273)) (node (lf 9482770506747171700960) (lf 1153019372953288752) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 9003074085033454960744) (lf 10134560903)) (node (lf 16174686381) (lf 927848738507571264) (lf 16174686381) (lf 16174686381)) (node (lf 1990867) (lf 116561118134336) (lf 1990867) (lf 1990867)) (node (lf 17114718415) (lf 1062937482117349384) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219407) (lf 3539297) (lf 5436219407) (lf 5436219407)) (node (lf 69823350956063) (lf 1116987275789402136) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 9298086864632337252424) (lf 6510321749) (lf 6510321749)) (node (lf 139104933028069) (lf 738668407972724750) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1310860) (lf 94568201084952) (lf 1310860) (lf 1310860)) (node (lf 6912811079) (lf 113260301500446) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 950363984375562252) (lf 16443613413) (lf 16443613413)) (node (lf 14020088513050675216444) (lf 1044949473497514064) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15637815461) (lf 136350985551907) (lf 15637815461) (lf 15637815461)) (node (lf 130305886822541) (lf 927853684967718988) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 122606955462698) (lf 16040943819) (lf 16040943819)) (node (lf 3326211) (lf 1153029268558086192) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13490004103) (lf 3506497) (lf 13490004103) (lf 13490004103)) (node (lf 1089971177395601554) (lf 1008918479804039244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 123158993305676) (lf 974871) (lf 974871)) (node (lf 132507192107241) (lf 855758700152324104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243006692703223812) (lf 3211631) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738356260913) (lf 131951596797976) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348688) (lf 9371954907919625748556) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8523800691) (lf 1044926379994693652) (lf 8523800691) (lf 8523800691))) (node (node (lf 12953329823) (lf 1135014318682636312) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874309) (lf 8855355976573503766558) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1044957718626762766) (lf 15638257863) (lf 15638257863)) (node (lf 14093884496544365527102) (lf 7010555471708161441828) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15772000427) (lf 1008913531129298998) (lf 15772000427) (lf 15772000427)) (node (lf 113813078204559) (lf 1135030262943416416) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 122608297689144) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178773) (lf 140750642249784) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 1099005860212703288) (lf 90119)) (node (lf 130304007577771) (lf 12886237248) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125265038) (lf 1135043457082949752) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 17181696056) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900803497552822404) (lf 3227973) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16376021156) (lf 1144026468625399884) (lf 16376021156) (lf 16376021156)) (node (lf 2023641) (lf 116562057658446) (lf 2023641) (lf 2023641)) (node (lf 132507192074449) (lf 1071931485487333384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691192343) (lf 3375473) (lf 3691192343) (lf 3691192343)) (node (lf 1441187619047669808) (lf 7527172385566955733016) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345441441) (lf 9298113889528636407886) (lf 141302345441441) (lf 141302345441441)) (node (lf 16712130803) (lf 129749620326420) (lf 16712130803) (lf 16712130803))) (node (node (lf 15100813465) (lf 819741997224189982) (lf 15100813465) (lf 15100813465)) (node (lf 12101424440460528091144) (lf 9371873817837565493278) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577781927) (lf 122607358050324) (lf 16577781927) (lf 16577781927)) (node (lf 141304358887615) (lf 1044925280483246116) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3260709) (lf 1071971067906097212) (lf 1597587)) (node (lf 16040468651) (lf 14228414548) (lf 16040468651) (lf 16040468651)) (node (lf 62128917192781) (lf 8265042165009354391606) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574827) (lf 950373883738456132) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5167489029) (lf 3457357) (lf 5167489029) (lf 5167489029)) (node (lf 93696104730989123407757334) (lf 1144037461594194016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 138554572243056) (lf 15101272265) (lf 15101272265)) (node (lf 8255348851) (lf 639588116927201292) (lf 8255348851) (lf 8255348851))) (node (node (lf 13745439023113) (lf 3375481) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 9150666008041444212760) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 9372026976508780085344) (lf 1876131) (lf 1876131)) (node (lf 1693419988264484920) (lf 936845490254381104) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1417381) (lf 1134996726899245086) (lf 1417381) (lf 1417381)) (node (lf 5302231115) (lf 927841590339813430) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 17181179999) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304358772929) (lf 8707745999584586399782) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221798021) (lf 3260721) (lf 1153049060707205182) (lf 13221798021)) (node (lf 16040583311) (lf 16912769148) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353737) (lf 9371900852629469298742) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 720654014831771656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955787) (lf 3490135) (lf 113810124955787) (lf 113810124955787)) (node (lf 1405158271937331224) (lf 8855148807692109463576) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1007643) (lf 9150666030031676768320) (lf 1007643) (lf 1007643)) (node (lf 66528306045013) (lf 7231979437793722482700) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1270031589404983306) (lf 3383707) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 117111478853765) (lf 100066161770526) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1004417075240370184) (lf 7047258149) (lf 7047258149)) (node (lf 8523833451) (lf 130852622024764) (lf 8523833451) (lf 8523833451))) (node (node (lf 12282290311) (lf 113261241024547) (lf 12282290311) (lf 12282290311)) (node (lf 100344237589254090412032012) (lf 17047060606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 1004396186532397094) (lf 1925227) (lf 1925227)) (node (lf 9482761497348356702400) (lf 936845484885508144) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355835527) (lf 3244349) (lf 13355835527) (lf 13355835527)) (node (lf 16174686381) (lf 1116999922857476160) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262509879364) (lf 139650862661696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913489) (lf 747672308961034248) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080049508360) (lf 3342691) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 140200686117047) (lf 7527091320773662916632) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369933) (lf 9371954905720602493000) (lf 8389369933) (lf 8389369933)) (node (lf 16712114389) (lf 936826793187803150) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777399830) (lf 10939990040) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 138549069316126) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 1071979316256817164) (lf 15369543845) (lf 15369543845)) (node (lf 141304224719085) (lf 1062977066146562152) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1044931881714614408) (lf 139649520787582) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1062963875027648652) (lf 1144026467081896012) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68727060930667) (lf 1071979318270083114) (lf 68727060930667) (lf 68727060930667)) (node (lf 3383707) (lf 1153049059767681072) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 140753326932024) (lf 1106053)) (node (lf 97318390243469) (lf 13423108168) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 109963377180726) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 129756532932668) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2885787659) (lf 3211591) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 1135020366734786638) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 138552290541646) (lf 1728663) (lf 1728663)) (node (lf 132507057856689) (lf 8560145008904202862600) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691175943) (lf 3482023) (lf 3691175943) (lf 3691175943)) (node (lf 141300197630113) (lf 9298059816646293913624) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564909216) (lf 9298276019115222040654) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17114783987) (lf 140748495519780) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 10603487262) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 9371900839435329765406) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642343) (lf 127558314950676) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445881521099197104318) (lf 8560145024297365651492) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1071986461069115452) (lf 2483101701)) (node (lf 12819243151) (lf 15033720928) (lf 12819243151) (lf 12819243151)) (node (lf 6510223433) (lf 7822338321638029361206) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574799) (lf 1071972723750453328) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11610988677) (lf 3457359) (lf 11610988677) (lf 11610988677)) (node (lf 105015642742935) (lf 1135039060579942512) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 139654889193596) (lf 14564270233) (lf 14564270233)) (node (lf 16577896691) (lf 140748226920460) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261038683667218452) (lf 3473785) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 55530505183301) (lf 9372080980121890029592) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892515) (lf 9372081028500401651824) (lf 1892515) (lf 1892515)) (node (lf 141303956185305) (lf 104464342564920) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11611185285) (lf 100067101294627) (lf 11611185285) (lf 11611185285)) (node (lf 13893214411) (lf 1116992774689718326) (lf 13893214411) (lf 13893214411)) (node (lf 15638257865) (lf 1004399484933111844) (lf 15638257865) (lf 15638257865)) (node (lf 141304224686305) (lf 1153018273038991402) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 1153049061109858372) (lf 2617319431)) (node (lf 1071961176731369614) (lf 17046986878) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1080987069898670284) (lf 9372026953419035902006) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194319) (lf 936823494652624904) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3318163) (lf 13892706439) (lf 13892706439)) (node (lf 173731159212093) (lf 11543969816) (lf 173731159212093) (lf 173731159212093)) (node (lf 1728715) (lf 8855355999663247949896) (lf 1728715) (lf 1728715)) (node (lf 13724936103172250566740) (lf 1153025967607234572) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10671579283) (lf 3506559) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 7822239229252087496734) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 1004380791624548364) (lf 7852564549) (lf 7852564549)) (node (lf 17114816755) (lf 1071961175657136190) (lf 17114816755) (lf 17114816755))) (node (node (lf 11879637157) (lf 116561320181844) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082829) (lf 927851485944463432) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960523) (lf 950373881725190182) (lf 7449960523) (lf 7449960523)) (node (lf 3219847) (lf 140749300006960) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1677795335) (lf 3211583) (lf 1677795335) (lf 1677795335)) (node (lf 1378131176212152338) (lf 954873085252239432) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 118761551708356) (lf 123158724870216) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129722695729) (lf 7674611221371986198536) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 12819292319) (lf 9371765728147973521432) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 9372081006510169096264) (lf 1040479) (lf 1040479)) (node (lf 16443547861) (lf 140747018305550) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282383) (lf 900809545872900120) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 9298023791147809767454) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 1004392886386851854) (lf 7047274535) (lf 7047274535)) (node (lf 139105000128748) (lf 140753327358060) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1400875) (lf 12214362166) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 1135020367338766414) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 1004407182319927344) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244303) (lf 107756703416376) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1071961172301299772) (lf 1597573)) (node (lf 792728653582860428) (lf 13691543628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434569) (lf 123157516910646) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 936853181668393022) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 3408201) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 1008922877850550356) (lf 31339772698647) (lf 31339772698647)) (node (lf 2023623) (lf 136353669906516) (lf 2023623) (lf 2023623)) (node (lf 141303419117745) (lf 8560226073697495678984) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282175639) (lf 3506547) (lf 12282175639) (lf 12282175639)) (node (lf 1153027620231053472) (lf 9298077831044803428376) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 876647) (lf 9298167936022699835476) (lf 876647) (lf 876647)) (node (lf 16577781943) (lf 1062940782262845478) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 900809546275553310) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 9150666011339979096094) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 122606956314666) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304359002353) (lf 1153018272770555942) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 7674728344649111994430) (lf 2483200005)) (node (lf 11476983951) (lf 16107462768) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573325) (lf 9298077847537477845046) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143666995278) (lf 140752455336016) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 918828891447050372) (lf 3391829) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1107989974220161174) (lf 774706007527112728) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 8265060184905422045248) (lf 1007709) (lf 1007709)) (node (lf 16846315699) (lf 8560036924712169029644) (lf 16846315699) (lf 16846315699))) (node (node (lf 87971199107208) (lf 3219847) (lf 87971199107208) (lf 87971199107208)) (node (lf 55531042086981) (lf 918828892587393054) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 122604673466376) (lf 1990851) (lf 1990851)) (node (lf 1121531563521933528) (lf 129753110380600) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1324114369164140578) (lf 1409059) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13893197963) (lf 13423181896) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 1004410480049553444) (lf 136904835899593) (lf 136904835899593)) (node (lf 141303956250817) (lf 1062942977796046890) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 1153051260938453072) (lf 2617434119)) (node (lf 167133284139057) (lf 900827140743299136) (lf 167133284139057) (lf 167133284139057)) (node (lf 942163) (lf 109964048269376) (lf 942163) (lf 942163)) (node (lf 140203773452495) (lf 855771899257929736) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288457229) (lf 3473761) (lf 3288457229) (lf 3288457229)) (node (lf 1564735) (lf 954857689203769368) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 7822347338732888768584) (lf 1663131) (lf 1663131)) (node (lf 139104664576213) (lf 936836692953399310) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1310874) (lf 878288798956634136) (lf 1310874) (lf 1310874)) (node (lf 8412670172895966150788) (lf 105563719991326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1004399483322499084) (lf 16443580645) (lf 16443580645)) (node (lf 68727329366077) (lf 1062957274937262148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15637815463) (lf 123158389948512) (lf 15637815463) (lf 15637815463)) (node (lf 130306155323589) (lf 1117002670294368328) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 1071979318001647654) (lf 15906726091) (lf 15906726091)) (node (lf 3285391) (lf 8707718983484380266544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899151881) (lf 3408193) (lf 4899151881) (lf 4899151881)) (node (lf 12282388627) (lf 1135017070347386952) (lf 12282388627) (lf 12282388627)) (node (lf 778263) (lf 139651399532616) (lf 778263) (lf 778263)) (node (lf 13577312605488510795824) (lf 1153018270757289992) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 945853788618670227) (lf 3309933) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1144019871287656606) (lf 113259898847256) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2089183) (lf 9371900864724097204300) (lf 2089183) (lf 2089183)) (node (lf 8523817079) (lf 1153035863346249742) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843072142) (lf 954870333587488792) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 9371846796239801221150) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 122605076414478) (lf 6912794663) (lf 6912794663)) (node (lf 69826975227967) (lf 747687702123823140) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1342130965958639626) (lf 927841584031383587) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644899552838074382) (lf 1135023665873649748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845590604) (lf 1071979318672736304) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3457297) (lf 17180360760) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1062957271447273532) (lf 1597575)) (node (lf 1062946280693858444) (lf 13825761358) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965263) (lf 139650191573046) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 1044957721847988286) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13624500363) (lf 3244363) (lf 13624500363) (lf 13624500363)) (node (lf 93694038668630720082395158) (lf 1080987066810892384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272277) (lf 136354475212896) (lf 15101272277) (lf 15101272277)) (node (lf 9445818464107209818288) (lf 1153035862943596552) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282224791) (lf 3277173) (lf 12282224791) (lf 12282224791)) (node (lf 565315) (lf 9298086838244058185752) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 9372026969911710318676) (lf 1892581) (lf 1892581)) (node (lf 66528306077753) (lf 140748898172970) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 160531180961796) (lf 1008895937332641822) (lf 160531180961796) (lf 160531180961796)) (node (lf 8560262138234951729288) (lf 9372062969021915398174) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757368004680) (lf 14966587452) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 141304358969569) (lf 1062940778772791334) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 8560226103384309628990) (lf 11074084997)) (node (lf 16040419471) (lf 16644333688) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353743) (lf 9298086854736732602422) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 140753327874156) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5301723143) (lf 3539285) (lf 5301723143) (lf 5301723143)) (node (lf 35737953558553) (lf 7526983234382605828120) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007699) (lf 8265069192104676802624) (lf 1007699) (lf 1007699)) (node (lf 66528306159701) (lf 936825693676208140) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 118757994471560) (lf 3441021) (lf 118757994471560) (lf 118757994471560)) (node (lf 97926681115943859833552900) (lf 1080958479173025822) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1004407179635572744) (lf 1876069) (lf 1876069)) (node (lf 8523849851) (lf 104464342564924) (lf 8523849851) (lf 8523849851))) (node (node (lf 1368199) (lf 107215270019136) (lf 1368199) (lf 1368199)) (node (lf 59928820162629) (lf 15033794656) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712081641) (lf 1062972118612672548) (lf 16712081641) (lf 16712081641)) (node (lf 9482770506747171700928) (lf 936845484885475376) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 1153052362060709992) (lf 11208302727)) (node (lf 1581233) (lf 954868685058244672) (lf 1581233) (lf 1581233)) (node (lf 1728659) (lf 123158187999296) (lf 1728659) (lf 1728659)) (node (lf 9372026984762366017742) (lf 1098966279136378888) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288440841) (lf 3162467) (lf 3288440841) (lf 3288440841)) (node (lf 69823216672799) (lf 1135001674298916888) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 8855392028460266979400) (lf 6510321741) (lf 6510321741)) (node (lf 139104933028053) (lf 738668408241160206) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 107213927677976) (lf 1302559) (lf 1302559)) (node (lf 6912860231) (lf 116558836432926) (lf 6912860231) (lf 6912860231)) (node (lf 15906676933) (lf 1004407179904008204) (lf 15906676933) (lf 15906676933)) (node (lf 14020088513050138345532) (lf 1062963872007028816) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637717129) (lf 136350985904248) (lf 15637717129) (lf 15637717129)) (node (lf 1062963875027697860) (lf 1008918478260535372) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943787) (lf 122606955495466) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 8707800048277673082928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268778629) (lf 3522881) (lf 10268778629) (lf 10268778629)) (node (lf 16443138213) (lf 1080976071694614604) (lf 16443138213) (lf 16443138213)) (node (lf 12618104422855913029654) (lf 131955086458956) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 141303419363565) (lf 882780298319200264) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1243039678253408274) (lf 3244399) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 35738356228145) (lf 136349643374616) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 9298239989218691383372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 7986896951) (lf 140748628738068) (lf 7986896951) (lf 7986896951))) (node (node (lf 15100813471) (lf 94568603475998) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 9150503881753393463326) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1062972117136277518) (lf 15638257831) (lf 15638257831)) (node (lf 14093884494345342271550) (lf 1153018272636338212) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15771984011) (lf 1080963973643681827) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717199) (lf 1144037462198173792) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639757) (lf 116012436029496) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195157) (lf 1062963868517138488) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3408153) (lf 140753058463800) (lf 155655)) (node (lf 95119232770189) (lf 12885450816) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 1144050656337707128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 122608297689148) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 1999012) (lf 1080977167783411747) (lf 1999012) (lf 1999012)) (node (lf 1777815) (lf 123159127523406) (lf 1777815) (lf 1777815)) (node (lf 141303419363537) (lf 140746615652360) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080563219) (lf 3408241) (lf 2080563219) (lf 2080563219)) (node (lf 1441187618913452080) (lf 7600959361861928157208) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345375905) (lf 8855446074954330406990) (lf 141302345375905) (lf 141302345375905)) (node (lf 17114800375) (lf 140750239547412) (lf 17114800375) (lf 17114800375))) (node (node (lf 15101075617) (lf 819744752982736926) (lf 15101075617) (lf 15101075617)) (node (lf 12101532530700077023240) (lf 8265096195010743402526) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15503777959) (lf 122608297689108) (lf 15503777959) (lf 15503777959)) (node (lf 140204578824383) (lf 1062939679261163556) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 140751447654460) (lf 7158066364012550996100)) (node (lf 12819243175) (lf 14227767363) (lf 12819243175) (lf 12819243175)) (node (lf 6510223437) (lf 9150485880549023481910) (lf 6510223437) (lf 6510223437)) (node (lf 62129856929871) (lf 140751649931332) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1207006482449645572) (lf 3359055) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015642841255) (lf 1144037463741677664) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 139654083887216) (lf 16711950553) (lf 16711950553)) (node (lf 7852679219) (lf 1152999579327774732) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301653) (lf 3408249) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 9298239960631389061144) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 9298276029010826690656) (lf 1925351) (lf 1925351)) (node (lf 1693419988130267192) (lf 1062946279820984368) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 15369347237) (lf 1135014319085289502) (lf 15369347237) (lf 15369347237)) (node (lf 7181279307) (lf 954863188104085558) (lf 7181279307) (lf 7181279307)) (node (lf 16175145191) (lf 17181696160) (lf 16175145191) (lf 16175145191)) (node (lf 141304224751857) (lf 1153029267886997542) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 882795696314450053) (lf 3309873) (lf 1153052359242137662) (lf 882795696314450053)) (node (lf 855780697633505422) (lf 16912449603) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8855446076609906966728) (lf 8855446061760190873654) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194343) (lf 639585917903945736) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3539287) (lf 13892706443) (lf 13892706443)) (node (lf 1405189058732695606) (lf 9297870665461944008728) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 104576584825608356753915930) (lf 9372026958916594040896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329300565) (lf 7674701295563557027852) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1302683) (lf 3408255) (lf 1302683) (lf 1302683)) (node (lf 125908377247941) (lf 7084369466302363254814) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 1044957718224109576) (lf 7852630117) (lf 7852630117)) (node (lf 17114833147) (lf 17181179964) (lf 17114833147) (lf 17114833147))) (node (node (lf 15503646887) (lf 113261241720910) (lf 15503646887) (lf 15503646887)) (node (lf 100344827885064449117683724) (lf 954868685662224448) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 1004399485067329574) (lf 7449976939) (lf 7449976939)) (node (lf 3162371) (lf 1044931877553012784) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607917) (lf 1135014321366990912) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544200348022960848916) (lf 112163608428616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856913457) (lf 7231871349203642138632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1225023082331226124) (lf 3178857) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12953575583) (lf 7822239225953552613400) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 9298239987019668127816) (lf 1826911) (lf 1826911)) (node (lf 139104664461525) (lf 936826793187835918) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399822) (lf 10201096216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 139648580960286) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1099000914021089292) (lf 1892455) (lf 1892455)) (node (lf 1153060609606975724) (lf 140753058922600) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 127554490237064) (lf 139651064365182) (lf 127554490237064) (lf 127554490237064)) (node (lf 1695823) (lf 1008919577772163150) (lf 1695823) (lf 1695823)) (node (lf 62129722712141) (lf 140752455024682) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178765) (lf 1153051258790969392) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 936853181466918972) (lf 1138821)) (node (lf 130304007577765) (lf 13422362691) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434573) (lf 112162400469046) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 129757338239036) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2885804043) (lf 3293511) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 1135020368882270286) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 139651802185806) (lf 1827015) (lf 1827015)) (node (lf 141303419347153) (lf 1153025967338799112) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893331) (lf 3506545) (lf 10268893331) (lf 10268893331)) (node (lf 106115624206496) (lf 7600977376260437671960) (lf 106115624206496) (lf 106115624206496)) (node (lf 1153045214564843680) (lf 9372081009808703979598) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 16577880247) (lf 792724804620124198) (lf 16577880247) (lf 16577880247))) (node (node (lf 319523) (lf 10940039198) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 8855446048566051340318) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 129757338238996) (lf 66527500755017) (lf 66527500755017)) (node (lf 9445881518900173848766) (lf 765703200144965670) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1099008059235991612) (lf 1409392645)) (node (lf 16040583345) (lf 15033172035) (lf 16040583345) (lf 16040583345)) (node (lf 7583965257) (lf 8265060179407863906358) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324303) (lf 1071979320820219984) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13758472325) (lf 3490127) (lf 13758472325) (lf 13758472325)) (node (lf 135802505322663) (lf 1144046259834699888) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 8265042170506912530496) (lf 16711884953) (lf 16711884953)) (node (lf 16846332147) (lf 738667308729532428) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261038683667218440) (lf 3506553) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 42336097181701) (lf 819749700785061918) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990891) (lf 9372081032898448162936) (lf 1990891) (lf 1990891)) (node (lf 9445854497302812360920) (lf 107762877497400) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15369347237) (lf 100067102187574) (lf 15369347237) (lf 15369347237)) (node (lf 15772262603) (lf 1135007173199233078) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 122606552809508) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304224686273) (lf 882798990016872490) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764803079) (lf 3227955) (lf 1153051260133146692) (lf 4764803079)) (node (lf 1071961176731336846) (lf 17046683715) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1080987069898670280) (lf 9298276005921082507318) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773485263) (lf 792721504474628104) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13892837519) (lf 3375457) (lf 13892837519) (lf 13892837519)) (node (lf 173731159212093) (lf 900814493675225112) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056403) (lf 9150503904843137646664) (lf 2056403) (lf 2056403)) (node (lf 139104933028083) (lf 1153035863212032012) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671579275) (lf 3539327) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 8264961087021922041886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 122604941901836) (lf 7852564517) (lf 7852564517)) (node (lf 17114816747) (lf 140750240350270) (lf 17114816747) (lf 17114816747))) (node (node (lf 11208532105) (lf 123156845821987) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871749) (lf 954873083708735560) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 1004417077253636134) (lf 7449960491) (lf 7449960491)) (node (lf 3227907) (lf 7231979457584931782704) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1677795333) (lf 3244351) (lf 1677795333) (lf 1677795333)) (node (lf 1378164161762451490) (lf 1008916280780783688) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 134154915848402) (lf 131954818023496) (lf 134154915848402) (lf 134154915848402)) (node (lf 62129722499121) (lf 792708305234821128) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (node (lf 17114325175) (lf 105563317338136) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 8265069198701746569292) (lf 778271) (lf 778271)) (node (lf 9298276040563618513108) (lf 7674728318260832927758) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191075032088930599054) (lf 900827138058944536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503777927) (lf 8855337962174994251806) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 1004393985898496014) (lf 7986864231) (lf 7986864231)) (node (lf 140754468897004) (lf 1099009161700474990) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 163830118498314) (lf 13087719478) (lf 163830118498314) (lf 163830118498314)) (node (lf 100948774286038799349235726) (lf 1144027566593523790) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792429645) (lf 950373882396278832) (lf 68726792429645) (lf 68726792429645)) (node (lf 3293455) (lf 114354578489400) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 140750239547452) (lf 1138823)) (node (lf 1062946280693907620) (lf 13690830915) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465225) (lf 131953610063926) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167116) (lf 950373883335802942) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624254603) (lf 3424585) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 1080980471888609364) (lf 65424767508519) (lf 65424767508519)) (node (lf 1630359) (lf 138552693194836) (lf 1630359) (lf 1630359)) (node (lf 9445818464107210014928) (lf 8707800026287440527368) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671546515) (lf 3178869) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231053472) (lf 9371864807339775852568) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 942183) (lf 9371954912317672259668) (lf 942183) (lf 942183)) (node (lf 9372063017957968363702) (lf 140748629737510) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1368227) (lf 900827138461597726) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 9298239963929923944478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 116010289201200) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304359002337) (lf 882796790993616934) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 8560172060188781084734) (lf 4630683653)) (node (lf 16040419495) (lf 16107044931) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595533) (lf 9371864823832450269238) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541573198) (lf 1062977070374420584) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 6715326495137909162008) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 8855355995265201438784) (lf 761883) (lf 761883)) (node (lf 9224480056519836713138) (lf 792710504258076684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972865490711134344) (lf 3375485) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 46734412128261) (lf 927836091842150430) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 1004392885984198664) (lf 1990819) (lf 1990819)) (node (lf 1153058410315186392) (lf 130852622024760) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1324114368157466630) (lf 1409187) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8634004080183119200394) (lf 13691617356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016101) (lf 950373881590972452) (lf 16712016101) (lf 16712016101)) (node (lf 141303956119745) (lf 1071950177185005610) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 1153052360450097232) (lf 4765048839)) (node (lf 1450157) (lf 918841539252813888) (lf 1450157) (lf 1450157)) (node (lf 1745107) (lf 112163071557696) (lf 1745107) (lf 1745107)) (node (lf 17114718439) (lf 882793497022201864) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288457225) (lf 3490145) (lf 3288457225) (lf 3288457225)) (node (lf 35738356211743) (lf 1008900884732313624) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 8265069196502723313736) (lf 2056347) (lf 2056347)) (node (lf 16980549875) (lf 1062937482520002574) (lf 16980549875) (lf 16980549875))) (node (node (lf 10738679948) (lf 94568200822808) (lf 10738679948) (lf 10738679948)) (node (lf 1630279) (lf 109961766567966) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 122604942196748) (lf 15638241477) (lf 15638241477)) (node (lf 14020088513050675347548) (lf 1071964474192019524) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15637733513) (lf 131952939393136) (lf 15637733513) (lf 15637733513)) (node (lf 114912724033677) (lf 1135017068803883080) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 140752454991910) (lf 15906726059) (lf 15906726059)) (node (lf 3293443) (lf 8781505959779352690736) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10268778631) (lf 3440961) (lf 10268778631) (lf 10268778631)) (node (lf 16308953267) (lf 1144024267454660680) (lf 16308953267) (lf 16308953267)) (node (lf 974919) (lf 113263388508236) (lf 974919) (lf 974919)) (node (lf 13577312605488242360368) (lf 7674647250169005228040) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46730922074131) (lf 3342701) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581121) (lf 116558433779736) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 8855446073854818779212) (lf 1826975) (lf 1826975)) (node (lf 8121147495) (lf 90163980304404) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140077751713934) (lf 1080971123154092056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 7600977379558972555294) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 122605076447246) (lf 16040927463) (lf 16040927463)) (node (lf 14093884496544902529118) (lf 1153012775078117412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1342130965958639626) (lf 927841584031490102) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405666967755) (lf 1144030865128407124) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 140752455073840) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490065) (lf 936853181466918968) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1071964470836232252) (lf 1204363)) (node (lf 11879669927) (lf 13825065027) (lf 11879669927) (lf 11879669927)) (node (lf 53331750395977) (lf 7527136373262611120182) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 1071979319612260414) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 1080987068958376032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368585) (lf 138553498501216) (lf 14564368585) (lf 14564368585)) (node (lf 9445818464106941382832) (lf 1153049057083326472) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159239) (lf 3309941) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 8855392002071987912728) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 9298276022413756923988) (lf 1925349) (lf 1925349)) (node (lf 1693419988264583272) (lf 96767761121328) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 160535408844834) (lf 1008913529518686238) (lf 160535408844834) (lf 160535408844834)) (node (lf 8560262142083443769480) (lf 12215222326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196226605860044872) (lf 122608298491966) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 141304358969537) (lf 1071947978161750054) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 8781587032269226901566) (lf 13221568645)) (node (lf 12819161231) (lf 16643981379) (lf 12819161231) (lf 12819161231)) (node (lf 123709085556937) (lf 9371873831031705026614) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090831) (lf 630578718649188360) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301854223) (lf 3359063) (lf 5301854223) (lf 5301854223)) (node (lf 66524816023607) (lf 7600770210677578252312) (lf 66524816023607) (lf 66524816023607)) (node (lf 679963) (lf 8855365002464456196160) (lf 679963) (lf 679963)) (node (lf 68727329415253) (lf 1044912086343712780) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 1116987276192055326) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 936823494854443016) (lf 7315726437) (lf 7315726437)) (node (lf 8389615731) (lf 107762877497404) (lf 8389615731) (lf 8389615731))) (node (node (lf 1892519) (lf 109962706837576) (lf 1892519) (lf 1892519)) (node (lf 59929625468997) (lf 16107536496) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175145161) (lf 1071979317867429924) (lf 16175145161) (lf 16175145161)) (node (lf 9482770506747171569856) (lf 1062946276330897456) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13355786375) (lf 3227961) (lf 1153055660595642472) (lf 13355786375)) (node (lf 1974449) (lf 954870336271843392) (lf 1974449) (lf 1974449)) (node (lf 1744981) (lf 131954281152576) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 140748226887688) (lf 1974385) (lf 1974385))) (node (node (lf 5435924489) (lf 3195235) (lf 5435924489) (lf 5435924489)) (node (lf 1432213955031851062) (lf 1144008873553674264) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 8389402717) (lf 9298113886230101524552) (lf 8389402717) (lf 8389402717)) (node (lf 16980582645) (lf 747675607495917582) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636696870935) (lf 819744752580083736) (lf 34636696870935) (lf 34636696870935)) (node (lf 5302181895) (lf 123155906297886) (lf 5302181895) (lf 5302181895)) (node (lf 15906676901) (lf 1004410478438940684) (lf 15906676901) (lf 15906676901)) (node (lf 14020088509751603462204) (lf 1071971071261786192) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15637815433) (lf 136350985551939) (lf 15637815433) (lf 15637815433)) (node (lf 936861435992506508) (lf 1080976072298594380) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16846250155) (lf 1004410480452206634) (lf 16846250155) (lf 16846250155)) (node (lf 3449251) (lf 9002947953457562779696) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 1458340) (lf 1080976073842098252) (lf 1458340) (lf 1458340)) (node (lf 1777875) (lf 136353133035596) (lf 1777875) (lf 1777875)) (node (lf 132507192107217) (lf 936823494652952584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243039678052057092) (lf 3285391) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738222010417) (lf 138548666662936) (lf 35738222010417) (lf 35738222010417)) (node (lf 193520556818524) (lf 9372026965513663807564) (lf 193520556818524) (lf 193520556818524)) (node (lf 8523800679) (lf 140749299908628) (lf 8523800679) (lf 8523800679))) (node (node (lf 106113677910169) (lf 94568940027934) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259970569) (lf 9298077834343338311710) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1071979316391034894) (lf 16577847527) (lf 16577847527)) (node (lf 115457101795695841518534718) (lf 855774093315080228) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1053936882281627786) (lf 1144014369366392867) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 1117024660526923888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 122609505796152) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227925) (lf 1098992666072973368) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p42175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445641f81cd1ce6442c88485dd20d60952884c1a52211442e0d2910aa2270c2c74e5111831e0a3413750f7a20a014474590f7036d1f2e3e5800aa21f063c0da81b70532014474582391c9143de2b990f6a21b0254885c5d7221306540ff5107864e1362882c18f051e06d40d9857300a23a6411e8e48a20715a43338598a1b31d4c30c8e9d0cbe19f43448e991d2a1c7486c5101846639a287fc5df09b143f622f84631d220d5619183db06a91fa63ff89230fd143ee499884aa1f30bec165480f825e1f8e3f1880ea1ef08ec74c50f58d9603fc874891ea1e7171c2b485f10a3623bc49988dca1e3390414a8e7ea1df019424d50ed86460d52873c0670935436e2f8825511e224d44204d4385fe0b2a69fc51b105a24d446f491d848a392247bc7dd11ed246e499882a91cb19f474e48038fa220ba3f2c51b0fba23923efc5c903e11f6630b85d30baa13623eac82b126620fa0e5c53b004e072c29d80270e2a1b3608f82b88beb17d40f88e410b92084c74b45f5811a07ba1dfc82d03eb24d441b41cd839a07d214bc29710950e86077826c852f1f2443082ca852b023416581ef11ea21820fac1f51d3639a40c78e4d1cf2076c13e8e951cee15b4077828d04da21343e6882d036907d673483a103ea076c74a41f583ea39e41478e8b1cfe063c2b682950ea61d5474b8e9d0abe1a4430c85c50bae39b41168e49011e434c41687cd106e07ca14ace790ada1c742a08e4d0bea16741b990e70d9a245c3e4882b1cf21c742a08e4d0ada17d42ce837321ce1b3448f87d9100624743ea888712361f444328599052e0a5414786b921b61a941df8e908d4b0c8c022856506a10efe726837321ce07d473c871d0a821ae46a18d3f1a820c74194803706ea0cf423e88bf11861f943ef88cf1156252423890ed0d4a3a5c1df84fb17ea3a743d48bf08d4b23e446e865f0ada15040c78d430abe186c2e285d10bae146c74c8e6d0d4a434c3bc863b074a0fba876c1f517e5436e72683b921b63a4418e80370679436e73c828f1d1639346a08323008a15941a9846f0942127487690db1d2d43b632f86611d3a3a6418487850f85439e22f84631d22246619180450aca0d4a2face790e3a150472688e711d21f243e6882b0ffa218c47889190d9a1b2422f84630a323a4419180450aca0d541dc90db0bea3a5a86dce7f07b63904169802f1cf215b40c782bd01f6001c0db43a19cd2063c7268e7903b63a542a0871d0ada0e8422f84631d220c8c022856506a60dcc2ce90db11cd0e8673481db1d2a15b473c871d0a821ae47268d4121da3a4419180450aca0e842cc859d0cbe0dcc1a9846f0942127487382c710ba1f3448c86cd0ea63a7472c830d0f89439e32f8e691d2a15b473c871d0a82063c17b8e9d0f8a1d4c87386cc8743063c47388e90f921f3441587fd0742000487750ed83b63a542b68e790e3a15040c78e4d006e43b432f859911ce23a43e487cd10561ff41d090ef800e03fa876ce4d006e076c74a856d03ea39e438e818f21b60c742a0888111ce245c19e85990d9a0ee42f687530c3a3a5a875c18f036943a63ec8802a1cf245c86dc7c9105606d247ac93310691fae4168935109909c600382708a8f121c15c4201a15605620fad0db1d2215941078e971cfe083472082011cda06b42e48e4d03ea39dc13e8e9b0a8e3a6c3aa8e4d005e02342e48d4121ce17d405388f5119a1faa873c32307720d441aa90e5893e11ba0fac02f064602340c880ef03ea20d43e487e70ff6029c07f83b908be0d5286dc20d1c820804736808d041e3a5c2e48191078200cc0fa88350f92436a871c7e9110b248c44250e191e6437e4918822a1bb178404e81fea1b71f9c05348e18fa2238428d50d98ad2166286bce4121ab03547244621893a142a30ec61d0a3e1882869c19100a206da868c32b1d21433e3f890cd928a204a863c47d102e24ac4614cc9a18e3324666841119b13326214841d1991432e80090c9a04e0be482150c7885e108c20b8cf0a18b01342b681b6a18707a40f085590b8543062e181db0aa6086a85fc1ad050d42f635885550ddd42ee0c38318a1731bd439290b7860a42d6494892b10ed42ce27885050a061e2426983fea163243444c50af89e2115c24e849aa12b13c421a83ad080142160a3816e9abb13cc84a4d5b9ab6357424d46b389361364359853b0e9e1c5a0a7d08502ee053c01343a18ada06e21cdc3a109060e6a2ecc5db0bb21362856c4ad027542ae0a4814b004d42a646885a1927622d22cfc5a10a22167a853c14f013d429649d88d0a1470e941e250a1876a101a84fc195032e079a457c4f509361e0426c47e18fc222ba84ec2f318e9426e1798c9888eb11ec23a8778a13313cc1b283ad0866100284bc4f1087242561b28404a1270d94278843908014246278843f0a11423e1d683dca11b13bc08182c302d2422e09790899026251440250878ef204f640d88d9129904d609e84870269421608b814d02ed069e0d385b903c5420e2aa85c2a10317f4307853aa0ff17fc308853aa0fb020c1ce507b85821c8283cc2d720dd41de24c848520eb020c09d507389d2136c27f5071828e05c2837c10b02c941b626e8427078941ae74c8e970cc639ca834c4e908621402833c4dd09d2109c27d40978126025c26c5065832207c2831c18d0341) (q (ReplayFast.packedGroup 6 0x1ea428647d180d603a23e4c7210e63235c46c892e8d530c04310c8130b0b2514439451985ae0afc79645178e7a1d6a14cc4f10c41068601c81a084db127c23641f1867e11b20eac2c3025d06d62c3858509350676389878a800f023473b81cd1cc606340ce881f1266212c003827301de3932003c1d51ce60734731826d1d2a067441089351082207c4998835000e39a40da8e8b031a14640f88e6d046e3a64333825505f639fa136c26d1cf109be0fd853a84db06d474581d51ce639fc17d858b011a39dc0e68e63031a0a2c0ce881f104224cc49a884b10ba09bc1d0826d058a0b1c35486a701e21c7c09581f3925e07be46c880c800f0734731808d1cee06d47458299031a067440f89331056212c0d9800704d906d60e68e63031a06d47348233048208fc7368e991c9207cc41b41b5836a39b40e68e63033a1e1440f8e491266091439841b5811a39dc11d8e990ae6443c74d882a811b0734731818d1cf2067440f89331056023473481b51d1607bc736823921ee39220dac08d1cd2067440f8933106a20ac73c81cd1cc606341479105036a06cc73685150a2d02360468e8b033a207c4998835039a398c0c68233048208fc6a18e6c811b067440f8933106a073473181d51ce606343e48e4101aa392412182351d3239b42e7808c8f9307547398e7905fa067440f8821126624d441a884104aa1f443e48e6c8fa307540cd823720d617d62eb8095041607fa138c28f0ae6245a0f7c1cd1cc606343e8819d103e24cc41a85f503de39a404782708fa30734731818d1d32173c0f881f39072248c411819c83ab0734731818d11d639b40ea8e691d3617d20eac8eb1cda0734731818d03aa3a542a2822b0fa23a62046c08d03e53a6e499881f033923ae0ce881f126620ac4754e97895e1c1c39a48eb91d639e26a1ce991c9220de2e78bc6833b0734731818d03391e16028818d0f0a06dc2888515033e22245e34785831a20ac4168933126a207c41b819f0a262f1a0cec78503393506030849a9793120c24290b290cf23fc4334bc7811e07ca4dec80111fe2092490c70b123b12ac2e08734922f06340da48eb843e088473491051d15222647a881e909b2334444482f9236207a1e9c3d309b10f461e884d88fdb15e429d46c98cc21b223efc66121e51f761b480268fa3173c3e881f08b8b023c2e247d19072248c411819e8f931f240478e4904863a643e6c5cf20c91f260e685c51cc51e160e68e63006a393239cc18d0a9e067a398ce990ae6173c48b46c98b8e17c22fac835105607c40f78515000a06da2e2c18d03dd0a360c6819c834706342a281a284e3090c72441cd834a39fc5e48e6d051a172474b855f0b9e3a642e285190a2609c40e88e951cf2073473982ff11ca186474e87530eca0b3474d88690e3a1b243ee8920851b0a3473f45598e62121439c4295924623aa146c1ab039a39cc1388e7905fe074474a8bc91cda06440f888350f9220fc4308255059a197c333866d0ea63a6474b85d10c3109c65e48e691cda064473c8271052a39dc14681b5105a1f3441b884d222214640f8429584e239e45e48e691cda064414a8e8b051e06d441687cd106e17d45e48e6d032239a40e682711cf20a54745828f036a20b43e6883710561f2447388611ce60bf40f4855904fa39fc74d81f10fbe0b3428985c521b23a5a14ac1cd1cf239cc86a8271179239a47368e7f04fa3a6c14a8e970b921d5448e8916852b35140ca81cd03d2156414a85770ba219ec0d286190fda186c3e887850ed11fb626987490f0e14ec32e8325048a10023c2c1e90aee1e143d5865d048a426486147d1834a07340f482950cf615642e88619179215dc1388e691cda06544de853b048a09dc35a8e490ed2023c02890d30f0a20bc17a865d0fa205741f387ed01810a560d28271039a07a42ac8e79221a2f247348e6d032239cc6a08e990b9e0a5448b87c9107e095486b906b035209f47268e9b21e243f405a8bc707b611c248bc191105620d40db8517800a07ca14ac1cd21aa39ca138c1a5035239fc28a8bc91cda06440f881cd1cf2245c0f485591cd215cc74c85170a2a14445e48e6d032220dc3e6882d036600141388e7704fa393414a8e9a923b1f2443082d2922f2f2473c85151cd215cc74c828f1d1639b40c889170f9220d40f9808f1239245e73c8d431cfd0a560e68e7305fe2f247368191052a07c472088350f9221844738917059a444c880510d9cf239fc88688350f92350e4308d42a227174487e90d90d95350e0e68d431ce544360438bc91cda442e0c881ee84e32f247348e6d0322145428b81f3106e20e43e687d11cf220b4427828d04e206ca884c945124944063aa8e96a1af444c72c47c78f8e002a5e4c1cd1ce639e45e490d585fe39fa5e4cbc91d1644040e68e7321ae063c5e48e8b1cf20734739823b0472392487b882b0f9220fc12a910b20d52f2673c91150f9220ac5e491051cd12f268848bc9034a43540e88e95039a445c73950d583762eaa5e4c1d11d2a442416a81a51cf20734739828b1cee09f473f8e9b0e3a08d486a910d1d2e19b43aa8bc917fe30043d58310a1ab39040e690d51ce5445e11b86671d3144260e68e7321ae44543e4882b221239e40e685d70bba3a6434d81d11cd2063c14785730369445688a81cd1ce6435e04a809b21ad) (ReplayFast.packedGroup 6 0xc9c1db434f86460d3a1a8c32306a11006279840086e30c941b841ff833207fa201c4f308050ffe27983fe880b13cc202440789e6101a3c8c4f50f211e2627a87888f1b13d43c6427b833609ea0bac4f702e941c627b907082df13dc0b7417189ee05c20b9c4f702e51e2e27a878a8f1f13d43c751d1894a4742171c17b05c546ce3a391b2a3330b948cc45f5833217d286ec19921b942462529090a44f0d0c1ef5225807e0f7a2d7c74f0e9a190c2d791210ab1488e05080eaa4430474176817789ee05da237c4a108ae11ba90fc2770a7548761b3849aa4370cac1c25055884a17b482a521982c6130c1f7446f8dca11ba27dc4e9025e450427d5217901e41ca90ac3ad07c1203e40788daa36b1e9c36f91b50ed2482c8fa5213a2fa1c8248bc10505491b9e38889168dab1b9c36a911ca423482c906876aa41f1b5c88e520d8bee45e2905c6030dd21dba904c4f306ca126a903c6b90e6948160358388a40701ac900c32907314746278843f0a15225e8e88896917722ec4a0514f89e2453a73bc35921460e1473b88a0a3ff045409d51fd8e0e1ccc39b86d30b5d2266486847711320e1a27fc4e909fd47ee09781f30e4947e621a83dca3ef13bc0818164921713d443b887912562434494890b0e4a19dc37886230f114426404812e8b0b161418248a7a212229a8fac74b0e9214ea8f9c4d70ed947c64958896a3df1e543a3911ea3db1d1c17991bc8a1b13c43d6850ca3d71c944928943928a13b44a18778a23f13d488f484f9246213a8f4c70b0dbe1cca8f3c70b0e6d479636f8558a3c7117424d51e18df21c928ecc4f723b1477e2f1876aa3bb128c8e6419d89ee0bc40ce51db81420f228ecc2f302e1119e2298466a31f13bc8c751d78ba245e28eac359070d474e33c892923a324ac4844813902625144928724a36312848d851cf8e0e1cca3ebc00b119a1f5a8a2c4ef228947363759132a397040c096506f89de0b74837513986ca44e28e4d0b1101546ee392862d237624b245dc8d9117521fe07587f990fe1fe23f9c8090fe5471e4a288a6a38b1eb48b851bd89ea46f28e1c80910ed46c622b91b088d7115c23541f188ae07c28e0c8db10fa0c1a8dfc2d9060146f63ca864b0f1946ee33b91b9921a242a8dbc48709321cca8dac7090b461cba8d9c4f50f261c1c3c551b18dba11ba3e8c7d1027546be4398304a35b10ec6ae49398db214ea354c4ef0d510ace1598938a10f13b484351aba3121c82861c4ed218546a62ca8386a34f125c24a82b4a34b1ebc8d1c261062146861d684d8a33f0e8c26c519d8c961f128b3c4e909be1cf48b3519b8ac609fa159c93b124d0ac61588499056545568aa871ea10f421c0b251998e2645b28cbc115094604e28b6c4f50f3245b28cac4530d8611a28c9c5ed1e954646254882aa31f0594310c621060946363308756a31742ac0a951898b42249a475c4e909be23aa872c45721c9461e0758251230b0ba4187518388a60cac2324855928a21528c0c9270e4145fe3289178a2fb43cc492517b86b222fe4a288bf08f945e638687110a7545de8868304a2eb131486a517388ae128c237517189e21114252850890fb21fc43e516f929622b648688ac9ca301d4728516d8e8e1e2a8b5c075025d45a63758768a27713bc16e913aa2cf1de487b84fe81e30a7c15280f104e545963d8850ca2c71e5c28651618b2a1c928abc4f102fa455a171c14705c5457e21584faa2bb10b48adc075000d456604b8026a2af04741769070a2ab11dc1c351538e161cca8a8c73d21a9453e2218508a29b11e4095514b80ea04aa7a8c32b1ea144ee39e913b20dd452621684fca28f25144a190d8a28b13fc08188db02ca207643f881ca2870a8442bc92b10ad450646988099256202289fc5ed20c144f638487050a7539064a28e40a27704f486a46a98d52059246bc87310f6251446c881311ae059425b84fea1670b6485990d88b0b16144a151398c920ffa89bc4f505d605c426b878aa233446440951358e9e1d3429d513388ae11ba235c33f08d544c679682ff1e4544be22b846aa25b236446b5089a11204b2895c4f505e6192c3c7512986d2126a41ac4f505e61e2a2d7c5af1069449e0508158a24b162c39b51238ca2195c29d51218da61b8c29d511f8c961e2288ec63d0c8614ea88dc4af0271445e2769116a23325144674e4189da3902171c4f705c604740b8511789fe233c4a28e419026250c7205115895e20aa889c18502a939262298e4890b721fc42d5111a0e6443e180910d91ae236443d480d89e206144064e4d895616ec39b48b59c9a22d2882c10f2203044c01347b789e2129c3db50fd8e7a41cc86a90f7919e43ce4a28942a1e318243b550d989da1c0416c8778a1af233c83950d589da1c0416e87788f6f061c3db50c38ef242ce4a1894510e60c02852c70105b239a2835c4f110193a6e278850c9d330d941cf4e95927624e23dbc7b70a1939e645a8e779276225245bc92b116d39ce22984691cdb42a48394e6989da1cf428b87791cc724e4726c93b128d3926234812d116a24ec4034e4182ca11ec3bc480d894e20326a1c1110271245e2bb878891d71d6c27f884ba14a24e241ac70709ea168c29d874f0c7a1e22415c1150271208e05f80e88dc3115c37085d90a751b6e36786db0a75206e46c881a901b))) (q (ReplayFast.packedGroup 6 0xbb40b8533186b202fc99792c2a48b196c922532fa3e20e1a8a6c389070e118c8a6532d8bda4cae1e4932989821d5a94ac4ab092e12641ce92950e694c9e43387d2a21344249615325870a47c496152bb8d7211c4194838925760e12991c479025d4c8626983e2a63f070c38a8588a63b097c2f18698a63700fc04253198e260bc43c85317835202d2423c7d7108d20d63a38834a62b016404253138e7a4bf637a92fca623040c987c0bf11fd4c364a4810511214c2e22f832b253e413a984c78b0f120b54311816907e24c1e4568818a25301848945305a3ea1362981c73d0eed07c624f81f0a60311ec39052ff8b82156297ec62d0eed4bee05b80e4a5f3125439b52f78352021297ac60921e2482c979c4d307c20f740218352a5e30ebc29d52ef85da490a976c70f04ee1ada975c4c10eed4ba62628778a5cf025c05a525982b2080409f811f038249640345175a19a43cc837d17520dd4b9624e91cca5c71e5c3a392e18e260bbc3c552df893a142296ec53b0c7f0ecc31f83fea5b717cc96cc8dd11d14b5e94f904aa5ab1cf4969c6f50eed4b4686a917d20f54b3e95381f323c14b362628756a5971f8c4a752c980760f7a963c555210614a437752c58cb6100a73cc3891cf21192933c0270233046493343b181560ec2961c817115623fa960d2a703e641ea900c453020613bc37c907b124a249c45f85a106ae480423252bf8bd61d5a949c2dd2526435295ec86305954aee23c871d025d4ae68bc8788a56f00ec05a801701094ad62ca8389070e11e423b812b08c61c7a959c6f50ef14ac635c9132a3c30b048f052af86ca1002956c49f23994aae1959286a553090c0f152958d724a521d8c3b107bd4a9e08282c1025d4a9637a9166a5470d641f752a18b1244d2903c8c111d124ee255893b073e0ca424a920708c94a7e01f834ea53b1b0c94dc59522a94a662ad8734a52f1594143529586521192481c11f12054a4e4a6881b02d14a4625387b30a114a3e25387a90a114a36876855d0ac21db2945d0cd119e13fa944c64d08054a1e26d86c3250b41cc854d0a908c94a0e4679281a19a058a93fc8a5117149f623385a124f7234427e47e18fc2243a8d4c359235149e608b8026a4ef1bd493ac73d0ef149ce2f68674a4e30bcc8d9526f89561704739839ca4db17b41958f54a4d701ac1c252698b161cd2933c27501e949962b08350a4c746242325261875a0ffa8c0c6c309c611a472485a108f6460292fc4a70a150dde37c84530d86138c83d8925124e22fc2d0837708c949761d283eea4b7130c1f75259816e058a92bc1430f9d495626d86c324a713f48548468a4a3045c07a524f88e21a94143524d8e8e1e32925c7d71185023604681cd05014926392837986f222fa923c55706a149160dd824ea48706ec15c46cd83821b32919d2330e3d49062f68672a4631ae483d51fd918e47f491883290d7211c291fc1bb03d148f63e387faa4771b0c83d5239825e202491752378e8e1e2a91ac73104e548ce23b8382a4631654393522f91a609ca916d0cd2433233c13951fda3e2231c2ca838308ee1c928dfc7470f111b5636a8788a2930e941f651398b1607aa739c4950e692f1e16a9166928b06ec158493b8b820e6a49ac557069924ce0d581a921d924ae1b2839692531ae43ab4923807e11b248ac11f1227017c24d49118d7244ba486c6b90bc61d5a481c119004d1b868e3889e8da31b4437048ff89d6486247cc4af23f9235e27488d6829f13dc0a748f189b639ca476c2bf237d238e21d913891bf13a48a441a18aa20682364c53f0d9123660c78bc68743064c1d04501894604ea0b3c4ef02cd06ce0c781b284e713a428041f7832609ca0dbc18f036d06460c881f686730c7419c433b863a0cea19ec31d0679067e0c6819e87df13ac1f7446988a611a2232c45308c91de6276877882d713bc0b5416389de058a0b4c4ef02d11dee276877a8eef13b43bb477f89da1dfa1fac4eb07e90fce27583f287db13ac1f643f189d60fc2447c8d9111d1fde46c87f69137236444d47cf92461f3a3ffc9230ffd217e491885e918324d446047cb926a1f2a441c9351105218e49a88628ffb24d43fe4821926a208246ec93511e1229648688a48feb24343fa489192562242463c92b1251231649d88c4913b24ec44e48a192762282438c945118d131e4a284c68fb721c43ed48cd90e2240a465c87111d9222e438888a86c723341b14145919a05123f7c8cd0fdd200647f88008a3724cc28d47c792661f1a464c93311f121ae499886a8d57245435548c792221aaa462c9130d55146e46e851a9187238c28d48c191be146a263c8c9098d227646584c688fb231c23e4891918611f2447c8c508f92236460847c875722741d54363911e0d8a408c88d06c51f6e4488362828b20440a2400b8fb6002a3e9c7d300151f3e3e7800a8373063c0dc515f89d2457a915c10b02cb13bc0b244fd89d213f2235c49f08d548a60a38179022205c23bec4ed0ef941ee37c907aa0f313bc83c46e789ea1b9a8f3c4af23cd46f63a391bca32306148c8426d88ae09b28b1c4f522c545962789164906f064441b508589ee4212850c4f321410d36191834c86a70c8c1a946b788b61ada07ac45d01e9143e278850e8a1713c4285450989e21422238c45708e111b622b846c876f) (q (ReplayFast.packedGroup 6 0x10249f693e9016e02fc5ee8be7a1322f9a4efc65f0e7a454416e913b2526251c26180b7017e22845f390990c3a2f7421485ed079203547ea41d197660dcc8398431119e234446d90cd238e1fe40e889df27c63fb416093d71f4a1e7c7e053e386e6138c2d08469024e04a407b8465006e0c7474a88a117660c349eb83af27c626b49f48ba327ca4fc6072816301424fbe09f8158a7cb02dc05f909917494f8e27185a108d2049c07b8465006e0c7474a88a106e60b049eec9db27d22f849ee93ec92770e741cb807b01024f8a1d7c4e308d203dc232803706520c7432f8bb30f3e17044f1893b00f602041d7839727ca2f949f4c5ed0ebe1d5c26284c102c60f24165808901764c9a49dc5c1127607ac1ce81a906d20d949f2844c93bf41cc46988c717660c2c186865f27d21eec4ef8fed24763f060bd8b3e93bf138c83988d10b42119419488d31012231c46791c7219a10c4081812f00d6277c5d687270e42162c23b839d26220d945d249dfa0e6234c4048103025e01ac27188d10b4211a42328037065223548dc88c7119e471c866843106e648ec4f089dd1fde0e641ce858b0b5a16e489a8fc10dde1a8c35687910c4619cc2f685eb13be2f827e0cfc101ae4fb60b193eb898a4f529f4d07311a6202446791c7219a23442188bb306e61e7c2e08e6727ae3e927f6c17b165d3e960bd8b429ccf138c2d0846506520dcc08193d7025e01ac1ce83af86ae0d949888bee83a341cc46790f309d2114c5d986b90d861afc3638fed03a22eb44d689b1058e1e7c2e0817b10ba2ec439a8b2f0e7a1bc408188bf0eee15c431288c083a31b1c35f86c30d7241cc46d87f911a6202446885a1119e471c8668431061604141d7817b167e3fbc7d2858b27a204ac231828703ba0744046838d1d120a3c73353d1886241cc46790cd238e3fbc46a91b911a2168445084e300d601bc094846706520e644ef8be10bda4f4433c49df93be276c1b983b908660ce45f5884d017e4c441ae81631186130c31383f09f4b041436186b909c6197c937812b08c60a1c0d481ab27ce0e741cb807b039e4f8c30e8fa517c14f8e4ee89e1086608049f18beaa7cf27744f090ed26ce0e7c03d8201014203949eec0b7017e42645f5536787ae10cc0ac93dd17d549be035812926cd3fbe1ab836526222faa1d7c1050d7241cc46d87f911a6202446885a1119e433418584e30f3e3fbc0958463050e06a40d583af207305ec59843af8b821cd43848705092a1244245843109c6197c87e89e513ce14ec1d7926f072e01ec0e793e50c3a2f947d2c5ed20720a3c7d253e593ce2794219820117de4f8e05093df817e03921d7c9e713ca170487683af27be24ec03d90ab0402176405083ff01ca4f8605f8beea7bf0f5c219815917de4f7609f9359817e058a7f7c06b02524d649374fed8d8e1afc36186b920e623548dc88d31012233c866843109d20c2c18684530cbe4f743dd89e113ba2eb427a817b020a2cfc096812f08c60a1c0d593df0b1616b40e891351fda1d5433c867301ae188c0b18791049204fc24591790bc213627f6cfed071a3fba9efc8d31012041414381ab035204bc03588cf238e43349ed847726222fac1b2839d073e10cc87653dd91a6202446790f3061a0dcc3cf85c10e6a1bc49ed8bb1135a26c439e877702f618b43128629165e2304081812f117e01b440853db91a620244678855020a04bc035828303d209ac0d882a2a7b3097418851a783d60e7413e91a6a7af1cf49eace950b42138c23284690eb61d5c01b82cb0bda17ac43288850671402e2c5909f0cbe0c343dd830b03d60ad40d5827d04ee14ec89a8fc10f2219b42e8900aa7a70b8418853d181ba035c9af83c8a79f3f6c2318efea79b16f42ac46558caa193c29d53cb8aba0d429e4c37109354f1e49e8756a78b02fc951527f88ca49fc1e5518988ca462438f53c3911e24ba9e0c89112914dae9b58162a77f0db40669094a77b238443253bb8ac20d329dcc79d239d4ede40e8930a76b42ac01393b38156054a9d8d12d09fd4ebe9a08158a75b0d941ff53ab80ee044c09b53a989820f229d3c8c723e248ca9d2c8a11d2a4ca62f693290785483603b811326e5180e301920ca7470e9426353a180860d3a9cfc49902714e7626a83e0a73715841a95399895e4e5e2de8736a4fb136c20f832b24f94e561a9855d07c14e4e0bb939181860324013538fa3e605529c6c0b7271710dc1d69288a71342ac0aa538786b24c3a847c437211d4e163438790a7071e6c3838736a703446427e537f8f261d1c9bec7070f114dee241849702754de63809274a6ef16dc29d529da3e2231c94e5375875a101a9b9c4af02754dc613f936fa17a0a1a9b3d36708cd4db645688d4a6d711e41f75369881a45229b3c32907394d9632d83fea6c718b49b0c3f307e211e49afc4c302c54d762e0839ea6b70d9422653598652119a9abc2d50f154a5694a90ac8ca3195c32886daa6ab01740f15353865224429a8c8e7119218ca9a7c495080d4d363a3879525c14ad603a92b4a6970bc40b8534989a61db29a3d1ab08d14d163eb858d11854d0e3118776a683010c1a848bb88ca22ec3ab533f8142054a99ed13308da1bb41a886a5124607aa99dc80925854ce68f88388a66f12640b852af88764aba99ac445094a142a999c147023a) (ReplayFast.packedGroup 6 0x2f724acc1d109560dcc4ac89c915aa2b7456f8adb20e61b0c39e8fd4939307444ac84ab17822eec83488d3118e234474a88cf21e62ecc0bd84db13c6197c25587bb17861b0c4e44fd5a7aa23424f1cb411f4a1b0c4e749cb93962eb24accbb302f612ac243848506e6256456a8add156a2b6c7ea895b12ae278c56549599766121c24289591fab0b949214959976612ac4ac8ba717e641a446988c7136341ec35c8fd492b32ecc0bd84ab20e6234c4638bb3178225645a0923b1fd9256683988d3118e256491d8bc292b3040c218907311a23a5445088cf219a136c1b98baf135a26c4361928724aa4fac01b80f702c64fa49f28ba283a307445de488b90b2215c40d85f5929241ba0e8cbb303a225645668bb3111617d45dd49d18dea1c822fac9d120d223442d0845309b611a423280f901ee0c742fa817b0dbe2f0459891a7a0d2234c46388db0ff2233c21884e906e62f1408190cd0dea26d48d3495d8376078a2fac95d178241a422988cf21e605ec2fa8b3091172ecc4e88bbb17661ae44ae8bc11116114c83488cf21e61ae42fac5f51fdf1da439d8fef178917d608190f3219a13a4186830b178a1bd445f89bb136e0d5c0dd82b104ea09dc14381a90356475c2fa876d0e7647d43bb85ad0e2a188c2c451d7840201ec92c45f58bea091c12480910ba2072a827c1ab03c53ad62d685b90a7527460bd84e906e610c483488cf11a2234c46d90cd21e6168446387f913aa114c26d89d108d2119407c80f7063a413c75a89ad1fda2ec408186df175a1bd48d3c8bf0e3e1c848a9c58d02524fc405c80bf01761f6e3ed800a9d6b1b7c75a504fa0d2234c46388cf12ba2e7c75ad07b139527565fb8ba720de2ce24e8c43120d21ae44ae88d31012231c46789d10ed2135c5cf84530d7213a408289cb05821be48f092a7200222fc2c5806b06ae0e74143815907ae24ca4e8d0690d7225744e6c30d173e1ae44678eb5139743cc8668c0720de3f024aec7ab25fd25664ac89d513a2469a4acc9cb12b225748d349cba2a6413c4e689cb234d413e3cc907311a6231c82791cfa3322f0483d89af1366469e174916da0b61d1c3cc876b0ab645b48eb878ca2a71ae482dc7990e8e1da2805c73120f507460e88bbaa00b1e7c8e74fef8dea271c3bc41d183a22f0a7eac25d1d6b234c46385eb85821be42f2d1e10b164f6a0e8c1d115990eae74a82e50e260c443c582510e76135c0ac8757113a02842f685eb0bca039c19c80b9017e22141d54be78cb6093a4f1c10b20e6234c46388cf219a234427484530d864a1c37c93ed0e3e22fc05f80bb0a86163440893d50e7e1d0446041d183a22ef24efc5b906820e5a4eec2e127b1276e00783ae927702dc05f8be6875f02ac10041d183a22ecc1d7893b1392222a4e7c73d0dea1d5c38f86610eed272683988d1119e43341b98bb327d647dc4e3c2d527b124ee35c86c31276454c7e0493b8d8e1afc36186b920e6236c3fc88d31012233c8e390cd0862197c08189df12750ebe1d7888ba0722eca1d7cbb306160c3483988db0ff2234474a85a11142233c866843103a2138c1b9865f02060ebc3dd8713139e1194234831d006e03dc4ed812927d6058c05b80bf138a277484c8beb138e272444581bb0b5a16e41588247049e09dc2ee853a938b17b49f48757138a1cec4f0c65b0f21277605b80bf248a2f6a445d3f1016e02fc44590991389222e1dc831d05120dcc05b80b90176002c3e387d711161f9c41881bb0672029c0d981e30562091c2f585911d6a09f42fa905a93b7138c83988d10b422ecc185865f0f76273c23480f708ca00dc194831d0e26040c46988c71d2a228446791c7219a10c490b806b13c6162c2d685b90e4e27844ee89db1fde44d49f483990f222f84219862317d6399e05f935f07e1278e32f87bb0e260c2c18691a7200a0e7424b832506ce402a4e7c6c317810ebe081907311b61fe44688e950b42228446791c7219a10c42718373139e11a49eb89e302520eba4f1cbb30f3e41cc4698809119e471c86688d10862170473349cf8d7224820e8c4e317660dcc0e889e3139e274c5d4817b020a2cec93792cb1faa2fe2965cbb302f62cec93783731fea1c1c5fe915127ae251a937c6b90d864bfc5fc5201a59604ba4f1c1d117660dcc83988d111a6231c4f18fed24763f044ef93d71f4a413e3838ff58b821cda4f1d07311a23a542d088a1119e433421881d109c60dcc08189e31fea1194234831d006e03dc82789ad27d22e8c9f293eca09f138c83988d10b4211a407b8465006e0c7408188d3118e3a5445088cf219a10c41b9923b27b93fd6081907311b61fe44698809119e471c86684310cbe1ae436186bf0d8e24ee7f78ff5240204ac2318287035206ac49d861d17c224cc2f6904e927724ec0ee8e9d26ce3a4a49dd3e7127548062189073119e43348e38fef020623442d084e324de162c9e84ff58d7241cc4698809025a40047fa84630eaa0a1c7fd900d035206ac1ea90ec93c7277c271907311a2168423480f708ca00dc18e8373119e43349eb81031d2a228421893ed016e02fc2e087370e0e278c5f793e921322f924efc6b925fd0746271837317660c3418581d1139e274c5d4817b020a2cec4ef8bfd0f3e2fe43618fd585824b04724907b00d601bc07b8925124e480486688a11d2a)))) (q (q (ReplayFast.packedGroup 6 0x49be3618720a4b312ac2dd83968b5f1c1c3c585af0f1d49165689091159d48fe311878ca41f097491f51d7910621728d3c09b004d454e31183ad20df033c203503984ba4f6a802c5ed0791220628d888083a32ecc0c381d09fdf10f4326869e9fdb02fc1ac93248e471c4c4c146818c961e320e8c1d117661a043914bcf979e1dba340c681177e3f5617091a48d031a045de8bbb02f6454c5984fc18d72231c83d4bf9a0e62f5e8ba88ce97a310dc2014bcf8d1a15625d4d20f0f111a0617486809397180c88e87888d031e643a3876b0f1a272c3408310967700fc87649cb93ae27648b6497f80d60e6a391c1d112fe1c8c5668bbd176605ec5988bbb1786136c229810309d241cc46788d111a63a544638bc10d864a1c5e286f50a2e22fc38f82cb0a8615ac1ba89c58b360a54432472392fe2ecc0e8872317661c4c1728bbf0f46260e325878e8e472b340bd872316762ce45a08fc113023fb2391c4ef0206260c4e28bf117f62ea45e88bf908a6138c16086f900ea1b0c0978805100e07bc45f85a1125e11941ba8722938b260c08189c517ea2fcc5e78ba709be272a4e2c10309b627145eb8baf180a272e2168075058213ea4e2c9cb1fa9260e5de8bbb138a2f0c3d18fd50812106c13485bf13061a7a7eacad511a6231c5e0923b173d300616a8310938b30045d58bff130348ec398907292ff2b345d981d112fe26044e28bbf17ef1ed44eac26127a5272646d87f901d127165d9817b166227245de8bb302f6136c81c89d511bd26065d981d1130227124e9c7b51c99260638589810f6a2efa4e2cbb302f62cc44bf89c513932fd45f88ba717ee1c0416e9166938b25fc5de84ab03a22ecc26d89c50f6a16ec4e484091c9a156424a86b9072e0ca494249c98b762ecc3da84db09562b547268559119e234446d84950d72168474a87f908ca0ca41ce839700d610ec22089d3175e2ec45d28ba30e7a02fc3ab83c101c927166018c0121fa2eaa4c1c649177125fe5d9879f0e0e05ec0e889c513922cec59c897f13062ccc59e84db11be234413485bd0b42156435c86d30dc6119488e832b0f121a7c34c8b351f4b135c1ec8158939327245dd4ad589b613f24e4c9cb1391278e32483fe93972ed42168bbc93932ecc3cf8707176a2ef483988cf219a471c7f749c58f3e1c1c4c0ce4d177d256688c907283a32ecc0c381d117790d6e2d591f483a32b340e8835b177641a4469880923e2231c5da8fd517810d6e5d981d106b625643d589dc92b32b344e2817b12b226044e49068930341cc46788d3219a43cc4e588c723e220247ea89811665256682d86b912b22fcc5e78ba700ea4b024acc95920e527160bd897d13c62cc24c0cba120de2f624bec2e9236512c62db855886b70d6c5de43ab8d864b021adcacd17660eac1ad8487090a27121adcbbb176605ec0e883ab09621214274845309b641cc46788d111a643cc74a91f110124014218903900ea469c5a0897d13023fb47d281050e7a1c0490b88bf22ce1ddc1ad828b0c4a2b5435f86c7229a146c3308861239f0b2c3ae51a7976607441d58485096240148a9c9d520e540e65998ba117ae43f45ec5005a0e6236c3fc879f08622ed403a82e90f160c4426b8251244605627f7c103270e2ee45fec2e90cb61e3a5e6c7370f161e3c37189c18aee44d2327c49902ed0eae3278acd17762ecc0e88bfd02f641cc46988c723e220247ea8bd716662ecc83988d3118e47c44048fd511a23a5446790f309b61b0c4e78bd905ca10c492a9287006e270446d87f9219a114c274810327d6058c1d580b7017e0c349228bcc9fab10c495a4bfd97fa2f3c5d38e4980ea16549674bfda0e6234c46391f1101210c45fe92b517ad2ff621888c724762e8403a929c8c9f07443278acc95af071401349cd8f161e3c80287370e9e1d344d6c5770aaa14ea327c64f15ae2eec5d9817b09b641cc46888d30b4247c44048431139a25fc4c18fc116661c2c03a89ad08ca0cac59a82e117fa1b345ee4bfd83760974158831104fa1ca40f14bdd85060a1c13a81a9075f0ebc01349cd978241cc46888d31012040c21891f11d2a136c144870b178a2ed44e68bc295af2ecc4f1903895ab114c74a85a108ca1d6c4628331277a0b2a4f1d06913ab233c5cf89d3a1e643348378bc4939b1cf403a9217135a1d6c165886510be0b1a4d6c6b924d24532327cbb3178205ec2189069119e234c86691c723e21c1c3cf87330e6e162c2aa89ad12fe260c5998075070e16ac1ac9121226a2cdc3278788935b040c2aa87070f3e2ed44dd89b7270e1b4c5dc86550b5624ee89a878883a32ecc0e8893b177a2b342558bc1135a2eea4e4c8cf21e643340bd895913a926b60bd84ab06e626b4598919920e623442d088cf09b6114c243848513921ae4234846501f203dc18e91a6939346648798fef0616490a4d6c17b166210c4839895911b61fe446988c711a2168446790cd09b6114c2748103139211a4232907b01f203dc18e89ad17621bd4390871f22a622424e4d07312b2233c87986b9139a3fba4acc8d3118e416c35c91ce927707442558487090a2ecc4ac8ad717e22fec5fc817b167624ec5d489c585c2490a49dc1030d86138c4e98373058241ec9608e49124a249c03780f727d643344508e9527da44ec8fb80bf127603645fe82d5138a) (q (ReplayFast.packedGroup 6 0x36a241dc83b1b5636b612b8dac9b57188c27984f704a236a612682491273024403180d0907736ac49c883b1b5924e61138db50ae636a241dcdab0b9e419447a883f1076219c6d884f509e224e412a82cd0cbe1d4c3e08dc29adb15cc0db4845834a0b4c6d58d511b7636f41088d6d0166364417b8dad1b620a1c2ad94c11b660c4487c876510c2219c47a88450f9a09546df865f296d53061858dc2a1b7180429d4d6d834a35446de8211015202cc6d684f309e213dc0f181eb037a03446b68d910316020c22480db1b71370604880d09b77178c12b82169b6b089c117822d1b5236fc6b68dafa1a60fa61df883685a706946a8820b040636c46de8dad03f60fa4169893985fe36ba169c20b1b7a36ec29f82031b5a19b40fd84f309e209544218841052a200c46e82d3127236fc34d85c70ad217cc2cd83b91a6f0dcc2244939847a08dc6b68da90afb0144288c56d036d0b4e6de866d04aa210c14a853f1b6214442cc87191b8619b412a884110c613d427887bb0ea60b4a288c4f309ea159c2b4865d1b7d0fa60cc8d371b5208dc11982350afa36fc6d98d6d0b8e198c17d82551b8620fc42088c910c6144431a83e91b721a4c16684f509e21d4c3aa87bb0e523702288c2551082237427a84f10a22530486d83b90ea61d546e085550e521eec3498db9077a36d41918043127243b269bd4d31a6e35b2a69c09509e613dc11c823d1b6636fc17d86630ae609544218803036e01240684d3789e613c406b80db1a6e36e41ca844f0d26370aa68c0912995533e20d8272a23344640b44d7181ae35c2a66c8cb1065532e02c80d0853f12a474d429d853e11ec14e54c9805a418aa63c5690a8a513ca62c03120c5530e1c786a4a983144428a85f2a97f060c0ad54bd817e106c9168166a9770d6420983eea97312a40c48138a96f174430b54b589421b7489746458c8a0dac1ff4605875a10dc302834707b952ce1c98557007e0d4aa58c18526694f7e20893de8e5f154c2ad872ea95f104c27e47df8a7e1f7aa56c47909fa44640b254a7816605629d3c595274d0fb620c862d21ee1ddc23b84fd26da0fb2a4cc5b70e69523601f855707260d42104c5d70abe082430d54658dea51928b6c7992942529c3cc949922da52342988523292e186aa55c7470f3245a2a53c615294d51c6a388272a95346e446a5471a8e22352a53d499137645b2a4cd499136d52962ae85610edd49ee20f927aa94727ac4f79178a9431d1c3b5549f83561ba4140549d95421654537549b87b21132a4cc799292f098c18854958ff2236aa49c4350a1152460c49164a91f0354070938102c552363cc87470d014fd69fa8724a91701f4a44c077004d521e12e8316a90b127474d54118ee24fcca085483884e10c458853d787e2046e25984fc822f16fc9eb40c5892e045c08d80c50801520626e842509f9032e06580c5818a009aa3fc42d00ea09cc8a092a6a8fb234c833547ba40e166aa3cc197032a07929f3c04508d948f608586f905ba4f9c5ebcbd709fd012e01591f702d212fc0a181410096224407f831f247951de8bc853b0cae1e22301c76b0c061da2a3ac40904e54ac646392b0a46b10ac91a9160a8e7063c0c982a2a8e346e433a5403a8062342a37c4df09f951b640c88ad102e13bca3651c98b2a01d409791c9071151b605f8359112212ec1f752b1a56241ea9a9c4e526a551ae26083eca6a71cf42f6849d053210241d29313128e228474a83c326a61d5aa34d07f0ed5519e39e94658e4245f43bb54638e8e1362a30c3b5004d517e2ea83b6a8bb03d4013545b808611b236ac14702ad180e3a386030da943fe0ff90dd21fd51668bc878ea8af0284802c429200945fe3c5917f0f19504e2169412a8ab10ec324869e809f12ec1d283a7117e230c027836291030f241e583a711020ceaa29cfe101ba3b3aa28d063289f166ca26c8cb105149ee19584db2146228493d544b890e125c1ce495992b248aaa24c5610739511e2188afaa88b1ebc87854438e02459aa20c701054150fe0bd943ca4a302b4013414d829a4942a1ec14702a91f263e484fea87718543b543f987f21132a1cc40d286f0e941f854358c161daaa19c4d30f1949e608d9278a26f1e9474d8485090e44da9e1d3c30e4950c6311878882eb0b9c0ba517b89d645ea8d5c6c3235550be3258698a85b1b0c7b9542b8b2a3d9aa14c32b235746ac23254278a5e186aa12c149076e1362a11c62328430ba43c7527f89c20cac93f431585d20c52844c10b211248aaa0fc1ff047a50763a78790a837182c10e54198c16085aa0bc103211247daa0ac4490d3d504e03a84faa8231c04574540f896a13faa06c77d21ef43dc27e540b89c211a2a04c57b0af2126aa02d4050801501e26d8468a80b09141ff540391420f22a00c43307bd4ffe304860b01694ad695a84fca7fb041409653fb8656119a9fcc73d24261de29fbc72127eb1cc427e53f38dea1be457653eb8dea1be462553e9887a143a9f3c4b7096a421a9f2c2630439216e42d894ea68f1b0c2719346a7c7110c28753dd894a3a6a8a1c701228625229ebc36508760e7a9eac43109f94f4616b810b11ae0c029b3c34504d94d7e20284830a112cee59d8396a64b23dc2f952f3a38a110c30492f321e14bfe304908ea5971c2c4e952b59286233a942d11915a9) (ReplayFast.packedGroup 6 0x153e70282ff1bed123e27a84f10eca1f021f5cd9d1b320bfc6cd42d38e7a445a166c2dd16a9021e0268d6c80531cd43df400985a606941668251001200a4016828d103e208448d88f51082123c043821d1aca36a41f58d62810f069416982cd001200a4016828d103e246c47a88211082123c1058095010d06e602681b88a7b132427a84f10f821f0c36f876c810f13cc27b80d7010e034411e8235047201246ea8e1f03660a3c70140879afe35dc043825505fe35d2247c251031a085c10a848f0a7a160c6d4854f01ae35ec8628d6e8a9f038c122854f0cbe19fc12a8e1b05f6382a2a7c4f709e6024406880490ba213d4278865d0ace06dc2a78dce8b07375402681b70a2a419229ec4f309ee24e429e80d71afd14f627984f50ba2160c32e867f01ae038c6bc448f9bca36a46f190c51b8a090c6b8402980120b3412882d3034a00a410b8215091e37946a585131afe1e146ea81d71c7215140cf853d103d144e27984f729a1123e27984f71b52123c6f18d470a2653446bd45139b521e146e88513107e14f647a85c4891f15140cf881f104223d4420848f1a7234ec29e85c51a6514f6278853d0cbe19c4003854f87b20fe229ec25505f6091469e448f8a8a067c410884109e613dc289854f29a215140cf88211082123c29e82548a9f13cc27883d90cfe113229ec6711bc235e43c28dce8a27174427984f50486160c32e865f0cfe123c12a402980120b4c014820b1aca36a46b18545033e207c48d83eb87d608dc6a943eb8ada06dc028823d1a9900a600482cd05a614f4410884109e613c401482550cbe14f440f891b010e352c71d866d0cde38e47178395089d021e32f84f309ea177411b865d047a159c2bb80870cda35f441d8dd2810f374441d8d7a80530e4c17b84f509ee00a429e82ff103e21146fd891b04720bd411d8d7f05120faa014ce110476381a004c2cd05a613cc27b854f0a26002410580950052021c12a868b01a208e402c8d3d05f634ea345c2d3059a153c2898009041600a404382550d160e4c043825510ce0bfc42240878cc6021c6a448679b9608cc703468b8d1620bc29e48459bf608cc6e4468b8c46094427a84f7036215cc3ba90eb049e35f4144866305ea0bdc12a453d851a067c01a854b1b1d123e2478d7701b6382a247c2ff1bfe036c6ba408789e613c432f86630cce021c22783951c6d0e4e17d82fd1bf100a610585130052021c12a80d701c635e470582fb0472386a043c6690cc638aa014c0950a2600a41b98d4f016600b4146881f123613cc27884f7089a197c12a80d7010e35dc068823500922112043c2fb05fe021c3498e00810f360411c8e22805302cc27984f10891002616982cd0a9e09440d282170052207c413891b11ea21340048087072613cc27b886701ae038c6bc809101a201240318d6d1b9d111e2e78190872701ac279848f09e212041cc839d07b21a2c2264087911a00e42a88513010e0dcc6a78392810f14f419c88890cd2111c1ec8086911314f427984f110ce021c20b842d1a0e1834677486789e613c41ec8448810f13cc27b80868a7b13cc27884f70772112404384f309e2109c208842319ad111e27984f109ee197c3348447010f37846a285cf106e06446bc808729950e4e3e68ddd1a72378c1ca8de10cd2095417f8dda801300a402183db0aba0d541a883730012353c1c94029851a00a40cf43938aba010c1ed83510726173c40f882511ea20040c880030a7a219a004c3731a9e0e4c2e7802d0012222414643939bc623141c94d4f8a8a199c2b4944f033d00261b9802d051a20944148801119600242a28d358cce34c62b4859a801300246f188c5871a038c6f0400988be00240718d8d071a362a446c7cd1bbd14f602183db06aa0d4422f8009072734e41c98de28013064400480fe805315142a8853d005200b401a8d8907b60d44433cd3507263632289c843107e437c47a828d033e000c01a85130a96363c10581911b05153e166825105a6069410e8d590a9e197c446884321be219c146488d918a09522a7cd590a9e067c4138821109a210444688c585fe355a446c4f309e209543348d61089e11341ea83730772357c01c83388a9f13d427885450a9e358c6b38d690e521d943dd4867806a353a166c48f0922124c24082cd10ce36c410182211ab5219e16682d31bda219c6ec8d85103e246c47a888d1bea09041228dc70f0a35ca446c5cf106e06446b98005047e35b46e34867859a37b46aa82d3041637cc2a5819f103e246c11c8233047635cc6e38df50eeb01446b644e780ba009a166c25705990fae02881b2859b36c41698d55041637cc2a5819f103e246c1668dc707d60a3c6f443eba1d606cc2b980511bea08f46b942cd9bd6082c6f98237046a37d46b981bb0b8e152c0cf882510ce207c698818d09e6139c27a84f71b6a2d9c4c88b5b168a1dd43b982d90c620fac166851b0eaa37a41458291118a22326dac0bf09e613d464782dd182136c616982571bb2361440f891b11ea1f346fa906522161454002808f036e35cc1218dc69b0b0a3401a8d849b5b099c3dd4d5191ea1f32422cd6d1b9520ee02881b685a706946a882d3108a20ec6df8dad1b52094410b4da98aee13cc27a85d10cf6197241dc83b04b236a46d994c11b2136ae40181b69b53188c27984f705aa))) (q (ReplayFast.packedGroup 6 0x24c4866887d29b1537608182c305b6535493b8949129a202440d90c383aa035c0b446a985b61aa426290c2a9b7040c161885910aa07bc40d887303aa53660b480d7060951de3cb87470ed61da42ff86110dae51da86ac1a5020a1be4463885720f60a8435c826b05094226082812d2112201426290f321a9535e2728103124a249c49790cd11423a540f7875703aa13149d480d302c53c9e79385071fb9526ea4d8f34a947528c7a153a9896a4ea2a6ac6f505b60c148c78873098a250aa69c5ed0eb1534616d94c7a56613148fb54c19e423f367e685071f89528e8188507204552767de85071f85526e80685071ff9524607387f128cf43348798167098a4acaa30c2c30e49513e0dd8257034a4ddc1ca895ca7c34f845a152378f2e48da159c2b30ead50962d385b32269507e32582ef049d500e12b81bb120607e412353b9815a056a9cfc14b0152055a9bbc1a503c14d2e192845909354bce00f845d28493f8e349868f1fc54a4e6c384a3250b4994899527f8442087c15c5273821e03d2931c47f091a04e292cc485273d494e0898068813f052c1da809ea487066c0cb82b6a45b135c0ab5223873e0e642ab90eca3f7361c25191330ac20d44a2d815aa3f3052c0a48135007638f28eac149033609ec29a90aaa377114c270889ca2bf1bd48dd51378c9a4eb2898c6f521fb18b43be916f286d43e627085950656498c39350c585de1c4c734c115248538f605a8e3b834a38e6143827f0d6209ea71bc0c7214138d64d289a7004d04de0898079026d38be0418134906b3a6c24288349c571bd416d8e689c4719346ae4e1f894a10e42854e1d8bda2cf270dc4e5065646aa709c6b91c153846241850a9c1712748994e078c5a103c33a4d3f8d4e34fc0db4e058e26528a701c6f528cd380604d941e9bff1eb49794dfb82164a4a47cc79b11f120fe170883e859b0b641664df989b6494a438c545033d115622a88708d5711543554811863e20421b1c31f06c5373e27a8dce9bef1cf486c4df5894e4ee2471c11d2695068627a88e2831b06340d04df3893a11b26f6c185053d37ae25494909bd3060489b4de78c5a51ac3bd4de58e7a0b6c88b4de3880a100c1b694609bc3051c0bc81549bbf457c21588d5237219e26eec2691bb71e8c1884dd9831252126ebc7110e1a44d488e878c9a8705e46a146e18dc20f0a6eac28704fe1ac43774dd3864611b26e8c3a52975373e22c8325095e1c1c24d4dcba2620be417d8f1e9b930ba48b64dc78dbe1dba6e2c7b50631370e272875709820f246dfc0a102b536f64a38dbb9d2a1d5a6dac323064e47e26d9c2d5061d36c624e912e9b530c8c6c34da78ea213626cfc6eb271d36763b48d9b89ae05526ccc4d70ed53656a4e8a9e9b270c8c19284ad0739364612c93d29b1f11ec0b24d8d84d20c626c5c42324fd35de27a8459064a1c4c6bb4d8989660fc26c3c4a308d936163a384f51b070c9c22c814709b1360626e840d074a500c56a4d7f8c161dba6bec323064a49626bdc4a108d935e62578459064a1c2c6bbc115093535d694281649ae7069413181ea9ae3295c1958a5e95372a1453c832b153535be161812c9ad706941404897882a475444b86789ad31e6c9be4d67a96e185c2e987889acb10a4939492b887624aa6b1d223040135862c58698979b16ac9bb475f894e1e743838bcd27711d663ac84b50ebd357e25491629aab2f145cf913b178535362c5895c9a9748b40b44d3d817e05a269dc4b5098a4512433c81d129e1dea41fc1bb10cd191e0c181d086ab010c2ae83548c83191c320853a8b0713cc278949a8a9f01ac075453d89e613c471a8e3d293635a2014c02900122eca248c18f2189123e0c7802d0a8a43141f5c82f20c50e4e0c5815483b751342cc402989ee13d417b839305ea13c40dd8583005208b412f83eb1b4e14f43e0883f03b635ac6c98d950f0a36421f5c2f709e2124c27b8481031604ec0ec828707d6375c6c08de70f0a370a1f5c48f0a7900a62c18493092213dc27a82f707260bd40dd82b709e212042a783eb031604ec69d824b1a7a352c4ae827d0051160e27b84f505ee0e4c17a8493092206ec15b82750336160c0048095044207fc1f585310b060bdc278849309ee12040c5813b007652226a5c49109ea13c4240867d1a9520fe24884f509e2120434887651a990e4e17b849109260e4c70392430b890e4e1c9883f1b3d0e4e17b849109e2124c27b84810726062c091813b1aaa17146adc1d3057135561c984910926074c0ef82b91c3a07646c38db3050e09fc01a86b104f615140769063137b26f407d4393872635526acc1bb056d355e8e090729aab381c6f682ff1bf5354e35381f69a9b1cd43e14d4b8f86123c39a40298992124427a84f109021db40144d499192239a6a3c2db16b1351657b8ab921fa2c021f6c3a50e7a0fb269ecda90d0614f269dc5130b0534e602e80590495153e2a78e129a6702b466bc0a9004d2b5e0fc8ad6927307ec10b48c584de085a2e2c4f509ee171446282cd18c923162e28c0a911b17240c84889820647ea433c49109260ae2422c1a504292106417877487270e4c6f582f91bd120fe17c8d9a8d1716ac33fc1bf03c5002600480a10b05171627b85c50cdf0b6c16c8b448b8b13d460e84f509ee0b5c5b34583899605622b3c37b298d) (q (ReplayFast.packedGroup 6 0xdcc26e84ff11a2234c74a88c718861bd438f8c1b0e7a1d5c29f89c48977137427f88cf21e6040c46888a1219a13a4213906d2146130c26084bb074e058c3bb88bf017615a41b189010c69310ea8a8c1c98570ba44c149ff88761a6a092cc2b16ba27fc6158c431572137427f88d3118e233c37a845309d22d5c93e91bb024a04a49244c4398861c8c5ba93f31591310e26e8b4916a642a43619512985727fc6158c450dea137438c84ff119e2bdc5128c1318d628a486691c721e6040c213938729e2321416a8269037619348d282b1049e09d406380cd004e06a46214c45988a1c8c64c4c45aa2a3112615cc2b2a2e549c37a877109ba36caa8bcc2b13fe1374a8b952b15fe2bc43d79519215154ae26e84ff119e43cc37a94f105aa46949f98c72aa2f4aaca8b4c2b93fe30ac3918fd52a5554b635c90a8aa5754ac58093f319d954ae9558c74985754546158aed27e701d48dd49ffa7e627faa94c6f524ee53c457f53f3a7e6549e170952584c20c3aa91c2e1061d2b5e1278ad7049954860d2895caa2f137427f86c3250e0cd44e253f384c2074498bc1bb0b7e06940f149c591a6231c4688e95119e43cc37a873d0a2e1c7c3bb82cb0ad2271261fc095262d1c8e17287a30e450c563d1831493ff109c4ff95170dea11dc26e84fd119e471c866951527e62d4c9888c3f0b7e10ec7ad871b1e61545e4ff84dd2a2a36ce570951704d236caa8fc2e9062527fe4ff86f503a23074a8ec2e90f46525a4ffc42713fd481e3a0920693ff304c4ff951518362b843d784dd2a2e546e16a91a2aa331ae46bf81d0aa2f13fc46790f3168a53c460e551585d23772a89c7a3130e262c5a8905b0e8e482c4e5c6d713961daaa88c2872a0b06940e85137887644da4ffc45309ba0dcc3619255250e0c7419a81d104ce54144ff8ae0aa0b1e8c174831093ff13fc46988c70e3e1c844688e9509d2049c448856b0b36239c4748863059623ac28b873f0e8227fc28d535b84c602d28ddc4dd083e13f4469880923e242a4195914d070a1c7423c84faa30f01040d280b4908f211ca1f8c5e9ea31bd4626497f8652162c4bf4cd7873a4d6c1cd4b8999ae2eca4d0d07f176521fe24f92b0908f317c7a8884710fe26845c74b6f830604d24d0c9a31342060c27283b9297e04d401d950f17121b0c8548e2f16dd344638982e5022a060c54e813490ff060c3a983b90e3252fc09a925910fe04548cb882b095a4e8454e82e50f761144a828d1119c2108c6adc32b20952a766ad830e90ff52fc0c18135007613943a983b90e32461c3dd831904a221fc54f8a9d188e3494a8791511a22251c36185a108ca0cac7178ce090ff04d403580a109ca13fc46d842710fd461e8c38c9a87773a542d084e50d8611941dd91baa153107c19590a909f9461ea5f8183026a01ac05084e509fe236c3fc8427230d543e25191fb02aa04dc8554847908e2d823e4c6f50f91211e4238c9aaa1b196c3c884d32a17100c203836508a154262ad941da96e507430b5507a1e649da81cc0752575211e4238f5120722bea928c263034a1b3413f821727ca09d404a9250a0731d4c38c90392a0e1eec27284ff119e43cc65386f529e20b54a4b8bbeaa0f0ee44d886b909ca13fc46988c7119e471c86684272a0d26c64d89132aa0f28d451c871305ca0ee45df81a5050e1bb436c95070b161c7c23b9311191219543c884d30e9e44d475a857b08a20ffaa83c1a504c6257281cc4e509fe233c87987530e32541c3dd8ca70dea53c416a90390625541e38c82e520722efca76c263061d0eee1dd8756a0731d4c0e88263034a310e9b8895c908f3d44272884715f613fc46988c70772305c83d92b10d7226c624f924e908f139427f88d3118e211c58f89b1188527f62c59038908f109c27284ff11b61fe4943833715f64a1c18e92550ea61c644c080f713fa2eac0d28dd5050e4dc42ad8d7327ca01ac05080eb01ca095405d80b9108d3d467a88ca497cf06ec12e8be69ea33d44a765501832a09fa7a8d5010306465c1dc882b095a539422895051a2233842118f50aa0b324c637841f1ea1540e35c9172aa03060c1dc815529f747e4a5f54eda9da2d82a77c08103520782a76cafb29da53bc57d8c9b020646641dc9067119e234c46d90cd21e6231c40487f9194e1bd4a7882d5084e09740dd82b104ee53f4a7d8163027e13143bb8623049e092404d94ff025601ac0f09377262e0562a7fc10302524fc2a7dc1bb146a28e405b80bf049e091ca7d8c88a9fb04bc392806b0b1607a2a7dc5dd0cb214ec75a94f983562572a77cb6129de2beca76d4ed193553de7e0905aa9db419ca7a8ca720b61ae4a7654f5a47a305aa77d4ef15f553ce375924ea9df31bc64d9067083e233c46d90cd238e1fe4a7754f19a761de2a77ca351472040c03a938719120b8412e81bb27e20ac405b8277049e1964329853b0dd206ac14354ed91a6231c83d8c16a9d7472ca74d14109fd539e2f186b90ed94e269dc9388a1f31b0c87c54e5a742056aa18c2d7183919be3378b669d33129421c8e98a01f3cf4283900e8c4318840b4487990ee21e446391b90e4219d437894309fef3cb42838ff69183230447d54e3874a02fc0b1930707dd474e8e98724a9c33c9c7f354dfa93a3c7aa68d0cd21e65342a6cc2d702060b0c960907b124a) (ReplayFast.packedGroup 6 0x6949bb895d2a8f01ac2c58888a80753bca0155179942545c60a5545829209ea72ec1291cb9550e07f8c9eaa83010c0ac53af88e24394a9593aeaa7f1c54387907eaa7b11c4872815b2a564d02a9bc90100f607aa155c2ab2a6d01a60668068aa77127489992651be544c605f9130a84f0e3c49183508a431484a1343cb832a066410a43c7878e12cc1e5553999420b7460a553781fe0ee4a948c9eaa67165482955298dd626c2923c319061e0b943dd438d871a491a9f2c1a527c949f62ae85d50c2d461e12e830ea2ab16542109154909b00e42a8833b109a209c83150098aa6170c2938616a007098c18c4fbf84ce0c627b5c2592a453d4635787509c7b06f40f24dbd8e7a36f2153c195050908de37c8f5081ff08dc07f825d030e1c643a9830f02aa052c0a483b902b6461c6ea937104fe078c29082a704f52a4e37a8e1a846f08dc54980ff05ee54426ebc1a5050d08de38c80ff0ea60ee4a948f5d0d720bdc0ae81250bda139411b825d201a375c1884bf182321c4c4818027038a0ae211bc2f72a5203fc0ae812515261c643a9830d03a20ee47ae85ed034a4dc410b81e3037608dca988fbf2006199c8044a9385ee057409285ed2a521d4c1dc927d077254a407f82f702ba04942f687190ea61eeca998e3d15f23dac3618a93152a3cd41608c4117e20b94928c71324a138f63a9815b1c7a4612a99d52905ee057409280ff0e320ee43a98f5d0d7209742f684e5061e375c79a4f5d9eba4fca07fc2ab01fd54be0819358855712748998df30ac2061c14c83b902b60554a2d934102960e3c1c68d7301690aa615582a9093503fe07f82f702ba0494a9483b913621ae4376952f2a6617b480684e51bae4f62a9ac7130f1d375e16a8dd705ca54c657c82c11829375ea9884c50eae375c650553388ae1d4c30e8617001217542eb85d309b2054412c8844aa6354c449b87570e7a3282a98d0cd21e647dc93b8b22aa5f0ee407f82f702ba04942f695290ea649f618c815b1c7a3db26decdbd24ed38f6108861c8903120426c40ff85ee057409287190ea654a43dd8e3d06160c341dc845713621bb4a9780ff177a2be451882c1182a1c4c93e4f8189ea437404a84d90e9e07fa780c1bb048d03fe5de80ff104b069410e40ff877226c436c85ed177a117ca9881a51e0209fc7c0827b006a03b407f8801104a0a32a98c0ad01520ee44d887132a62065413e82b51462240aa98c0ad01520ee422b827f033610a47fe8451089a09b424f92090646240aa97c4f50ea6187430b874f0baa175c26c8151108954ae2ad855d08e13d76290852f0c2d38f617b815d024a17b4a948753077205547ae8e3d05ca53b271ed3b90296052471e815a9ebb26c436c86ed02aa052c0a484d702b6187405a8013002a0104a2d936704fe1214228827b05ca1e4432a8cc91eb954a617b815d0cbe04940c387b91b19549e2c5806b1ae520463d18810a1130b74844551985661c824e5c095016923162f18218824b04945af88c5024a272c42353f38ab61bba4e5d3f315f2327c5188a2d0f5e482ca8c905b0e8e272aa8cc10b19420b74a8bd5130beb205c2fa551385821be4463885720f60a84a79c6b929e309ac14148118c9220429f9d3f315f151561b68406a7e70ee4a8a8ca10e7a4b4435c86c3136232429edd0e508e209ac3528284a34706c4a7e4d4d9a9a1c7a462c125108e30545188a2d04d20b840dd91a3056209dc5de81a512ba16cc2d3868911894d568728c90a67b0334013524f8a4209ea924c8d1098222841e24125824a211c9279249157120460d0945509a60ecc2d892b88ffb114ca058465117e03bc19b80570aea03ec3fe8810a49f492426e951517ae2c02924d06711a6231c8f0907b0df20b042c586b904c24f6a711c2170169240648081ea9bb701d46064dd7aa0e24da622c43b1c4527162df920e8a8f02e43ed44bb9bae260a092c8470976151c0928b45077253cc92786b90dda1b644e286f509ba2d9427f916711a60b544638b3104d21c7c2c58c4498870b946ed49c596ce263c4c982e526a9151e09290e50d724ab41b98b450e462d9c26e8b650e7a13fc4688e950eae17bc4e244bb908e04941dc84bb188653cc924933d0dea151c16a916715fd151e37a83b9249e1ae426e842709fa234c4638acd0e3e099c2c58546a67b0b8499e53558f461c4c88e878ea67b098418887a31601492683388d3118e0ee492786b924921bd438f858b119e43cca79952905aa09a42a3c3b90a8d4926170826120ce234c21388c7119e471c86683b9249e1ae418887a30a8e162c34986890d061c7c378847726222f14924927d834a49440cc8216a4930c9419383ff152146ee0d6821c988b493c36c86ed267a0694622848503c6004c00a9251038635562fd853a8a8f4cf40dd84850a8d310e26e83b9084e13f446788db219a471c87987f918861dc437a8ae1181a27ac4f7810329e201d49c382d504c24fc460891a5249e02dc0b0864d0dda1b64126824f037e09bc6aa4c459ae60694480d355010912ee09290e504da0ca44808723188a12ec1309317159912ee37a86b909ba13fc46988c709761c7a6d9c95d04fa0ac225dc10309ba13fc46790cd06e612ec0508159027e13540b180b7017e4abc5dc8261262d04660a48118988b09a498b8bc49203049487286b9255a))))) (q (q (q (ReplayFast.packedGroup 6 0x10f4326869a95272a4c6315377816e188c84b5267a6e20e7a7ffcfff1eba3ff2549c1030e3255945499377094a55a462d8c5f0d8617b421492670582302ca0f8c5929c60d5c5d981a51baa4dc41438561289e0e5aa0fd56515264ddc93382c1181655a462f84290bda281450484a50e3210e45d981a5283e0204ab595571c5155c605b80e6a4cf5594549937718b61b0cab48c5f085217b45028a09250231645d981a5283e01ac03d8081258208048558c0b0152499aa0fc71926e23a629bbc4e50206316c62a86c300ea108c19584651cf222cc2ca90cd238e317c9c38bc918b1226612b9520911304bc444889910154c5e12b937697931e84324843d27d22f2428452d18376097ca0f4a938e32558454984a518b6319436192d118162ecc12b944f262e1ef42844a9389ca2ecc62d8a9318aa1b0c160807508460cac6058e7904ae55be2c59520aacf17b43ab55659be655941608bb30772302ca46c2572a4252349bb55659be60ca41918e0b0db21bb435c84e52aca55bcab48c5f0bda10a49408c592ace546439084c1124e22841e1556f940a0c8c08183b9268231540ac8075084607cc26b92c12212317c60586550f421c4c3c455659c161ae4ab095650bda2ecc6328c5f0dea4b44605825b2a9155b613293169527316c6328a9318a955ae38984f124120d9421c811f1206142485583b509b21e0c1ff55698f4245c2ab3c49d087214241b29367140a115c27886f10df242bc605811f120642ac1da93ad0f061362940c4e5020602fca7184772a321c8426292811249538e05f83a509ca538c1f784c51b7622a20f9c0750b2a04bc0f98726a213040c62a8c5900ea02fc1ac9108aacb558427295190dea3192ab1c71305de1e3aab0c73d18c9014e029814102861f4e3e9880101f5557e0d2827eaab71be415f872087270e4c57c53db8aa6170a9a2c59126894d3616188c71012215c8f0907b1ade075415082a50d4e03bc9ed50d585b60b5c6254393a69a0e4ca9182c3020613bc6d38bbd21aa53ec60a8a2f1456326c37c8253231e0c1425f8141028621cc43b8891219a2154463880902d20a948f08d6f03aa014c248802b2a2d43566d382c3182a328486a85f4a69b0e4ca9180ff02ba0ee45de955b0e8e0bbc9a687130f22196c0c5844d1936321c2148253017e3c941188ed4aabb1db4976907eaab70b0c081955b29aa3282aadc2510586328437a9548a6ef06ec9bb53db83ee1fac2484393993e548c16183931b4e040c1dc8c150df25364a6d86b90d860a849ed8c908727327ca9180ff02ba1c64515804b19420bbc389919d09ae0e4aaacc6c329b1555e143855b1ba948463ca921123dd482e26a815897531d1c3ca920b17521da2aaac6e90dae448aaa6c6ed2265548e07f8c5ca33b1e2c8ce8790aa2f1f5c418404b8586040c27786f505b61cf43bc94c712922534492880510361c840ea812d0d86012aa63d0cd21e6531aa7dc7470f2a50d29adc32904d944c645688b89e6f317416d8ca09b4f0b5c60a413789ae056207fc3b901fe060c09b919129f6444a6c6c4cd080d362e2f68dc29a2f134424d4d158a5614d438b934a861314d429883271b4d0aae291852b0b8504de07f818305ee0ee409b8155297e34543d7884723f20ee468a87af03060554a5f8b6f24b21c6408a8a9d06120aaa68ac183063252fc09a815524c600ec26584d725ce08443b54ce58eca0872155c183026a00ec04180770556338e292852d032e06542e181e285570ee4228814b0292009c291852b1b2a10a42e18f5a826f03fc0c182f707721c6415581370632339468a8261108e10a468b94e519c611446ad4d17a97e2dbc0c184ad105644c2672c3b901fe060c09b8319297e2dbc79b82ab05ee1c646c688471a2e33940ec8d111b15345e35c81d9050d33962f684e5297e060c18982d5014236f468b8e2f19c9363607f81370306363209bc137193d493e20386870801461626083c4826f0aac07f818307721c645b794bf026e1eec688918522633cdc0ec8d8a9e6f00ec00f935a9b173754927827e99cb13946de8d8b19c904de3d181371a1f0a1c0d28bbc826f03fc5b794bf0076139415581830d7209a418782d5177a02a468785e319223cdc89885a108ca0cac5188a2d18da12b409b8139021e009a898d3eb124e1c7c2c581a5042e42ee11981e29e6f060ca914d0f89ca36f465042ab81fe060c6d484a30772343c1dc82ab01fd343e9b3813702aa465ca8791d52a010aae0c191fa81ff545c79780ff0556545c57f8d0f1e5f0974aa14d0f84ba42ec3d2954d030e3cbc2528e1f0a16102418782d51a1e0b0479b95569a1f0b540c38d0f1e6f44c46464d0f85aa040c68780bf29be3b4c0b49557048a205c79b88c70cce4782797c3b92aaa0c3c6398c9706563cbc16082e11835555e1708c52aaab0d3c1a686a5007e155c0f5554d84ba5532aa9c32b15ed554603a8e5eaa9f52941a6554daa86061c65287b90631550e0c387b106311fce3f980e8aa7f0db4013551784ba545c57c553191160b7415052e98e42249486690f325d247daa8bd5431b92545ca9882e1146228b4aa18bbd03760ac413a8277062206949bb895d2a7e4f9410b80ad015207ec14386e9039554fe3b285ff2a7e42fc75a954b8d9a0212a8bc1032a9654e4a8b554b99421bd45de95498376) (q (ReplayFast.packedGroup 6 0x35c0fb81d5259e2144402856d06c622fa3eec3250fb943e605083c69fdb108c0754d7f8f5a50d261fd34d0be92a4e4508e952655296e9118043073122c621480bf1161268627085ed0d861c84a8c892702b2228443cc0a12751202e0d28c3e8d530d6498845f7893a516ca9d40f19016268407885f7094a1aa43cb87470a121da43b584090d72156c2f187470f2e0b0c12994d910f20c1416a92370f1a174470246a98586040c12994d5178a0b0c129842904ae537a2fbc0f10bee1e5c3a387690d720b0c08181f329b24b8c60645f781e20b0c08192e50bee094ca6a45f798ea2a4c64c40f18ea617dc8e292e5192603c465387970e8e4b8c3b48c170d725362078c2c3020628cc37a82db29aa447435494c729b6094435e8925100a0b445df946103aa2194aa4884f1006305c24880f08bef4b946bf87970e8e1da43b586b90dd2536452d94d90bee38148f74d7f82063fb416d911d298e1ae440281d500ea31bc5da87ad1afd3fb608183b9194e31d464c87ad084601d4195954f03aa412c402843d219a471c9c38c8e94b74b8c60b46a98dea1aa24d0c80b020626841608c0b25ca316c7f68c5f085243e462a8a5b18b20e9405f88b118ca1e5c3a38713261122c63169437116222b440e894b02c613149694a5b894a4b9462d82c11816281450483b906ca10e4284879718ca1bd48848a5b0eda4bb49408b3b1d6a17542e893ac94b710e45028a0909a61d243a58a5b21264eb475a81ab04624aa2884d2e507721ae437486d71676162c75a871f07662494493892d212643342d087f5016e53fca054b3b88720d942528b3b1d3143e621484e121f13fb662d8103077247143d68c552a9e108c03a832b209610f47f68c5893432814504880b02064b9462d910918be10a45498c55094a472463287970e8e14243b4876b08721b5c4d08c58a39310a408186f52392316431680bf286e22c4456881d1296058c2628776a3931bd40818a9318aa129421484e106ca10e48e488171292228c2fa8c0b24ae480c35c876d25da178c97484c307860ca41cb954707314ba65028a0902c602dc5d990970cb241fa940c55d0aa60e5a901c721124e24bc2d081ef08ca480c09752578e76134c96986232759472646388090e4a04bc2c5806b1d312a4e2148a92a213316c1dc91c50f5a3154aa784230656442421e904a94b7281450484d323ea19649d649a1874a02fc9848711134129663a38cbf14b2296c9085181834a095c4ae821703f63ad287cc32b0b2a01d473c8bb31ffb1ae46eb4a93865647224bfc32b08463d64281904a90172a4c161880b12fe3ff465282530852537c12b8bc2a15f0b0c081958c9fff0cac64b4ffd820655a45e48c732aca55ec646497f90162a4c1618103195a1bd416d94d5298e44744928805113e1ae439281d5025a382c2c5806b192e138423180dd00ea038c8518c731d323232405ca930586040c1dc90af21f255ccabe880b12fe1b0c649842904a617b4ac78fbda3023ff4abf8fbc92ff202c16183b90e3225fc2f6842929b24a046088fff2303526ca27861c92ff202c97482c309ca040c6498a3714663224229918129b202fc208928101ee03e460b85e9177e495ca27897ea4af0e9427783ef286e11dc2b8835f0c461c843199585124a23f439d9257098d25fe16188a911561684463880908ca1c9c4bf81d49a2f1294278938902aa0da408f8d1690170b0c08183b91992202c6358c6f18d21b0cac0557daae60b0c081957d0872561c3618c930cb6094c9d684d32b0a563e609958d8df20b5cac5d34d2b1321dc1825587858610e41dc871929b2196c9d684d32b0a305c2f684291ffd561638982ef0f2155f6ab982c302060ee4abe880b18de17b4129949b29be55fe12b861c90171394161807503aa201c40585a1237255fc3618c930bda094cac1c5950cf155fe0f99183192555f6214842318dd55ce27281032ad21e845e495652ae61b0c6358c852af701d405f835926760752ab9d56529b255cc60695758e260bbc4c15573820601d40ea8805100e43348e385a1270e460c64255658846104463450f9a15e4ba4161871919321b0cab987bd194e17b487c8c75094a559428455738d8655cca6c957d183955ce63a86c309ca040c1958465117a1f8c9d2c07503a94ba6025911d0d86288a88ec2c30dea0b6c97450af85860ee422b8e0b1be6127435c86ed0db20c8c194957329b244749b39569274a42bc2f68429250230441778713283a526a857ce0b0d7237cc19186ed0db244749b3956929b228d460b912305de1c4c3c88bbf09ae44d41b38159215e535e0548902a74b536416184e5020655d42f6842929ae1c9c2c58e9900d607549d28806a23b1ae4a6c82c302060c8c1dc92650d4a4d04006800f002600fc88e957f224655eaac0c5ed250155fe60681f3182d55ee161957b0bda10a4a6b87270376162c0f3557b8e2631bc03a842305de001c3c787910a0e48b288ec15d0f422f24068911d1822376c05f8e4aa23b44743d09562aae7382c35c8df30586040c1dc871929ba536460e957b2ae60ee408182c31c1637cca6e86b929b23074abd957daada2f12abdc6b924ca1a9401f8c7503e6329c12f957983760782abbc7a1130555d6ab48a352ad6305aab9c7bd194e4b7c2f69565885210e49408c8ea9c713140b1541f84be) (ReplayFast.packedGroup 6 0xb5c15f86f909c250a43fe40ff982a03fc8628392914b2294a918d09187527e62708464914b342407f952307260ee46d388a513f21ae48b98c910df21ae436189fb04a2094c5fd87470ed21e5464d49fb82160c14439885529e20a824fcc6b922e627ec4fc8c4101061b0c62490770e8e2ea485682870eda0a0c08781a50a4209ea452c8a50726548c1288253177a0d2c64d4bfb97f6348c1a5c083069530963a39210914b548c6848da7182a1be485b47fd82161be427784e10e42249449390cd10aa16843fe8168869706942df81ea822f561497682870eda157c89140ff9942343c771952318760ee41c99523022e03fc79b8ee3114a4a4c6c3834b26821a946238c2504a2094c09f8c15177a326c89d941b193d3b8e1dc8393022e04546de8d0f01fe3cdc08b88a598da324421186f509c20cac23288b31172229486690f328ce42c40698779070a131423c81649a1f1ae468748a5916622e487988a5230a1de2612d52305b61bd41c983b91a7a1c844928927118e43cc2d085f50ef2310461284b5230534f66c395412525349675d8e7501a63b8a08bd523022e1ae468493eb1876328460a810b29e254c2623d4d50216305208bd5230726342408b8c3b857e305208bd0d527d612b462387210106045c61d4d0991520e4a625c715243924fe05f83a5127d311e86a93eb0e4242dc4638253188e17d46924c3b924a433461d8c4b1a12042c69e4c3b918e24942fa9467017e30ea864c25f03d11ff615282a1017e1ff2820c07f00f22e241004f278c162eca718c4ad010606949bd8dd5050e4dc4a244dbd89464a4c491813a92df128c949892323fd257e2ae834c921701ac09a48a9822a229e04190ac87770bd47a7439381fe0e4c07883bb246e22a4453890b25c6257c15f8ae092bf499c3cb874715c2257c3b4490b8e8e47144b7896d2421229e1dd88a9246e03c4453890b057e4b8c570490ba4ce108c3cb874725c62bec2ca890b060a0b5c570495f8df20b5c35c90b6914f03c41dd923711521e5c3a38bc912be1be415f876929f61ae445349618dd21b5c29d495fa5c61d1c4af8961242122a67189237077603c445490c923120afc58082db24ce2bec21486f507722bc46de8ae11e4e10e48208925120a19dc38f86790c461ae42f193492759499e1298afaa3132c0416d8afb04a60c144398f278dea2bc47938dbca19303c41dd88a9238a2bc2820c36508721294278858b0e3a2cec86486e9293e133c1549040915338c407888a916022bdc57d86f509c20cac2ca918924673ff456648a99c620eec07892331151229e4538ad291532c0457b896712c62bd437a88a8a4671eb4211843d06e60ee457b832b2a9e412a8edc4e10656119438e83829b7b2bec6de8af4a1fb1eb421e92de915313842298411074a13bc1ac832b240622a445588a10b4222441e293fb020e042405280a30fa543261b28439094a2cec1cb856125021db27efc1bb03c93ef635c871e9e4f1bd4879946726ee1df2718d2e5077538a625284390a1136f621480bf21f9268610b82150bc6476a1ddc0f107762bfa49fc169260e495a453d203114e1c82483c71305de55da370c46511721684858892724650eee07889072656241c91b86e101e224fc6de89a1057e0eec1dc871915ea2bec570841104a617b456682ef289e095c8648f271eba3f7a4d0caf715ea2bec20882531c522b8437c82d70216268409f918e9c533ef457d4dbd927e241c91b86e1094a03c438c84390a121ef46de82bf08720d9425283b90e3225a44b28afb15c210a42f68acd034a499c040956b1c623d747144dbd8e3224fc37084a5087214243de890701e236f285bd0b70e4136f657b8afb0852196c9d684d309aa56144d086f915c124fe3709569120e48dc07883bb95ee2c044b389630775241e709890701e236f46f9832909ca2bd457d83a5017e10442f683c3113e229486691c7127e495c3ab847929c54ba62f083b69c57094c1834dbd8dc248dc07895691b7a0afc71552138822428a715cae12ada2b326decb010dea484c9e249079c261b8421c92df0e3212946e9936708ae48dc07889070f7a382caa686d9094a259457d956b0caa094c5709097057e0b5c08580b70c41241e370923709ca241c6de85e30b7e507a483cbc901e22c02370d23701e21b844838af087771b0c27284ef0dea0b6c39e8dbd1c564f144a389490b420eec463919508ca05040a18721006e03ec1e083bd05fe1feca48913181761f1a483c9072656139457b8af50656480c8988464920f4ba4995890715f54f1616d9276a5d32f24974932b8d862bda984c0d307094ba62728af716020cac9745155a3e20e0a370c0f122aa2bc427280f126122bec2f686e0a61303c499584e50dc3108c6f9832915ea0e943709202a2ab03c457892372612384c483c253084617b42ca86791212231c487889b120e3a544508905219a13943ac875722aa1c9c26293a901a60be40b3530981e22bec984932b8bc60ee45668df30d4a17dc132821ca6132bec7098bc909ca2c046dec2db1b794ba616d9277116a1192954c0bf01cd495e20883eea46f03c4577520388460e949e251c980d60792884c4a506ca10e41cc436386c653627dec3b90bda3ef21b1c2c3020613bc37c82d7269a42bca6d8817054a0a8483c816900a21a9c25f8141017e))) (q (ReplayFast.packedGroup 6 0x3ffe6398fff1901495e1288053009606ec57f86f502065344492880529f948de07f8c34a31f503c95950d59e7646443df4f2da72a0f7a029c04b00a60afc7968c1a9e6701f409a4f2d80a60b0c0258cad0096431457f4e5185ae042c8c7405380a6394462384a909f2012c60d80ff0a163204204843f086a31cc86a8c8c988f012c17b8c1b15fe03c4640804b188e205c83c813f02ae02cc5e14e5180a6012c65691911ca20bbc7964e5185aa1c4c02582f715fe040c0789577190232948e88c730b2a094c91b8877060e372c79981df1ca148de40493a49b17012c64f40538096327c029804b1b160afc60d4d8b80963dcc0258d8b1835272e01d89caa33b234c867d23723ed3dce16b8c1a90a310b41c24727a19e03a2029c04b00a632b21b1c0e304e5014e17b871902aa135c485404b85ee1c640ae805306c61dc416d87bf1e9e0bd49e2894d225a462402581bb022a496409a924300fa01dc15b827501fe1c9a025d3c5129a44b48c48a2b00962be21b1c363268d1c9e51893b518f50d8e1b1919d0e4d1fae8c488d3118e233c42a90cd0df20afc16b810b24ae497483c82a50e4a05a435d814100a215b40fb87eb036d1c9e26f88510e4e0afc09a8c1301061b0c60690a91ee6303a393c8510e4e4e2616b8d8ba4ae53cc92e4727a312234c46388d11d2a228446791c7219a304c5cf86c3250e370c98087210e4e0ca460784770b164aac213930f181a362c60884ad1256305a428c8512a064972428c9ef13d62e7c9dc8dc32a1d03f61d080ef10a243a407e80fb006e4a1a2c7c58f249546761b1919709be43145268a51193220ac08c86c3026a12b403e807718ea42ac01390a92766320a798c42d01d5242e38982ef23390d8e48583631e624d1e02980ff18f6370c5de4f319e622b848c488cf219a41e4963c13f02a90eee3df83ba9ee7370c5cf4f31858646244698c4713d627bc0818809025e01ac5cf825b1bb606942df81e5037a4e22623c103188d242e1b1805305ee1c6479882c312163d863df8f3a9ebb1bb41a384709e630d8c580890b9b36460a3e9c0370fa50d8e38c82f700a61f141b1890b159a370e059815a92171c6417b80530f8a370c22f86c31ee63d747b694290bda242a6e1c71905ee014c3e294290e320bdc02987c51b860d8c57b4dc38e320bdc02987c5121617b47b680ff23121094a9e88d10d72228474a8dc292172bec1b1c2c31e75014e27c8363024612a44858d091ec2014c4158f309ec312a428584f9088a03fc8fd8c7892170d8c254812309f23d8402991911e62305c8e88c0d0a1610bc21a8c1106b202fc09c81012586242c94e4f619ec20d8c254850b086a10248e89191258e31ac64290d518254b1e7b083630952507c2854f6189f23b8c27c83631b5237cc8fd834501fe2854a874f3181fe303a771c0ff18f13b4e63c8c85240631aa708c87d06053426221850a80a71b0c271845309de1be415f82d70216556c8d59347124a0c7401b90cd10aa22fc83c816928e6014a498c7fb01f50d8e1b194dd09f2056c56680ff01662bca3f0c0ff15e50d8e68491d106c6110c9f182990f422c041618103193231d427186c300ea075440387e30b4224c4798846506f61c9a1b1cd0923a20bdc38c83630f7a143c2048435160231d47718c8e86c74744a4887e10586040c7088f610d863b4c0f9836318193b4e7088f610e263b4c285848703764faa769c2c30d86040c0f984350e260b0c8e8815d18d202fc1778ed30d9a034404c81549ec30b0c8e88c6b085e4b1a708c2c3020647446378c9300ea138c36181d5100a201c3f190cd238e168449884650e4e0dd41bd93111c2232223f0d49123a22bdc3618afb0fc23d84204843515e22b8486a8af48fc3524457b86c315f647443f08f60a93f02dc0b34f618e323d8457847e195f6474420484350e262bc44b2896915ea165412980bf06b21f8431182ef2b0a06ec15c922d015602bc48152c79dc63cc421a8c849c23196c7084f61885e16547b092c71eb52fc61778bf0a9230a64a0fcdf307ae056a68bc3491246507a684cd171a12320a68bcd091a2e1e84a145449812e0edaa14d4291e75345e6848d1715e65124607955918f1513e1298304a893382c35c94d9181d345e6848d1728530b0c5794d178e263424579810318fa285450c942918f21b0c0f98d1718cd50a650c8a152852345e68b8bb6a85354ec9dc8bb6a83f4f9c023540ba24656129fdc1bb0e264fae17782b8a7870b6c37a810329a234ec9bbc8cf246e421a9b3c33f1b0d0a7e14f850b08861ef29a4c48909b14cae2ca835908a64f0a708c4351c224982983c4350a154a06254850a9b630d1c6d85267885a09ca92bc6f902160a8442c912d1036495a92ed55b124a24bc866912d24af41e491bc4b709fd48760598156a313137c27f518589be4fda8c1c64b2b091f8633b87e107e5435605f86f905ae042ca3681689dc7040cabd4da7a18a303a691d1c71ccd343e32d95849a1313e407f4c49817e50da370c4210dc1311e37c82d726993106206925c98770afc9e84bfb86b224fa1c9c2dd181503fe07f8393232206141dc8155175347e40ad49fb865627e2452c6c318c51b86270832b0b2a1b823fec3a524ad03fe68788a52a460e4c09183b901fe1be415f82d70ffa1c844928c91219a48ac09f8d3c8ffb) (q (ReplayFast.packedGroup 6 0x234474a88a1119e471c866877105ee137c0d3896312ce2bcc57a85ed2b2e0e941d4930f1cce13140a1814107920d7c1ae86270eae029435d86c12495069e26f843104e6234c8f888c711a23a5446791c709f211340d38ed31f02319c63485ed259a565a769c6b90d8626c476941a7886209cc46988090206137c174916d118e234474a88cf238e43343b882f709f2475c05f8c770bda0974912907b0eae4ca460884c51772523c38981bb1fba069ca0e52258d721b0c91251d78206058c26291d70eae17b463b93111cce11dc8c651d78206058c0a0814302d21ae436186bb0d8248949888e67063e0d7c1ae862723ae43945115225a1ca32127c0c0752535380623c83f28bd753fc09543efab3e10c413988d3118e37240c183ef0cb64eb42f58af10b2a380457086f924661c7a2f5c1831b92567c1f7865b275a17ac639947f18363806ac284d71c0117aeacf81831b920fbc32d93ad075a0ba42f580b7080e1254192848906d61e443c784d7061a093c1268197226a0cf47c045eb886209cc4698103118e233c866877105ee058c0b484c50bd641ecad545eb886209cc46790cd0206058c09f86b904ba3804081827311b61fe446790cd0bd601d49f845eb91a6231c2f58c0c9c03097417487130376093c700824887df0ba4218827311a6202446388cf238e43343b882f707de040c9128c8d1492291405f9311270e399c12e816302d20d5c23b835f06ba31cc311862702860504a01907b0e3e306c2c5871303765614ad092a0a807290c52386b908d6325c94ec6c50d7a475a912c43104e6234c40491f1118e234474a88cf238e43343b882f709be4894a018c6900ea165494e8387190a11dc95d871ea80710c413988d310120bdc3b888cf219a471c4688e95118e137c912825d1442287417495a920f630440dd93fb2b5a02dca018bb8ab5b41ec081816302d21314ad5c8eb257b0b7c95e886cab531ae4361846b1909489608180bf26224e1c733816302d20c7c23b835f06ba189c26281430282463436186bb0d82475c51181f11415475e470924b10de01bc95382de87df10c413988d3118e234474a88cf238e433457f896312ce2bd426f80bf0752058c9c3930f1cce13145788477231a1ae4361846b15ed0ea605f84df086209cc46988c711a23a5446791c708f211ec08583ef07e6130c26083a90c5652f48c682df0d761b04470886e867b02cc309821d0aca0f8a162d22502b101c623c847b070e0e0c38f872500e2153436182c523ae0cf28c6d18d0e3d569e0d781caab3f567c20d842d191231bcad2c65b2759567eacf818315f60ba432d825d275a31bca3f8c170e2606ecac2824f0492135c700d4a71c01568e203824d092a12243c884d7294e3e067c08158a75b0eb421993acab3f09cc46791c7219a37240c1959f0e260b9451c8a3515f632240819311270e399c1ab8c6f0c461e3c3c8830d0e9e1d3475a931f226a568638981bb049e069c7008248ab3f234c4638afb194a305c91d947f192607c4637559d8c2a02ccacdc1370ed5529603a80e8a11f18241d68437211e191487894a523e9046e40c90cd115a233c08d83eeab331e243c5862305aa4f5c0b384b7098613f49b683f0ab2f106c26e84fd119e43348e39595874a02fc9b55289816e4a22676c42d03e233b2ac9c1631cce12dcac8d1c72b1f233c27e558d93c61254ac653d79032433445688cf27ad300664b80bf15aa233c8668269180205a2ac6c6492841278e1d6843713c5561e23283292b03482c1ef557f8dd645a43b784d7275d30c6618923d19fd55f62699584aaf716546ef55778e8e56128acc48d02264562610c36b093519ce2c58672983f1bc423d84770df2059460f82d50f22188c32d93691841294e3a38a5514a6484294bc76307ba0f84021929706a53ef67de8768aae71d1c3ca90f094bb1d1c52f8a5d242155b64238cb6aad70e4c63255658d72556aaacc02d2aa7152c8315549a68e3ceaaa3c06b070d4f6e2a5819e8ecf4f6c8418766aa831f0c7a354e3a9c60c02a98c42b04e54d1e9a38f28aa471c848c7c925231e24baa0bd417239612dca745519919a20caa81c11505e94a16942846ca3b7107c8ed53b1a76221ea8f5c6f523d553f646e88faa9e74bb4840d0810ed953c6aa98af2a9d7042c16b8168a9c721cc43d918fa1e644b48c754df9042418aa6ec19b032e0aeaa18c2db2861536ea548676960b03fc58254d985f20bf479054d184ee3ad2a48cdcb1e7950a6375953d1b3d507e1ac840b07094fae451893d053d4ece2ae855b225d4e9692b892ea72b2524463871ea653137c0ae81250bda109427e8a9311a1495e8969188a44b135491290aaa46f13540ab508b8206422c0b14d4180ca35028a2c53b21ab1b649764c4789be4512370cc0f130231e21f4c4df29d50eee36186e0853f139499440538d86556a025c3bb09f20fa4029877100960bdc38c815d05ea311c14f8519246d311e1f48c4707753dc6081810b15d50eee02983e90ee20bdc0ae82db0e320eea1f4d25723220fa214fc4a9053d0fa602982db0e321dc417b87bf1e9e06ec78b90d51e520884117822d1e3a3dc476c83e90ee9435638c80530ee20bdc3df90d5268f0bfc7a35257a1aa0b0c0258afea1ab014c3b882f70e323cec3de90d524ae097c78f50d58e320bdc029877121a9) (ReplayFast.packedGroup 6 0x69a1a3c87f11a508de39181a7834e0d1c0c18afa834f13e40c182f702ba0d1c09281a7110630c4a7a8237189a51fc1608ce903e2347483988d3118e41ec8f086b913f9220e27c81a70e32220c27c818305ee05741a38125165a329462491cf18f9312637a84f905ee05740928c7d147228d464982e120e6234c46381bb04ba0ac413b8d17050e06a46244d178d7209f46a64c4982320a1c5ee81ab002e1b340e587150e9653ca5f3c42d00ea48e2596c1a7068e329a4e3c0bf26c522c60578d16910354c421591fd11a5151e91e8b2c87530b54a4b4347834e060c2a383a915c2060c2a381a70e3213e41a387bb17cd0d1e1a395290232060c0d383470a8e520c13988d10b42233c8e3896915ee136c45884651602259457994f115e2220457a862d1891220617082f704ba06ec15894ef04ee2202458c183116122066e881bb048e093ca8285dd1d6a25722a3c347034e151c26f9189119e234446990f311423a5446391f1110210c44e3905b13621ae483d8f81139e303461b826d21070ca414f49c79d2a137c361923b139e30722a3c34720d2234c46388810a8e26c435c86eb20f6306a2a3c1a720d2233c866810311a6220446d87f923e2231c46885a108620d1c0c184ef20b6114c26d88b120f63e046fc846501f203dc18e89c70dea22fc9fb871f181e27a42a349c7a0d2234c463907b183922c617b86b92a21220612e834709f2069c83488cf11a6220421890cd138e54a446382e111b61fe48414547a9fe163445880bb0a8d420e08187190376475c15886d70dd209f40cd895d03c2162c035871f27e21bc405b82b9048e093c24b85dd0aee197429d9083064e0e5420049c7868e271a6e8c0c72679271e35c89b123ad220638c8880868f069c0c1871909f20d1c3a987bb138e0ea45708be785c20c4412c8acc938f0d1c8c488d3101247c446388cf0e3213e40d387530f762f9c2188dd120f6271c9284dd18d86416c0f8916c97cf0d1c38c84f9034e220e3a98880868f069c0c18883068e2b841d4d23d16010d1e441818315fe09740c1843104e60d1c3758af709b60b8435c88d10b42119419482f707520c42441c1a7110610c483488cf11a6231c8f8907b1f022f9c6e88c0d255a097483488cf11a6231c83d925105aa23442d0905b09b61194194923324494946a638c1ca44b060c17b8fa503a12f9e9128be6a4670c440c182f707531d941d45225868e1bac0c182f7244a09640e85225834e10c40819069119e43341a382e10dd2236c3fc871924490ea67ee83a8a44b06ec158827d12ba078403593f1016e093c12385770bba197484c85c29f4b18548f994a690db3e943b44347868e060c17b90e9068e21b28ebc28703060bdca8251cf8dd60d1a7eec4d502a20f8a441c1a70d72220c218906911a647c44048fdd08d645b681c8c0d247a31d27eec1a720d2233c0c182f71ba23f74874c4d70751416e609923d19313f7635c886d83060bdc4364dd18e3213e43dd825d06220b54a638cac91071ae4441846b068e10c483488d323e2202481c8c72868f11c41a39133090e1214141819b1ba20ae418591691c031dbc26b83db02b137461918dd1038647d26e8c323038653ca441c2e1034e374426988830e961d2408c86b91c0218540598259217e08741f18219067a065419181f9039538060c182f703a1374635c818305ee21b45f3c1a711071c6427c88818f762772436c76d0c2a0742431ce010d751f6e26f8453232a4a1c45f80370a8615ac1ba859b0672220c47446e1a1d2230a35dc41b1ccd18ee431882c87df02fc9b043a9a94e074219dc9030571069e0d383e707de1dc40c184f907520cec31d8dc915fd18ee218827311aa46e446988c711a23a5457984dd12ce258c17b84f90bda1aec99487570146029426287410e7e1b84a4786791aca16342c888e111fa18ea370c47b0212041c9a2871e8d771ae436189b115ed0cee27c818307de0ea40d390690676233c46990cd118e1b8483d87db016e1aec6e48c1a8fb741ec081816905aa45b45248a4518362f0c38986cd22da3744a848dd68dc30fbc0d384f903060ea419d86b920b6375c5e143a985ee05741d4433ba312234c46388d11d2a137c1f3877105ee1f6c05b833b20f61b842f687570eb24af469d46e1981e1aee1728be6867710c4081918911a6202446388d11d2a22844678855219a137c35c86c30d761b0419d828928fe1be48f082c1254e1634a39806f01a61b842f683c7063a2202370c9b10dc10cee36186b9016e0bdc769833b23ee0b545f389b118250cee26186c10d8610c426f85ed07920354052957b06751f6e081918911a23a5446790cd09be1dc4277816902c60b5425f84c5028605043ed886d0eae178c2f68c0f142a28649288bb69ba34f9405480ad110b0464013486d8d721b0c436433b898617b46e883c310ca221419d47db91a6202446388cf10aa51fc37c91e105824a9c45f858d28e601b4037831f0fb521b617b82df10da218c6e88ed3936231e26e8c4c50bda473a0d3c3ef03060bdc27c815d034e0ea60928c7c834f10c413988d31012231c46791c7219a1dc417b82e922da069c6468aff190202fcacb83a5262237441f8810302d2050c0a0847706be0d746398627178609741d4907b0e3e55bc60d43a99486291c35c929d21ca325a0d3c43104e6)))) (q (q (ReplayFast.packedGroup 6 0x234c463871f0b2a31523edc0fd0c1f13e40ae818a8bfb1bac7d243d385862b82017c15d09f203f40c587e923ba1f6c017847301fa1c6427c86151f4a02cca538fdd09aa135c19183e10ed610243e1827311a216844fe402fa3ba048c23983b901fa1c6427c88fb175610c413988cf11a2236c46a90cd0b4221f48dc83d3027e135c0a8802f118a1db42f1860f0bfa19d433c86230b2216546248305174e059438e84db1bf2041c232803710030ce407d8801110d312616a8e050f2123162398bab086209cc46885a1174e136c4d789b3118930de26d846493fb27ac60984db118900be1dc87c3005d0f4e47d8bab086209cc46d87f90052056405089fd0e8e039c05b80bf186e1db41e982831873117422d827a986f1d1c36b86e913d627bc608912318630eb49a4840693fb1c6427c815d0f8650c417a8bab086209cc82188cf07b243cc3b5873b25662ec2462c7470d721b5c374846522460ca47ee85fd0eca4ae23f4c0fd08e6057427c818b02460ee438c87c51816305c2188273119e43345cf82530166529c09f84d7029200bc4fe878b0f12188c11d822f118a51c2017c15d28620bd40b381651d9a3c1c05c8107005e03ec3f480a693fb1c3413d82830e321ae44fe8a91a3361bba4fec27311a6361c0f88329274e30324fbcc1b0d86304a47dc253175520960de925288e72094370882508e603f427c815d03164774ab98c1d2ae650c430489f71f4a02cca5386b909aa23eca3a83e093ef55cca188609174e41cc46788fb21e61ae4959873b0ed923ee46788fb0176519a4fac41b255123ee37a865f119e234446990cd21e6519c2d088c725661df405b80bf01721c7c26284b50e8a188c2b4863502ca23ec0838bd1187227d44fb846508d200dc3e548258fb611cc07e923d2ae631923edc0fd181511ce23986f918361be437a847b0de2462446790cd183a2e7c30680b3294e04fc26a84d702ca0f8488f82d5270911ce07e847318c6306c370c2bf2711131e22b83d11b0d11ce0ae84f901fa062c23987eb098e2e7c2e6c2650c1a2092263c0b3173d11ce8c488d323e2233c8e390cd0cbe0ee42778c0b021648f43ed8c6518b6361c0f8832918aa10b49c38c5913c60ebe1ab926b26f508de0598bb2834f0bfc075415f8106044c856412580d604ea07ec4f902ba0bdc0c181a70cbe049411b8af302be2a4407e41cda0e62bda0afc237039a48f40c18ae081fb08dc0e681a703061b844fe83af15fe041c239923d0dea13bc26f91890e7a459c46788d111a644b40af896312ce2bdc87985a11d2a231c2639195250e1b0c3bb85cd01f90ebe57f81190dea46248b388d305aa25944b488c704c220fc1d749fd8dea13bc57f84df23121cf413088cf11a2234c8798e95118e1ddc31189fd15ee114c94386c3117e1d5c38f83750bc6162c6188af093fb462446988c705c227f2618c4410d351b8691e8ae081fb03f401b87570e3e1aac07d853f0ad21b8211bc1cd247a13e40c182f702ba069c32f8125046e30c43d789dd181d30c608186f509f20bdc0ae865f024a13bc6188c812312459c3ed88d305aa3b4c13088c7107d30c691e8c0e846f069c11b8fd5039a08dc0d387af0c121dbc61886b9247a1bd44f789eb1826423c26d90731822233c46d841b017e43343fc8df929fe4fda618c6eb0edd08de0e68183046e069a134c5bf072d08de081923d0dea13e417b815d0cbe04942778237183646243ed88cf11b6304c86691c70ff207c46068ddb085a4e1c9f8938d182108de08186f509f20bdc0ae865f024a13bc11b91890e7a459c3ed88cf11a60b5486690f3118e1ddc31182690dea462446988c722ce0b544fe4bd1875a2f424fec11904c220fc2388287032a0c8c1d7483f8376345c15843afa26611c4242848706920ae40e283ae84d3040c37a8a25145209a441f81bb0562093c1248d17016e026c5ee828702c61b340d2813f091643fa11bc23705c209845248a4502060c440f88c73085a01d413988cf11b627f486687f9016e4fc211bc1030dea0b841308a49148a13bc64b845320e6233c4698311117e231c0dd89fd0562345c5ee80cd00b2323490783590b7e31ca0e6c183039a2c046e481cd09f2060c17b815d034e197c092823715e51f6e8c488d3118e23442d088cf0d861f6a11bc1cd030608dc5804c0189e64682441d1c7219a1314260936a846f08dc0c181a70f46563444181f115fe462446790cd238e2bd45708af10836042c9c34883846e060c0d3815d0f46563427c82f70cbe049427788832312233c46888d30b42231c57b86c315c2042c37c87db8fb61c7a441cb1d1ee2106c60041cd89f2060c17b815d034e197c0928883190607340d387af0c121dbc87881370166060c17b86eb03a12a467ea81a6868f0eb489b41cd910613e40c182f702ba069c32f8125039a2a4461b8d0328fe26048c48cd3068e33d2548c1cd110632b460e947f130231d40f8905a839b069c44184f903060bdc0ae865f024a320c17081a704c20c4408c82891106040c17b8cad2312233c8668a9102c605a409f814302820b7c5288a4d1496293c43789fd0376056405580af004e012402c80cd0f9e483c0f08c8f00de1a4c20d81cc952302dc05f81bb0562093c0cd864d152227f2596d07304e633b469049fd83760ac412782770d0653e43204883aa2a) (q (ReplayFast.packedGroup 6 0x57427c818b06921c646318c4d18ae316c26f90a918aa38c45d94349a2e6361c37686d9069211a446888a10e3213e46318c5709be164c0ac813f09aa135c0a49597121609ec62c81a10d4a09fa2c9cc57065202849a0906d24260e8c0d08c5886930d24234d18909fe137465d43498e3213e43df91730db21ae43768da911a2234c74a88c718c6281463284df2ac21d5c32086f50bc61c7c5d9858b04b61a62092c0b30c260f841f18341089d00be22c9106801703f4017800b02ba13e4862818a80e30454389924314422fc2005c00b069204943ed8071005e03f438c84f90b261f0c64c84db20e6234c46385cd08d21ae43b785e30de7329c59682532af511a683988d10b42136c2348c37006e0c7446a91b911a6231c46790cd194e292c2188253165a1654abd83310e3e19dc23d86f70de6171c6ba81691186050c0a080bb0fad173616a8ca70862432c2e686b910da1dba2e6c115165a16540dd871f0de20ae22c9c3490c1200bc3ed800b024a173435c876d050e135c0ac80af10a2164a2e6c349001604943048c9920e623442d08c370652164e7ee94a71789002e1a481250fb601c401780fd10021c6427c87c305b61bd400586b90ed21cec3bc894d225a164a005c3b90016164e8398273086210b44548cdc80170b6c37a88cf11a2234c86690f328ce168446392b30efa1c7c26287430e8a15a40b28109020e17342ca8593192628cc51b87e511e230dc05c8037001520060388349024a1f6c017860905b61bd440086b90eda0a1c39d84d309ae1de40ac894d015e44b4139840907ba21462b288a906a5200616d86f5100213fc8398273096e12d43bc894d1036059c21680b7017e22a49c58cd490030b6c37a81230772233c46888d3219a43cca3385a1118e4acc3be80b70e3e13143a187450c462f442b48165020e17342c9880111e230dc18e803701f61fec28d80bf1435200605f8c848b9b048c2e688f1186e00dc2a188008b9b22a46354349824a1f6c038802f0692173462488d10b42329c65684f909be32c464c8c3704a60ca459683732af6178c5e280b313f9173616d86f522ce334c46790cd21e64acc262816508f21df43119467016e234c8f88cdb0b9a214465283ad080e10acaa3937a99b717342ca8ca499a741cc13984311a35173616d9467016e214484c8c728693049401780710fb60d245e280b30b9932c63618c98989346248398d20965b22a463a43498dea0b6c8b3834924ce0b6c37a88cf21e6519c3be80b70c462f4442843498dea0b6c8b3834909fe41cc13984b7096a337c20d87791a0a25341d68c49255d0d2616d86f522ce233c879946725661df405b84c50c462f44454834890a302fc6464349a97a336a092c02f0fb601c409291dd1b0e0ca49b384a30692214459691892a6234b2596c4a326ce45cc35c8d8706520d244698ca708564e9a428c4a326ce361c194834918e9131e050854e86931bd416d9167069209cc216843119cd0d2637a82db22ce045446788d3219a43cc8f892b3098a059409d847900d6214463941258fb647743ed8071005e32c409291891659049603887db26ce45cc6c38323005e32c463a85610692049464783ad086e19141f085f90db22eac29d41259b0e0ca4092434991a647c403887db26ce45cc6c38323005e32c463a834902a202ac1eb8cd3191e13cc26381190db21d44299953f0c7d049646991f10249334e6c38329024b128c08a841306b204941c24cb19b0e0ca4251811505b632c493388cf11a6433487991f1256613140b2813b08f201ac4284cb18dea0b6c8b3936718e5312640d949e974f10b42188cb093fb0f8c1f283ad089d278608a8d58918b01dc8ff451789be145a11bc60908820f72038cba724ce01c446988c7119e471c8668ba701fa13e4624865f0b2a10ac11b8c6302b204fc26b89fd118a3194378847b02ca4e1c16a89e118b132ce2f1957a989301c446885a10fb603f46248c6318be47743048c5b02b23f7426b83290eda1ae461b4c4980e2234c4678ba7005e1f6c07e80ab016602bc6248cb3141228145f88c6499671bd487983730232318c5048a0518be009c30481c519661ae43b6876f0e76134c3a592970d0e4acc0ff869505aa0922659c8c70e3e162c03b90c898934774631407189be1d4c46991f1118e234474a88cf21e643345d387db024600bc14483b901fa1c6427c8c490cbe165421587c51766529c626813f09ae01c44e7871f02ca319437893569893137c01787db01fa13e462f8c4d189243146324c498ea6233c87987190ee21bd439e87770f7e188c6244c4d8d721b0c8b98c5a9893234c46388d11d2a1c7c3ab858b263908de07e82369757066ca804ba78fb600bc07e88a918a90a9e0cd82a693fb1c643b886f50f863ef2370c3ad080511ce30a876c805f00bc370847290270afc08582d711ae0c1461d87eb0df21fa427f8273096e19c440990788fd31be408588cf11a6433442a88c702d20a9439282d100a215b46d5886488e700bc23980fd0fb6317c8348c5f0fd21be408584ef119e234c4638a09140a316c22988bf06ae0dd463188c50b16165462a84ad010642b41ce839f02260d0c1eb8200918b1c7c35c8fa517650dd61ab86c3250e1c7c19483750b163154443c4ad20f91fa68ee81f10fd24624a988cb28fd345cc35c81f10df2) (ReplayFast.packedGroup 6 0x41dc09d87910202188c32d8e671821045e08b91dd0ea6137427f86f7218a13743a38c13181a27bc4f590a924221ae460b876d04a632ca08bc1170512369a08bd1dd0ea602d60d08c7880ff01041a4800b00fe1f6c45491dd024602d408b8c9909ba31d485486b9050e06945e2411789ba13fc46991f1118e23442d088a1119e43cc86687530dea0b6ca3392b30efa131426087430e8a059423c8109020e0cb421390cd05b643cc95984c502ca041c08487450e861cec26086f50efa519c08b831d06560cdc19a8a0b01721f1c92581bb0ff615cc314856901f63be477e846718dd0cb626e8c6b144e288c21380b906620cbc19687d72496247c2b486cb0e3d0cc61c280d3078902d605a8c830dea31e426d9073119e23444698a171426319c86690f328ce16848f8842d25661df405d80b9098a1d0c3a281bb02ca52b408383af06660cc43e3924b0ff615cc314856901f63be477e8c7d08cf1a4c77d43af89b630dc233838507061b14015858e822f27e4a7383c2816b0b6c641407f80820d243a9800b01fa50c430791dd00fe137427f88cf0dee43cc29080fd001601043078349075e12b43a991dd00fe137427f8427119e43340ae82f5286200a438c84f9016a1f0c3b58769208638842f186d7089a0d9408b8159027e13540b28167020202dc90484070afe1c5a08bc0a102a2045a05ad4310ea6477403f84dd09fe1bdc46790cd016a056409f84d502ce52f405b92af182102d68ee87e501690ebea18875323ba01fc26e84ff0dee233c8798c1302ba0bd438c84f9084e303419590a90d720ebc290c73b256630721d7c7690eda1f0c4af868f206901fe03f81a1a0e61bdc6074117895a137427f88d11142109c1e483a309b2123483a40b5810616fc379407f985a48f467a404181fa0d24005807f0fb6477462b804102321c4c08a9243016a045c25690ad1aee410208bc4f92ada109426e84ff11a2168438c8451022e0c8c52f82ab14aa35c41d741178e8e045c3a395552b0902d63898115248647743a380b5242212b46bb404181fa002c1a4807f0fb6315c26e84ff11a6231c46885a1119e471c86691dd0e8e282462d804102b204fc0a58149183e0684290855f0d722eac0418287215a06a4880455f89f230dc38f83290b61148627c956d084a137427f88cf219a316c46991f111a2228462a8595065642a41c186b908f21db40b185e32af603541e341a189aa04fc32f80b50342565c52c404181fa002c1a4807f0fb6315c26e84ff119e433450488d3118e471c8ee8747005213e405081510fca157c2c9956d0b4a307c2d8871f0d720a1c141876d0426010429092e708ba09ea2d8c4ad0b16020c66b45a5884a137427f88d3118e234445084c30792302c2f186f90eda2ecc35c81a504ae020c89c871e8b271d1c3ca92110ed6008400993fe8abf137427f8c5b11a222843a3802909f202d462a8ba708a2164a05ac4dd0e8e1e5452e8a532a5a1da203fc0fd069200a4005871909f21f6c62b84dd09fe236c3fc8a0514121fa408c811500fe133c269874b0e9204dc05080b5095a42b4035803b00f2009c0488c4b23ea1ba49ef82870abe1dbc3e192af18b10ebe4fc8ff90e3a412205ac0a123ba315c26e87e909fe233c62d8a09140a234c8f888d11142433438c84f918aa4e8420f90a9065649ec35c83c7078a0a1c2f184c300821dbc3e185a5089202d41d7924e816b010405b809102ce02d416a95a68b4b1c6427c87c306561374854841f09fe233c5048a0511a647c446885a1219a3fe48ed871d08f241240b18c590d0602dc6f1407fa3ba315c3f48115141228142d285b1215a01e403f82008b4b477462b87e9022a04645048a050b6242b401d85a48fd3319491e8c0a8fcb010c94645b198b61c6462a84dd09f242a435c87690f863c9c3b643758b620dd2379c4ad289604ea2d2c0791711164e19583c51c4a467a234d37103d50dd62d2853a8693057427c80fd0316002c1a4837508d2164c8628ca51026306a2c9c37508d21c6427c87c50fd6369c2c9871305de1e3c32d844d084e432a2c9d18911aa46e43f584df182e10942f682532af619e45cf8c0d0b16020c0d2825703d511a62348c8109ba13fc46788d111a643cc45091f10b2632b437a82db28ce109c3bc84c5098222a4a56896f10d9164e60d923d102634b2234c4df2312233c87993c519061f9465385ed0de50dd638c84f908d255b44688e950b26318c26f8c5706ea17b44858c4d0e761d5a1bac46911a6231c4688e951142233c27c956d09de137c62b84250bda31346058757053e042c37c84bd065222fc6c3837518b5164e23488d11d2a318c6268c572ac2137cab3434b8d72420a1a4c15d09f203f40c5800b0692164c862834b1902306c21382bf05ae30ec3f4827286971c6426f87eb181e2e7c12d834b13ee304c8548e3118190d2e1a591730db2361c69e86a5029209ec13f45938b2620044288c81195a325c26e84270dea0b6c95a9073098a130446788d111a6565ca569467114247c464680b70c9a46b4436cc81084e3ffc639930920d921468c488cf21e64f1464c8c8325562cb2400c7e5195a48f460d47e5a3121fac4678c1d21e64f1237bc2bf05ae1fa461d45cd857e0b5c18245938946164c08a813b010636f22c9d1730d72497460d8c1d28624a921a4c0fd0016))) (q (ReplayFast.packedGroup 6 0x1cc255855f1602329c08190690862233c46d90cd0ff207c464c825d191e42641b28433016e17ac9f8425d919e23fc16a91c708624334988835f017e23442d08a4b149e12ac1d7806b00de170412e846706221eac656455f82ba13e40c581f10abe2bdc57d84db20e610c45eb88cf15c243348e389c715ea16c41709099275a090c2e08db31241181613e895c8abf07c42bf855f081210c40ff8a39146a305c64983ad21324eb438590730c46233c40082d5018e090c15c8903015e489a2afc1f102ba13e40c582730abe426405b843306ca12ac1d785eb80d64d722afc00b0afe09cc46785eb238e433417b8605138e321450d8a1f0abe2172302cc89017e0ebc2afc06b0e2d07fe218841b191101ce1a3815d09f2062c17b863f04e6234c4048bf103fe2c045278a4b193231d4081807500e604ac07b83af017202ec3e3881f0fce21841dc81d10596029c059828d0abd07fe0ff83470c7e09cc467917515c217e40ae84f903160b84385896512d218149ec86cd138907fe5f885f902ba13e40c582f703fe1eacace81d08c0b0b8412e895d241e1b3497b41ff8bf2002c0ae84f903160d1c31f827317e2233c8ba86a90e16040c30287db11a6202417b89d500ea2f9c09583af017202ec0ff8a43148e325c03980f70f9507fe31f8075075e02dc00588cf22ea1aa446991f121e61cf412e82e103fd12361ab84772686101a0ffc1bb05620ae4123824f04ee123431186530eee1d4423b8c01070e052c2c5952103fd275646791750d5218fc17b8a0b141e31ac42e89d513b9217608188d31012485c09583af01ee03e442e49d585c22844506870b00d61b3490789c58e522f72354c10311a6202431f82f7182630346ed89e913da01cc35447db820618fc13988d310120bdc6428c691436287c03980750d532f9c5e8812a8d3f02e4898463f886210b46374605a38e43344e3938718dd17ae8e390cd182e271c6084347868e233c83985f902ba13e40c585eb17124b2c64c8af70afe304a2f5d2670d5227148c48c72868f2fc42fc8605068e17ac83994cf190917ae220815d09f2062c2f5815d09f218fc0c545eb8b76471c86687b5020617ac8ba8c8f08361a7c73345eb91a2168425585bb0f6a274c2ac84950e161ae41cb85eb182518165f886050d5341cc9338c6a8c0b057427c818b0bf2181458087b522ea2754570460582ba13e40c585f90c0a10dc1d687b514b210b403a83af016e10042de848325f118163ed86a922ea1ed43028bf718212fc623785f8971312843da84410b760cfc97c839694b331d48ba87b513aa30324e2c7b50c121b743b746a9a38e43345808c750d52323a3edc41b085a31a231fc7b515ea1816a8d88fe8bf3002c30285f9119e41cc64a45f98016057427c818b05ee17e43028b890c7e471c8668afd147a290452c8ca314ba2714081843111b613cc1d69099275a1fe405b93f102c6194c32c806b027e483c2dc8eb508b64c1231fcc710fb6234c404842d15fa32ac51d8a3f192a2cb431f810317ce15fc0398bd181ee0ebc42ec0b901761f2e3e5885d058d2e26302815d09f2062c2fc82f721d2511252ed069194527166558ca3191610c44e346058016057427c818b0bf2473c52c45f9801617e452c84f90f7605744ee818a8bf3002c4e283ad086e17e489b85a509fe31c42168afd165a4a241d745f98016271452c86050bf118fe57e8b2d020604aa302c4f308ae135c184843702322eac0ac80ab015e009c1b6863f1ea21d4435a82828bf3181422b83ad086e1914600815107be0f8419185f9175645124e2c15d09f2062c0058a5d1916106c1398afd083602fc1d7806b138a2cb6638807515f929760058a5995fa30642bf8caa94a70b6c31688008db7196432986db210115860858560944f02fc6c48862944730042448c3124c202dc204911909f9218e05f841b115213f416a88cf0f2243348e3862310c527e605f841b2b3127de70888da92df45d4ac7411b86b2046a4a1c60d07c5247e16d8e4091ff106c197447582ce05a426284749153106c27e832f119d21b6306844107c11a7e31182610d3d214620d80bf11be0d64467811b238e23fa409c94310e5200686690f30ef61df42628d8e8ff70b6c439887b11ae43cc896940f08e91fa6384873683d306fc0f447e5a28204aa3edd07304e610c468c471d864e0c8c1f147178b82483a37bc73d0eb91bce2de81ea8d9734bc2bf8c4e8d771df423b8de68d030af49e8462b8e7a1dea307c805101243348ce45eb865230da2d8d09904624eb22d2c4df09b6347a2c9c7a30d01163e896881b219d15fe08182dd0e022f5c69d84b7210d1586380908688cf10c408180bf0d764c440b1862b0c4e0d5c0a18141073a1f5c1948467186d01ce03980f90255157e0d28eae8a434fb4233c6bf0d8e230a1d7c10311b61fe44698809119e43342f5812e866715841ee4331817e37ea197d1c7219a02fc0b4816708f2496a196c10302d106863da8310822f1c4c17794dd281502d669d81030dea531c9bb407f892e0ae2020c7472b0a555432b955c80170d2403f804101fa00a400584f902ba062c08b88a9022e12b48ee87470ea602d426e84ff119e1bdc86689ef13d60684041813b0202043c0b2813f02b245640568b9e8343109c26e84ff119e471c86687530dee1d1c16a84ad0106) (q (ReplayFast.packedGroup 6 0x23aa092c2db08e901ce09280730306499c8398c5526ce316a185c7470f26196c9be41ff822a1c2c9214125824a07fc0c1830b0cde16d4631466f8f2656745d945b5824a019c0ff830b0b6a196c33795848b6b137c092818300ce07fc1858707119e4334605865b0b6a19be26b84cf0cb61c1c0c18a05141212bc279866f1c6e126c0878113004e02bc0ac466f8e9e1c1c5028a0906d644d4a4c8a05141244822dac10b09e61e4416a922b027e288a1afc7070f364e62185c125030631940ff84af11b61fe446991f111a23a542d088cf00ce45d460581150e160c2c62f843106be19bc2da91e88cdf42649d68243048a0ae22dac1832362316c62f8431140a282425785b50e6a19bc3a4874b179919be0c18473176516d625784f309f21ae436787610eca30dc36d8329027627f47ee806b01424bec618435f8e16045425783ad09f2318c3e084df2ac2479c399858b0d721d5c2f18bb301660f841f1843306523154902813a86171c2c25785bd13c2097c4ae827d0e6907fe092818300163182092c07309f205740c5806700de002c57e811b8f3e1c1c5fe406780ce106c1af81ff0236287451088f900ce106c1af81ff0236323c38b87cb191901c689a940a80cf019c1af811b00e22b5464291b1061501c60338a1d14420d7c0c18c59023619bc27c88f9177202cc46790cd143a2884a538137027e13540a59079024a3044038940b0da642fa033c627023619bc1af82d52366019c185cad509fa499c26f8c7326ce325a033c11b0cde0b548d9830b05ae1c1c27a835f095e233c46d86a906221fe4311879b0f22133c26984d70b6a306c5248a4500ce32922dac11b06be19bc1858707119e0c4446d87f905aa1aa4311879111a211bc2da84d709a6133c3cd85a1238e433405f84f5095e137c3e887db022a490c6bb8c4b0fce44d437187348fb70b5c4f78c1713d6094c3f380e900d64a523e8c79b05aa12bc3e881150fb622ba3e8c2d7017e12bc6068c1708ce094c08087d08b6b135c26984cf0f360b5c16a870709ea12bc5148a251826324c033c1150572094c45781b500ce27d489a8371014216d41a0929907c51f6e38384f5095e0ae409d805d036a0dc2185c35f0306046c3ed8ad518b646c49b38c63061631523edc35f03062814504811b0cde1c1c25784f9119e234486691c7065e1aa418885a105aa188c3cd87930f22318c26784d309ae137c3ed936718b61f9c41a88af06ce44d40928bb2906b04cc94a47e78b6a16a489a47db8e0e12bc62a84670202042c4578c0b0572071c0e283708cdf0d7c33787db15aa32149b3926718d11f6e46d87f9119e0d7c0c1866f023612bc62c8c8f144228748ba8c110e2e32343e58c8904a6045409d88c500d601f46b147cb943a28843e3c4af236911d687990cd08e91c5e1af818318b216bc5dc86d1827e529a359cc650c5a317a337d4cf02360d7c0c188cf065e19bc38582d51cd11aa68e390cd07dd19bea18956a86bf046c03784f902ba062c039866f083610b42188b0706be2c62337c06f023619bc03984f902ba062c4b989710e0e1e7c27c82e9068e1e2c3c784d30e9a448c0928ad28cdf01cc38384f902ba062c3cf866f0e8e27e2337c07309f205740c5879f0e0e0c44467806f28de2bfa188c0bf219a471c19782d50f1e188c9b0411b8cde0c440c1800b18c2322c20d80bf0d521acc19788cf15aa32549b38c7111be046c25b81668d671d1c20d82d718321c4cac28623144e471c90c46a98306002c6308ca909be22a416b90c5183119be1888183001632ac6308c8b0caf0b6c31fc41b0c4f0cbc46794ce862301bc0058afc80df13e40ae8123031601cc037897d024601cc27c815d031601bc3cf870717fa0c42037c4f902ba048c0c580731b9201ba2fcc6951fc517ae3cb88348b2750c433744b985d2164a1e7c3cf24f9013e25c804e8b630dcc9854377820a0dda2d7c4df1bc9157e20b946c8a431e6c2d74467882e4e1a1d7c40b1ced0c46039806f02ba13e40c583af0622433446784670a4212ac383879f09ea0ba43c7878b0cae134c26b874d0abe10242188a8b1512448c1a0872f07b9157e27e8ad509be34145468a8f0da211aa290c7070f3e1482233c311219a233c1d7807300de1c1c0ae84f903161e7c290846709fa2b5426f846f1a09148605f841b28464f5a188c3af00e601bc383815d09f2062c3cf831088cf10c42168cd8862313e40ff831105d22874510878f0f16195c2699135024a2ee21d7c15d09f2062c039834700dd0d7e38389d2868f1c1c3cf8c2a8623040c05f816302d212dc16a84fd0f1e233c3118d228617137c46f406f80e6002c65484df061601bcad28c8b0622106c9c04311948228f408184f509f2322c05f841b02c605a427e813f05aa233c8e393111cce0d5c311878d0f1e133c269848509321c4c38886b313be11040928bc080df002c65484df061601cc0ae84f903160bdc3d18a5d194601bcad28c8a80df234446791c7219a10c41b98ca9147e28ec08180bf2622399c0b183af06be0d743138143028201bc3eb81f10a423252185c10300e6057427c818b001631c4596842d11be214446788db191643343fc83ad06164fc405b82e90cb60c369a7878e86170eb4185830d075e02dc32d95a2823710b405f811a84bb04dc3b44073868e17e40ae84f90316) (ReplayFast.packedGroup 6 0x47445db8bb30cbe18742f684a50a161024a4d82f9294538765d98f3505862f026ddd335177d2f8e0258ab496731b1435e947a83032ed459c814703012ce6252916523a22f8c5a08b350f6e4cd43e584e51c3e2cfc59e8e1d0f4a2cdc5a1935326261cf459c89470d8636ea5f1c4a522ca47448738be30f6e4cd43e58e1f0a162f845ef87a517b610245f280bf26260fc44a588ad26c5439e27c87b701fe2f02871c62d28c9434e08e870b25dd157e2af8891097e4d62867c3591bfd432e17895348ecf02fc20b835902064cec8b546858e8e1b9c74d93dd090a46fc3428766a18f01d499850b9967a2cfc2ca8b32a167065c0ca81e2836b439c0da45a38e12168c39b431784c20c5a5e7c6df179e0c6225cc5550971270600e802502424d2a3f3c70709561f9c39b44b98e0e312c4e0878a85d70bac25c912b09ae4cda856cacb02162ad23f9c0750fe645aa301c7470c0542868a08c00a11f2f7c21e8bda88fb0d6423e438d87ae0e3283bc59b20ee239a841c56d0b36533486943d180860f44973507d871e0d3c0424d5381de354a702c56d1c0941de48d8490a0eb118c01b86a69113040c1618595085e01d444450718df24d32807d00f202d288e511916aa0b74e440a750478ea60d22820c6f9057e4e94937500b85b620021a7d293069d3ffe0c2928087e320744a78819115a02fc31683f09feb12ac3858ff49ff30b6c40091ae82a7021401d81529fcb1ebca1a4cd399a62b527f1c4131fc652ec8e388ad119e252c27e84b525653f8e37a84c109664ad27dec6c30dea4fe27c1c74925d93806375847122d23804abf4f71a01613fa7a8c6c311e10c36a19830c9e9b02140034f318eaa0f1a795c43507bd3c9e20b92a29e0f0cd41e14f038822565277ec07d02753bee37291729df319a427e4ed3816e196c37046518ca24dfa766c32b283d3ad603a8f3099ab05e466a435b8dbe1dbc3b48caf06b6156273cc6df0e8e1e4c3b44e778e8e45a2734c10305865352733c8c724dd176e253850b0b82112a1dbc5db076d390640495889c6337b400f87bc9c432a2c20049df830e277a2e7c19b032e0ac2002c5730b9e001246cc91b11ea434c28a88d89c2305e48424e05836e53342cc4dff85b6040c49f4df9801603fa2a9c5530c2d30c62798c309bcb0bcc067879109a6135c203849702ed372e05981369b8f043c88d4dbd8dbe4f326d9c41d22bd2a760c18a9c9b130afc859401f803e46440c284a9027204d408781d91c7135a616b8c18975306145d484a922c6012a671c15b014213842f6926f0d862a4c4934cdb830a47ea5d4c1852322336c6e18ba92225336e66d8dec803f06140ad84a9030a4eac00f4cdb8f4a2eca00fc4a9030a37b494087a1003e46448b18cdb1c5e04e4799813519c6043c6c480271b0e14d413d85b4803f38bc04880ab0046008400f800f09ea112c6b490a10f06456409c4d69892e04e204bc4f50f06025c6b484d89b5735c452a40a7a1c6029a6d3d44909b1026604c814701a136261eb838f23f60d3a6c1c1970332092a6bbc6c316b935d608791589ad317641fb83b6953b04544158b6f090a2a724e9c49313a5358e1958e789a9b16e40d581e687d7107435441b9805a0fac0dc4d2f8c5a107439e8d65120a34b68e390f3229211dc3bb418183020552691c07d035211a2690c7b927c5347e173817b061d27363cf89cc9a371eac8014d178c161e9c6e34d05a7620c0a681c43d252133d60d28bcd03c51b8621a86e099db129c3d48cdf82fa3a6a3afc2ef0ebd33760c194bf22364ee4054910499b71e746f64cd985e648a266ac1112235334e50d88ce86930d240254717823a1c5a660c4a70f5247a25eec2ed17b915e63b485590e6615e48fa4cbb857a42ca659c11d27f517ae0be85ea8c9f193c3c84333888618243d6876b0ede37fc26983329963248ca9d4caf8dc6154c2ac4c4da922372ca6c8f2a98971c1c3c74c49aa5611c489983db093e4d02616c55706a51a9e35380ef21e9210642090629857101c225483d9e523b6406a8eac906720cc01a80391e0520ce77b80371f050646419883d000b06dc0028190983f40fc7a68507208d300615e93fc97fb042c0b44bf7894a14225f8c497090604e252ec8a114b92f7608e8bd1819e2e9e0a3817697130ee422f832b29ca395a596c7ad27d12a460568158951f2a2c66b8450951b0d9c1ce4a8b8956129c2284a898c5a286a334d49501cd0efe88583bf21d50c5e17383168ccb19a47f286651fc119a6334866720a505d6088817f02e929761958a59a67e0f12523c53f0ada0e04335859a944f106ca374a2388f20e1a50fc2532171287627b8d82902711ec4094a1ba38e43cc1f849f985b61cf43bd813d23ed27d6361911c93c30b0c39049df8f4a52124eac183232d274e26b814922b1271632487471ad125f6253850892e712bc3994971828e05ca0dac1b5279123fe3a387970ed122be38082a49153096c320869890bb13ac26e93a2906b10b4a5247db8e261e421f8c3f307e211dc975416b8fb61de44a4894d1122206c25f816a8fb7131425e90c702d51f4646986f5020a0b649a6477f88361aa490c43f582d2059c23c847b098613141fa916f0efd1f2e0c38e9a8e2f05f483846db974e32bc2178cc08d9f129c3ce8e9a8cdf094c8e093d48b6b2a4414144758d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b545248de7a96a28a25eac6230c5a2f545284daf85b2379a6d2c103017e106c9eb95929b271b0c54a42eb8f460baa6b7c60b0d31357e06880bf1db1355620c844f1ec525d64ba86c312f5345e54b86c3155934563618a7499a705eca434c3f89ee044491482f31a29307e24f912e980f267c07f8a7a980b398c37b4c03823a2e9a5ffc49f1ba52fce3618a5e97db12746e9494386460c9c059894284d30c8c19284a5088a09a25f5c97b00ea29d247fc323296a345c0e888fe97c311bc54a4bdb827e311a5ecc2e9292d2f56383879f28410c5e04185c11b2505fe0bf83168f1708bc3c54bcf80ea392a5e5c4a709ee11640a38cdf19da1e741844bb18c5a307a5d6c7b31bd92cfe0888dce966f11146be4b2d88de2a5a56dc4a70f66453a56cc323064e0f72565c7070f3644aa4ecc0b30e39275e16186f524dd270e3aa83c28b6b0c8c29a8d870b6918e627884a7269518de38584f7023a4d2a264c4cf0992126a2a5c5c70a9617c487094c88a2b18dc28a8638937f040c86349b38c0e35521a7c3d7069d04b608282c129d204b247fc7b5179d1f8e2de86988d0b0b54a214443883218b466941538666054a1adc1050d090cce0be943c82a7054c0c38b3102a60ccc5e18bb3030a0d6c5cf82d7021613e43f18ad9238a2b3c2218ad101fe2b6c947843d17f62b4a221c7ad238a453c221849d25e91f8e5d982d709f20af43f180ff11f623fc8e287ad178a2f248f78485229e2f6c3b38bca91ff1c6427c8c0518061e5c8488bd300ea1d9c8468ed317d123ee37c82d7021630fa3f1c7e30f522fb23f1c7e311f62ffc8e28bd491f72efc25391c5138626fc8da47e382160af416b868514a61d9c8b58805100e433445094eb20f2035406d84b709861f8c2f183c911f618245ff89d913ae300c32888fe91f72f84847928e8fc71dac3a38bc486b72ecc27c865f06b603fc3f18acb11f62e8c4448e6917422ec43cb90908fc713e407f8bb30fc61e5c16b810b08fa094c2e69245135f41c443b47e3857e1be416b810b04a61734a6a8877269a2b7a1adc2530fc626cc4d78bad0f520d6a50fc305238645aa3f1c10b05ae2b3415e8685060a21cc866917529d602fc5e0928f0fc64dfc32d8bb88fc72f6421c93e08d0b01d415e850d9c8204ba113c25305b20fd48d7416b8582041437c82d92b15054e5e1833302a612a428584090a1a37ac5d98d5f20d613e40b58b2f182e2ec45d6822701fe2e9421a8ba282d712a42868deb1766357c05e837320d605ac59f8b43167a42e415f82d9143d05ae254850b0a1a37ac5d98d5f20d602f44ee8bc1021613bc27c86f908fa3014601843517d20d6405f816a88fb1be415f825322c242d42e6415397860ccc56680bd06e641ac03a8153167e2cbc08292a7259e1be43f190b90f5a2cb46d28da308fa2cda0a9d06b180e054c3428bad1e760af46b74685980e02f4287906b17e62fac3428f670b2a2efa5f9c0bd20d62fcc6b7cf2f1765301e83580bd0f621eb43cb8bb317d62fce5298c1711122eb2529c10322ea0af45294beb980e2ec456f8e491805277616b82db17610cce5e1833325c62f12199c333178520f61ac84150c5a51ac96945db80ea16542179161125a24bc85881ef14450cce8c88acd107a2ecc8c885db0666054c8358d6e907b1ec44ee4153817a0dcc3d68b2d27c601d472f825f256e20f402c809902a50cce2ed8daf238a1eb469f8beb25be0ccc5ea807525ea2fcc5ea8be108460cac96b8006866713e407f8333176d2fae2ed8187176636bc69f91c509f2110c21e8beb1b7703fc5db4beb97aa2f848678bea9a7f1eb469f4daf9b5e34fc0c38bb31ade176a6d7c5db030e2ecc3d48d6f977e2f046a1c2531cd134fe25391e88bb7176c604c17d166130165ff80ff17bd2fd636b8f8297db1eb45ff4be38a0e3f425d7c70b12ad2d06385939686f3041437c91e106f24a9a56ec06b19ad2ad62518d4294b3402c86b4a53900a45aa445c10b111622ba4b8c79b2ae9256e16c9175057a46ba4abc4a70f664e5a372c41d044d1aee3728e0a87eb43cc8e3862d083a1aea05ec0bd1c5e2ed2113c2db030108860888e10830318b41f880bf07e902f65da81811b7608848e88ad1094a2ecc9ee8e1f15a6094c05e8add1a5e2b7c3ce8adb287a2f8a05ec2530a1610244ab895b15a213e4835916315b62b7c07f86f50c5a2ad452989491296231c42b88ad237250dc8a486771c0e02dc05e847906ba16442f3908512e2047416a8acb057e556c4578d3f054108866dd91d1094a060427c8e1f0a1608848359163176e2ee45d98409044e301c07f943d16851186118822f12e1089e23082270dea1c0452c4461820602fc16d83f102d1089e23088730c5a094c529894b115a50dc05b8227060a0b0c15e8a59967e4ccc5d64a538efa0b645cf85dba6662cc2230c62d238e43cc5298a1b229202dc23b877d044f0b544b88b308443197c8e8861d094a142c2048e1f1766094c5db8f3508c217b4a708f4b045e0884113822d1c3a176c7b48f1b1e2a3b5c7b285691b5d11865d9850b08122fb42308baf26662d0408180f1017e30140b486cf07e23022230c3a504a6142c20482bd060a21cc43a887721e60cbc4508b41028e118460286cf181218b4380877c88c320244638105256241ec6b78bf508c2118c52c4f359786) (q (ReplayFast.packedGroup 6 0x151401a945086f34f3c7f5437184aa1f54875434986e60dc20c4c2f30cb6033c1868de50f02193a0bfcd93154505d60d2937081fb12148df405380a605d40c4817f06f20d243d880fc869305d40c4817f06920de438c83f3030e1eea1f9c18902fe05d402983790f7203f21bcc34914a205fc0c4805314420de43d887af146228e4316877e86f305d40c4817f0692294452483790f7228c495282d529da26ea1bcc3490a6229440c481750e3228842958a390f7619743168bed14921c6429a852314521bbc3618f6e869305fc0c4805302ea288427587a50f321e8c5188a491472137c20c84fd119e234c4638809069211ac4b483f313de48ec1bc8a2887e728840ba8053031205fc3d287990f460d242358969146228e420c8a490e3214d429183f314521bbc92a86c31baa491c79c81d91cb90fce510817500a606240bf87a50f3211ac4b48a310206292426f8dd3093e2144508437986460fcc1bc849f142111ae38c8535004a344413d85b486931e9407ec0fd146105fe504818900a605740ba8a2100460074068817f1462106c313877f05b60b5c3118a5113de56143a3834882ff28240ae846b12d20b0c3b38a1104d228e4372841d14a21e5c0258507144e05fa235c4a909f203fc0c28ba91432294468486e514710626235818900a605d45108a31141237b407f896914320b0c8488767142111ae0ba8053001618c20c4c05302ea1aa4235826900a605740ba8719144214d40118523003a03443e58dd91bd606245148a490dde50b23e5ca11017e005400e8969010a2f3a354c6a9146111ae23581751462014c354c0fd0c63014c0ae8a21004600746af446b947205d438c87cb030e129450882ab2855014e4c98053146228740be8d9a882722ac4a4883c80a7264ca1f8052846f1be408288be80a7264c0ba8a21064628240298969082611ac35c8237183e28a211bca0912d228840ba841308d60b0c11b84ff06e61b0c52488d3118e233c87982c312a20c6c6c28a51143a1bd439d872525fa1ddc318862f167111ae0ba8a21058608dc27f88d3118e556c4f089ef0dea04749fd8a50846f0c8c19384b509ba136c26f8a191452292423582371b0a1ae451c90e314a1104e504896905862844209827311a620248f888c706b201d45f3838502624c0423192bb14510de695391e106f20dfc6d04053932628240ba8a21064604440a38d87245205e47088a2905aa02dc26d86a9142252bc7f188d314a2231c6c288e31492014c4f746a9932612b40bc81750e324ccc61f46379a2a29b21f9c91120f505d61f9817513250fce31b83f31482288435489c114a22cdc4b88a38966f1e742788d7912d21c2c05f841d04a60c443f880e900ea3fd45084a2786460c9c298852307ba0f7c0598618938327041f98a410d5213c46bc8a2112d228e456d8b371432433c50849c18dca2882354c6a913dd060620e81808d530bdc1f981751482288408582d70d520bd44e08a49251e10245138adb166e28645fd8a10944f294451085310a5628e432e8bb09383294416b84f108b21d4c6fb894d10360c2409f922a8d53129c27887070f3a37b44e043f1883a0fc20bac17514622f2c5204227857a089a31bca4107e61edc50443f382ea28c218bc40d09ba11dc27e936d22910bae139900b119d05d61f98a41144205d4175863714920c5c4c9863f0d52282416b89ef12e22942354c34714a10c5e18b841b0e7a264c313946f1bf60b6c46791c71432480c50889ef2596282231bc2eb003a008c06884f914420c8c1928637089212ac2dd839d00d60c5c354899291ff236c3fc80e48d531e9c19194b5083628a456a88cf11b61aa43fc862301d209446b789ba8c6f0c8ca5a841b1afa264c05f8eef143228a41958a1085d728841758317817e264a175c2eb09f2113400e802301a2288420d85310a5628e477a87930cba3bcc3168a5085d713e4226801d00460344510841b02ff148c2988617143229244c98a39017e17b4778417594820fcc0ba8acb05d629240ba817f062e23fc504431794321374510841b09fa233c8798a5105d629240ba87a7064652d451484f9062e27bc31b84ab142211246ad4317a1b21cec50e417f94a20bac52481750f4e13dc27c8a21095e04446bc934b13de1bc40bf8a09144e0b6446790f30efa188c2de831704be50520bac4f906460c940ba42eb89f20c8c19282eb02eb11340ba8a11095617041cb42eb85d6288427b8a191412289c46788d321e647c45ea8a2919a627bc31b8d79095625a450880751d99334e6fb8acb14a12f561918d7a85d71ed40bd82e305d627bc528870122ce0b546694b3f84ce06821f6c4dd07d90fce52084f91442106c7038a3902ea28441f988cf11a643344048b3f12d236bc4c980bf1b4a040c5ea93591412062c09f84b704a64cfc77c4daf89560c8c192863713de04142e0839d00d604bc15e943f14112cfe7038175062e2842227c62d0e021dda1f9c32315aa28a4a5a946f149105d627c8a3914420dcc2278e1f12d205d4467926682eb0d6420d91c702ea0fcca5d862d17aa12cc5288a091b9e38720bad0f3238e12bc05b80bf13262cfc31b817514a227bc6d78a089c3f0dcc20d8015003a048c03a8f4c9c0f250c4dd4dcf944e233c05f8851024a04046e78a50944f106c1918a271c0d387659f89929c0f) (ReplayFast.packedGroup 6 0x34c2019c033014e0ce2045c08b028945362ae9340905f20bcaac5149905a20844384b05960a2aea8a3c57500ae06da6a4c03b02b10dc62b683708b2f35242cb506fa0de3282230c461080d45160a38188960b2c1458551418e0e255a3f0c7e115f944e689c8b5ea11f423c5ae513998f603fc64e513189ca1bda695c0ff1a5544ae8958c82a25f2d8465382db18bd44ae16d8c56a24714fc70245df8bbe1d42452cc5b114a318288cc03b1201071e38a81c69b5b36b4189456185ba1582207c62d081d104e209859522a907ce2ed847b03e51ace3598c58a2271cf46554dc584ce3712301c603177d1c9637c82bf0e4924e63b2893912c1391612d8e44a21f39bc0698ee0a21b15cc0db95190c65442e9e5821ca20f1d1c6874a1b8c5a286a882c2bf1c3d20f620a859510790f4e15f83d2a2031be415f90b6a08b06fc6f54f81882a560a1fac2d507e93d26822903d0a0e3d2241ec62d0cee24148e390f3107923b616c88ed135f04144d746c98cc21b221a7c043069d222e16e888a9bc715cc31a4c1f9bca378a157c6e32931008638582ae801f003c010492b864a24aa07ec79701f9190e01681a28c4f1e7460f4017802e189a1c6c043071918f6321863d0c92014c29d4a5d89c229724e6c70713992e261b98b889aeb10bc7c04493892635d24dfc417137d43c638a90f0a1ff1f741cf50f785da3c6a87ac075082e001a878c4950e1e4b72725c0d51c9536c63768db0984313cc38a8c2088170e94205492b8a4614d449546038f2a180a874c325064e398a665cccb22fd439e15e846b85ae11aa871c42712dd102e20592a2848342cc3208241209d438617795850b9e3d9a86dd1212799435e12982ad85b20ab21d7c329075d432e217915a9b7b1e9c6de50c7a21e419a85cc40d2b2250e285ac70b0e691f6622b93b30fb142c620080529e9717b47a54247832e066412350a985b62d8a84fc239202541be16c8c1492571904193906f00a50d862dd84ab125504363e788e1021a0d844484107820e492a82dc73b228d0ad617682b5057209d40e2905aa11f2d5c1958b5899770af465d508d885e4532845c40901d141d67b783e507c20d049785071886a4982422c25710893f8e93486788387070c0f14f838f42453a7b7c61321b53cd621a921484cb099479a4ef58f1e3bd43c84f69a37e17fc8bc424d85e60932009c01b0026021484f4f678cb6014c8914f65a26a4df225cc4f523ce07fc6bc82ef097225ca7a6c1bf22693d2e21286749e731ae4a694f358c0e16cc3504f2f85b20d6a78dc1bb04b622644a285a70b6609dc29d81fb1bd53c56ac290cb1deb1d1c3e2440f881e50da779c42f082647c403a91a89de311dc9974eef8e1e0ad276ccbcb042d3ab67b682111d593b3e89690669d773aec75380db1d9d359e03a908a8e5f1c1c3978d669daf542c2264ed38f3e2f62768c2e72a491ec63d88d9092e71c2c4b949f793ee4f52766c4d307bd02c605891ba8e631cc4aad4e63880e014a50dc4191435397630081fb0431391630686989c831c1c3c84e2f87ae087265dc2d9060238bc65d4363a1b20af4156810512922534404912d06c604ba717c4b52761387e834910d289d212e130884a93ef094c4fb458584a64702157c11524fd0ab686c82bd0b0906d615682af03693876352846c9a43061c690441f883e09ca017c05309e600ba708c6f927e937ae32082489bcb0c9419383ff00a53766a9c8b5e8c83193402986408c8b134c32291f4878f108419583c69bab514c74e40fd81fa3a6a6e7c4350a1d36d609c810f1c71272621889c920d119a6218866920d136be21886789b431d3435687909b2709fc71c8155003247526c7c4d72875360e37c94609afb134c3c3840693fb18544fe4d6f8a16143c25387bc8923354c24882a29ad310949204d5fa91604d247fc8ff15a934568338103250534466b48b629a130474176939299a747c440493230709333666680db01c63912666ce4f01b23b42665c74d0e9e448ca2c4cb1832e0664124484b8f4650ba2abc84b0ead15569d986990aae15548974c3f8a7e171c9a88598983f1c1c2538df50aaa1cda4eec01f178a061488a8fff175a061466a8c1f13ba30fc1288c4c93bb1dc40a98753182e2cbc37289dd174a10d430e9193174530fe7ff8409030a054c16c937912961fd409a8f33241a01ac07589b7137602848c54c1f8ee20bdc17a4bf185b62f566c79274979f094c5df4bcb850e1d94aab4bb1871e4a7a331c5490cc6171c1e085f2935b116c22c89ac975315cc87543a18a0e1efa14bd063103e23d4885428b85160a5c1d04b398a8a15b42cd4b37845e101a56bc4d102b1120623f8480949310b42188ccc944f115c26c4a21824a233a4edc4290862332a4e3c4f309120fec26c4021802e00840118091040106e62b981b88fdb1c3c3f649c180ea3a4a4b8c4df21ee4b524a8c6c313f51b2629f85690d924b642cd491189c646aa2a6c54d20e9209603b882491c7127465848ab89ba42a2313c0230c4d1f560c18bf080971d4c025409d813a4ba2190cdb500a5013e190804e8f97360c56b4781820a544a0e5c5cf03951aa60a891f88cbb10744e34631801a54da2d8c3b90b610c2622c83088c4f00844ed439385b60e4a2dac183061d11ae1298e51060a12dc43d912d27a9071e0e382b887e7))) (q (ReplayFast.packedGroup 6 0x23548dc88db0ff2234c46388d11d2a228426f800b05ee2adc56086f90d861c7c2c58263034a078caab93e5042e02840598233157a377421388470bda4ea426346cb8d962e6a93fc18324aa52fc5d580b324fe36a4a87527f84b2060c187927f0631155e2f6855729014a063338f1ea4ff069476c817521751fa62d587e8a31b0c9419183969f831a4c3418de48cdb0b8478d44c7a31a1c7c3ab866d098d179637c88d31f82179293ec781129149ee2b88890a4d70ba4a764dad9b5a0c3a934c6f50d864e5493b525d89ba4fda92dc4dd09b631e25bdc84716f5495e64a8cab09b6310a92ac0ad297d0ace5af8b6316ce0acc5ae50e389be2c0457090e315e5461657e8e6780162ae218acafd15722b8491e8315160138be4238c7c853f1ae414f4e0396c20a7c5ac4d27a0d23924469887f16e52e0e2138b8296570d9c1b5844a87270e4c5954cf987aa38ba2afc0bf0abd2ca65c88cf901fe349a2a3c547165121a68c4800b11a6399c5a642b38dea1cf426f84750d860acc48882cb1c0646142e383bd0a924c9443442b38dea1cf436182b324dd450e08582dd22864542365c6cb1651494e081880f09fd1f9608187e509fd0ea627c87bb075149462aa8c169ad310946b494a928dd0ea65b18b6716620ea49525247838e01c28dbc6b911d5310e27f88cf16c645d460c426f843a08640d7826e970710c45bd49a78dbe0a1c8db81dd26e52696a6d84fe8ce71ae43aa86730e6920464d289a7085a106c5b9881117050d1e1338c4284c309843da834703424f4c16a895917aa3072486c287121a085a922c7bb1b21490616a91869cc7148c7315239a46604d2412c0cd104948ce01e8286a44f0cd43628c36a44b2fd430a8e5d0162087410c81af03f214ec48181c6a4231b1c95f520f8946140477e9488a4131b8c143482586da209265fc41b197d3efe3d78fbea40b066c29281950a6e1bbc14051fd80d62722885c6a522153bbe49585cf21ed213e13b8eee8923213c4018490a3f70dcc88c41e1834a02dc07380e9014201ac422823503c1453635c82868bcb234c46382c10bc9358e2708d62a0fb00fc83e436385b20d8a330c5690cc12ec6a138bb08aab09842aa49178582245a887c45d221d029e29f80a69b6b0f6c8a6492b8a7224aa120c25f048130fe4158db48f9743a43e5428b85f20a2a330c661187d273617489cca173137485c51f9819e014c9c851ef8c2a4f928f4c0b71436322a8edc1a5098f19dc33a858b0bc607ac263821c99a7334c469430385b60c0a88fc04f078525063da93cc9277495c4a043038ff60c0a381c46f15f912c637184b089771e6c3838cb10b7a447c371938309761e1c49d410d91c21c0c0865125a24a257c02951d98da64bb2658c79b2799300e15f9110913b114c271889c93070bc460145558c960ba465887a30c960ba44c185551995475e3258cb0a3ab10bc03a88c723e2202495d8d74861b0bcc32d80cf0619473e07f8afc92bf196cab14935a77624d42ac46a1926a257c3504fed85b2305a725c2f52075390e7258e429f0301d47f647e18fc22ae22afc35909de042c37c855f258524264848f809e9b337c0be8147090e476249dcf4d127544961778cca9de301d41618ef08b2744944df42cd8b260b3238dc359082e13ac08180bf0ece26fc961871b0abd3bc62178e2b0bb616547788876a38b4c6c964519580be4252273c4e323290ade92184e7056d470e2f694e0962b2c54594409f83f2027a602cc051bed208e20e88229a5b319462b86b31a5a316258bc65b2afa0ffa484d3a712110e4e56480ff162d0b36632839305994706275932a968f1be493742cd859a2d1a48bc6f9122d46fe3618c78a3772bf40258ab8a36b2cc40258bc0a35f1b945dc51a18bda4682588cb11164944c62f69130a35717b418188751d2a44c28d4c41d065d2a2620e8a88a34301d472d4b11958a03fc5884b15962a03fc563519f8cfa37928cec4ed0e024c346fb519ba2ae306a8bed17d13c146562728c78a033384c5ae4ef79dee40628b7c0a9215651722aac4850aa9272e1ec84508c131824973420b8416272a887c14909b142c65d59120a033408473f837f20313d16192832721613c86887815a9a9f3d047a28f091a9e3c827b4c6111ed1443e0ac81470315391e723916f1cdd3a96752910ea327171c8864a478a7e291c2e492daa2df45bc7e2518b8e8e50ea489c37308a1016e02d8912a2ff4c843b5478b8e0e1e2c9be431385ca0c4a731c535064e3d9c73149db885e276a77bcef720360e0473e4ef786f60df474045998ada15142cc944d2989076e2a281db0c8503ee07d8ef6a21f443c75b516f81b23b828b6c2dd16c1459693c9084a2c749e40bb4ee7a8924562723cee71cfe036c7235119a23207aa15bc903056d17c63a985f0a1df41c424194928137026c030c0d100c243ba3c4c48b099e1e228b0c48b22b124ee24184850b1224ea752cea51c7e03547234ea581ae0374752406180c20342356c6ad0f1105b60b6818a910b23d400241c5838a22128adc5690ae63e6a731c3251cc50d461b983509dcf038c06b8ee6a2b3054426c41b7800206da8aac5c9264a06428a7c3e71a6d2ce62a2856d1672239c474891b104206dc00090629a6352a4a404a49884e292219cc56d0b36232c0c84145810e54646f140a78cc2) (q (ReplayFast.packedGroup 6 0x250c1e5821d04320b8472e81f9023202c40d781c50396240c38782b8891b1c649228010853f02cc008829f1eba04dc86a90e0889f1c648c28b5723aa2d8214fc0b3053d0b760d2894529a2257214fc7191bb9098e7b5801084c303fc57240118022061c2d2815483c336fc1e34011824e078460d81e1182a078400882610e7a098c8c488cf11a2234c87985a123e20a7c3da8b3f1b8a0b548b3877b0de211dc3118e4d05ba2d242168075070e0e142c583290ab239146bd86b9169627ec5a642dd9bb63034037842d181e0e14194832b1af6304a14fc263168a305c8c488d11d2a1cf426f829f0a8e303a14fc0b300de53b40ab826d85aa2f6a131cae113d627bc66e426183c209b460e424181f203dc3e741e183c2327c093801104c22cfc3da8267128216f40d286d3048242cc0f18699047e06fc2fd90e921b50986008846f04c20784136829f0e7a113c2738263171e2de42f68dd926f2251c74a848c84c711bc17b82dd09ce1cf43808105210e45d46fd8a2f1456326c63d82631921113e14f826103c209b46ec8b5f0e7a113a263c1491c71113e38081050da2421a14fc1e104da3282131c89f126e130c0a08143017610a42f6829f2261098609381e10022098422a8dc484c30784008826104c626744cf8cdd1585098e008826d03c2098c227845583062be2227c73d22a2251c74a8af908de139c5d58dc719ba14d454f8a7b04f617b4494828284c72c8c5538aa519b9098605994bf15f1078609381e104c22d920f0c26100221154093873d0e0211bc26f84e9098e041413191672312233c46888d311b643cc74a91f110121fe43bb916d16ba10c4227845316b622fc0f08b590a8f17b4246cffd0ead078612c86230e7a02cc1d693ad27ca12345ab85e303c201d43ab86672119131e55c8bab1326337222ac12704c209b45b342638d0a2cfa130c26d04c609842bf8cac84c3098c136801108de137c12c857f09fe326446788d1219a43cc74a81a508aa2cfc13085bd098a078c119890c88ab069426f84ff11a23a542d088a10afe29342378c9914a2096422a8ca7190610c42f6831518ea17040f181bf050e1ae4890875703f613044d0426384da0044131846f15fe52fc26380b324b5098e0ae826d002211bc2a387b504c635122a3c01109be0964136845521c6131e0c192550faa52fc88d8bab1b8e53b40548113004e0c9c0299405081225bc528445589be0bdc0598073243a0c3c09f84d505aa44ec9158959219a233c46f84fd081210c41ef8d1d067e33a218ad14d13f50a7e1e182cb066e4c9a136ced30021098e0c184af297e0c641068c3e8057349472180d701ba3a9a008c12700563274008927f00561b2c26f8081988632aa008c02b193a00ac654802b04c602045b18bd90f4649ac8c488d11d2a228426f8bab1482328c03781a5086226c463f8e390d7217b400c80110eae21e41004263a4fe2bf4015c12700563054015829f04c609b45c98b911bb20a8693e927684db098c015829f0a8d098e263802b853e020493f802b04c60a845a9898716a2262c37a873d2312137c46788d111a643cc74a88c72606188c004826d182e099c0d282871c72243435c86d9003200440a481fb0bbe1d5c38f8201294e4bcc2f1858b13fe4462150c02b04c60a7c0058dad05aa205c05a8c5284c70a7c93f8ab715da2bac00592a505aa36b2015c29f0102117c18a802b04c651fc5b9849f03e24ac4a3e8b7e8057041416086f900163cec3dd8267061e0b54307858f282e4a9c49788590056478483d82a102aa150409f8c470d4d0c5693f8ab924fe0a7c00593b902b6364c22a820d06290a7e14f8555169e03fc61794a70b4b052471d4555a4fe020414f8af905821be451885552272326c0f885db18d90a7e04085a510221e045a8898b24a209b68c488d11d2a2284469843123aa2d2413681f121ca0ca414f8b4a9023169493f8781156d169604085a50f02098c693947f172e2dcc133849f10224ac49174781801649aa2d2d27f04b20ba48c2830e8ae3002c5a845479bb21e042fa8ca08103020464e8081182a020464f8547010232441d5806b1581151e04084c7a4fe2be2040c081024f096468f4081824e020492b41278102049c0bd8ed108ab1eec8014127810213a417b85470b4a002c2638b5316a22d344c489850dea459c39e84df231221a42298f51250e1b0c23a88cf11a2049c14590f3117e3a5422a92d50eae0b2c2b885490b8e4ef2263c4c704c7098c8c445a58102151c2d290030f76099c18782d5102e314c05a8b50902f0b549528c1c8b4b36b416a8781102e234c8c484ff20e612dc8fb8b8a8a8f49fc570808124fe151c2d28e671b59169616a92a51601151e2a38ac6810302040bd926a8103020465480811aea1694a8e8b948b4b169427f88d11d2a22842188ddd01662e6c5be4ddd834a555c9f24d75a4fe02042d284ff15fa234474a88a124d601bca8e85a5194631fc6b9c431173717b40d282872aae1ae49f288790ead2b060ba8d72810349fc935800b01022d4456384c7971641cc131c2630bc90206935800b24fe462446888d311423a5446391f11012131c56080812a3a305a040cac1169a1b0c4c584df240a10c46ba8b4904c606940ba8d730102555c31890ab27ca529c050932d16952b068f09527254d131e935927f2312) (ReplayFast.packedGroup 6 0x3efc0b08dc904b23dac093830f1b860ae45c182d509f20bdc5bd82c704c650a492d42638dea50345a28ab90582098a163d39f132605540a4898f1abd0ae65c18b5317022e7426e84fd0572179456442b9a4aa06946c94263a50238420b0c0091a363dac00481a104c6058464e426382c230640b0826322ea233c8338dc318fd098e0b080b119550586004816103430964aa1416182c230540048fbf02c2305c2188273119e43348e381a10cba304412c830f1b860b54a338801016e188ca8584d502a906860b080b11839058600480b11f7e0bdc0b08847193648f46e18cfe82c3058407f8dc318f505862188273119e4334a7682d5258e48aa058cdc90011026e524834680231c9c1964009801200440c38f6a80130044171809b16ca004404d80b105c600241708b3f16c5002600881a105be09641708f6b02c20024131852308b214d429883270c2e1d448ac93e484c71c2c15982b9048207e442242418b9e0b1a0b0c1a102c202cc00882e104b2048c3858241064e0054191805307be10cc19d4241816609020b0c09b00220b8c0b082631585058600881a10e16026c17184df05be05845c1825905c2173c2da8ac51592255455e946f0e7a0fb42f688d1157e3a543ab86b9023242fc16e416180220b8c059816112aa096417082419cba090216fced3034302c400882e316c6026e00881a10246026c38582e11b220b7c98b889906761ca4919434793b633842118cf68677552c98b42df80220b2404d42dd9ba2027c16342c98b82226215cc1ad217e085410e86e303f6185a159c5cf015a02a413381c5057109b6056928484cf02b4a6b409f8152027a120c5cf0376251413b8cf48137026c0588c9c8343026c16e41618306445204dc0b10022026c0b08ca90342320483388d10b4211bc64b81a511320c542e08c72834300440378f6a82c3026c008826315fd026e27780b100220a2417b84df04ce0d1c23782b3020613fc13688cf11a2234c86690f311423a5412c82e103420b2439e8161146628dc63e8c93084e114c1d4809b0dee1d5c16586c70d7e219412088e102c60e9c0a0814307920f0c05284630f9e01b43f2409b89de0acc08184df09fe234c46790f305920044170834704b20684237826702c2324c22983a905c609b463e8427146e28cc4688e950b42433408c800901620bdc2f785e905be058c0a0814306761ae43aa86bf217e238404d43a98dfe49ec981409b9472173c3858839108622341d48dd1089a32247048fb110a2026c2558c6e87530954770433b884e145c4788c37059603e41e088650f9e01b447f42df947228dc519873d05c2173c12c811905120bdc05b80bf0482322443282cb11d61ae485f87cb0ca6196416f41618566137c164873d00220b842e7834704b2068427f88d52372234474a88cf238e4334133826d023211bc38580b1086219740b08a2918f232142f691310eae1ae485f8dd107520ed4163c1c50675058621884df0e7a0b8412c84ff11aa46e44688e951142233c87990cd0206046414482f72422113c2f691310eae0b2c35c8865217e0a5442f816102c6130c16383c308c60fa20b0c5ed0e7a137c05b87cb0c461dec3bb8d651ad2058437f948f078e1672227c4df09fe233c8e390cd0cba1cf417085cf11a23a5408c828905ee285c50c8a1318ee113c37b875705961ae443290bf21be217c1208dd10e720b1c0d28eda889f28642e781190bc64f943668d3285930044170834704b20684159826704da11bc058828905ee0b2216fc287050606bc90f4241817202ec42f8241058e0fa2164c4df09fe23444508c99149e292c6418ca7084e17b416484c51a764ea468a82df0146029405d80d310de1f3c07b87e48593137c27f88d11d2a1d743ab82cb10ca218486f885f10d61ce416f82c7034a3dfa159c267068e004408c846f0e16137c27780b105120bdc12c82e11ed606842da85cf00e6520ca3788cf11a2235486691c721e63a548dc8b010e7a2bdc57d896915e619742f6913115ea1d5c16586b910ca42fc42f8dd10f960b241d4862307ee0e8c3bd8ee502c22272136c2f7089e09b4159444f80e648721d4d50b0c4619cc2418e20868f099c00882e11b22173c3dd88991f8219b2133ced300220b941a384df0162099c27f88d11d2a046415983a913621ae436c86ed21c231fc39d84d70e9e04dc3ab8a91015217b455581ca875300441a380b11946004405882e504ce137c27f82b318fe234474a88a11ae50ace03794ec84cf004417280b1153a2bf2131c1831ed502c60588c9f01620044171826300162d92058c01104ce02c4171871922710a2e8a7863484cf098c0c180b1089e002c8c488d3118e234474a88cf21e6137c38c801105c60bdc5b38b5907521cf437a92d50cbe099c14589b10d721d6c3ab871f0596178c2f7858b0ad2219414a81a527ca47ec2cd428ba312233c8798b6725aa4a9437a873d1322263446988c711a23a542d0912d09be1c645ae82b30d86489c7a884750eae1c7c14582cb0bd215a435593bc889f02c438c801105c644e400883470162098c0c182e308aa26c435c800b170646244688e951142234c227935b1c05115600883470162098c005801105c60bdc26f918911a23a545c188a10e322d645cd8e2e85bb1154131429f8b9e0b72058c0b300220a7c24682670c1a)))) (q (q (ReplayFast.packedGroup 6 0x12a498394b900a6124a0a9cbbd02a61cf416386f5058a2ecc0c38155027e040c9209086862736ec163cbbd058a2ecc3db8bc0858b0b1c1628bc085a7196483842c5858a2ef44ee8acc858b2ef4169834708ea0b141898bcf017a01d4204847505b6054c39e82ad002202fc5cf846f177602f41b984a702a61d4c38582af17722efc21a861d176e0d349364313858a2ef42838312858b0b145de815305a61cf41a3833104a60ab45cf433182a61cf423a8331182e0af444582ad1bf6294c0d88251016e2f4c23783ed2132170459d42c5858a2ef4169834708ea2efa162c34705a61b945dc848d177a048c28789bb136e2ed486593bf010a02bc162450f891a0d1c169825305b6143c19688190fea2edc5da84232949143e5de82d3068e11d40a987530c3a123405b80b90a1e188c3148403051206ec5db8bb521ba108c2f68fb9077e3ea2287c2530a8d12361a382d3177a054c129810305b61cf4246850f0a2e05a405b8d5d0c46151e80589051aca2eda28bc365094e054c39e84f1103a253c3bd862307fe170426684d309aa0e5c1e881588a1f42649d680b70c46219c196448d868e46bc1694313868e2ef41698475094e054c39e8509062610e47fa8331891a2fa41988c16891b1b9412982ad17490c4e5de84a70a120d1c169847502a61cf43a9848d0a1e294c03a8c170dca2e9421a846f0c3a0c4c5dd89350bda0cac2d88e928a1f2f4c86b8ba0891b2ef42538509091a10d45da8bbd00ea1c2c253850908121cdc399858b0d7211bc5dd8d63176d12361698347177a129c23a870b17721b942c98bd288eb129c5d687b315b64a4421e917116820b6c0ae8475215a2b445698bfb159d11d623a8ba3174a433c5d044758206054c39e84ed057a43648a185610e0225340c9813f097e05642fb8bbb111e0c7c02b4347977a3024a1e8b3086272f7c86b8ba285a703445e242c781a22f1416382c3177a054c16989f51f7a0b5416c8b310e2e2e7a163c2c7159a378459842c781a22ef40a9804b030a0b1c56f40d188ea2ef428787a1177e0d1c3898bbd02a6145c169831317660b0c24686c30a1e141c1998b3101e22edc00b81f3176a0bbcad286cd1772034405f841d1dc90d1e5de851706262ecc28787a106660d1c5988b9f04a642ba1a3c15305a61b0c59e8c1705ae0eac83d8347124a035c866832c8a2f2ef4287879d178112365de831317660ccc246450f977a3d34598850f062611d42778bbd02a6145c5cf8bc105a603c436192c1176e0ddc8488bb48a2f143c23a831317662ef43838b9f05ae0af428b825312ae2efa28bc97d08121c1c0818a1f060a2ed4439843906230c445dc450f977a26ec4db850f0ebe2f02287c47506262ecc5de80f105862edc848895f176a1d9c5dc448d82a61b3c8da4475977a007c5664313977a007c4ef87a5030e143c5dd80bd1bd21edc5668bc11662040c07f8313176e2e7c690843505821be45df91c11771115643f8bba889f0a1c0ee90b487db16dc82740578e7a114c15e888b233a422489d8dfb00ae15d407b80f90286545c41d43e98f3e060c5b784af0632076461f43c7926a3fea1d4d1dd17850e9e35c87551fc50dd6a218105057a32ec457812f05a218ec043434782a60b4c3619100861f051c08c8159061e1ae41a3430f828e056408c830f068f11c415383230086342219dc07524ce10b4669430f97661bac5e18bbd2312234c4638acd05862744170ccb317890b4e1698bba85bf384c88e42d385be02f40be82d316610b7e1698b3102fa0b7a169c2d31766061c05e82df86e60b7614c8df302b60f5c2fb42d382a6012c0c284f901fe12741638acd176e2f147c18bbf111207c45da42c782a64f144a48809129a206c15c804b030a2b3215cc2db0206430c734429f8cca3fa482e867120ad09d65b4800b1971098e170918684bb1cf4475425989be1cf449d875683d3137c16941cb8e9a4352093c5ab03d100be3b7821304b90026004802f00df1b7c6eb402f801201bc3d8812702f600ba0d0d1f528d101ce13a82b0805f068464e81a116c6002412c806f1b220ae45fa811905c2049c8cc82f700e654a40d28dd717963b643b086e927ca07ec0fc8151005e072a0d0c00900de096417082630b9e44e451881a084c701bc1708127001209647ea919905ee002c163906911a2234c2d088c704c654a414f86f5107e375a14fc1a517ea173c4d58b81171a0c545ba829f0bfe4602163c5cf16f6268c0d042b9815a42fc0d68ce4834302cc91240b1a7ce516c10e406f824e05ec058806f168902c60938187024e01bc058817b16c502c6093817b034202c40378009058e2d7c12c82b916c246943d7860b05aa1dbc8c79230858f002416082590ea62e4c4d489ab28fe2dd415c8b990f5e182c7f2876f201a3f0c269874b0e921ae46e5913706ea4b045c08b85200e035c36490b88573179483441a1824e0684037817b157101be093806f0572061c60a42b980de068409380091b92096415c818719390ae6093818700122be416080ff0df2042c15c85f51116231c40491a2857333ec131c0b323dd01be0ae81a1024e0024005826315d201bc61984dd1b92310c6284263824e06840ae800b00123724655857f230906860c1812682c312d42b041278012346c00481a102c2049c6e1913882c305840938b630012) (q (ReplayFast.packedGroup 6 0xc8c0468a9f152e29c4216807507a22a2c8688a7e87a302f418982e5069b02cc790408d8956128405e831305ca014c1928253069a062c1d4808d14de10c483988d523720f44059871d0bc6454c33a43d1802a009429c8a8b23f23d12046c4ab05ca0c4c1a6818b002a00740428487017a01d421783d115163a74395808c87a314e41918015004a02cc4fe8a1d23f2014c19385310a6a0c942038ba70f0e1d421d4c053064e0c945368a9500ea10bc83489c911b6235405b87f92372101c7a28eb50c46114405086750bc61c721a6c2e5002a00742558085069a0dd6aa88a10869b0b9405e84ab0e5a00541a3c1a504ae2402198c73d05590c665ee818a8627002405e42e585ca02f2188c31100a614c42918f451bca4a3c326823d0462185c10cc21901790c460298323064e3caa174c0b301790b9602984f31af2009471d42e3802a009429c91f904410b8692d84fc85632a8c2138a82843719346f2417b87b2142208dcc5b18aa0cac62b40d1843602f60688bc5017a336408d41538e62462205ecb310562046c0a9817b017a2f0400582e1119e43341718bc302aa04fc1728bb320f22e7a172c15b0f322dbc18c81d90076364a171c153178202f4005817b208e2ecc174918685c302f4839918907522eea158c17b218a046e08d8acc82a705ec08d815305622b342378bbb1cf22f0c38384af16620b841af8bbe85c302f483988d5237223442d088cf219a137c1298431173e26d44dc82d720f253ac4fb8143028202ec1d388f10fa61192158c11b02f62ecc1f48acc82a7046c0bd8bab0e322b344dd811506261b8c36982ef248d04e603a842d01c9046e0a98bb3027205ec3918bbf05c62cc405e9199178646244678713056210c45e0879f02360c42158c0bd0272054c5d9817b05ca002c8c3415385c2054c05e860f027203445e282ef0561054e09c80d105aa0b845e2815311a62024158d3fb0206125c24381bb01a22f1438989bb136e0ac413b833105862f0415780711ece16ac98f4331837626ec4db80d1178a45ac0978bb500d635340388f670b5a4c7a170cb31027203441704153937626dc0688bc5017a41cc8c490691776180c5e1413982722ecc5cf815306620b5c598433182722e7c0a98bb316620af408280bd0c1e235c0978305061f035c0718d4a858f42848394153828e02f4187887b058e44b40a9430f828e05ec0c4805305e604e45d98b9f057a041405e830f1786137c8c488d111a626dc2d0880917ce04bc5da806b06622f04383846f0956170448e8bbb055e1ae436984651ece0ca43c88a8d22690cc605e918911a6260422a430fa3da49c43a982bd020a02f45df8bc120d238ac37c88cf11a60b4442a88c7101221948f082e7aab63004248812e858f05ec3a3813909ea02f409184f910f644b48398bbb1e42115c1e881e78dd611c20e8c18f03260a720bdc0d11789013e027906c827303445e28b9f02f604e405e82c103a22eeca558bc32312234c46392b102b641ec8f0849f0d72162c5da8c491102212c5df41d1817a41cc4c088d329ee2f0a0bdc139178203445e2879f2a3d04e617b812302f6074409c812305ee07440688bc5178226ec4db84a1139904e605e800b165e51fc599849f03e24ac4a3e8b34820f1fec16d830081a303445dd80bd08de041c16381391766041c0688bbb017a056c0aa813f0b5e2f0c37581e6827303445dd8139159a041c05e82e70016490405a42e781a22eec2378bc0858f002c5e041398946361ca5f81831756516c191813913a605520f3cc49271d041e0838b3082a746245e1410781a22eec0838ab51599041e0688bbb08de2f040688bbb287e2ecc05e812309f20c3c5cf810186c61f44a0740d182022cc40a380d0820302f40a98bb309b613fc4678101123e04fc068c0d102a9040608380bd02a62ecc26d84ff119e433416d80d1098a34ec0b28acd0202446a083c0bd09b6054c5d984ff11a216840f386b908ca0c74a03803711a6231c467812521e6433452c82db136a2f0437a92b30e3e13143a287430a8615a405c80bb020e05920f3c0bd09b6054c5d984ff119e43cc5eb82db02ba03443b884f9173e2f048da93c325662f0c566873b02b600a441587690eda11fc91c86090f85034605e81e701a20b9c0f38179166202f4163800b0dbe2f02163c0bd01a2079c16382e785ce002c189c115178212bc227937285cf079c0bc8b30858f2f0c0f381790d722cc405e84db09fe23442d084650e7a3a543ab8549063a501c01b81531766233c16d8a59024a16bc8b385c7017202ec0a086ff0df626d492540d183ce05e405e84db01a22e7a0f3cacd03ce02f40a98bb3058a2e7a0d5c1ab24110b1626d84ff11a6202446790f310aa0b6438083750ef9079e05e815309f2062c05e84db09fe234c46381531766051c08c90d3159a26ec4db8bc10dea51844f0858b0d7204741769393037606a491981e682a7117c17b864702a5098e26d8556830f0e9c3ab415384c602f426d8b9f230e0b9c068cbd7166102f65de82c7058a2ecc0c380bd01a205540ad8149028e054c4f389e5168603fc5f280af276a0c4c56f871b277e2fba189c0d102a60b145d98bbd030e05544f289e70127056c04981491abd054e5de82c51766061c0aa814716622ef41628bb3030e055426b815b062602bc0a98acd1756) (ReplayFast.packedGroup 6 0x2ab412983790637095c05e402581120d345418953153200cc558817f00a60c8c18d8015064e0094011801d125644dc3268e3514ea37946fc88ab06561af47ac8f570d1e1a4c7aa87df1ea50f1e0bc815a875305fc50888ab14510dd66988f4a86c31b0c4cd434d9c0e0b96298852301120b94170c2e10c310c4604484db09be2a62170c033011214d429186ef1bad05fe170817f05cb276405e417f806602241898a6105ca2a7c1298aa102fe14d429186ef0f8a3fac17085310a5618641088205069a43046ca905e85cb381c170c0fd125629ec0198aa1011205fc55183130a6a148c3778531153e185c3e2913e859302242ca8636843702240198d17155505ce7a98507209902ce07480528113014c04480b301d310f410d40b3816629441898a090592022427c803300a6290451c80ff04a6286473484351ffe25a2044c31302e602cc029808901fa03a421884091bca188c3268a6313462abc52c8a9681d302240b980fd01660b245288313141228a41708a59119e188c0748124859305cc4c94089811202f20b9c2c902fa05cc0298327064a033c2304173859202f4029817d028e28741938325019e101c0b990850476121c74d8763034a085a164c0bd0012287439d80b30ea600cc0298327064a24ac06782e317ba1f0c2038a091472094c12b86230a6a009413d83231fb63eec77f854d0066290452883d328c9055e0a3817d02ad02ce3a3805309e6116419384d9027e36140598dc9017a0b2404480fc8593264c02985390cb6398c6f29585016e102413988cf219a058c164810b13e10b2683c89ee845f567405e4121a9f602f207ec033180e2a82059c74700a613cc193853108b214e42918bc90f2e1dac059861b0cb6398c07e924d22b208e442240b380a614d429c83250a463d9c8384033806602cc51840338066340c02940b3806624ac01982c90626048452a842d016601d427c82e5002a007404280530646062c72b8e59086e35ec6b8412186220c4c27c82e5002a007401982c9010a02cc090822f1256062caa88996845f02cc11783112312048446d87f900660b2418982e512560d1e0298327064a493c05b84f9002a007404283230316265c03a842d1c0e45740728e5713321a3c1e08e5a862308bc189831109be00cc16480b300a60c9c1928a7914d201d4216946f119e236c86687f9068e493c05b8835125626ac92982fd06590d1e189831100660b2453c80b309f20b9400a801d010a0d1caa8431189f20b9400a801d00660b2404280b3062614d429c85230f3618f48748c4b02da0dd2117c22f09f200cc18882e5002a007416480850166014c1918361296a27143d38a9b138229e21b0c2e5002a007401982c9010a02cc18985350a72148c5598a750f3618f4aa890e902da312a188c05306460c9497f89e3156508be1728015003a00cc164808500a60c8c11792ff086e29d45f58de515b210b4472422f88de00cc1178dbd150508be1178033062224ac4cd4311816613e41728015003a00cc164808506260c8c18880750656395c1a3c92b03150c4601982c91b7a29d2164c05306460d82117c0b306262824090c2db0b1e34ec4a6877b0c4637948748409016e288413940e9816e43a2059c2e512d1022630a89d880670b944b482e500a6009400e803301d200cc02984f30112051c676830881130c4c50480b30066022405e82e500a6129c27983270a6214d422c8121251e142c188875122b10486129832300a644242988523081210d409087a90a0e185c11783471cb60b2416d8a850bda2aca1a3c07517d629ac12b91c28593014c19383251c9e004472a80b7166d08be00a8025004600744cb8999234238d2090c2530242265c03a82571ce904861298103024243a405b822f0fe629e416d8620845f0af416482db002201d498b89f28243094c311812114f2402c3f8890504ae476a090c62304a601d409082bd05920b6c73a822f1d1d0b2698b8a008243094c7fc8a5081d31c1c367879d0c7205f44af8120816700cc044831314c602f41918053221229c403a80e90622001c059842314fd03a612b8b2d00a610d453f8323221229c403a845f06562e2473e8e710a0e0bfc1e3408d86f63a32044c4a705ca014c00a801d010a10e42e0918c806728e405e82e5002a28c483488d5237202342f18089006636bc1a6858b068d02261298088811b28c429a83a920d223442d080bd062600944ec803304a6295c0d2831504fe2954164827a81130c4c504403394620ea483488db0ff223442d084db086202f41e8808d0c46269429f83e901d603a405b80891e8a11441b9844f00660fb2227c3c107db3ff461b43e9946210c41d484db011a188c4d2858b20d2236c3fc831305ca0c8c0358a8f1e8a02dc07380a11e410236518808d064637948748451016e272403585c119ad0f46518906911aa46e421883231b5e19d42c586231bca43a454780b723f90ea65f080bd06260f441a6846f14be094c1d443d187d20f442378c7887d30c8c6f343d187a211bc54c43d1a0d223548dc88db0ff210c40468313064617b42378a5f04a636bc33a858b0c4643a405b80e915ba0ea21a6c05306460c9c0599400811b0b9425580bd0626023436d8a5500ea0d34255831314aa0b9400a801d010a12841918a8b1ae23a42046c2e5002a007425580850942))) (q (ReplayFast.packedGroup 6 0x17f62fe80bc8083010405e461b9f4a02f219ec33d017918666bf80bc8c2b4c5c05e4613913202f2308d3b901790d1e1a380bc8c1b529c05e460ba83602f2304d0bf01790aee15d80bc8c03180405e45ff8bfe02f2109c2130179083e10780bc835b06b405e4207840e02f2106c20d0179084610880bc815b02b405e4205840a02f2101c203017907ee0fd80bc83f307e405e40a9815202f20d2c1a5017917ee2fd80bc84b7096c05e46078c1a02f210ec21d0179180e30980bc8bcb184405e45df8c0e02f20d7c1af0179085610a80bc88e711cc05e45cf8c2a02f20d0c1a101790e8e1d184d323be0f22137c6dd1c15060e13780bc802b060c00a45c3a76e53aa017c02f050916de22d852f0e923b9a2dac2d9288116c62b690768b4b38c43e245a386262daa2c7c6b90b0b375c05e45799bc22d8223ac4750e6915d648d88848ab3118c81745578bba0ac2133c73d193d00260048266834300240d04555801241d2120c00904810ace00482b284df0024137454d801237422a3c0092101032e00480ca8a7700249234071801201c229cc009241d0ad600482b48977002425d42b780120ada29ac00922dd14c600490f68a57002485841c580120712291c00922c9148600491628a2f00247b2450f801224e227ec00921e112860048f6e892700247b4448d80123c6a23fc0090c8911d6004913c88c30024684445980124e4a22ac0091995113e00487ec886f00244d9442180121f9a1f6c00912c10fa6004927887a7002424943d180121f1a1e5c00919e90ef600488a887770024a0541178012045a1d4c0092aa90106004804086c30024612434d801250921a3c00928ed0c9e0048902864b00245e640c580120312191c0090a410c8600486508623002432a430d801223e2184c00923e90b96004912085c700248bc42e1801244d2100c00904010b2600490aa829f00240a742bb801241fa158c0090a75009e0048026855749dc42d891683c322840f04269970e03fc6894257895e1cd210dc0090b4626ca10bcdb71b7213620f3c21703ce104420d8cf6842f1074214843119dd079e683842719e105fe0a691f882ef182c05e4173a83202f207ec58520d103a652689eb0e26065c0cd82f1023a0aea059cd8f0179024e16d82d9131e455c4f54089879602f2029c217017900ce9cf80bc804700240cc91a6803b00243b78caf094e15e200ac00902aa2eac049400980460c4400483230626014c00a8a8314ce361c6e98bed12f6127c55182b10586419c53a8be711a611ec46391f1101240e44f04015811224ac00483231b0e005400e80331ba6127c042848717da014c1898311031603f40598a5512d651fc03a89f11cbe4fec3df40b3862600241918d8717da0c4402980fd2312236c3fc818b002a00746e9849f010a02240258955132e0d1caa8408980120c8c6c3800917da148c029831306220024019852b0f8a02246e9849f0166026c2e1845114ea54cc55640b3801200cc19180150a56148c00e849f010a026c2e1845120a6412c74e8de51b2a0dfc3118a6b14e2094c1ba408980660c4c3e2852300a614c430b800914ce298452b8a6320aa2ffc2284053862600240298da917da00940c580cf0012014c1898da917da00940c58a1d028e374c24384f3064a05dc6be8308804b0ba40ad402380120c8c0f3400980a600940118ded002a007471480850a4614ac05980330b860224004821b02e605fc03a80e91d3e0b24558417f8046014c0128e29011200cc31b8a7281d300240b980b3043610bc03a80e882e7008c0128ded011200cc4ba897881d300240298025004637b400a801d1c52021405980890a62148c74e8e87086a1d5430b8ea08013014c01280231bda005400e8e29010a148c29580b30066170c004853501121bbc191905f1d4641441bf8a7104a602f412b8fea80470094029802301d210f48cf40e98046148c044853105c1008e0128033064202cc0748023055503a601283210a46014c59d8a11004a0c8405980890066286419180e915622a645568595065610840b9904881d300cc51c8a41077628a2004c08900120c4c5334009862600240198bf314c902ce05980248013009402980e900120b941898a5680130ee40048023062605fa011c523011214c430b802500a60c8c00a83270046442421c909316763794118823d04320774711417f8066299452f8a550776298a004c0250066014c5e4843d1bca188c0bf80090f72299452f8a6914aa4b5445a8950801305fc0298025087a0ee429a80330a46022437783230a62414482c83bd20c2187c0048daa82ff09a4012c0890066014c193831302fe0d340128a6714ca297c52b86c31156295489b808906260094533803314ca297c361834d14ae14d429186ef0a62185c3e2913f14c500960bf802505c624ac1868311208e0d82188c03314810c360bf834d004a0b8c495830d00662a048238998861b014c193913707510b8e012834d02fe0c440198089062614d429186ef00a60c8c29886170f8a0f445558a97043629fc823905120c20ef427e89a311a60c3417188c7155e275c4bb43d180660c4c04487c50a4614d4377831b07a2094c7f543d1863600cc18980890f8a148c1a685310c2e00941e885ed04a63f9a1e8c033237e2a02012c03301120c4c29a85230dde0c8c54c80250f8a) (q (ReplayFast.packedGroup 6 0x10f468190fd2a9e2bcc07f84231ab62c820dac3f309f22c1469f8ae28213024c700821b012645c46f683f309f2553c0848ee3164104261f980931bda04244bf8af2821313e41f980931bda026413082db15e6142420491711bda197c27884f901fe13841958b1b1c4e40ec1ac832f074a24fc0da8893113e0f0c0848fa722460e0a130c26115d1086e04c82db012645c41998ded0ee20bdc1f984a70d9a09bc572954f15ce0cac7254099813236f408580130bea231c0499171066637b41f984f904362c141ac82a101fe0afca6a8725161e09442c58fee854337b457e421b94a623ec6384099801a024c8b883331bda0fcc27c8099162a294c66880ff19d502660858013001a024c8b88ded1a0616f404c8b0d06b22c7204cc5f51012042c15e812f0542222a009c013097e12f42b0401389da1c0444885f4801b024c6f69171001a129c2de84b1279a1b4c009821b077900ae89d84bf2339003604982b925be10f48b883f30bee12747058df32a9a49945d88159001a026412d802a85730b7404991710572172c6f683f309ce0b7c23d8477192a18c403580750c2a5042318c2db18fe0cac21183851126225486688a102ca04fc261912707890b7e16e82db012645c415c85cb24ea252c4a688ad012645c46f683f304b618c45898b212406108c19582df163518c640d82db012613b4081832d23ee02dc25f86a3111e0d6464542df887a1a8482542dd86662d8c15cc0931bda0fcc27c82dd01fe4f144a4894d1012206c15c8af285bb024c6f683330ea61dc417b83f316b2263c55c873105aa123416642a1836201ac864413d84b606ec28e8deb086e06bc029409386660b7c16e87ad0f660a8404987330e722bf4654811904b618c40118c8b017e37fc1968477027918c651e81a500a6166434480a9015a18c401347398f661eb416e82df01262d8c399c4f901fe2ae4398c2c309f203fc5b287311f7a4062049c2a105aa024c24642a18f661eb416e82df0ee20bdc16684f90e6603fc55c8b4505422d92399c77105ee0bd41668ca916c61cf457e8c191bf60af415680db1fed0b7e3b882f705bd060e21b825b030516662cc8214816302c4a9d47318dea45f493b42dd8ee20bdc16e82df9ffe061434a833323220bd462642dd86660fcc16e8c790f5a1ecc16f8b7d16fe2af41618d471f790b7e1f982dd18f21eb416f8c8113ea2bca16fc3f30f6631fa16ec7b307e631fc19983f316b20b74a5883f305be2bca16ec7b307e60ccc39882dd0a0e336c4718e0b0d722d643998ccf162643d46794733a23a2bca398c023093a0fcc70e85f704b60852351c43d0c9a4d7a2e5c3330b9637b46388d03094e2d5c39e86a3160e02fc6fd8b4115c51a8e23786a2827b04f493a46a3968231ac6068a0f1416015a2e5c7b318e114a64d783048a3b14a428e825f2089166634880d087e706941f9456785d2181c1f243f385d2181c1dac25b04390dee211832b1e6227ea13ccccd1e4a3b5406b8e58844702b40d6821c8047008c21e864d080a0db420184d504be0ed42f0836b092e06640ac872b0c6e009c13c853480ab3524042402383f6069411182350c9a10f40cc80230e56169c0f1402386262f240678731059a069411182350472193421e83e70cbe1a8c0118637015a135410e83ff09060d5c284868903ca00fc2b380551d8a038481a4055863a0dec7a48ec7207e385470c8fa31f1621c42a285990ad2063c40f851b123623242e58ba91ada1454959870100aa4f021bdc37b01c23ac21bdc0e11d963aa4764856906f60fca2b3ceb91fa63f447bd8fcf0ace3f5a011c0cd034a008c13c827e8e63066411c848c8e5710dc15885b30d3515de2d3931e877f15cc2ba881f077e000c14640638122018c01345578aee155a1fbcc6118ba002c5aa42578e16095a1dbc3f7076d1c9e86f95528e470dcc09183ad086a432c39191c501091c8e02c919488cf208c3f890cd238e119a38ec4f50bb24df238bc4270852326a387ccbf0da310c420e8cbc8d9b1e9c5a046cb994631c46228c8a8d9300b414646c78cf252a413946ab869a1a62353c3290d0b39b461b45b59292215c2da4673828e1882333c2e90b9e3cd20b3c7710cce19cc64d831323222c9c58f8b03093a1a1459287bd19be2b1458882db278a524c848894b129a2c6458488ad103602fc79384c302cd1a163398c9b232211bc58f46738cce324c3b88afb13aa3bec8cb8ab50ce644bc9528ca28ce734a40058b968ccf1dc400a8afa8613380423787c2802b0054184451986121eac333430998be19cc0c2880d0af205748c88c1705ea146465142bb8e0a1c2418482bb0ed919ce339806f0f8519ce6f68667193608bc3368ca31bc22d84005815b02aa366479d8211268d19b665b88471989199e4d391e4817b1bd4a91402f805e02f2037c06f0179086e10d80bc813f027c05e4009801202f2058c0b1017915562aa80bc84db09b405e42b3856602f2332c86d0179197667c80bc8cb3243405e4655a21602f2329ceef017914d629a80bc8a6314c405e4651a31602f2287c50f0179191ea4680bc8c8b211405e44a1894202f231ecd6b017918e675680bc8927124c05e448d891a02f2132c265017918de54880bc8c43487405e417582ea02f221bc4370179187e4d080bc8c3b557c05e43cb879602f21dec3bd0179) (ReplayFast.packedGroup 6 0x21343b0855882f701247e480d91dd203541748ec081b30014816823d000a40b401880d320621a1c1fc804905d20862018c03101a70c4c0248fc9000a40b481180e101b6038c7608ee91d063d0c04882452026034c0be94cb047a193432d805303ba40a430c912e81a701247e4902301c23b0418980d304a610c421482e91969034e002902d00923f2481180db1dd209147f880491f92408c7a180e11d8240c406d8ee901c63a0c1898005205a3834707901305fa034c341902904863e74147837081a705442ec85dd0db61c5c1fe8cb707ba45640f894b307220d043c187c30f821d840e14049800a40b406c80491d82034c74181d9000a05ec81640d984623ba2024c005205a08947da80491f3a08347c382310f0a3ba202ec18515f50126002822b205900160d280048073021c41681f50f9900d600a87c080631024a5140059fe23e1c7828035000a00e401882351f3a3e1c40f891b009100167c38f05006a001440f8038809309c484f400591ea246c0188fb500a608a40028f9c80730a347c3402d805a15d440f828c80633ba406c80311d06035c7e4403180623e1c0eb8039009201747ce8d6d105a20840c6901d071a21c4814403983ae074c018803b01b23f247c386a3205200e404285ab00763e1c0298095004e03b40918f05006a068c01a89bc83af03647e481d71dd1074e06c8fc91dd2074c0ebc0db2045074e01880d91f923e1c204821f03ae0174814854505d241f480e818d1052232c69a837303a5087e0188ee91f0e3e740288d6d105a2084204818d203a0f5c1c781d3a946114201cc373071e151469a901d11d200e4a6f40d981b23a0c01882031f6a3ba441b88391006074c3668ee881b301ac77480311f0e3a0c06c902304063ed441b883921be190c814838d031a4072018cee91d8200c40698e82806308740ef80d1043a087c7c390290a8a3b0401888411f391b363ba8f9c8d471a4c81846a196ae31c463a93c315e1100e20183ff138e120c0a8850a8ce31ecc3d38c9f0f361e9c65687a716ca1e9c338846f192d19c626d8bd7183519ae089805b027518d62438ba68c63096c0f5462784b650ba206c40d062e4fda273c03b0122139a292c1f9064d0ede1e683b685030b9413b82808a1b149429986170b55061e4828937030d0e06286881306090df67c98f950a0e3c3a046c08d1d1640d41bf903c811b02347448381206d02361be808c8c3319ac3388fc88ac3158466145f78b920ce22fad56118c5177638786d1193505864b784b702c11746171879082230444a8145cb87d21162267c25b0f8512a622681e71ec506165d58185095213c40ad815524c6496409a8417099d16ae0ca819900a5165e03e82c88b1300641b687dd089515362a69455004d15ee03586148ae3056c0aa945b0591158e3cd8c4a8ac3002c5b64461823211822afc54d183d11860a384608aaf04549b9427584ea32d22a3d20b080514d65b2800b1951145e2b88c4e88431cec1b143218ad2106c21685970c6909b621380eb0fea235483342619a2231820bdc22501a1027e3ce809f1bea2eac0bd82e50f3a129c3f4417b8e9e1e2a04fcdf51756027c36986e31ecd027e0bd809f00a608743ce84a70a121c1c3c7823905d209b42698bab22821e7438384a70c4e1cdc21085170af630aa04fc79d094e1c1c39b8df50ac61e745d583210d9e05ec369832509ea149c3a782610a2e135404f915904310c866fa8bab0f3a1e2419089ad034a14b2190c79d0e0e129c39b417b9bea2eac8a0879d094e14d40bd83210e5d14d609b8bab094e1c1c3ce87371bea09b437385d105c914b62ee85d100a50f8e17483e289170624179874709ea1db42f194710c463bd4327848b0e1a1c4406184d90a8e517a28ec091082e04d4273c059004d138626884cf80b60b2225fc45d22b112f60d28314896301dc013447f8a7e15b48aa44758152009a03fc71500fe16220e4c1c90b11026e20481e71aba026a20bc03b02690ef605b9220865f0b64182887310f643cc896940f21b10c7e850918886130274a2f805285ef0af48bb42df894e524a16ec33720d90ae634f8930854317b42e385ef118218d2137c7470f260c843b4426d8f3a4df2132d35518d9042e08182db0a19004e085801284c31d3c38e425f9ee62d9210dd2e506110716174826c83870a9c23a401d8f5200720c9c4170abd0426296851c818f16ac0e14063832e018a04fc1990aad0266063809e8127066c35882b080af02b429a4055832e0712015c32b113e22cc4e189fa803700ac15e9143063e064c02b400d8132024c8b8833316ae02640498ded06662ae40068619012645c41f9800d0212380404c833302ee1d2c26b84d3099e553c03a8ded09e21dbc8478e931eb2015400d805f00b2086c28189150e2a0fb210dd04b0802105c2118b7682130ccc04c800d168a01d408282bd025e201482d8618801b0264199800d16c90266006809322e20ccc6f683f309f2042404c8b15043633ac6808423219e343421e825f204e3f8417f9000843703fc640409982120264006809322e237b41f98d03175e2bac61e8c29219e30d2084cdbd04360424049917107e605dc3b786b9223a322c63f90cf18e1086e0498023087a186412d826502e6065423f41b598e203fc63341098132024c8b883331bda0fcc27c81b50212))))) (q (q (q (ReplayFast.packedGroup 6 0x96617682b3038e213c0c140eb851a11bc13482d3030a31b45ab830305b60a3425780eb18e6137c2d78a0b141e31ac09f84c30cae2fe48398a590c1a31a46069167119e234446a862318ce1c2c37f86fb024a22848dc8427054202dc12c83c90d720e9c050897304ae31bc2a3858b0bf103ae635828d0ee22eac1e88519030a31b4257812309b62f5c0758c0d23fe095c0ee828685a72d5c189818b051a09a4578895b181a283416d8cc118e61cf42378c6b034a0c6c30981bb018e0b4c3bd82870a561ca40fd8f7d1f5a0efc7ca42d383760c6c0d284e3128e3a5413f8277079607ec32c401d8dbe0a9c00e428f84d22d5c7348af0851b09a4146817d056d0a36134828f05a60a3417ec00d18dd0b4e13482b700bb003402e428f851e0b4c17cc18515e10b4e13482b7801e31c2147cb5704d2350c638428d8ee209a409186a118d902c624484cd1c2e02c46f740eb84d203ac1468c6d030a2aec3728c690cce1b7c582428d84d213e400786df18e103ae075828d1bc21b7c58540eb86260a341478c6d086209a4129812320d2234c46d88090ff20b4c15b8f21014203ac094832f1bb50b4e0a3922106260a341478c6d20d2233c091826904a602dc3348a89014231a418c86d4856f09a435c88f11802309c36e8c22851f33b4638428d84d20ccc00742718eda1a6c39d934284d30c4c62a41f981aa35920e5c4e30d86561a0d1c7970ca106360e581370775052e0c6844a82231b7c00e400f98da09c45ab904718e60c4c3b88719001e197c3e18c6d04e22d5c005826905b63d3c0fc815b02aa0bd441584d51b32120c4e59404801f31b4088828d208e003a088c27116ae1dc40fc801504e231b416d918f00161bd43b8815b02aa052c20b93ff23e61ae438f858b062605548f986e9029605245d5815b082e009c92c813504b60a3c626811105ea0adc5fa827d0c82068c287428f82ee3662146c31304e21c643b88c6d0f7e2dcc673800b04eb096caa442719bc207e2134c65f18da355463441f98e321dc463686a118da051c0fc8af104a641a40b588cf181a48845ee80b704d107e60ae800f028e31b46378a0d18e62bc413882d903f23032138c2c3141a1bd48c787210d7214c40bb876d08423032007cc6d044a2d5c6358c6d156a003c9524269943631a212ec5bd034a18c2127c30f025d09166fb82bd020a16d2121c11902f2088428e83c6845b0704115c0ad08e9087e10f8b56844b1b0c122421f843e31b4112822b06260894634821f045a093c63587530e321efc0078a772312236c20d87f906260b540a3860d0c6e3c8422480a10152409c0e782fb2ae1003e16a82d904861ae41898147226611c4790848700862e9c0078c0d141a04642e5424f8d8631d4122d2a50487137c12e82f90f9108b691482d518da08ae9528c74844b087c1128cb3181908a60a381f8844b31b40a38c6909be46240a988d10d721b0c4508c6b08e20564194841b01420ba48518c66843f0ccc5ab41f98c6e11820fac3bd01c9076615e832e83af39f41e08e3e83a71ad43578284839302a40e941a386de0722001c5452206239c47488f51042111c00181a283a707e410a41cf828e1482061c0a9018607e485341c38d721a9a0dbc09d1829066e1b582d2831b02640be8157019e02b4291417b82060c3c92982ff1ca5046e5e3922881f7178c10e40d9821e04ea069c3131e6e0c4c16d82d501a62c0465582c3001631342678f3a81a70b6c16b82d5183a32ac005815b24b20aca060c8150b42561a058c22d0801027660c800b1689025e0cd8284811f056c7ee860c80a315b486f8803036e068a024c5c70ae617cca7e86328003000412d8053047216ac32581fb009216cc1a685d08093096c029823503c5000612d80530c961dc432f8005009208cc04780011f963bac0f1869301b64092000c65f0b8e014476e8edf0ae6443431980010e4e23f2028c65f00a23e4406d8f990d26078a047d0331dda3e84028c0512325012612d85ab0c960124355878c8093192c12d824f037a46f41da80530b56023c02487710cbe1e8c04b84d309aa17843c8864f05c612142d9869b079a02741f38c4502aa014c04a85ab000a062caa68123069e20cc691802701da02c447e85151f9640547f9901f05fa046a058d0df0ffe4f6c07d40978f46192c12d824f037a06fc8de92d1076a014c04b8d9b0f221254927864b04b6093c0df8d9b0c961e4438683b504b6014c2d5804903f60ba4395869308920dcc6a74097812a16ac04780490ee200140a880970e760d34170833d0446009c290818b021e229c2c28d3d0d7202c413090150cc24042058c0b118f209a46fc88eb171502c60588b290ac2145c12f8c02816323ac89c409789ea45843c8408f8f361f8a024c7a12ad23d1c1f9864b0c4e096c34e85030b66069414394a1013e012435786ac809302c4377403186261ef2002c0491f92036477480d51d820ba406c8ee900923f2406a8ec1012e081c7da808f01a6035c7418005205a07748148f43006240c43438313089a1144a6183e706e640742a181cf1f3a01442be88310fde03040ae856d11b2420c47382530b3a1c646fc8274812f001481680491f92036477480d51d82034c0298095076e3e1c7a180d71d0600c4818868706263834707817b08a20dcc1c7815122b2407404b8f050f82) (q (ReplayFast.packedGroup 6 0xf6e3758d9f02b611c41ed942888a31294007444797ee003a21ec41914364862189c4c309664a2c83c4023823208aa004c023034a002412d8052806b0c4c01a4421862617d2130c31304c1105e189848a87ef0c4c1fb421b8626086a201c3130b490ff6189866c87f70c4c79043f986263d82166c31305990fae1898d2c87c70c4c45243dd862644ba1e8c313225505b6189816c879b0c4c35943bf86263bd21dec3131e290eee189954087430c4c1d043b78626242a078c31301e10ed61899560874f0c4c2e2418b8626062a1c8c31318b10e3e1898c5a86e30c4c3e2436f862631821b0c313140d0d3e1898a02869b0c4c605432f8626315a18cc31315dd0c261898c5c86070c4c50242f586261efa11fc3130f81082e18987c283a70c4c5aa410986260bd2067c313198902361898cc6810b0c4c63240598626318a01ec31318bd002601e843d00121a2433d935f00461a3410a8177019a4b7c2849291090e48149b78056807b10f400486890cf6084c284848324160ffa004c0590d2200240d28308801319f421e810907fe1354004850502a9002621e803d1d3219f408483ff099a2f24348821328f202142ef8db5001e13c4046800909fa126a046c31303ca033c11f82cd0119042601e8691042651e4042867d087a0dac1fd84370212135c201410987f6122427881d309b1021621e803d1d3219f4202848304261ecc0e28bca807b10f401e803b060619f408481850109042601e83030bbe17ec1f9820b04262f241b28b3b06663124084809304fd0426189867d0aee0bd40844303860600f601e805984b63fba01ec43d0d2219f40448319007a061404291ad00b20802042c085262a0db420243198d220c260118214860708447f74029862600a217fc921001d0bf61cd800e85430c4c5aa82c3157109a626a82e90cca135417483e307c2246434a865c843f020c00741f3a3a2003a0f8c1f1001d06d65f18f2283130c4c1f98d6e82e31e5473b401f8b2a094c03a82c31de207cc3aa8896801f003c0b881b5003e47b4639401f836a051c007801f02e209a45658189043e31c20dac01f16ad003e0078c6e803f003c6378a0d02e2007c1b08c72803f007c6368a0d04d205c482384bb18e1007e0b8809f07e613e40da400f803e2d5c007833318d9003e32f82a1003e2d5c0a38a0d001e427417bc159051f028405480ad0cd202dc0e741c783920c22093c2f704e503ae0d28645024e0a1c0fd852a803f05c40e3801f05fe0bf4147826905ae03ac639846f0b0a069463586b90da609fc4ac9545098a18341318c6685ff09a414782d7220a31c217ec269051e0b5c31f8c69220a05c41858c7085a7055409a8f3302950a3e0758c0c838f09a407581c718da439c60641c782e2027c638826904a603ac8578c0c81d703ac0b8c00f18e903ae134817101d60a3c025904718da197c0e38c6905a60b0c150841d05f30c6ca4e42d384d205c4075828f208e007e636801f15e1071e134817101d60a3c82380ff18ce0ba40e3815881d703ac147ccb316ad071e26b8d0e81d703ac04f8c7081d731c4636828f05aa0b4c5788115038e12bc506817109be1c4c21893d5119e43348e380eb055e0b82169c31304d20a3c16a815d0246062c15bc31b18990a3e636846f18d641cc46790cd051e2bc41968313016e05c46368af1188e04fc0ae87130cbe18fc0c58c690c420bbca86428f941a076638981150c3a12bc13b82af05de14ea0b8cc73196605c44ca804082e331cc9718c6d0e8e41a46879585119e31a431183ea829701dc16440ebab0a343c31183ef18d1003e0a580eb001e31b48358c7102e2197c0078c6d01d609a40c282a115e20a3c0b582d282e3003c63682fd04d1003e189800f0296197c3b8821b03b205c413480eb18d62d5c26d82db1a760966963911683b303aca1e400f84d213e40078c7103b231ba0b8c26909f2003c0a5817104b22c2c6de8afa84b305c413484f9001e052c3b8801518e22eac1e8417182e209a427c800f029603ac5788de1132a2dc409a911b02aa056c26b86df24660f4a0b8caf104d2197c27c800f01d605c463584db18e22f5c88a8c0c82e30c4c0a587710435052e639831304b2052c07582b70ee21ef474d848705f2051c0b882d5210a35bc0ab82ff04a202dc050840901ce1fc4a838c7085ff0c4c3b887bd01d6552413442f9829603ac6398b5704d2012c638414b862609643b880eb056e35bc639814b18de0bfc17c873d094e13c407582690066094c1568a0d181a1c2c08c8611004e0c9c2c4849b0636365a17fc4a701d609a49838c6916ae0bfc372805c85ff09a45ab8c6901d6188409f89f90c5a31ba0a5cc7304b203ac134814b0e7a0a8415682d3a66630320a5c313056e055c12c877101d635bc0c2896d05d2052a15bc31304d209643b887c101d60a3618d954884b309640ecc25b03b10966134800d056d076607581d904d216f46269549034a42ec2cc41d981d616f40d29119095e30fa075c0eb051a11bc63540eb84b203ac134800d03b231b41628c0c84b30c4c075828d04d200340ec812303161c2c08e924304b103ae15080ea8567037475e41d981d60764150c26904a631ba0ecc1d904d20034146846f18da31ac5fc85bd0c2630320eccb5702f22bc2075c26901d605f46368179051a2bc486981d91819) (ReplayFast.packedGroup 6 0x38407f8a7c81c30ea4070413b95520d1a07ac74722d2194407a8aa91ece038207ad25b09fe234c463955b25c2305a070c4932941037e2448d8c819b170400740a7888a003a04dc5cf0a2d020e21f800e806b00f42bc80350106024664d8087182e0244007815f08de2eac45385c1092e043c4438e390352005c499409188de499c46790cd20f204fc93388d10b42324c30681a5062a31f2041c37123ba15e464d80830c36183401285cf0d723f7400583290d0a3462043c1ff03b1020e6518c9b06e200d42bc83fd23ba496c00584ff02aa233c09f90cd20f2305c5d5804080e7218c6878c8880e313e4641839316ce03c4655406980d200fc0389265050d01c6034803f255a43b4374828680d354a449940658dca2ae2031c1bb0c2a1914780807309cd01860dd831b034a01441e580c70501014e21c800e80a307ec001404d82b20714115808324e603cc09d404984b605dc0d285a700920fb2016c2e9011d008e256800e800f0db40344003800e014c2e985d50a5a14bc2998527042a17fc21b84a1000634e4016822b08ba136427b84f109ea160c1d38513013604242824003842a02b4299852f00a617fc00385d30baa14b40018151004613c41999159144e117461c822b009a018c1248109013e4fcc14240238006085429985270a5e014c25084370bfe174c2ea852d00463b5c04d8051031613dc1269159047e38ca028c21502a2120405680508047014c2ea85d3042a000c0a88481015a0724299802300a30f4c09d402382a205b40c584f707d212fc22c4003842a02b40e485330a4e14bc02984a1086e17fc00385d50a5a055426884cb0292051caa282c90a9a01440f38023089a0dc411f87190e0e09e47928f5f1e323c2c03080030e5a3d6a028c215015a14cc293852f00a6128421b85ff000e14b428f805100c601941248109013e38f414290090dde129414c838d1be50146296804d837a092a016c03b1a720b22011c0ad0a9a12a2003c21505d2085429681c9015a01342998215000e0464273400780a2147c10a8053004617fc29785270a6601c414485d30baa14b40168007003211748ac84f709e63702003c151090202b4115855f00c601940038cc903ce488c27887d8800f054405085e3000e085c04384f1047e14f2043c151090245643ec8dcd1c5a0d540dc85511c4900b610a8051015a008c299852d023208ac2af806300ca021c0038f191ebe3c2c0168f12810f33240f384a50531008e02985fb00a608541ec85ff0a5e149c28f853300e2174c2ea852d0b06021c8ac80910496008c066844d089612949ee91290e1600c2011c5330045024610a80ad03920152043c533042a14b422e822b1a7255e2028c5fb00a5013602a824a809307ec0294045a73a0562021d2e523ba0fea01cc39d001d0016220800e8003011401c809102a2183402186870d1e00e404885070002001432f80491cca3a047308e850ada171c0288b3911fa0a2a024c00500923e6c8158f85105e021a024c507000a01247cf8f7522b6152c0ed87530e320e82024c005009a01242888f8881233c247888e53091e3d0201cc04300720fcc2838445001e1a947298f4106fe3cfa01cc043008a00e41eb8441001e024405382071cd5029e1038fb306fe3eba048c04500860f5c220800f0a1e1a1c28a915b07721a3c002865f03da45540f280490a92406a01cc04500861a3c00286870cbe202c06f837301c200e47cf8f9b1f1e029c6a888e6807302442e4803881233ecc0248fb68073024401c902a81c339947408e6b0a7e17da06fc00f0d4a1124287851507ce171c8ad81451cd6378c4668190808b010c34780050d0e1a54204865f0432087406f804501c23f1c7e594c10093171c29f804d0091038602680dd1d563afc76185070a7e171c024c0872326381441687710e3223742f882f4808b3a9432f8e6f1d023a1429f856d0b8e038402280490caa0dcc69a823911ce232c73d891b11922124875863305b20952024c5c70ada14fc32f83b9009217cc11c88ef11e623dc73d891b052a21243b980f481c33a142e3856d0a7e39bc0c78e7d03ae038418e804911de23cc47b851b12360a54424874301eb43ac8818d8904a903867378e7d1c7e198c74240df9cca3e4406e8eb2812314fc19c404384b60e6c72380df008602440708213032a159434d82b30d4a24cc24f839f21fe125c0a480f521ca1ac432042b381be084c002865f0772081c0f282b31f8e3e447e28a471f550ace0718f99204211fc7d841e59cca3a0423f8e6a81c3096c0f240df81c20acc7e280df1d6d0ace07182b281c339bc73f80e11c7d0c4618884068a3308e410a4511a292144228bc7470ed90a668e8829914b51456742901f06fe40aa287ce651f2e0dfc7cd4505847e410a1cdc39b1dee003a281c177041506a601381a91c71131e30681a5098d13f6174922d08e5133e956800e8967044c01343b185d2173c10e42a78d72186a141c60d002e38e426881ad0cd6009a03dc07b001d09de1538609216a0ba41d88c2d0b52155413b828287630ba476683e507620f7c8ec84a1064e1334a0444958e7a138c3ab89370c1a4334879813f17a9122e3088240890f1cfc35f8262890b1c640d282870d7230dc45583350b39120e0a3860c821b04344324475834a1bca1b2c365001d118625193ab0ae1))) (q (ReplayFast.packedGroup 6 0xb5c728895b06b60c1425b84c310e621d44d790cd2352228419680b7024e28b40c58ca1193a321c137865b06ca327c9ba840718f6515c91b412785ae094c15e830510e6433419680bb10aa074443b880910ea22844d78e510286050426184b7027e256c8e5815502b202843068127085240141e483c50a92179c18e80370f9e1f5c41c8865104e419483182d11f9a080c1068f78824f320c04f8c7e81d704ec958409180060af412984f9024602440c5831b1e3d0246001843104a6049c83488db0ff20b5401e80a1051e039c05b831b048d00f60a38158802b051c17b400381d6329c0018c1701d604bc00a8afb0122326c01e82c50436324a001c003146a08a2097cbab194a024464d803d2312233c87980eb025e305c6fb8ca681d7000c17980ea825f08a400140eb800632cc0488c9b000648a457d8771028e00f460b8105057a28d40978ca52312023446788d100d601b442a91c71142183463e914506361c5c644844d02fe3754075837082ff0e9426f8147014202b405483c90a4217a405b817f188242e41358477221a0a8a097c091193600f4001922915f6305c15e810517ce051c8d98ca3228a322420d827311a2234c45088c7101218340ac8725025e31f422680a10b1601ac26e921306520bf204dc7250922556a048c333000500d60d2831501b6033439a402fab0e1ae413b4003807a00bc6528b610136326c823809105aa0b5c60b8ca30006062c15b40038136000c01a84b88123026c0f68b611936411c0018091194507b604d8c9b16c22bec0c592c7188d026e01e802f013632920f5c65b258a0ffc05b8d6706c9079e2728a9281d70c6c07541e589ba1032015c4e50055077e26584e083bb181c13441db8a6e0a0206bc70b01ad07662de938283af1dc421041c986e60d4a007c39f001d07161cb800e837b0e6400741b9868a003a0d0c433001d064621d800e831f0cfc007418d8686003a0bdc5bf001d05b62dd800e82cf16b400741658682003a0afc5b9001d05461c5800e828b0e54007407980f2003a09dc49f001d042e1b4800e81eb0d9c00740db8956003a06bc11d0569033e1768652818346ec18c409b8006027c5b080c1182e0b5c0c28afb194626bc2e6809b258241ec06b85c281832d840c28afb0206000c04f8ca3146a03c40258c7d01360ba40678c9309c604dc30692e11a1e04fc2838c8901824d62067cdb10319026e35c86c31c16324a046d189020a0af44074073857a033a001cb61194e026c01e8003030a2bec046802f05b601cc271801b182e036c848843f00620ba449086b92b0e125445985e3219a3cd419680bf1911036e0468003007a329c039809b01b6061457d801b182e042c385800f05b603d4253818515f6009464485070b2503d607a84d50c1903d6174845f01ea0f82085c2db08be10d41d682e91e6a03d679685e30c121ae424a40db801e01cc653809b007a000c0c28afb005e00c406d90ef0c4627e4070c2e927dd036e001818515f6023401e8ca700e6006c60b89f51a1626fc05cc58b0c25026e00184f901722e6467f8d2b013601ac0d28003030a2bec03a800f0b82036a05cc03d01c2000c0c28afb0172305c122826b0c390386001818515f613e404d8075001e01ac0178b9719fa03fc69485c1034a036e18d81ea817315ec04dc03d011a000c0c28afb01360af460b845f005e0c6c309850d00c205d204dc03d0006061457d808d005e026c65380b916c1033e6fb8105240102e608182db025e2014866832d01b6035465282db020604bc40290cd02ca050426284c3096e0cb405d80bf017202dc4048877100e168445090f320161de418086230ade1bec63e83c9078a0dec2f785e9063a0cdc007924b212e2a1a04dcca7007a000c0c28afb005e042c5cb873d07ba0e02046c03d16c2324c001818515f611bc70586b90135000e5b0808d00e6326c00180e0811b01cc64d80f52312233c00185a3011a033c1ee94c681eb01cc0018c9b0276051407a8b99172a059c7f692a4828b04ec0018c9b0b460234067816729e904ee01e80730006326c07a8b99044a2e5207acc9b01c3411c6514073805e3292001cb6108de324c64d84db0006305c5eb8ca6800700f4017823f1756000c0c5828c800712bc8f391ff03be25cc36991e7095e47fc08a8119118a0c9477e81dd004e07f4001402f807a01cc0178ca6812f06941d8402f812e00bc3d484f900e62d84651801515f603d4153911c8137329c88e8ca2812f01cc1ee8015005e2d84105818b0dbe13f400a8afb193634ec6538c7d09ba0962039c02f16c21d1c3c98797193600d457d80970eda026c2f285ff031628d46518c7d05c60b0c38b84dd00e6494c60b806b05ae05ec0934097805e1ae43cb803515f61e4c3a38b610086326c63e8ca30e2e1374161925d0de21be40398c1680870ba41fd402f80861dbc2e785e516c21da43a480e1193604dc109802f012e068407a8ca3198225f425382bb04f62cac07984c881eb03fc63e40e180861da43a3801509f2062c6ce404381c2005457d804309f22d84081818b01ea05541ee8d990c1e08447949347049d03d602184f901c20054059c18b02b5010e5b080e1002a2bec64d80430dbe328a021c6b9223a03fc64182e92122173c059917f008618dc9cd40e18d722d8432886d70dd21b7c07a8c9b0276) (q (ReplayFast.packedGroup 6 0x4922049c01b020a0af45f3813b2562054c46990671901013e09d801b1b7a05c465592b111a6419c1398c830812063c2b34019803600640498ab9012232ec5b38121003600640498ab90122013c5b182c316ca015c8c4808d0d72233c469806b10aa231c392858b16c61be455c81050c7a09ac15181b12191024e00c804f00361a0461d8afc80af2d8c0a98b6480330124251804f05122eac040945b0032140406c80a9096500662518bab22e61b64aa6805704fe38e4aa280190099015e251917304fa024c2b8813300ad024e251945b1b0e01e417483508103006c5d591730d72128c1448159027e052471c93e70402044c280807924ce233c46990cd118e41e4aad8b62809f11bc024c01b00920af415f804f01020b5416c8291052648a45808af715fa1c1c8a2845320e62bd4467917b01b603340d2831b055e19fc39a827f00a2024a040c01b009e012415f82bd01c6335404a896515ee136c4fb80031b7a0c8c04040e39bc22bf204ac01b009e012415e8cd515ee136c4fb80031b7a0bcc040caff28862c02027c049057e0a2400d804f16ba28940e38c9505ae01bc64b84df0102042418689f70005020600d8049009e071c15f8c9500de325c26f8b5d05ae18fc4fb8c85000619341af85bd202a32648088161180a42942a085c70641013e15f82bd0512006c26d804f20e6234474a8bab010227dc16b825f04c22ae40fd85851e722d62040c2bd057e2eac1448003012a2ae40c5808105ae042479e40958006006c15f84db1756013c1448095061a0b3468282510b7a03760d285850cfe0144172409580360afc1448b6304c232a44ac8585098a46da040c4bb15f9013e00d84db05121d4c02781211cf2000c13089f6809f006c26d8289059a042480b89f7000619c404040498512006c0718049009e4f445b28095059a444204ac01b09b604840a1404f96ba325c0838c3b193239e464a404981f6038c00d8049009e2bdc64b80911976048464c404f803644446ab80fd05aa0b641288003009e069404a404f803641cc4698809118e234445088cf08a6051c2748cad14862bfc8a28acb020a485c5f38c01191a32a406e8d830df208dcaad860d0a820d7435e8463009e320204ac01b02e604840bb860b012a2c0411181cf020a485c5f3817b046a472207dc0e3003606540cc8a45144a136c3378d57000609440b940e38036137c0718a250cde44446ab800305aa0b6412891d71499038e00d84df035607440a3866f01f62bdc0828cbb231202345f38c99119e234446d806d10aa471c450887d0c1a0c1c63c909b01c603748a28c8502fe484c42681a51d5d03ee00d84df0cde000c8888d5705b203ec5808acb20822bf207dc2510006006c082808d130201ac03680e301ba11d40a3860d003641cc46888a1119e471c42a82d905aa32ac63f9145034a322c0bf80fb1b010746144801b038e44449e882d5059a2ae404889810c96158c13041c780362bdc3408b5c8357006c26f80490cde000c0d58b5d208e041c64a830d193106ae144801b222241cc9e882cd11a60d7c4638b4716c5050e3378002809305e491482d52222431c3398c78803706ac64e8049182a006c18481c7028e336457c81d10c1a050a0e8c01b038e451464384eb0092305466c8af906120bcc0d58c9d0df20afc090825b193e120c63d84e508220e940e8845324de24441d58e1b124a249c19481a500d605ec11b88a121920d5c30f8039046a18d20e8c01b0242327c51681ab193a012460a81c705e6336457c848318f6139412d864b228a321c0a38c9102b202840e886b91b421bb4960806b00ea05ec0d290c900a206fc15841d1992209942388075075d071e02481ab098e44e20d5c1a5063601440d5858504fe1a2c049404983da327400d8a2d061201245af90c50082062c6c541c182f219ca039c19106ca0712024ca2d0451006e6508a2d0612077457c801b193a0b0c0e08c1520de071c1288253000623b40248c9f04ce01cc15591eb00d606c42c590c880930694028875302ee0b4443281db0e761db402481d083b7041416186f5256647ac4a488c71012215c17341d18d720fb496081bf2391070600d81c1034a28b4114831b076244e20e0c1dd15f20c2400d8c9d058628b41fc82290315006e18481dd15f2328403782670036074415681fc818f069406381190b7a078c0e0822b042a08742eb81db086d07460378c9f0612094412981a500061bcc067806b00e6305200dc1dd15f211bc648806f193e3284516830916be006c0e8420d84b6000a101c6f5216e0c1435c887321e64acc39d876d0a061da20e3c309182a41bc0e341ff9a6e1a6a0fed0d3182907760ee8de116bd07760ee8c9d00de077464e84af194207f463d81ff182a45d4459846f034a324471c858501b21ae44fd821e83ff077464e81150e1635640ff85bd04b6181412b41ff83fa31ec0ee8c9d0612000c11f871704a6479c066891306363f820fec1dd193a28b40fdc4af241a131c306859723fd07760ae8a2d0e3244e40ee84c70b0a005c08a81190c3a14e485e861283bb057438c91390b9e0ba48ee959b0c1a077410541ed945a01820e8c0611829050e0488c7b000610a40978b5f028e13dc129816b194245140a141c7857a14a20a1c44d0e320c6c6f78fe1034a0dc40e39462825f094c15e812302ba) (ReplayFast.packedGroup 6 0x2d1201ac10b0935008600d8035006e137c23780290042445401f4029975612bc00c91ff26e6036424c81131c7208ac0d68137004e00a404c8c108053006400d865710c63072010c01b006e11bc099803f0042006c01b846f00522eac257870b0232012409b8ad723b2126c335804d01ea05448f38087030608fa026c70b095e126c00d926706922344a0485810b0e168412b807f0d720b5431f8c7713f63212024c06b014208ac03c805b24ce10b469b88db1c1237f43fc81a68043006c01b846f00522eac2578021007602a401f870b0232139c013807900be016c26680df08021934489403f8032006c6078c1320ce23442d081a5062a087a010c06b003600d401b846f005212bc0ae801915ae00846078c13084e419c46991f1007e126c3788707059a459c60e403f86ae486c1b24021895e1c2c157813723b20464035801b006e00a45d5866b1842126c158835706ca499c21688d323e20e1c2c591e7004202640134021835a00842fd94b72b0a08fa010c21d0042034201bcbab095e0ba4024860d004a04dc08a870b23fe4764268806703be308401f84a1011d00d600d846f192e41cc46885a10032306c25791ff08de325c5d581fb034a087c18a8c80803300dc01a801919aa01340378b64809b006403782d7003618fc01a8019095e2eac23780290512325c646907312b22fe446788d3027e32b486691f106be1c1ca758003055e483405b84310cb6037c0269373093601ac10f835706d60e14170832b18623202026c497021e38dc0d44019806a006c00c84a3239a2ad4522853508c1006600d8019009a0b5c168886100ae28fc51d8c9520e6256418988cf11a204fc0a090cd1142056430694eb014231fc16e869e80af00d400d8289001605540ad80250d51013601a801b1bc22d8c5ae907311a6231c2c7955a806f00d4144803705d218346f0813f0092020400d804d05ae1fac4ac8c94809b1d4c5b18d7700ad0126306814905d200a42378bab095e0a0c71c84990e0a1c240d681af26e61284100802d039201e201bc019006a048c00d80490eaa01342378cd500da285c5098c7916b241cc478868505ae233c01b8959219a050415c94ea80db00d425780190eaa006c14490670bda233c468800321e616841af8df719322d9c166868513f618fc194816d00e6323a026c01b003201243aa81530ea600d41448c7f147a419c2f688cf219a43cc6fb8cab19b2015c130863f245653ac645813f016e209436588ab192a128c0264049806a006c024806d18fe1be43f5815316b21b0c55a811b213648a2036c049006a006c26f846f19aa31e45ac907305ae23444ac8e95098a013e49485848093006c26f8035084e419c46788d111aa433487988a11d2a46e46fb80490e3211bc66a858f0eae1314260873f0e8241e41e18b5d16ce26444c6832b066a0d7c001825306ea36bc2b4851b11ce1672024c58f0036419c4688e95119e433421384df006a054c3ab81e7098a028483c83c716c500d600d80190092013c01a8afd208e054c8c48ab90d721b0c3aa88d1028e2bdc450860d08e22bcc0ac8329084e43e201ac049009e259c4b1801b08de2bdc83988cf11a2235487985a1237237dc580870700da000c129809115e6121c1ba85ed006a36bc35c85690d0a098c2428543240d024614484c6811b051c26986370186073c05b80c91df20284100406d809e012400d846f15ee41cc46790f31bee2c043cd8af7003632c42de81d90d72036c31386850c0e53c2027c04900360244046806b04ba006c02482bd020a2f9c04680910cbe0c7c8c488cf10aa234c46388db10fa013c8798df711a222848e3806d00d60a246558a3d04b6192c0bd81a5219238f40d881bf012a1bc404d829d05aa09843c88147228a04dc645860d083605fc63f409b8dfa006c077829b03ee0c1442990fb061e232c40f8b630b3e1b241798f8c812b192c14482a505460b54130826b0c7a05346d0822b0305013e37c81530e4a1ae4360863d04d616c415140498092013c57f4093831e00141f2404f8036024432f8105057a2f9c0278cad012a32a404d8c97027611b4899818f0d72024a04dc6f9020a0af45f384e908a641cc16388cf11a6215445f88c72ab61c94362856b0b36239c48d90fb228e354c151409580362f9c06d81d8809f006c1b184b509fe0b143e88c9708de32a2024c01b0032012400180910862258c4b382d110ca013c580821b0e020b6457b910509b641cc57e940d256a234436f86250c52130439d8743114211cc3b688e115e6178c783404f803602444b2800304a610c473c8afd057e09cc23588d31572231c0a39565082d01260bb8dbd0242006c00c82d110ca01245808afd0e020b6415f80bd04061ae4128876d0e7606943bc83b1129a3b3c57940499b7a048400d82bd020a2f9c267804920e60b1490b82c7119e234c6558855118e1be404d4049803632640808c948033012400c8ab50092006c027809500061c0c15f80fc812b006c0278049012a2bfc6de817115fa2c0415f82d929c5025602780490e06006c00c804f028e01248c48153119e234c35c825b21e6231c8998df70e4a056409d8b010b16183462491450c9607fa027c01b1976024408282bd003201240a38be70276013c237913302b211b435c80a10652063c0498ca918fe137c8c488eb084e)))) (q (q (ReplayFast.packedGroup 6 0x477401ecc9500162d7201bc02f006e012409a8c9702f232548238b5c806f00dc22f9205005e090c8ff8135004614d401e80030806094c0278c7f16c6019c306813f0b5e257c655404f89b6411cabd928716b2178c194802c807b117c0d2825b08d100de83988d10b4247fc25e80228053001c01b803d09ba13e4014802e806f001c01b803d895e13e466a91ff007d00de003855709f200bc00c8037181d00be01784f9009e0fdc257803d03a611bc2ab9373071e03641a68e390932044c26d8bf9010a0c0c11581ad026e009c43180990721013e09a803d807a0c0c169403d805e074c27c83f7007a00dc197403d805e13e41fb846f071e01ac0e9821f084e41cc46991f111560cac35c83890b16095c74b834d02c20212017c221156a05e405b838f20e6236c3fc81c1065e109c017806b1b7e0392017c1790269001e0278af3005e006c01e8aff0bfa001c0e6404f805e006c01e8aff20ce001e0038003005e36f457e8121160205dc18c801915c2259446788d321e6231c02786b90eda1cec95982db04522ae2027c319005e00645708119000e000c0908b011b7a2bf437a817712ca1c7c2c581a504b6078c116821c807b00bc18c803d157200645708965045100f618c802f0036411c57e800700060064570896504b6031a017c00700060c6427c833300ba0fcc55c8b0115e6027c8e74007807a015c01e807315fe0c6427c802f15e603fc57e809f16021cf403684a70bda1394278896500be188c3168af504a610a40038ae122ea24dc027400781321cf416d81190e16061c86690f324ea2f5423d813f02d218dc05b8055004e0c9c06f805b000d017e01e807315fe0c6427c802f15e603fc57e809f16021cf416d85ed09ca18ac4a38e95009d00f60178af3007a2bd418c801915c2006c26e93d5119e43348e3806515723c0c372877f00be2c04311957715fd019601e8af5005e2bcc00d84dd06324f5446791c700322b8432f8147023a488405b840f08163104a1c8b0106ae188c3899319077a036c264403d86320064570803d17ba2ae201ec319007a2bfc00c8ae1003605748238afd0e16017c2d7818b1602184417780990481017e00d8319208e2bf42378af7005e2bcca4088d11142006457085ed084a137426184c50786098ca7886b905fd00f618c801915c201e401e818b00660c641298ab9003600bc579842500ca2bdc56a88db0ff2233c02f836500322b844b28125201602dc31184070232184491b8027064e0154050854f000d01e68838b0080bf017c032c03d157200bc57991b115fa37e41ed405f863200f455c801b005e2bcc20f88d11142233c21284dd15ee53c434286b9009a04fc8f985e3078607842608df9123e2bf41858b00809b062c0aa403d863200645ee8ae0805f00bc03c8afe805f0c6402f801915c200bc00d842b007a0eb40268b0112ca04645ee8ab905b60bac0f48623027e026431b854c80bf00bc01e804d1602197c039805f086a2bfc0328afd0062165496f926915ed0196017804d007a10d40398189085e0c64129817d1602017c16f806502120c6c0da406585d200f421a8965242a066c09b91d9094100be01e83ad09e60134580865f06ca068493084010c4602dc032807300be11442848aff031218ac018817d128e25342378ab90b42206c57b8bfd09c62b84174802e80cb06841b28b010632006c00c8ae100ca036c385807f019a071203fc1a106ca498431183ad080213cc4b28319031e063457b8a59157203148f180ca80cb006c0d0836524c2188c5808afd041608bc57f944712e100f60268b0115ea00f403f806501222bdc09d846c80ff01345808af50c5a0c6420a807f003600641758ae11572094c41e90d315f901fe57a804d16020c64174807e807b2bd40268b010652023c57b809100ca021c01e8afc80cb01cc026865f00ca114404180310a11024631683190036006420c844314b22b5457080b71572233c08e83f5174d01960268b010632020c92f817d00c900f60268b010c5a10541ac807915fe138c01e801b00be129c3158947129216848f8846507061ae42c590b5098d00f60268b010c5a0c6452c803c80f301e401ec2e9007a2ae2047c32915ea0134580818f0e06021e1ac8415082501362418ab900f22bfc174804d013e2bf4047832901223cd457a809515ee18346d880872739025605f831904a6138c3618465116622e486687f529d6208c2bd8ae08123023c18c804d09062ae403c8aff013e094c57e82e90cbe25942f186010c060f3c1ea82e301222bd404a8af709c61b0c0e588bd116e21f449e85cd0eae2b8439d8d0e812b13d422b860d1c16127445882c90db235041b683108123023c1ea85e306520c640268483157201e457f809f04a62bf417480bf083a024457b8e0b031e1ae4484409189c61b0c0e588b3116e220c9e3408f85d200b43019581010f0c640268483157201e457f809f01822bf44b28507010611f48928ae081030ba4059404d86320064570871309062ae403c8aff0036411c57e896505de01340c5861080f3057417480b300e70c640398b0100f22bcc33382e915ea01fe0ab806480f3259403c811115f901e627c80ff00ad01ce27c809f0bd6068c3f0406d8632094c58091ab00bf0c6416d805786662ae2026c0d70482062c0194049894647fa01fc1d30032) (q (ReplayFast.packedGroup 6 0x41a470f820b11a60b5446394610b22163437a800720d2234c46389d10d72176c01a843105a2219486f8803033e43ac0178197032a3dda017c2291836304c3b484db0119001600181470dea001c9e182c309f20064010825b005e05dc2d582290c6e27a44f68047099e304c2299073119e234c87988c713a2518435c86bd0d8a162c3b682710e76134c0c8800525661ddc0618c11181e0b542b487df0b9618bc42e8d8101da022c4614047800e499c21680750676234c46391f11012274481c813108c6304a01ec2e9012500be00184f9003200840678c1a804300bc0018021007a006c3a982f5008e012c106804f00aa29341144055800e0b0c8c488d3118e234474a88cf21e6137c95286f525aa5184311858b0d32178c37b82fb1f85013e0178021007a006c00c80470096083400382c3028e462446988c7119e43cc3a982f50006307411286f525aa274460994610c461ae430693af1ac1012e0238021007a00640178c19019e000a024d0b90816188c0bd8698808f00bc010803d00061d4c17a80070246062c13a403d804200bc001800702460ccc1f9800d00e10086017800306de0084019c4f900630ccc1f981d301fe0cba010c36f010a1bd400383b5005e000c3a9801b05ea137c8b3918905aa233c46888d311b643cc4508e95118e1fe496a862300620fdc019834d023a04645d380b700420e3c1f18f5124de1d5c38f81290bc6162c34c869704a2422a010c0b7028e001c0ac80a10272051c0ac80a1060604ec010846d008e032c194832f24260e42019c0072312234c46384df247651fc7b8803d071d00c6a1e801b010a1bd48b382d506061234166402f8ea6197c018802f006602141b780070096006c0be81d31bf20cbc0248ef3009d012e003836f0ea6137c83488cf11a2234c8798e95118e273c35c83e323aa00d2019c7530cbe00c400380330586094c18d8fc28093020c223403d8d7200d609d9132806700bc3a9865f0062001c09191131956094c1568c19006a2d8c0c5803305d2184c3238df302e900d60a3817d003641a44678bdd23d24882019c2530cbe1d4c003812302ba0b6c0c0818b19160c6c0d286450c263f6410e80510a3208ec3708552805f00bc019943d03a500ce01787530cbe00c40198035287a2d9a01ac0070586094c0b586f5006a009401dcb592666303a01acf290bda10a47b6863923a6083c10280a3014a164478682971e3900ce0038253005e28f48898b6319560ab40a386730c22306463f8119023a34bc0b780cb191500be3a9865f006200bc00387530cbe00c41b7808500660cbc01a801b1b9e07cc7798390806b001c1b780850ea6197c01884df086241a47b18971119e234446983cd21e63a5446391f1101206844e7903907c500ce07f873d20d2234474a84df0ea60ee42f68f6d0eae1ae4017953d07c500be129831b1e51007e32f8753007a00b400f803300360dc48238c7f084a00bc7b1895f089900be019802f000e048c0c54033803e00b401e8007006631fc025888900ba00d420e8c76806700ec01982ef0e26122a01dc01f09f203fc02d403586ca014c58b401f807a197c016802f16b22d8c00f8253007610a402b402d807a00bc0038123006a263c5b182a1003e094c01d82e9002e056426a8149004e165403a842f0cf200b4487402788a2020c1ef8049031a009a01dc253000e048c32f875306e2062c7948f6d0422056a01ac03d0cbe00d4025803b04a6015201dc75306e200ec3104055800e040c0f9807500a9007e2f685e3003e2854177831b04464fec2928062803f0ba40ad8007007a0ba42f1802f024600d40c58f3516b6007c022c0830089017601e8253000e048c017818b05860be202dc007024600bc0c5803518fe17b4214803d04a6197c02bc2ef0ea61c4c18d94e12a12161201ac007005e048c0c58007020600f4129803500ea222402ac4670e46322a01ac451010600d2024c1650e2613d408f810b0992126c22d8116806b1c4c27a8753002e011c90282e902b22b5cac08149031a009c1938034807b00bc3a9830306de074c01e801b01fe0cbc00b80e100aa1144041803f008e20541c783e30b42138c0e58465015e0ca408c8049004d0156003871b009f1c8c1c84049821601ec0de4047831e11b201fc007020654bc0b18391016e0d9484a403d86de00bc0e9865f0ea613e4005837102aa00ee26b92e0805f1c4c3b8865f0ea60a2407482f113060ccc1df80b700360dc43119189033a235426991b9005e09441298bdd08aa0e4419e90b9065d00be144877101d20bc4199801b0862260c11e8623051e19d42f18231043100b60f7889b144500a627188ba80471b0c22986f920f64b04488892500d60ddc194823706ae06f2010d45b12464f9c0dc8046800f001c01081850035008627c8007005e008c014802d19aa00fc0378020806f0b54720402d800e008c0148bab00c100a60148bab006e0464121802d007a41cc46885a100ee087c03e8027002e12f40274037894655344918d8700522eac08a8119043e14e400b8350805b2eac0ad81550076052a014c4f9005e00646f0809d006627ac0ad8155007605242584023800e00a427c802f0032008c6f0809d0269008e2c78037009204d401688ab004647fa016c179009e173c30d81c30059013e63f800b16b1012609a803702f2) (ReplayFast.packedGroup 6 0x6c1b88e1f05aa18341478c0f026e48fc1ba401f800e003c00b8019000639241998001003e0084214841d16b22d6c1d6836526c9008600b800f000e00641298e4908a20ccc0108b5d256207c4899846d114624f41a58b5880430b0c011831b1be1007e0018007001e005c724801904a61144199801f0ea6020c2838b590bda0c6c7f381a500a2185caa6855b0aba0de45ae401f801e006422880170df2001c16181f30a162d642048ce316ba382c6f992b10d720ca49f540178016003c60c8019002e0ccc5b14017801e002c60c8017001e001c0058c19057a0064000800919161d9c00840178006006427c812f000d002e0108001000e048c00b800b004a460a005c00b000228f4001801f008232a200bc00b0002241c9718003003e32a2005c0070246008400b80010016000c09083b7004b135c02640178002002c48380028017000401292e3000200943a3800f0cbe001c16180170042006c0058b5920ce137421288cf238e0bbcabb8d0f0c462d6c85c81e526d20c5c05b86b908f24fd418d8f010eda13ec2c5820900d63f7a005c01b004a002c00780010e8e005c687801b0cbe094c218844d06363c92012c01f000e005c010800119022d940788df91b360eda00bc001004a006c1f981a30006007c00b8ca8803f007c0004017804a006c1f980030002068c0168a45002e02bc055832727f5005e00080250036068c01083f30006003c0168b65148a001c0ac801709aa05244448026805f048c040402589f2001c0918081004332cc000400f80420164000800f06060102010c001001e008465981d280430dbc000800f003e000c019801b0016001c01086230c9236941c84021800e055409f84d7188e0b543ed400f800e0dbc1a682c10df200040108003004a48d400780590e8e00bc1c7813b2562234c834402f800e0b0437c9235001e0164082834f20e6136c90b88cf11a2234c09688a1118e478483d85910b1a1ae435e846308e61db419785e3084a447a012c34d00420dbc012801b08a2001c1b782c100020ccc0e984ef01fe0cbc0d1808300b2008c0f8838e804b000c0038e49069900861b780210062006a010c00106de00840908059000e0b0408284df2825008609080590022003c00d40118f420012007c0072312260446980eb071d0006007801b004a008400080590022000c1b78303005e08a41a6402f82ee096c111800706060414a3f82c102f600bc1c784db242e3dc403581a521921ae43058173050a38f41158233046a03cc0a7402f800e51fc01e813b065e4ac4a3e40258022000c007801b000202141b7800703a602d41668007016a0b54181848c8023003c00d802100020214276836f0dea001c32f820b0022074c1fb8103016a00941dd8da3059a0f44167906710ca233c40188bf228e06ec78b4011801e197c1058021000201641b7831b0022025c1974011810a006c83488cf063610c40a384f70cbe0ee40088391079a11341f5843d1c66415c7f0873b016e03542ec8da71d7500460a38159060610c483488d11142137405080ad01520e8c1f4801105aa2f42008d069119e43cc21884f70dea0c0ca0692b30c461cec887854c801f0084000805906de003c19981d2801f003c00184f9010a001c07f832f0cce0e441e683f10e3610741f7803f115a13144a592fc801f001c19980090f5a00140e9871b07210016053844680030084000801b000a00ec1998a3d0036001c006800304a600bc5b190a9030204bc6458c190cce31fc214800d0006094c0dd831b06fa53040078075002202ec168863b0365003e18d80990cce13c4228805306ca14240588fd1001e0aa4a02816702be134c1d982b1089e1adc24d876504460c9a01dc0210002006c0028007001a000c129802f058639a40b5803b168a010c3338b5b017236ca021c007000a000400d800d000600841298e69007605ac5a282c30dea176c228802f16b210a4022804316b60d94007858b28c224b43fa91b90cee188c20283ff016e135489380e68087000c5ac84290085003e0e28069001d011600386f50bb6014c5ad80438172457a01dc001006b0ccc00d402f800e32a4734816b23362d92002c0070002006c6558021195a0ccc5b3812300e20fcc00182e90b9e22240224001800e0014655802f16ce051c0ac8005000e32ac0178b67028e008465684f90032307405082e91906419c21388db0ff207d483388db10fa028427c8019183a000401a93328003001c03a806b20ce236c3fc88cf238e109c27c8019183a047416a8ba7016e039c12882fb04a6000c0bb817b17ba06ec6478001009100d6003807500d60ba427b82c309f2006460e8a4d060a387c128800302f62f741768fdf0b6e081c09e402f858613e408180d311ae183c182830f03a9001627c8019000e048c0028a3d183200bc64a9073119e2344866803518fe109c01d818b16c642a432b8a5923ee322c311813f0986184c30a86370232157c52e8144807713e400c8c19147a08a201ac4f9008500be00284f900323064017814717ba488464580b7083609cc3068159119e234463f80a1238e228426e840b214604ec194846c805f00840028ca9000e13e4091818b07b5001627c8019000e048c16193c30dea00140c58b45004a00ec21384dd01724fd2002c00705861bd427c80190042001432f80fd04a6))) (q (q (ReplayFast.packedGroup 5 0x442f6800a80230024002800100060044006c01b175e003404f8c1c8023000c12d80010b7a108c0038075000a419c46991f107120ca419590b31af6003e0638c1280171394211800700ea00041298ddf0cf2006c482890f013e4334879889b0fee0e247c08329065602840ab81591af604fc5ae8bf1193100260008005069a0c0c030400580020014005825b0b7a0c0c06e4005801600040038019057a003404f87b3066600240028b670ece323a005c001001e006400580110026263c0888b64802700040078019013e000c0038ced02fa094c656925f044e3cbc0298c8c802300040078019013e002c001800704a60cc45b383330031003e005800303a600d4007805900de0002007c007086209cc469880911a2051c1a78361020a0004237838f001e452c008860d065d003e0a3860d000e10c413988d31012000406680db08de0e3c468834f06c20414197800f002204ac478806b0d7239cc01c4011890e17b422984df1d2a168421884e901ee03e42c7826308ca1d640f38741066a0b2c051810c801f0004237838f065224cc8a686848017000c003812302ba002c00d80190316003c197800702ba00ba007c007000215fc0428e7900b246244688707060617b4237838f03c2036c06682af0e6a1ae436982631ece1cec01b8d3a8017000c003815d0512000404f82cd024e02148ba8181113e24141c8800b00a60d94947805903ae44ec6fd84b7098602dc84a8405065e188c0fc90048017001c093815d0512000404f82cd010a06041c89175021210bc009900f06ae007435d805903ae0e3c89d8dfb098602dc0159095065d0006003800f002a002c00c84f9000204bc0014001800e003c0058019002a005c078800107e60024008819318ed002e00a80170016003c000801f0242306c82380ff07e6303a00fc00b002a001c007801705860004001801f01e2303c0d18c1b1112020c0f88c1309c61b0c174860d2b0e04fc26a88b303d64334a978c10803f002c0078017002a006c0ae81b70006001c1618e1f05aa0ada00ac007001e005c161800b0002007c0108c1b13d62d1409085eb0006006c1298e1f05aa0052010c00f00320ccc0078019003e00044c7834716c9007e003800f002e0b0c000801f0042006437c833307e600445ac8e1b00ea2d7470992c08043007c0058b45000e003c00b82c30666006c8c488db0ff2234c46388d11142233c8e384df028e002c4f580010c1a303c213914505e630441d28159014202b405490a3039e0ca405b94bb0ffa03940bd835708ee01ac01c926f0276304a00fc017001e1d4c00382c300160004001801f13d62d140a382530666) (ReplayFast.packedGroup 3 0x62c4c1823e801f0044006875307720004007831b0a1a0182007c011001a0014000809f183a1cf400185ed08de0694609828706561ae4014400d80120014000800d04b6002c2c580050002419c46885a108de06948598315001d004600280010022000c12d8dbd183629140634011802a0024003801b04a601d413680a102460fea005c423000e01d4004801104a6004c005801b20ce09b446983c12671002e0058015800a000400a89eb0222306a00ac00119822914030401384a6108c0038075000219e43638905121e006c866889b0fee027c1c48f8106520cac050815702b235ec5ae813f19320b6c8fb400b8012)) (q (ReplayFast.packedGroup 2 0x1e00082e9063602240304005800a000c2638c0e8007000c0038001019a184a003c0010006033400289eb063603740004003800a0004007801b20ce23442d0800308de069418a8c128007001c004800f00360044006800304a60dd43118075139202dc1dc891300161d4c2c5842302460c6c0018f25053e) (ReplayFast.packedGroup 0 0x5000600040038a1500c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42175 : (runProg 6 (evenMask 217) (s42175,get4 s42175 0) p42175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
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
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6607 := (m.poolC false [30, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h44 h64 h74 h78 h84 h87 h90 h92 h93 h94 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R (R Z7758 u64 64) u92 92),(R u1 Z3 1)⟩,⟨Z1122,Z4512,Z1122,Z1122⟩,⟨Z2044,(R Z5504 u22 22),Z2044,Z2044⟩,⟨Z2770,(R Z6552 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u84 Z183 84),Z3632,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z4640,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2227 107),(R (R Z5730 u29 29) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2870,(R Z6851 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z512,Z3824,Z512,Z512⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5011 u29 29) u93 93),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5835,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u43 Z3018 43),(R (R Z7253 u74 74) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z813,(R Z4195 u22 22),Z813,Z813⟩,⟨Z1856,Z5291,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z6168 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3238,(R Z7449 u92 92),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7782 u94 94),(R u65 Z29 65)⟩,⟨(R u87 Z1176 87),(R (R Z4528 u29 29) u93 93),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2061,Z5665,Z2061,Z2061⟩,⟨Z2786,(R Z6626 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1383,Z4700,Z1383,Z1383⟩,⟨(R u107 Z2271 107),(R (R Z5746 u29 29) u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2892,(R Z6880 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z559,Z3849,Z559,Z559⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5044,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),Z5862,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7334 u16 16) u94 94),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4238,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1889,(R Z5445 u22 22),Z1889,Z1889⟩,⟨(R Z2654 u20 20),(R Z6265 u16 16),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3298,(R (R Z7538 u64 64) u94 94),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z7806,(R u65 Z67 65)⟩,⟨(R u87 Z1192 87),(R (R Z4544 u29 29) u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2087,Z5693,Z2087,Z2087⟩,⟨(R u87 Z2817 87),Z6725,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z326 u23 23),Z3718,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1423,Z4931,Z1423,Z1423⟩,⟨(R u45 Z2309 45),Z5779,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2957,(R Z7005 u94 94),Z2957,Z2957⟩⟩,⟨⟨(R u45 Z631 45),Z3878,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1769,(R Z5220 u22 22),Z1769,Z1769⟩,⟨(R u49 Z2524 49),Z6006,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 Z3113 45),(R (R Z7365 u16 16) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4335 u22 22),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1962,(R (R (R Z5461 u22 22) u29 29) u93 93),Z1962,Z1962⟩,⟨(R u84 Z2674 84),Z6344,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3314,(R Z7650 u92 92),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3598,(R Z7851 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1236 87),Z4572,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2174,(R (R Z5714 u29 29) u93 93),Z2174,Z2174⟩,⟨Z2841,(R Z6784 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z369 8),Z3769,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u87 Z1603 87),(R (R Z4991 u29 29) u93 93),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2334 45),Z5807,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2986,(R Z7109 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z738,Z4076,Z738,Z738⟩,⟨(R u43 Z1804 43),(R (R Z5264 u29 29) u93 93),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2556 113),Z6080,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3185,(R Z7386 u16 16),Z3185,Z3185⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z4360 u22 22),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1993 u110 110),(R Z5485 u22 22),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u113 Z2726 113),Z6428,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3337,(R Z7677 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z7763 u92 92),(R u1 Z12 1)⟩,⟨Z1128,(R (R Z4516 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2049,(R Z5508 u22 22),Z2049,Z2049⟩,⟨Z2774,(R Z6578 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z4658,Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R (R Z5734 u29 29) u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2877,Z6856,Z2877,Z2877⟩⟩,⟨⟨(R u43 Z530 43),Z3828,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1660,Z5025,Z1660,Z1660⟩,⟨(R Z2482 u110 110),Z5846,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u107 Z3033 107),(R (R Z7298 u16 16) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z822,Z4207,Z822,Z822⟩,⟨(R Z1863 u44 44),Z5299,(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨Z2626,(R Z6208 u74 74),Z2626,Z2626⟩,⟨Z3258,(R Z7458 u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3496,(R Z7787 u94 94),Z35⟩,⟨(R u87 Z1180 87),(R (R Z4532 u29 29) u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2065 8),Z5678,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2792,Z6658,Z2792,Z2792⟩⟩,⟨⟨(R u78 Z281 78),Z3682,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1398,Z4710,Z1398,Z1398⟩,⟨(R u107 Z2275 107),(R (R Z5750 u29 29) u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u49 Z2908 49),(R Z6909 u74 74),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,⟨Z1731,Z5054,Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z5869,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3089,(R (R Z7342 u16 16) u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4250,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u45 Z1904 45),(R Z5449 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,Z6296,Z2662,Z2662⟩,⟨Z3302,Z7553,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z88,Z3551,Z7818,Z88⟩,⟨(R u87 Z1196 87),(R (R Z4548 u29 29) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2097 u72 72),Z5700,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2821,Z6742,Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),Z3733,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1436 u26 26),Z4936,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u109 Z2320 109),Z5789,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2968 u26 26),Z7011,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3883,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1775,Z5249,Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z6016,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 Z3137 109),(R Z7372 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4344 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1967,(R Z5469 u22 22),Z1967,Z1967⟩,⟨(R u49 Z2688 49),(R Z6364 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3318,(R Z7656 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3604,Z139,Z139⟩,⟨(R u84 Z1245 84),Z4588,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2178 u44 44),(R (R Z5718 u29 29) u93 93),(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨Z2850,Z6800,Z2850,Z2850⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3794,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u87 Z1607 87),Z4999,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5813,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u90 Z2990 90),(R Z7141 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4080 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),Z5269,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z6100 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7392 u16 16),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R (R Z4469 u29 29) u93 93),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z2006,(R Z5490 u22 22),Z2006,Z2006⟩,⟨Z2742,(R Z6456 u92 92),Z2742,Z2742⟩,⟨Z3375,(R Z7686 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R Z7771 u94 94),(R u65 Z21 65)⟩,⟨Z1137,(R (R Z4520 u29 29) u93 93),Z1137,Z1137⟩,⟨(R u8 Z2053 8),(R (R Z5656 u29 29) u93 93),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2778,(R Z6592 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z3651,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1366,Z4672,Z1366,Z1366⟩,⟨(R u107 Z2236 107),(R (R Z5738 u29 29) u93 93),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2881,Z6863,Z2881,Z2881⟩⟩,⟨⟨(R u107 Z545 107),Z3833,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1673 u92 92) u94 94),Z5032,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u49 Z2490 49),Z5853,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u107 Z3042 107),(R (R Z7311 u16 16) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4211 u29 29) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1878,Z5305,Z1878,Z1878⟩,⟨Z2639,(R Z6236 u16 16),Z2639,Z2639⟩,⟨Z3263,(R Z7503 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R (R Z7793 u64 64) u94 94),(R u1 Z41 1)⟩,⟨(R u87 Z1184 87),(R (R Z4536 u29 29) u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u8 Z2069 8),Z5683,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2804,Z6666,Z2804,Z2804⟩⟩,⟨⟨Z292,Z3688,Z292,Z292⟩,⟨(R Z1407 u92 92),Z4724,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2294,Z5757,Z2294,Z2294⟩,⟨(R u113 Z2928 113),Z6938,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3864,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1745,(R (R (R Z5211 u22 22) u29 29) u93 93),Z1745,Z1745⟩,⟨(R u113 Z2516 113),Z5906,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3100 u92 92),(R (R Z7356 u16 16) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z936,(R Z4323 u22 22),Z936,Z936⟩,⟨(R u109 Z1925 109),(R Z5453 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,(R Z6316 u94 94),Z2666,Z2666⟩,⟨Z3306,(R Z7599 u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,(R Z7832 u64 64),(R u1 Z100 1)⟩,⟨Z1201,(R (R Z4552 u29 29) u93 93),Z1201,Z1201⟩,⟨(R Z2101 u72 72),Z5706,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2828 87),(R (R Z6769 u16 16) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z348 u72 72),Z3759,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z4958 u22 22),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2324 109),Z5794,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2975,(R Z7056 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z3930 u29 29) u93 93),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1780,Z5256,Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z6044,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3153 u93 93),(R Z7377 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4350 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1976,(R Z5476 u22 22),Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6384,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3322,Z7661,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3613,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R Z1278 u26 26),Z4608,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z5722 u29 29) u93 93),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2859,Z6822,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z420 1),Z3811,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1617,(R (R Z5003 u29 29) u93 93),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5819,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z2999,Z7159,Z2999,Z2999⟩⟩,⟨⟨Z773,Z4094,Z773,Z773⟩,⟨Z1833,Z5282,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6120,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3211,(R (R Z7396 u16 16) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4476,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2020,(R Z5494 u22 22),Z2020,Z2020⟩,⟨(R Z2756 u22 22),Z6471,(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3392,(R (R Z7737 u92 92) u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7776 u94 94),(R u65 Z25 65)⟩,⟨(R Z1145 u94 94),(R (R Z4524 u29 29) u93 93),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2057,(R (R Z5660 u29 29) u93 93),Z2057,Z2057⟩,⟨Z2782,Z6607,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z231 65),Z3656,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1371,Z4688,Z1371,Z1371⟩,⟨(R u107 Z2240 107),(R (R Z5742 u29 29) u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2888,Z6871,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z554 107),Z3843,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1677 u92 92) u94 94),Z5038,(R (R Z1677 u92 92) u94 94),(R (R Z1677 u92 92) u94 94)⟩,⟨(R u49 Z2499 49),Z5857,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3052,(R Z7326 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4224,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,Z5309,Z1885,Z1885⟩,⟨(R Z2650 u20 20),(R Z6248 u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3294,(R Z7533 u94 94),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z7799,(R u1 Z45 1)⟩,⟨(R u87 Z1188 87),(R (R Z4540 u29 29) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2080,Z5687,Z2080,Z2080⟩,⟨(R Z2812 u23 23),Z6680,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u8 Z302 8),Z3712,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1411 u92 92),(R (R Z4926 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2303 45),Z5765,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2946,Z6974,Z2946,Z2946⟩⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z3874,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨Z1754,(R Z5216 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2520 113),Z5980,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3104 u92 92),(R (R Z7360 u16 16) u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4327 u22 22) u29 29) u93 93),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1943,(R (R (R Z5457 u22 22) u29 29) u93 93),Z1943,Z1943⟩,⟨(R u84 Z2670 84),Z6328,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3310,Z7619,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R Z7842 u64 64),(R u65 Z115 65)⟩,⟨(R u87 Z1229 87),Z4562,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5710 u29 29) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2832 87),(R Z6773 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z360 8),Z3763,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1579,(R Z4962 u22 22),Z1579,Z1579⟩,⟨(R (R u109 Z2328 109) u110 110),Z5798,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u90 Z2982 90),(R (R Z7067 u16 16) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110),(R Z4062 u22 22),(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110)⟩,⟨(R u43 Z1789 43),(R (R Z5260 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z6068 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3180 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4356 u22 22),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1985,(R Z5480 u22 22),Z1985,Z1985⟩,⟨(R u113 Z2718 113),Z6404,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3326,(R Z7666 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z176,Z3617,Z176,Z176⟩,⟨(R u90 Z1290 90),Z4620,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2223 43),(R (R Z5726 u29 29) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2866 u64 64),(R Z6842 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z474,Z3818,Z474,Z474⟩,⟨Z1626,(R (R Z5007 u29 29) u93 93),Z1626,Z1626⟩,⟨Z2435,Z5830,Z2435,Z2435⟩,⟨(R u43 Z3009 43),(R Z7209 u74 74),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z804 78),Z4112,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1847,Z5287,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6148,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3234 u64 64),(R Z7414 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u87 Z1071 87),Z4494,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2032,(R Z5500 u22 22),Z2032,Z2032⟩,⟨Z2763,(R (R Z6536 u92 92) u94 94),Z2763,Z2763⟩,⟨Z3399,(R Z7748 u92 92),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R Z7759 u92 92),(R u1 Z4 1)⟩,⟨Z1124,(R (R Z4513 u29 29) u93 93),Z1124,Z1124⟩,⟨Z2046,(R Z5505 u22 22),Z2046,Z2046⟩,⟨Z2771,(R Z6560 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u84 Z187 84),Z3633,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R u90 (R Z1356 u74 74) 90) u92 92) u94 94),Z4644,(R (R (R u90 (R Z1356 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1356 u74 74) 90) u92 92) u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z5731 u29 29) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2871,(R Z6852 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u43 Z519 43),Z3825,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5017,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2479,Z5837,Z2479,Z2479⟩,⟨(R u43 Z3019 43),(R (R Z7258 u74 74) u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4196 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1858 u44 44),Z5296,(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u113 Z2614 113),(R Z6184 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3239,(R Z7454 u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7783 u94 94),(R u65 Z30 65)⟩,⟨(R u87 Z1177 87),(R (R Z4529 u29 29) u93 93),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u8 Z2062 8),Z5674,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2787,(R Z6628 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z251 8),Z3674,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1384,Z4704,Z1384,Z1384⟩,⟨(R u107 Z2272 107),(R (R Z5747 u29 29) u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2893,(R Z6883 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z565,Z3854,Z565,Z565⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5050,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z5864,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3076 u44 44),(R Z7335 u16 16),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4240,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1890,(R Z5446 u22 22),Z1890,Z1890⟩,⟨Z2659,(R (R Z6289 u16 16) u64 64),Z2659,Z2659⟩,⟨Z3299,Z7540,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R Z7807 u64 64),(R u65 Z68 65)⟩,⟨(R u87 Z1193 87),(R (R Z4545 u29 29) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2089,Z5694,Z2089,Z2089⟩,⟨Z2818,(R Z6730 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z340 87),Z3719,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1432,Z4932,Z1432,Z1432⟩,⟨(R u45 Z2310 45),Z5781,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2958,(R Z7006 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u45 Z633 45),Z3880,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1770,(R Z5221 u22 22),Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z6007,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u45 Z3117 45),(R (R Z7366 u16 16) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4336 u22 22),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1964,(R (R (R Z5462 u22 22) u29 29) u93 93),Z1964,Z1964⟩,⟨Z2675,(R Z6348 u64 64),Z2675,Z2675⟩,⟨Z3315,(R (R Z7651 u64 64) u92 92),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3599,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1238 84),Z4576,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2175,(R (R Z5715 u29 29) u93 93),Z2175,Z2175⟩,⟨Z2844,Z6787,Z2844,Z2844⟩⟩,⟨⟨(R u8 Z372 8),Z3773,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1604,Z4993,Z1604,Z1604⟩,⟨(R u45 Z2335 45),Z5809,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u90 Z2987 90),(R Z7117 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4077 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1807,(R (R Z5265 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u113 Z2557 113),Z6084,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3186,(R (R Z7387 u16 16) u64 64),Z3186,Z3186⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z4365 u22 22),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1994 u110 110),(R Z5486 u22 22),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2734,Z6432,Z2734,Z2734⟩,⟨Z3339,Z7678,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,(R Z7764 u92 92),(R u1 Z18 1)⟩,⟨Z1131,(R (R Z4517 u29 29) u93 93),Z1131,Z1131⟩,⟨Z2050,(R (R Z5653 u29 29) u93 93),Z2050,Z2050⟩,⟨Z2775,(R Z6580 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z199 1),Z3641,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1361,Z4660,Z1361,Z1361⟩,⟨(R u107 Z2233 107),(R (R Z5735 u29 29) u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,Z6857,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z531 43),Z3829,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1661,Z5026,Z1661,Z1661⟩,⟨(R Z2483 u110 110),Z5847,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u107 Z3035 107),(R Z7301 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z828 u72 72),Z4208,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1873,Z5301,Z1873,Z1873⟩,⟨Z2628,(R Z6212 u74 74),Z2628,Z2628⟩,⟨Z3260,Z7462,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z7788 u94 94),(R u1 Z37 1)⟩,⟨(R u87 Z1181 87),(R (R Z4533 u29 29) u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2066,Z5679,Z2066,Z2066⟩,⟨Z2793,Z6660,Z2793,Z2793⟩⟩,⟨⟨(R u78 Z282 78),Z3683,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1399,Z4712,Z1399,Z1399⟩,⟨(R u107 Z2276 107),(R (R Z5751 u29 29) u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2916,(R (R Z6923 u16 16) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3861,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1742,Z5055,Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z5870,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3090,(R (R (R Z7353 u16 16) u92 92) u94 94),Z3090,Z3090⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4252,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1913,(R Z5450 u22 22),Z1913,Z1913⟩,⟨(R u84 Z2663 84),Z6300,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3303,(R Z7569 u94 94),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,(R Z7822 u64 64),(R u1 Z89 1)⟩,⟨(R u87 Z1197 87),(R (R Z4549 u29 29) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2098 u72 72),Z5701,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2822 87),(R Z6747 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z344,Z3735,Z344,Z344⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z4954 u22 22),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2321 109),Z5791,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2971 u26 26),Z7013,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3884,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1777,Z5250,Z1777,Z1777⟩,⟨(R u49 Z2529 49),Z6020,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 Z3139 109),(R Z7373 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z982,(R Z4346 u22 22),Z982,Z982⟩,⟨Z1969,(R Z5473 u22 22),Z1969,Z1969⟩,⟨(R u49 Z2692 49),(R Z6368 u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3319,(R Z7657 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3606,Z141,Z141⟩,⟨Z1254,Z4592,Z1254,Z1254⟩,⟨(R Z2202 u110 110),(R (R Z5719 u29 29) u93 93),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2852,(R Z6809 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3795,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1608,Z5000,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5814,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u90 Z2991 90),(R Z7142 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z750,Z4084,Z750,Z750⟩,⟨(R u107 Z1827 107),Z5273,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2578 49),(R Z6108 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7393 u16 16),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R (R Z4470 u29 29) u93 93),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z2015,(R Z5491 u22 22),Z2015,Z2015⟩,⟨Z2745,(R Z6460 u94 94),Z2745,Z2745⟩,⟨Z3378,(R Z7687 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z7772 u94 94),(R u65 Z22 65)⟩,⟨Z1140,(R (R Z4521 u29 29) u93 93),Z1140,Z1140⟩,⟨Z2054,(R (R Z5657 u29 29) u93 93),Z2054,Z2054⟩,⟨Z2779,(R (R Z6600 u64 64) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z225 65),Z3652,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1367,Z4674,Z1367,Z1367⟩,⟨(R u107 Z2237 107),(R (R Z5739 u29 29) u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2883,(R Z6868 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z547 107),Z3835,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1674 u92 92) u94 94),Z5033,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u49 Z2491 49),Z5854,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u107 Z3044 107),(R Z7314 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4212 u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,Z5306,Z1879,Z1879⟩,⟨Z2642,(R Z6240 u16 16),Z2642,Z2642⟩,⟨Z3291,Z7506,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R (R Z7795 u64 64) u94 94),(R u1 Z42 1)⟩,⟨(R u87 Z1185 87),(R (R Z4537 u29 29) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2076,Z5684,Z2076,Z2076⟩,⟨(R Z2809 u23 23),(R Z6670 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z293 78),Z3707,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1408 u92 92),Z4732,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z5759,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2930 113),(R Z6950 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,⟨Z1746,(R Z5213 u22 22),Z1746,Z1746⟩,⟨(R u113 Z2517 113),Z5960,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3101 u92 92),(R (R Z7357 u16 16) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z4324 u22 22),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u109 Z1930 109),(R (R (R Z5454 u22 22) u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2667 84),Z6320,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3307,(R Z7600 u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3561,(R Z7836 u64 64),(R u1 Z101 1)⟩,⟨(R u8 Z1221 8),Z4554,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5707,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2829 87),(R (R Z6770 u16 16) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u8 Z354 8),Z3760,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4959 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2325 109),Z5795,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2976 90),(R (R Z7058 u16 16) u92 92),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R u78 (R Z719 u74 74) 78) u110 110),Z3966,(R (R u78 (R Z719 u74 74) 78) u110 110),(R (R u78 (R Z719 u74 74) 78) u110 110)⟩,⟨Z1781,Z5257,Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z6048,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3158,(R Z7378 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4351 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1979,(R Z5477 u22 22),Z1979,Z1979⟩,⟨(R u113 Z2712 113),Z6388,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3323,Z7662,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z156,Z3614,Z156,Z156⟩,⟨(R (R Z1279 u26 26) u29 29),Z4612,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2218 43),(R (R Z5723 u29 29) u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2861 u64 64),Z6823,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1618 87),(R (R Z5004 u29 29) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5820,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u43 Z3002 43),Z7160,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z774,Z4096,Z774,Z774⟩,⟨Z1837,Z5283,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6124,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3226,(R (R Z7397 u16 16) u64 64),Z3226,Z3226⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z4480,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2021,(R Z5496 u22 22),Z2021,Z2021⟩,⟨(R Z2757 u22 22),Z6480,(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3394,(R (R Z7738 u92 92) u94 94),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R Z7777 u94 94),(R u65 Z26 65)⟩,⟨(R Z1146 u94 94),(R (R Z4525 u29 29) u93 93),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u8 Z2058 8),(R (R Z5661 u29 29) u93 93),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2783,Z6608,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z232 65),Z3658,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1373,Z4692,Z1373,Z1373⟩,⟨(R u107 Z2241 107),(R (R Z5743 u29 29) u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2889,Z6872,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z556 107),Z3845,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1678,Z5039,Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z5858,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3061,(R Z7328 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4232,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,Z5310,Z1886,Z1886⟩,⟨(R Z2651 u20 20),(R (R Z6256 u16 16) u92 92),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3295,(R Z7534 u94 94),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,(R Z7802 u64 64),(R u65 Z62 65)⟩,⟨(R u87 Z1189 87),(R (R Z4541 u29 29) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2081,Z5688,Z2081,Z2081⟩,⟨(R Z2813 u23 23),Z6692,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u8 Z305 8),Z3713,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1412,Z4928,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z5766,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2947,(R Z6981 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z3875,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨Z1755,(R Z5217 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z5996 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3105,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R (R (R Z4328 u22 22) u29 29) u93 93),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1949,(R (R (R Z5458 u22 22) u29 29) u93 93),Z1949,Z1949⟩,⟨Z2671,Z6332,Z2671,Z2671⟩,⟨Z3311,(R Z7642 u64 64),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,Z7844,(R u65 Z116 65)⟩,⟨(R u87 Z1231 87),Z4564,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5711 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2833 87),(R Z6775 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z363 8),Z3764,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1582,(R Z4963 u22 22),Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z5800,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2983,(R Z7072 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110),(R Z4063 u22 22),(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110)⟩,⟨(R u43 Z1792 43),(R (R Z5261 u29 29) u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),Z6070,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3181 u64 64),(R Z7383 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4357 u22 22),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1988,(R Z5481 u22 22),Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z6412 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3327,(R Z7672 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3618,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1306 u93 93),Z4632,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2224 43),(R (R Z5727 u29 29) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2867,(R Z6848 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3820,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1627,(R (R Z5008 u29 29) u93 93),Z1627,Z1627⟩,⟨(R (R Z2456 u44 44) u64 64),Z5831,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u43 Z3011 43),(R Z7210 u74 74),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z806 78),Z4116,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1849,Z5288,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6152,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3235 u64 64),Z7426,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u87 Z1072 87),Z4496,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2035,(R Z5501 u22 22),Z2035,Z2035⟩,⟨Z2764,(R Z6540 u92 92),Z2764,Z2764⟩,⟨Z3412,(R (R Z7753 u64 64) u92 92),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R Z7761 u92 92),(R u1 Z8 1)⟩,⟨Z1125,(R (R Z4514 u29 29) u93 93),Z1125,Z1125⟩,⟨Z2047,(R Z5506 u22 22),Z2047,Z2047⟩,⟨Z2772,(R (R Z6568 u64 64) u92 92),Z2772,Z2772⟩⟩,⟨⟨(R Z189 u72 72),Z3635,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z4648,(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z5732 u29 29) u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2872,(R Z6853 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z522 43),Z3826,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5021,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2480,Z5841,Z2480,Z2480⟩,⟨(R u107 Z3028 107),(R (R Z7261 u74 74) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z816 78),Z4205,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1859 u44 44),Z5297,(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u113 Z2616 113),(R Z6188 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3246,(R Z7456 u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R Z7784 u94 94),(R u65 Z32 65)⟩,⟨(R u87 Z1178 87),(R (R Z4530 u29 29) u93 93),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2063,Z5675,Z2063,Z2063⟩,⟨Z2789,Z6630,Z2789,Z2789⟩⟩,⟨⟨(R u8 Z260 8),Z3675,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1385,Z4706,Z1385,Z1385⟩,⟨(R u107 Z2273 107),(R (R Z5748 u29 29) u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u49 Z2898 49),(R Z6892 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z567,Z3858,Z567,Z567⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5051,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z5865,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7337 u16 16),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4246,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u45 Z1892 45),(R Z5447 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2660,(R (R Z6291 u16 16) u64 64),Z2660,Z2660⟩,⟨Z3300,Z7548,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3548,(R Z7811 u64 64),(R u65 Z71 65)⟩,⟨(R u87 Z1194 87),(R (R Z4546 u29 29) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2092,Z5697,Z2092,Z2092⟩,⟨Z2819,(R Z6732 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z341,Z3722,Z341,Z341⟩,⟨(R (R Z1434 u20 20) u26 26),Z4933,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2311 45),Z5783,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2960,Z7009,Z2960,Z2960⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),Z3881,(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1772,(R (R Z5247 u29 29) u93 93),Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6008,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u45 Z3119 45),(R (R Z7367 u16 16) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4341 u22 22),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1965,(R (R (R Z5463 u22 22) u29 29) u93 93),Z1965,Z1965⟩,⟨Z2681,Z6352,Z2681,Z2681⟩,⟨Z3316,(R Z7654 u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3601,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1240 84),Z4580,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2176 u44 44),(R (R Z5716 u29 29) u93 93),(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨Z2846,(R Z6797 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3774,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1605,Z4994,Z1605,Z1605⟩,⟨(R u45 Z2337 45),Z5810,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u90 Z2988 90),(R Z7131 u92 92),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4078 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5266 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6092,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3195,(R Z7388 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4366 u22 22),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1995 u110 110),(R Z5487 u22 22),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2736,Z6440,Z2736,Z2736⟩,⟨Z3341,(R Z7681 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R (R Z7765 u64 64) u92 92),(R u65 Z19 65)⟩,⟨Z1133,(R (R Z4518 u29 29) u93 93),Z1133,Z1133⟩,⟨Z2051,(R (R Z5654 u29 29) u93 93),Z2051,Z2051⟩,⟨Z2776,(R Z6586 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1362,Z4666,Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R (R Z5736 u29 29) u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2879,Z6858,Z2879,Z2879⟩⟩,⟨⟨(R u43 Z532 43),Z3830,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1671,Z5027,Z1671,Z1671⟩,⟨(R Z2484 u110 110),Z5850,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u107 Z3037 107),(R (R Z7306 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4209 u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,Z5302,Z1875,Z1875⟩,⟨Z2633,(R Z6216 u74 74),Z2633,Z2633⟩,⟨Z3261,Z7463,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7791 u94 94),(R u1 Z38 1)⟩,⟨(R u87 Z1182 87),(R (R Z4534 u29 29) u93 93),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2067 8),Z5681,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2795,Z6662,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z290 78),Z3684,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1403,Z4716,Z1403,Z1403⟩,⟨(R u107 Z2277 107),(R (R Z5752 u29 29) u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u113 Z2921 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3862,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1743,Z5056,Z1743,Z1743⟩,⟨(R u113 Z2514 113),Z5871,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3095,(R (R Z7354 u16 16) u92 92),Z3095,Z3095⟩⟩,⟨⟨(R u90 Z926 90),(R Z4321 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u109 Z1918 109),(R Z5451 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2664 84),Z6304,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3304,(R Z7577 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R Z7826 u64 64),(R u1 Z91 1)⟩,⟨(R u87 Z1198 87),(R (R Z4550 u29 29) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2099 u72 72),Z5704,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2823 87),(R Z6758 u74 74),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z345 87),Z3756,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z4955 u22 22) u29 29) u93 93),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2322 109),Z5792,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2972 u26 26),(R Z7015 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 Z657 109),Z3885,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,Z5252,Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z6032,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 Z3143 109),(R Z7374 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4348 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1973,(R Z5474 u22 22),Z1973,Z1973⟩,⟨(R u49 Z2693 49),Z6378,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3320,(R (R Z7659 u64 64) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3608,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R Z1275 u26 26) u29 29),Z4600,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5720 u29 29) u93 93),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2853,Z6812,Z2853,Z2853⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨(R u87 Z1615 87),Z5001,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5816,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u90 Z2992 90),(R (R Z7144 u64 64) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z758,Z4086,Z758,Z758⟩,⟨(R u107 Z1828 107),Z5275,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z6112,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7394 u16 16) u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z1042,(R (R Z4471 u29 29) u93 93),Z1042,Z1042⟩,⟨Z2017,(R Z5492 u22 22),Z2017,Z2017⟩,⟨Z2748,Z6464,Z2748,Z2748⟩,⟨Z3385,(R (R Z7734 u92 92) u94 94),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7773 u94 94),(R u65 Z23 65)⟩,⟨(R Z1142 u94 94),(R (R Z4522 u29 29) u93 93),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2055,(R (R Z5658 u29 29) u93 93),Z2055,Z2055⟩,⟨Z2780,Z6605,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),Z3653,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,Z4676,Z1368,Z1368⟩,⟨(R u107 Z2238 107),(R (R Z5740 u29 29) u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2886,Z6869,Z2886,Z2886⟩⟩,⟨⟨(R u107 Z548 107),Z3840,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1675 u94 94),Z5034,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2495 49),Z5855,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u107 Z3045 107),(R Z7316 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4218,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1882,Z5307,Z1882,Z1882⟩,⟨Z2645,(R Z6244 u16 16),Z2645,Z2645⟩,⟨Z3292,(R Z7511 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z7797,(R u1 Z43 1)⟩,⟨(R u87 Z1186 87),(R (R Z4538 u29 29) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2077,Z5685,Z2077,Z2077⟩,⟨(R Z2810 u23 23),(R Z6672 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z296 u72 72),Z3708,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1409 u92 92),(R Z4922 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),Z5763,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2937 113),Z6954,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z3868,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨Z1748,(R Z5214 u22 22),Z1748,Z1748⟩,⟨(R u113 Z2518 113),(R Z5964 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3102 u92 92),(R (R Z7358 u16 16) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R (R Z4325 u22 22) u29 29) u93 93),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u109 Z1931 109),(R (R (R Z5455 u22 22) u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2668,Z6324,Z2668,Z2668⟩,⟨Z3308,(R Z7601 u94 94),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R Z7839 u64 64),(R u1 Z102 1)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z4556,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5708 u29 29) u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2830,(R Z6771 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z356 8),Z3761,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1572,(R Z4960 u22 22),Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z5796,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2978,(R Z7062 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110),Z4056,(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110)⟩,⟨Z1782,(R (R Z5258 u29 29) u93 93),Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z6056,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3176,(R Z7379 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4352 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1981,(R Z5478 u22 22),Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z6392,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3324,Z7663,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3615,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1283 90),Z4616,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2221 43),(R (R Z5724 u29 29) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2864 u64 64),(R Z6828 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z455 u74 74),Z3816,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1621 u93 93),(R (R Z5005 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5827,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u43 Z3005 43),(R Z7162 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z775,Z4100,Z775,Z775⟩,⟨Z1840,Z5284,Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R Z6132 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3229,(R Z7402 u94 94),Z3229,Z3229⟩⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z4485,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2022,(R Z5497 u22 22),Z2022,Z2022⟩,⟨(R Z2759 u22 22),Z6484,(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3395,(R (R (R Z7740 u64 64) u92 92) u94 94),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R Z7778 u94 94),(R u65 Z27 65)⟩,⟨(R Z1147 u94 94),(R (R Z4526 u29 29) u93 93),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u8 Z2059 8),(R (R Z5662 u29 29) u93 93),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2784,Z6612,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,Z4694,Z1381,Z1381⟩,⟨(R u107 Z2269 107),(R (R Z5744 u29 29) u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2890,(R Z6873 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z557 107),Z3847,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5040,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z5859,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3067,(R (R Z7331 u16 16) u64 64),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4234,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1887,Z5311,Z1887,Z1887⟩,⟨(R Z2652 u20 20),(R (R Z6260 u16 16) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3296,(R Z7535 u94 94),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,Z7803,(R u65 Z64 65)⟩,⟨(R u87 Z1190 87),(R (R Z4542 u29 29) u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2083,Z5691,Z2083,Z2083⟩,⟨Z2815,(R Z6700 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z307 8),Z3715,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1419,Z4929,Z1419,Z1419⟩,⟨(R u45 Z2307 45),Z5769,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2949,(R Z7003 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z3876,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨Z1756,(R Z5218 u22 22),Z1756,Z1756⟩,⟨Z2522,Z6000,Z2522,Z2522⟩,⟨(R u45 Z3108 45),(R (R Z7362 u16 16) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z4332 u22 22),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1955,(R (R (R Z5459 u22 22) u29 29) u93 93),Z1955,Z1955⟩,⟨(R u84 Z2672 84),Z6336,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3312,(R Z7646 u92 92),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,(R Z7847 u64 64),(R u65 Z117 65)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z4566,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5712 u29 29) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2834,(R Z6777 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z365 8),Z3765,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1591,(R Z4964 u22 22),Z1591,Z1591⟩,⟨(R u45 Z2331 45),Z5803,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2984,(R Z7073 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z724,(R Z4064 u22 22),Z724,Z724⟩,⟨(R u43 Z1801 43),(R (R Z5262 u29 29) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2554 113),Z6072,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3182 u64 64),(R Z7384 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4358 u22 22),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1990 u110 110),(R Z5483 u22 22),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2720 113),(R Z6416 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3328,Z7674,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3619,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1342 90),Z4634,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R u43 Z2225 43) u44 44),(R (R Z5728 u29 29) u93 93),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,⟨Z2868,(R Z6849 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3821,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1630,(R (R Z5009 u29 29) u93 93),Z1630,Z1630⟩,⟨(R (R Z2457 u16 16) u44 44),Z5833,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u43 Z3015 43),(R (R Z7214 u64 64) u74 74),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4193 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1850,Z5289,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6156,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3236 u64 64),(R Z7433 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z1084 87),Z4497,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2038,(R Z5502 u22 22),Z2038,Z2038⟩,⟨Z2768,(R Z6546 u92 92),Z2768,Z2768⟩,⟨Z3413,(R Z7755 u92 92),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R (R Z7762 u64 64) u92 92),(R u1 Z9 1)⟩,⟨Z1127,(R (R Z4515 u29 29) u93 93),Z1127,Z1127⟩,⟨Z2048,(R Z5507 u22 22),Z2048,Z2048⟩,⟨Z2773,(R Z6572 u94 94),Z2773,Z2773⟩⟩,⟨⟨Z194,Z3637,Z194,Z194⟩,⟨(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94),Z4657,(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z5733 u29 29) u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2874,(R (R Z6855 u64 64) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z525 43),Z3827,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5022,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2481,Z5843,Z2481,Z2481⟩,⟨(R u107 Z3031 107),(R (R Z7271 u64 64) u74 74),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z819 78),Z4206,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1862 u44 44),Z5298,(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u113 Z2617 113),(R Z6204 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3252,(R Z7457 u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R (R Z7786 u64 64) u94 94),(R u65 Z34 65)⟩,⟨(R u87 Z1179 87),(R (R Z4531 u29 29) u93 93),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u8 Z2064 8),Z5677,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2790,(R Z6650 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3680,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1397,Z4708,Z1397,Z1397⟩,⟨(R u107 Z2274 107),(R (R Z5749 u29 29) u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u49 Z2902 49),(R Z6900 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z568,Z3859,Z568,Z568⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5052,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z5866,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7339 u16 16),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4248,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u45 Z1898 45),(R Z5448 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u84 Z2661 84),(R (R Z6292 u16 16) u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3301,(R Z7551 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3550,(R Z7816 u64 64),(R Z87 u74 74)⟩,⟨(R u87 Z1195 87),(R (R Z4547 u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2096,Z5698,Z2096,Z2096⟩,⟨(R u87 Z2820 87),(R Z6739 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z342 87),Z3724,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1435 u20 20) u26 26),Z4935,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2312 45),Z5785,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2963,Z7010,Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3882,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1774,Z5248,Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6012,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 Z3134 109),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4342 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1966,(R Z5467 u22 22),Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z6356,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3317,(R Z7655 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1242,Z4584,Z1242,Z1242⟩,⟨(R Z2177 u44 44),(R (R Z5717 u29 29) u93 93),(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨Z2847,Z6799,Z2847,Z2847⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3793,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u87 Z1606 87),Z4996,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2382,Z5812,Z2382,Z2382⟩,⟨Z2989,(R Z7139 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4079 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5267 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6096,Z2575,Z2575⟩,⟨(R Z3205 u110 110),(R (R Z7391 u16 16) u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z4368 u22 22),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1996,(R Z5489 u22 22),Z1996,Z1996⟩,⟨Z2737,(R Z6448 u64 64),Z2737,Z2737⟩,⟨Z3372,(R Z7684 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,(R Z7770 u94 94),(R u65 Z20 65)⟩,⟨Z1134,(R (R Z4519 u29 29) u93 93),Z1134,Z1134⟩,⟨Z2052,(R (R Z5655 u29 29) u93 93),Z2052,Z2052⟩,⟨Z2777,(R Z6588 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z206 1),Z3649,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,Z4668,Z1365,Z1365⟩,⟨(R u107 Z2235 107),(R (R Z5737 u29 29) u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2880,(R Z6862 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z542 107),Z3831,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1672 u92 92) u94 94),Z5029,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R Z2485 u110 110),Z5852,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R u107 Z3041 107),(R Z7308 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4210 u29 29) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,Z5303,Z1876,Z1876⟩,⟨Z2636,(R Z6220 u74 74),Z2636,Z2636⟩,⟨Z3262,(R Z7492 u94 94),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R Z7792 u94 94),(R u1 Z40 1)⟩,⟨(R u87 Z1183 87),(R (R Z4535 u29 29) u93 93),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2068 8),Z5682,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2801,Z6664,Z2801,Z2801⟩⟩,⟨⟨(R u78 Z291 78),Z3686,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1404,Z4720,Z1404,Z1404⟩,⟨(R u107 Z2278 107),Z5756,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u113 Z2924 113),(R Z6937 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3863,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1744,(R Z5210 u22 22),Z1744,Z1744⟩,⟨(R u113 Z2515 113),Z5872,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3099,(R (R Z7355 u16 16) u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u90 Z927 90),(R Z4322 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u109 Z1924 109),(R Z5452 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2665,(R Z6312 u92 92),Z2665,Z2665⟩,⟨Z3305,(R Z7598 u94 94),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,(R Z7829 u64 64),(R u1 Z92 1)⟩,⟨(R u87 Z1199 87),(R (R Z4551 u29 29) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2100 u72 72),Z5705,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2827,(R Z6767 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z346 87),Z3758,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1543 u14 14) u22 22) u29 29),(R Z4957 u22 22),(R (R (R Z1543 u14 14) u22 22) u29 29),(R (R (R Z1543 u14 14) u22 22) u29 29)⟩,⟨(R u109 Z2323 109),Z5793,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2973,(R Z7026 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u109 Z659 109),Z3886,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,Z5253,Z1779,Z1779⟩,⟨(R u49 Z2531 49),(R Z6036 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 Z3145 109),(R (R Z7376 u16 16) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4349 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1975,(R Z5475 u22 22),Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z6380,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3321,Z7660,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3609,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R (R Z1276 u26 26) u29 29),Z4604,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5721 u29 29) u93 93),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2856,(R Z6820 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1616 87),(R (R Z5002 u29 29) u93 93),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5818,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z2993,Z7152,Z2993,Z2993⟩⟩,⟨⟨Z772,Z4088,Z772,Z772⟩,⟨(R u107 Z1830 107),Z5281,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2586 49),Z6116,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7395 u16 16),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z4472 u29 29) u93 93),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2018,(R Z5493 u22 22),Z2018,Z2018⟩,⟨Z2751,Z6470,Z2751,Z2751⟩,⟨Z3388,(R (R Z7735 u92 92) u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R (R Z7775 u64 64) u94 94),(R u65 Z24 65)⟩,⟨(R Z1143 u94 94),(R (R Z4523 u29 29) u93 93),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u8 Z2056 8),(R (R Z5659 u29 29) u93 93),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2781,Z6606,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3654,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,Z4680,Z1369,Z1369⟩,⟨(R u107 Z2239 107),(R (R Z5741 u29 29) u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2887,Z6870,Z2887,Z2887⟩⟩,⟨⟨(R u107 Z551 107),Z3842,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1676 u92 92),Z5035,(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨(R u49 Z2496 49),Z5856,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3047,(R (R Z7319 u16 16) u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4220,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,Z5308,Z1884,Z1884⟩,⟨Z2649,(R Z6246 u16 16),Z2649,Z2649⟩,⟨Z3293,(R Z7532 u94 94),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,Z7798,(R u1 Z44 1)⟩,⟨(R u87 Z1187 87),(R (R Z4539 u29 29) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2078,Z5686,Z2078,Z2078⟩,⟨(R Z2811 u23 23),Z6676,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨(R Z1410 u92 92),Z4925,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),Z5764,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2942,(R Z6973 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z613 u74 74),Z3873,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1749,(R Z5215 u22 22),Z1749,Z1749⟩,⟨(R u113 Z2519 113),Z5972,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3103 u92 92),(R (R Z7359 u16 16) u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R (R Z4326 u22 22) u29 29) u93 93),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1939,(R (R (R Z5456 u22 22) u29 29) u93 93),Z1939,Z1939⟩,⟨(R u84 Z2669 84),Z6326,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3309,(R Z7602 u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R Z7841 u64 64),(R u1 Z104 1)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z4560,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5709 u29 29) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2831 87),(R Z6772 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z359 8),Z3762,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1578,(R Z4961 u22 22),Z1578,Z1578⟩,⟨(R u109 Z2327 109),Z5797,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u90 Z2979 90),(R Z7064 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4061 u22 22),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1784,(R (R Z5259 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z6064 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3179 u64 64),(R Z7380 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4354 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1982,(R Z5479 u22 22),Z1982,Z1982⟩,⟨(R u113 Z2714 113),(R Z6400 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3325,Z7664,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3616,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1284 90),Z4618,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2222 43),(R (R Z5725 u29 29) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2865 u64 64),Z6833,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,⟨Z1625,(R (R Z5006 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5828,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u43 Z3007 43),(R (R Z7193 u74 74) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z776,Z4108,Z776,Z776⟩,⟨Z1841,Z5285,Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z6136 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3232 u64 64),(R Z7410 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z4487,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2025,(R Z5498 u22 22),Z2025,Z2025⟩,⟨Z2762,(R Z6492 u64 64),Z2762,Z2762⟩,⟨Z3397,(R Z7742 u92 92),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R Z7779 u94 94),(R u65 Z28 65)⟩,⟨(R u87 Z1175 87),(R (R Z4527 u29 29) u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2060,Z5664,Z2060,Z2060⟩,⟨Z2785,Z6620,Z2785,Z2785⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨Z1382,Z4696,Z1382,Z1382⟩,⟨(R u107 Z2270 107),(R (R Z5745 u29 29) u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2891,(R Z6877 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z558 107),Z3848,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5043,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z5860,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7333 u16 16) u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4236,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1888,(R (R (R Z5443 u22 22) u29 29) u93 93),Z1888,Z1888⟩,⟨(R Z2653 u20 20),(R Z6264 u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3297,(R Z7536 u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,Z7805,(R u65 Z65 65)⟩,⟨(R u87 Z1191 87),(R (R Z4543 u29 29) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2086,Z5692,Z2086,Z2086⟩,⟨Z2816,(R Z6722 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z309 8),Z3716,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1420,Z4930,Z1420,Z1420⟩,⟨(R u45 Z2308 45),Z5770,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2952,(R Z7004 u94 94),Z2952,Z2952⟩⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,⟨Z1768,(R Z5219 u22 22),Z1768,Z1768⟩,⟨(R u49 Z2523 49),Z6005,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 Z3111 45),(R (R Z7363 u16 16) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z4334 u22 22),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1960,(R (R (R Z5460 u22 22) u29 29) u93 93),Z1960,Z1960⟩,⟨(R u84 Z2673 84),Z6340,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3313,(R Z7648 u92 92),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3583,(R Z7848 u64 64),(R u65 Z118 65)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z4568,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2155,(R (R Z5713 u29 29) u93 93),Z2155,Z2155⟩,⟨Z2840,(R (R Z6778 u16 16) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z366 8),Z3767,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1594 u23 23) u29 29),(R Z4965 u22 22),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u45 Z2332 45),Z5805,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u90 Z2985 90),(R Z7086 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z736,Z4074,Z736,Z736⟩,⟨(R u43 Z1802 43),(R (R Z5263 u29 29) u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2555 113),Z6076,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3184 u64 64),(R Z7385 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4359 u22 22),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1991 u110 110),(R Z5484 u22 22),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u113 Z2725 113),Z6424,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3333,Z7676,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z182,Z3620,Z182,Z182⟩,⟨(R (R (R u90 (R Z1354 u74 74) 90) u92 92) u94 94),Z4636,(R (R (R u90 (R Z1354 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1354 u74 74) 90) u92 92) u94 94)⟩,⟨(R u107 Z2226 107),(R (R Z5729 u29 29) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2869,(R Z6850 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3823,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1636,(R (R Z5010 u29 29) u93 93),Z1636,Z1636⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5834,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u43 Z3016 43),(R (R Z7237 u64 64) u74 74),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z809,(R Z4194 u22 22),Z809,Z809⟩,⟨Z1853,Z5290,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6160,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3237,(R Z7445 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z1093 u93 93),Z4509,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2043,(R Z5503 u22 22),Z2043,Z2043⟩,⟨Z2769,(R Z6548 u92 92),Z2769,Z2769⟩,⟨Z3415,(R Z7757 u92 92),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42175 ok42175)
