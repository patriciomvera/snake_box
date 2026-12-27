import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s29983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 57349) (lf 57349)) (node (lf 10994736874783047434250) (lf 131952939303024) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 42336231399437) (lf 9298276011418640646208) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 1044949472289554446) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110511187370117) (lf 3473749) (lf 110511187370117) (lf 110511187370117)) (node (lf 16443220147) (lf 1117015863091724384) (lf 16443220147) (lf 16443220147)) (node (lf 1744981) (lf 1004396184921784334) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796814) (lf 936852087592419364) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 151738241949700) (lf 3473791) (lf 151738241949700) (lf 151738241949700)) (node (lf 33539064487979) (lf 1135039059036438640) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810643) (lf 1004410480989077554) (lf 1810643) (lf 1810643)) (node (lf 16980582645) (lf 1153049060572987452) (lf 16980582645) (lf 16980582645))) (node (node (lf 157231907782670) (lf 112163272884282) (lf 157231907782670) (lf 157231907782670)) (node (lf 97926681115941660810297348) (lf 9298113876334496874550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 114361961086984) (lf 1925315) (lf 1925315)) (lf 141304224719037))) (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 900819991233364022) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 9150666036628746534988) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 1062939682751217700) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675520901268) (lf 100067101327414) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 679959) (lf 122609506353172) (lf 679959) (lf 679959)) (node (lf 132507192107241) (lf 114361961332774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 188435) (lf 112161126023244) (lf 188435) (lf 188435)) (node (lf 12953559213) (lf 1008911876090232878) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 116011631624260) (lf 8389402717) (lf 8389402717)) (node (lf 16712130803) (lf 1099009163713740910) (lf 16712130803) (lf 16712130803))) (node (node (lf 160535408844834) (lf 918839888039215168) (lf 160535408844834) (lf 160535408844834)) (node (lf 5302198343) (lf 954873077803057210) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 792721504743063564) (lf 15906709733) (lf 15906709733)) (lf 141304224555201))) (node (node (node (lf 9463472261) (lf 3244349) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 138548666662970) (lf 61026184060967) (lf 61026184060967)) (node (lf 1504262753983447054) (lf 1004384089891045384) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 13429788193594314358860) (lf 104465953980472) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 122887) (lf 3211631) (lf 122887) (lf 122887)) (node (lf 105015642841255) (lf 138550008840250) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 950352991003951142) (lf 2023623) (lf 2023623)) (node (lf 132506789224625) (lf 936846590839504944) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6789122479188201341064) (lf 107215270019136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926223011888) (lf 1080987063388209198) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843297) (lf 1062977070374420584) (lf 1843297) (lf 1843297)) (lf 141303956283625)) (node (node (lf 127005875298439) (lf 1117002671837872200) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 1080980466318344250) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1044949472155336716) (lf 7449927719) (lf 7449927719)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 3408201) (lf 4765048839) (lf 4765048839)) (node (lf 16174817457) (lf 927853683625541708) (lf 16174817457) (lf 16174817457)) (node (lf 132505178595529) (lf 1004393985764278284) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127393965) (lf 130855843659886) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225005487863463944) (lf 3424633) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16711622839) (lf 1080976072298594380) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 116012436766762) (lf 16711950553) (lf 16711950553)) (node (lf 68727597867123) (lf 1153049059767681072) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12684845197) (lf 864791194952532022) (lf 12684845197) (lf 12684845197)) (node (lf 141300197630113) (lf 8265006136212335362102) (lf 141300197630113) (lf 141300197630113)) (node (lf 942181) (lf 104464343171080) (lf 942181) (lf 942181)) (lf 8255266875)) (node (node (lf 15637880997) (lf 1117015863829921888) (lf 15637880997) (lf 15637880997)) (node (lf 8560226109437932765320) (lf 8855355995265201438784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 1153011674090078222) (lf 66528037642313) (lf 66528037642313)) (lf 3408145)))) (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 128654404575394) (lf 10201022510) (lf 128654404575394) (lf 128654404575394)) (node (lf 12249124504285601153092) (lf 8265096218100487585864) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9150666052579048063176) (lf 1153049057485979662) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 12685090981) (lf 1135043455740772472) (lf 12685090981) (lf 12685090981)) (node (lf 102762974726248130400632852) (lf 1004410478573158414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131957436235982) (lf 1071961175925571620) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14295408787) (lf 13087637656) (lf 14295408787) (lf 14295408787)) (node (lf 11585104750433446281242) (lf 1135007169977434158) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 2056415) (lf 1044957721445335096) (lf 2056415) (lf 2056415)) (node (lf 139104664461525) (lf 114362364182596) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123708011454617) (lf 116553870164003) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342661) (lf 9150666024534118629430) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1044949471886901256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9335178535360133824700))) (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 1008906382290452534) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 9298167932724164952142) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 104465014456362) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 954863188104085558) (lf 1499191) (lf 1499191)) (node (lf 12618104419557378146326) (lf 116009886548010) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 132507192074449) (lf 140751448358950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893319) (lf 113262785134670) (lf 10268893319) (lf 10268893319)) (node (lf 16980091053) (lf 1117002666804314158) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 127557510348904) (lf 15101305045) (lf 15101305045)) (node (lf 16577781943) (lf 140751448604740) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351813) (lf 1008913531800387648) (lf 1351813) (lf 1351813)) (node (lf 15503843527) (lf 1135017065582231610) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 936838891842076684) (lf 16443613413) (lf 16443613413)) (lf 141303419248833))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810447) (lf 954868684320047168) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 1004406080123928584) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639757) (lf 882808891795603516) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5301985295) (lf 3408241) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 954868685662224448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 122608298541094) (lf 1777753) (lf 1777753)) (node (lf 9445818464106941382832) (lf 1044939578966605872) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7969822190145161576584) (lf 136352529481848) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197744825) (lf 1135043453861691438) (lf 141300197744825) (lf 141300197744825)) (node (lf 23623114844) (lf 1099008066416705644) (lf 23623114844) (lf 23623114844)) (lf 9445854497302812360888)) (node (node (lf 11208532105) (lf 1080976073842098252) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 1117015860944044090) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 1153049057351761932) (lf 16577798375) (lf 16577798375)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3375437) (lf 13355786375) (lf 13355786375)) (node (lf 11289920815357227327522) (lf 1117004867975446604) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353741) (lf 116011228561420) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368015970476) (lf 1099008062188847212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1008919577772163150) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1062965521945559082) (lf 16711884953) (lf 16711884953)) (node (lf 68727329300565) (lf 1153024870645727282) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12684894349) (lf 927841584031490102) (lf 12684894349) (lf 12684894349)) (node (lf 9445602263833815416992) (lf 8265042165009354391606) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 942147) (lf 1098966279136378888) (lf 942147) (lf 942147)) (lf 2072701)) (node (node (lf 15637815433) (lf 1117024662070427760) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 8265069192104676802624) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044872) (lf 936845489046159374) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3195157)))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 113259898847278) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285601103884) (lf 9150593976835685220424) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742795) (lf 104464343269396) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3318163) (lf 2885902347) (lf 2885902347)) (node (lf 16443187365) (lf 109962706092078) (lf 16443187365) (lf 16443187365)) (node (lf 9003002018649834406036) (lf 1062972117136277518) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946225) (lf 1062963872275464228) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268876933) (lf 107214598766646) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311931) (lf 116553870164014) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 116012436914236) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618513108) (lf 130855843905646) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 352291) (lf 123156241842234) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 927847081589604410) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 140751448113160) (lf 7047258181) (lf 7047258181)) (lf 25636585582))) (node (node (node (lf 2483101701) (lf 3211577) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 105563317338170) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 9298239993616737894484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722712141) (lf 882802294725836848) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11610988683) (lf 3309929) (lf 11610988683) (lf 11610988683)) (node (lf 11437512781245968695318) (lf 1135007173199233078) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2023641) (lf 14161674400) (lf 2023641) (lf 2023641)) (node (lf 132507191877809) (lf 114361961365546) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520954929301) (lf 136352529318008) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886466742) (lf 1135019264605519918) (lf 12886466742) (lf 12886466742)) (node (lf 14832804045) (lf 130856850538606) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077753) (lf 140753327751276) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1117004865827602490) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 936842190377009164) (lf 16443547813) (lf 16443547813)) (lf 1157563658807279808))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 4362477615) (lf 1135012669415194688) (lf 4362477615) (lf 4362477615)) (node (lf 8191291231262545068174) (lf 122609506254856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 127556100817000) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13825597578) (lf 3506545) (lf 13825597578) (lf 13825597578)) (node (lf 1515577) (lf 1135012670757371968) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 950356289807319082) (lf 6510288969) (lf 6510288969)) (node (lf 16577896691) (lf 936856486444302384) (lf 16577896691) (lf 16577896691))) (node (node (lf 221195) (lf 109964249595950) (lf 221195) (lf 221195)) (node (lf 106115557171377) (lf 927841584031416374) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345375905) (lf 1152998479547695112) (lf 141302345375905) (lf 141302345375905)) (lf 9445854496202495295672)) (node (node (lf 15637815463) (lf 954876383787122766) (lf 15637815463) (lf 15637815463)) (node (lf 128107668906181) (lf 1135043453861691450) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 792721504877281294) (lf 16040911047) (lf 16040911047)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 1080977170468044878) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898670284) (lf 1044957718492545036) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584211023) (lf 140753864228980) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 1008922876307046484) (lf 16711688377) (lf 16711688377)) (node (lf 680011) (lf 1099000916034355242) (lf 680011) (lf 680011)) (node (lf 13724936103172250566740) (lf 1153024871048380472) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 990895282853200020) (lf 1080971125167358006) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1630403) (lf 8265060179407863906358) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 936839991085285384) (lf 1990885) (lf 1990885)) (lf 14020088513050675347516)) (node (node (lf 1044931881714614408) (lf 100067102097462) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13893214411) (lf 8855392024062220468288) (lf 13893214411) (lf 13893214411)) (node (lf 16175145191) (lf 936852086116024334) (lf 16175145191) (lf 16175145191)) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 136349643374638) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 8265069198701746569292) (lf 130305886871693) (lf 130305886871693)) (node (lf 7181262891) (lf 140750240251924) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 16443220117) (lf 123156845821998) (lf 16443220117) (lf 16443220117)) (node (lf 729159) (lf 950352989795991572) (lf 729159) (lf 729159)) (node (lf 13577312605488510992432) (lf 936845490656772134) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295408773) (lf 13087473722) (lf 14295408773) (lf 14295408773)) (node (lf 173731159212093) (lf 138546787074094) (lf 173731159212093) (lf 173731159212093)) (node (lf 9224371956932425629850) (lf 1071979319478042684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 974963) (lf 1071984267414585448) (lf 974963) (lf 974963))) (node (node (lf 1400995) (lf 131954482479162) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 1116998268757737530) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 720654015100207116) (lf 7315693605) (lf 7315693605)) (lf 141304224751841))) (node (node (node (lf 4630618117) (lf 3506491) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349415) (lf 116558433779770) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 9298276029010826690656) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 1071953479075741744) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13758734477) (lf 3244397) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957927) (lf 116559775957050) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728663) (lf 17181696160) (lf 1728663) (lf 1728663)) (node (lf 141303419347153) (lf 1044949474168602666) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094446217) (lf 11544059950) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564854) (lf 1135020364117164078) (lf 1564854) (lf 1564854)) (node (lf 1810637) (lf 1099000917779185732) (lf 1810637) (lf 1810637)) (node (lf 13872496543862660726840) (lf 1153052362060709992) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10847144912192639614982) (lf 1008916274136809507) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101460469257547055112) (lf 1080977167783411770) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449944167) (lf 1153024868095590412) (lf 7449944167) (lf 7449944167)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 1369155863667154990) (lf 1008916277895102536) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 114912858317001) (lf 140751649439752) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057627309) (lf 17181425824) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288457229) (lf 3309941) (lf 3288457229) (lf 3288457229)) (node (lf 171531867463734) (lf 1080973873275338824) (lf 171531867463734) (lf 171531867463734)) (node (lf 14564368585) (lf 116011228807210) (lf 14564368585) (lf 14564368585)) (node (lf 16577880243) (lf 1071971072335527984) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805797013) (lf 131954482479150) (lf 10805797013) (lf 10805797013)) (node (lf 141300197728433) (lf 1116992771199549494) (lf 141300197728433) (lf 141300197728433)) (node (lf 9445746397716005126304) (lf 936830095480487944) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1007731)) (node (node (lf 12416589989) (lf 1117009268907638868) (lf 12416589989) (lf 12416589989)) (node (lf 119311039013001) (lf 9150485886046581620800) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642343) (lf 1062937482520002574) (lf 66528037642343) (lf 66528037642343)) (lf 3178765))) (node (node (node (lf 10268778631) (lf 3490127) (lf 10268778631) (lf 10268778631)) (node (lf 12416606373) (lf 1080980469002928212) (lf 12416606373) (lf 12416606373)) (node (lf 1745107) (lf 140752454778892) (lf 1745107) (lf 1745107)) (node (lf 7449731119) (lf 936845490522554404) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 1080987067414872160) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 114361021128752) (lf 614427) (lf 614427)) (node (lf 16980549875) (lf 140750240579644) (lf 16980549875) (lf 16980549875))) (node (node (lf 157231907782670) (lf 105557613084730) (lf 157231907782670) (lf 157231907782670)) (node (lf 55530505183301) (lf 8265069186607118663734) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 936846588155150344) (lf 1990887) (lf 1990887)) (lf 141304224768237)) (node (node (lf 1400875) (lf 112161730003020) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 9150593972437638709312) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388489) (lf 1071961174449176590) (lf 132506789388489) (lf 132506789388489)) (lf 3490079))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 90117) (lf 90117)) (node (lf 10994736881380117200906) (lf 136350985814136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59929625468997) (lf 8265060189303468556360) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712081641) (lf 1062963870799069198) (lf 16712081641) (lf 16712081641))) (node (node (lf 13490004101) (lf 3490133) (lf 13490004101) (lf 13490004101)) (node (lf 12013838485) (lf 1135030261601239136) (lf 12013838485) (lf 12013838485)) (node (lf 64327135043605) (lf 1004403881503293454) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268774) (lf 1153024869706203172) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10268876947) (lf 3506559) (lf 10268876947) (lf 10268876947)) (node (lf 67624059232307) (lf 1135043457082949752) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810635) (lf 1071979318806954034) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 1153051259596275772) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12953329817) (lf 113254932627491) (lf 12953329817) (lf 12953329817)) (node (lf 97926681115943859833552900) (lf 8855446061760190873654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 140750240153608) (lf 1925283) (lf 1925283)) (lf 9445872513900345131196))) (node (node (node (lf 1204363) (lf 3162419) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 918834389742878774) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 9298276018015710412876) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 1098968479770247204) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476885643) (lf 3195235) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476094877844) (lf 864791195556511798) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 974919) (lf 1044957719029415956) (lf 974919) (lf 974919)) (node (lf 141303419363565) (lf 140750240399398) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 188423) (lf 112163273506892) (lf 188423) (lf 188423)) (node (lf 139101174472877) (lf 1080969471201902638) (lf 139101174472877) (lf 139101174472877)) (node (lf 6241820749) (lf 13960200275) (lf 6241820749) (lf 6241820749)) (node (lf 16712130791) (lf 140753461821550) (lf 16712130791) (lf 16712130791))) (node (node (lf 1315106069256880132) (lf 918841539252813888) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893181639) (lf 1008916274136809530) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 846764700271607820) (lf 16443580645) (lf 16443580645)) (lf 141303956250849))) (node (node (node (lf 10000343173) (lf 3277117) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 900825488791502912) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920480632667160590) (lf 950352988990685192) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104396091627) (lf 1062950677867495480) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 385039) (lf 3285391) (lf 385039) (lf 385039)) (node (lf 105015642841239) (lf 900825490133680192) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 1004396186532397094) (lf 1630359) (lf 1630359)) (node (lf 141303419117745) (lf 855787295105056816) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7969714099905612644488) (lf 109964250415176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926222979120) (lf 1117015860944044078) (lf 175926222979120) (lf 175926222979120)) (node (lf 193520556802136) (lf 1071984269629177960) (lf 193520556802136) (lf 193520556802136)) (lf 141303956283577)) (node (node (lf 1035927981061849222) (lf 1135017070347386952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 1117009263874179130) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 1062963870664851468) (lf 7986798631) (lf 7986798631)) (lf 3260675))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 131954281685164) (lf 954875281389813836) (lf 131954281685164) (lf 131954281685164)) (node (lf 132506252353743) (lf 950352989259120652) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007368016167116) (lf 17181573280) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 149536802717708) (lf 3449251) (lf 149536802717708) (lf 149536802717708)) (node (lf 106115288719513) (lf 1117004869317623884) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272217) (lf 122609506533418) (lf 15101272217) (lf 15101272217)) (node (lf 66528306159701) (lf 1153051258790969392) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805747853) (lf 878307492667850806) (lf 10805747853) (lf 10805747853)) (node (lf 7121298999747529801888) (lf 8855301946572114755638) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 876647) (lf 114359947821064) (lf 876647) (lf 876647)) (lf 16980599027)) (node (node (lf 15637717129) (lf 1117015865977405536) (lf 15637717129) (lf 15637717129)) (node (lf 8560262138234951729288) (lf 9150503900445091135552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196226605860044900) (lf 936839991487938574) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457297)))) (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 1053936882281627786) (lf 105563317338158) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249052438445024641036) (lf 9150539933640156676168) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1925227) (lf 1153051256509267982) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 3391835) (lf 1006739467) (lf 1006739467)) (node (lf 12685090965) (lf 100067101294638) (lf 12685090965) (lf 12685090965)) (node (lf 134704470204565) (lf 116012436537358) (lf 134704470204565) (lf 134704470204565)) (node (lf 131407344877774) (lf 140750240383012) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268876933) (lf 10200924195) (lf 10268876933) (lf 10268876933)) (node (lf 11585104750433446215706) (lf 105557411708974) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1826971) (lf 116011228954684) (lf 1826971) (lf 1826971)) (node (lf 16980549861) (lf 140750643249220) (lf 16980549861) (lf 16980549861))) (node (node (lf 123158188531864) (lf 116559171977274) (lf 123158188531864) (lf 123158188531864)) (node (lf 125908377215173) (lf 9298239977124063477814) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1062963870396416008) (lf 1876069) (lf 1876069)) (lf 9445872510601273245884))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1080963976328511542) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 9298276019115222040654) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 140748898172970) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167489035) (lf 3211625) (lf 5167489035) (lf 5167489035)) (node (lf 31339772796967) (lf 1008906383632629814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777875) (lf 122607358967856) (lf 1777875) (lf 1777875)) (node (lf 132507192074417) (lf 936845490925207594) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282175639) (lf 116561320018004) (lf 12282175639) (lf 12282175639)) (node (lf 2072765) (lf 1135017065582231598) (lf 2072765) (lf 2072765)) (node (lf 15101305037) (lf 127558315655272) (lf 15101305037) (lf 15101305037)) (node (lf 1117028513516142774) (lf 1153049061109858372) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1876133) (lf 1080969474624847936) (lf 1876133) (lf 1876133)) (node (lf 13893165191) (lf 927853678659469370) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 1153011673955860492) (lf 15906676933) (lf 15906676933)) (lf 1157563659344281824))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1008911879848591424) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 122608298295304) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 140750106132540) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597698182) (lf 3441009) (lf 9597698182) (lf 9597698182)) (node (lf 9076653869361651925142) (lf 1008911881190768704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 1004410480183771174) (lf 6510288981) (lf 6510288981)) (node (lf 9445818463007429755056) (lf 1062953977476120624) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7969822190145161560200) (lf 13086703662) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691323553) (lf 864791188308705334) (lf 106115691323553) (lf 106115691323553)) (node (lf 23623114840) (lf 140753327874156) (lf 23623114840) (lf 23623114840)) (lf 9445854497302812229816)) (node (node (lf 15637733541) (lf 1117004870861127756) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013061) (lf 1135030259721961530) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1153051256375050252) (lf 15638257863) (lf 15638257863)) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3391821) (lf 10134610055) (lf 10134610055)) (node (lf 11289920813158002606098) (lf 1135019266484961356) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353737) (lf 122608298328076) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298226494919463764140) (lf 140753327358060) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297241) (lf 1080977171810222158) (lf 136901614297241) (lf 136901614297241)) (node (lf 761931) (lf 1071972721200316458) (lf 761931) (lf 761931)) (node (lf 13724936103172250681444) (lf 114361961431090) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14832377997) (lf 927848737836482614) (lf 14832377997) (lf 14832377997)) (node (lf 565315) (lf 8855337975369133785142) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 140748226887688) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 68727732084845)) (node (node (lf 15637880969) (lf 1135039060579942512) (lf 15637880969) (lf 15637880969)) (node (lf 5302231115) (lf 8855365002464456196160) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860028488) (lf 8781442890692871716878) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3227925)))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 116558433779758) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 9298167929425630068808) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 936845489448812564) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3375457) (lf 5033517067) (lf 5033517067)) (node (lf 16443187349) (lf 112161729380398) (lf 16443187349) (lf 16443187349)) (node (lf 9002984002601856041108) (lf 1071979316391034894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 140751448342564) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235077) (lf 10201022499) (lf 117108257235077) (lf 117108257235077)) (node (lf 173727132655674) (lf 123151745237038) (lf 173727132655674) (lf 173727132655674)) (node (lf 2056395) (lf 122609506680892) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 134154378788980) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 123158389325882) (lf 417827) (lf 417827)) (node (lf 125908377182341) (lf 954868679756480570) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258149) (lf 1153049057083326472) (lf 7047258149) (lf 7047258149)) (lf 25636552814))) (node (node (node (lf 4630585349) (lf 3277113) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 109961363914810) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 9298276022413756923988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662989) (lf 114361021759536) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13758472331) (lf 3342697) (lf 13758472331) (lf 13758472331)) (node (lf 93696104703966975552176150) (lf 105564659515450) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777815) (lf 127558315409512) (lf 1777815) (lf 1777815)) (node (lf 141303419347177) (lf 140750240432170) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88520954929289) (lf 138549405089916) (lf 88520954929289) (lf 88520954929289)) (node (lf 12886466742) (lf 1008919572671741998) (lf 12886466742) (lf 12886466742)) (node (lf 16980353237) (lf 17181597886) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466164312) (lf 140753461969006) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10846928735012479320070) (lf 1135014321366990912) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 1135019264605519930) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 936845488911941644) (lf 15369543845) (lf 15369543845)) (lf 1157561459784024256))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446959) (lf 918844285347528776) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297806) (lf 1062972116733624328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 129755124072556) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13825597574) (lf 3178869) (lf 13825597574) (lf 13825597574)) (node (lf 66524816023607) (lf 918844286689706056) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 950357389318963242) (lf 8120967257) (lf 8120967257)) (node (lf 16846332147) (lf 1153029268558086192) (lf 16846332147) (lf 16846332147))) (node (node (lf 483355) (lf 112163272884270) (lf 483355) (lf 483355)) (node (lf 106115557171361) (lf 954863182198292534) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397716005191888) (lf 720654014831771656) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 2056315)) (node (node (lf 12416508041) (lf 1008919579315667022) (lf 12416508041) (lf 12416508041)) (node (lf 119310502109321) (lf 7822320312737077985344) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 846764700405825550) (lf 16040911015) (lf 16040911015)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 1117005967487074382) (lf 16308920467) (lf 16308920467)) (node (lf 1080987069898670280) (lf 1071979316256817164) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584210991) (lf 855777398694952996) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 1515673) (lf 1080980470345105492) (lf 1515673) (lf 1515673)) (node (lf 1007699) (lf 140751649718314) (lf 1007699) (lf 1007699)) (node (lf 139104933028083) (lf 114361961480248) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 990895282853200012) (lf 1135014320695902262) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1663171) (lf 8855355989767643299894) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 936842190108573704) (lf 1876163) (lf 1876163)) (lf 14020088513050675216444)) (node (node (lf 1044936279761125512) (lf 11543969850) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 9150539929242110165056) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 1153024868229808142) (lf 136904835915977) (lf 136904835915977)) (lf 3408159)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 138548666662958) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301381) (lf 8265096220299510841420) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 936856484565254164) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 16443023509) (lf 131952938975278) (lf 16443023509) (lf 16443023509)) (node (lf 974937) (lf 1004396185324437524) (lf 974937) (lf 974937)) (node (lf 1657386792662171696) (lf 1153018272770555942) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1745045) (lf 107215269855296) (lf 1745045) (lf 1745045)) (node (lf 12953559213) (lf 918839882200645678) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 140750105501756) (lf 1810525) (lf 1810525)) (node (lf 7986896951) (lf 140753059168360) (lf 7986896951) (lf 7986896951))) (node (node (lf 1466531) (lf 136352529055802) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 1135012667535654970) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 936826797213990924) (lf 7852564549) (lf 7852564549)) (lf 141304224751809))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349391) (lf 123155503644730) (lf 26941189349391) (lf 26941189349391)) (node (lf 1504262753983479878) (lf 9298276037806919712880) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 13429788193594314408036) (lf 1098975076840013872) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 918828891447050372) (lf 3309933) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957911) (lf 123156845822010) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827015) (lf 950352990869733412) (lf 1827015) (lf 1827015)) (node (lf 141303419347121) (lf 140751448391722) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119307280490633) (lf 13087637550) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 1008922871206674478) (lf 1581121) (lf 1581121)) (node (lf 2072797) (lf 129757339058284) (lf 2072797) (lf 2072797)) (node (lf 13872496542763149099064) (lf 1153055660595642472) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12282290311) (lf 1008916274136809539) (lf 12282290311) (lf 12282290311)) (node (lf 12101532526851584983048) (lf 1117005965339246650) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986815079) (lf 114361961119756) (lf 7986815079) (lf 7986815079)) (lf 3195139))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 12953460909) (lf 1080973871933161544) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573325) (lf 1004380791624548364) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127590605) (lf 114362363936836) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288457225) (lf 3252619) (lf 3288457225) (lf 3288457225)) (node (lf 12953526455) (lf 1117002670294368328) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 122608298573866) (lf 16711885013) (lf 16711885013)) (node (lf 16846315699) (lf 1098992670099800112) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805797005) (lf 136352529055790) (lf 10805797005) (lf 10805797005)) (node (lf 141300197728417) (lf 1135007169977466934) (lf 141300197728417) (lf 141300197728417)) (node (lf 9445746397715736690848) (lf 738678308946083848) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 1007723)) (node (node (lf 11879620745) (lf 1135023667417153620) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035209) (lf 9298059838636526469184) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 1071944681774759950) (lf 66528037642341) (lf 66528037642341)) (lf 3244301))) (node (node (node (lf 110511187370119) (lf 3375445) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416606357) (lf 1117009266021957716) (lf 12416606357) (lf 12416606357)) (node (lf 1728707) (lf 122606285078542) (lf 1728707) (lf 1728707)) (node (lf 110620845065368920025317422) (lf 855781796741529636) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 151734014066692) (lf 3383707) (lf 151734014066692) (lf 151734014066692)) (node (lf 16711688377) (lf 1117015864433901664) (lf 16711688377) (lf 16711688377)) (node (lf 1007643) (lf 116012436815920) (lf 1007643) (lf 1007643)) (node (lf 16443662549) (lf 936856487249608764) (lf 16443662549) (lf 16443662549))) (node (node (lf 19193348118) (lf 109955995090979) (lf 19193348118) (lf 19193348118)) (node (lf 42336097181701) (lf 8855364996966898057270) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892547) (lf 936849886690082824) (lf 1892547) (lf 1892547)) (lf 141304224768189)) (node (node (lf 58827831894059) (lf 113261241630798) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 9298167925027583557696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145189) (lf 140750240202766) (lf 16175145189) (lf 16175145189)) (lf 3522847))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 129204227498123) (lf 138550009069692) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132458639373) (lf 8265069196502723313736) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145161) (lf 1071971070053826574) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490135177) (lf 3359063) (lf 13490135177) (lf 13490135177)) (node (lf 16443138213) (lf 1117024659184746608) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632900) (lf 1004406080526581774) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796814) (lf 114361961316388) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268876947) (lf 3539327) (lf 10268876947) (lf 10268876947)) (node (lf 33539064422427) (lf 100059450884142) (lf 33539064422427) (lf 33539064422427)) (node (lf 2056413) (lf 122608298688568) (lf 2056413) (lf 2056413)) (node (lf 16712114405) (lf 1153052359107919932) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100813465) (lf 113260637044794) (lf 15100813465) (lf 15100813465)) (node (lf 117111747322053) (lf 9150593966940080570422) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 936856483759947784) (lf 1990851) (lf 1990851)) (lf 9445872513900345000124))) (node (node (node (lf 1335435) (lf 3195187) (lf 1335435) (lf 1335435)) (node (lf 130304812916909) (lf 927841588997636150) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629957) (lf 9150539936938691559502) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 140748495519780) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3309923) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675118133396) (lf 918834391085056054) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 581655) (lf 1062972117538930708) (lf 581655) (lf 581655)) (node (lf 132507192107217) (lf 936856485773213734) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 450583) (lf 113259898847267) (lf 450583) (lf 450583)) (node (lf 16980123837) (lf 1116998268757737518) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 14161674430) (lf 8389369941) (lf 8389369941)) (node (lf 16712130743) (lf 1044949475913433156) (lf 16712130743) (lf 16712130743))) (node (node (lf 1315106069256880132) (lf 954870336271843392) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15503794375) (lf 1080973869248479290) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 104464343203852) (lf 15638241477) (lf 15638241477)) (lf 141303956250817))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 918839887301017664) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967755) (lf 1004396184519131144) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873101) (lf 140749837697080) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 647183) (lf 3342703) (lf 647183) (lf 647183)) (node (lf 135802505322675) (lf 918839888643194944) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 1004403883113906214) (lf 2023575) (lf 2023575)) (node (lf 9445818464107210014896) (lf 936852088397725744) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7969822190145161576596) (lf 123156846370912) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691421873) (lf 1135030259721961518) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556802136) (lf 1099005867393450088) (lf 193520556802136) (lf 193520556802136)) (lf 141303956185273)) (node (node (lf 11879637157) (lf 1008918477656555596) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 1135023662652096570) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1071971069919608844) (lf 6912794663) (lf 6912794663)) (lf 3285391))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 1008918476918358092) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1004403881369075724) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368016167084) (lf 1099005863165591656) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 149536802717704) (lf 3473785) (lf 149536802717704) (lf 149536802717704)) (node (lf 136902151184567) (lf 1135019267827138636) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 1044951123436044330) (lf 16711885001) (lf 16711885001)) (node (lf 68727329415253) (lf 1153052358302613552) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12684894357) (lf 900819991971561526) (lf 12684894357) (lf 12684894357)) (node (lf 9445602264933595545776) (lf 9298023804341949300790) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 942183) (lf 1062937482117349384) (lf 942183) (lf 942183)) (lf 16980599019)) (node (node (lf 12416589961) (lf 1135030262339436640) (lf 12416589961) (lf 12416589961)) (node (lf 8560262142083443769480) (lf 9298077853035035983936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040712) (lf 936842190511226894) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522833)))) (node (node (node (node (lf 548875) (lf 3227943) (lf 548875) (lf 548875)) (node (lf 1053936882281627786) (lf 109961363914798) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249124496039062568972) (lf 9298113886230101524552) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976939) (lf 1153052356020912142) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3440987) (lf 2885787659) (lf 2885787659)) (node (lf 16443220153) (lf 11543199790) (lf 16443220153) (lf 16443220153)) (node (lf 9003002018649834406084) (lf 122609506304014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 936856485638996004) (lf 1974385) (lf 1974385))) (node (node (lf 1253525) (lf 13087473710) (lf 1253525) (lf 1253525)) (node (lf 11585104749883086422042) (lf 109955995090990) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728715) (lf 122608298721340) (lf 1728715) (lf 1728715)) (node (lf 16980549845) (lf 127557309022312) (lf 16980549845) (lf 16980549845))) (node (node (lf 303139) (lf 116553870237754) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 900825483422728250) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1071971069651173384) (lf 7315726437) (lf 7315726437)) (lf 210014909153390))) (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 1116992773347541046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 8855446078252865290324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 846773497706807344) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167489029) (lf 3228009) (lf 5167489029) (lf 5167489029)) (node (lf 31339772698647) (lf 1080963977670688822) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827033) (lf 103364831109180) (lf 1827033) (lf 1827033)) (node (lf 141303419363537) (lf 936852087995072554) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282159251) (lf 123158389784672) (lf 12282159251) (lf 12282159251)) (node (lf 16980091053) (lf 1008918473160097838) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 129756533604460) (lf 16980386013) (lf 16980386013)) (node (lf 2039929) (lf 1153055658179723332) (lf 2039929) (lf 2039929))) (node (node (lf 11611185285) (lf 1080971125838446656) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 954875276826345530) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 936839991353720844) (lf 15906676901) (lf 15906676901)) (lf 1157563659344281792))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 11142328842871013457934) (lf 1080969473886650432) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 131405532684431) (lf 114358336774152) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307900154029) (lf 107764891516996) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113259295359110) (lf 3457393) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076626847213796245654) (lf 1080969475228827712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 122609506500646) (lf 5973385289) (lf 5973385289)) (node (lf 8255348851) (lf 1071961176730878000) (lf 8255348851) (lf 8255348851))) (node (node (lf 1269787) (lf 105564055535662) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 900819985864540214) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 720652915320127496) (lf 141302345441489) (lf 141302345441489)) (lf 9187586568371679461560)) (node (node (lf 12416589991) (lf 1135019267223158860) (lf 12416589991) (lf 12416589991)) (node (lf 128107132035269) (lf 1117024657037197370) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1153055654421626892) (lf 15638257831) (lf 15638257831)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 11289920815357025861650) (lf 954876380901441614) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1008921229322191048) (lf 1004410478438940684) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9298240007367613317292) (lf 1099009161700474990) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 1581241) (lf 1117005968829251662) (lf 1581241) (lf 1581241)) (node (lf 1007709) (lf 1071979318270083114) (lf 1007709) (lf 1007709)) (node (lf 13724918087124272316500) (lf 140750240497714) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 846764701211852940) (lf 1008913531129298998) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 614467) (lf 9150485880549023481910) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 936838891573641224) (lf 1892581) (lf 1892581)) (lf 68727329366077)) (node (node (lf 828759099600830600) (lf 1135043458626453624) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7181279307) (lf 9298086860234290741312) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803303) (lf 1153018271159943182) (lf 136905372803303) (lf 136905372803303)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 123155503644718) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 9298239987019668127816) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255299691) (lf 1153024868632461332) (lf 8255299691) (lf 8255299691))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 12684927125) (lf 113261241024558) (lf 12684927125) (lf 12684927125)) (node (lf 9003002017000365523092) (lf 140751649488910) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695729) (lf 1153049058962374692) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295441557) (lf 10939990074) (lf 14295441557) (lf 14295441557)) (node (lf 1423205656265465914) (lf 131948912001070) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1663131) (lf 1044957721713770556) (lf 1663131) (lf 1663131)) (node (lf 991351) (lf 17181573310) (lf 991351) (lf 991351))) (node (node (lf 1351843) (lf 131948912001059) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 1008911876090232890) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 1153051256106614792) (lf 7852630117) (lf 7852630117)) (lf 210014909153390))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 112160387203130) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 9150666047623862812768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 1044931881311469616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11610988677) (lf 3178861) (lf 11610988677) (lf 11610988677)) (node (lf 11437512781245968597014) (lf 109962706092090) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1728711) (lf 130856850292846) (lf 1728711) (lf 1728711)) (node (lf 132507057856721) (lf 936856486041649194) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462601) (lf 138551552573564) (lf 101715094462601) (lf 101715094462601)) (node (lf 1573055) (lf 1080977167783411758) (lf 1573055) (lf 1573055)) (node (lf 1810645) (lf 17181696190) (lf 1810645) (lf 1810645)) (node (lf 13872496543863466164280) (lf 140753864622196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10847144912193109418018) (lf 918844288233209928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 954876376337989690) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 1153018271025725452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 9482761497348356702400))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 927851484602286152) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 1071979315988381704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 130854635700334) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113259295359110) (lf 3195253) (lf 113259295359110) (lf 113259295359110)) (node (lf 171528109367350) (lf 927851485944463432) (lf 171528109367350) (lf 171528109367350)) (node (lf 8120901705) (lf 950360687853895722) (lf 8120901705) (lf 8120901705)) (node (lf 16443662515) (lf 1044949474571255856) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269907) (lf 116561319460910) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 1008906378532044854) (lf 141300197728441) (lf 141300197728441)) (node (lf 8302034753247350751392) (lf 936826796945555464) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1024123)) (node (node (lf 15637880999) (lf 1008922877850550356) (lf 15637880999) (lf 15637880999)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 104464343220238) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707))) (node (node (node (lf 1122313) (lf 3440975) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 1135020365996589134) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898653896) (lf 1099000914021089292) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856700463) (lf 936842191987621924) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 1117009267364134996) (lf 2039993) (lf 2039993)) (node (lf 679963) (lf 140752455024682) (lf 679963) (lf 679963)) (node (lf 16712114419) (lf 140750240546872) (lf 16712114419) (lf 16712114419))) (node (node (lf 990895282450497676) (lf 105557411708963) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1613893) (lf 9298077847537477845046) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 936845488643506184) (lf 1876131) (lf 1876131)) (lf 14020088513050138345532)) (node (node (lf 1044936280432230536) (lf 105564660236352) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13758980235) (lf 9298113881832055013440) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 882809990099271694) (lf 16712016103) (lf 16712016103)) (lf 3440927)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 100065759150134) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 8855446073854818779212) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 792723705108496420) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403045515) (lf 3514795) (lf 10403045515) (lf 10403045515)) (node (lf 846777896962130068) (lf 136350985551918) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 729111) (lf 122608298393620) (lf 729111) (lf 729111)) (node (lf 1657386792662138928) (lf 936852087726637094) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14295408773) (lf 109961363914787) (lf 14295408773) (lf 14295408773)) (node (lf 1581245) (lf 927847081589604398) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 140751649865788) (lf 6510321749) (lf 6510321749)) (node (lf 974951) (lf 1071986466437841004) (lf 974951) (lf 974951))) (node (node (lf 1351717) (lf 138551552344122) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 918844280247222330) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1152999579327774732) (lf 7852564517) (lf 7852564517)) (lf 141304224686305))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060971) (lf 131951596798010) (lf 61026184060971) (lf 61026184060971)) (node (lf 1504245711217672206) (lf 1004379691844468744) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 13429734148749317144652) (lf 140749300826160) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 131952938975290) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023647) (lf 122608298524708) (lf 2023647) (lf 2023647)) (node (lf 132507057660081) (lf 1153049059365027882) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715631349897) (lf 11543199779) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222010417) (lf 1080980466318344238) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843423) (lf 130856850686062) (lf 1843423) (lf 1843423)) (node (lf 141303956300021) (lf 1153052362329145452) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15503646887) (lf 1008916280780783688) (lf 15503646887) (lf 15503646887)) (node (lf 12101532535098123534344) (lf 1135020364117164090) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047274567) (lf 140750240186380) (lf 7047274567) (lf 7047274567)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 3342661) (lf 4764852231) (lf 4764852231)) (node (lf 16174686381) (lf 1117002668952191048) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595533) (lf 1004384090159480844) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590573) (lf 140750643003460) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288440841) (lf 3375481) (lf 3288440841) (lf 3288440841)) (node (lf 1515703) (lf 1135017068803883080) (lf 1515703) (lf 1515703)) (node (lf 14564368537) (lf 950367284923760682) (lf 14564368537) (lf 14564368537)) (node (lf 9224480056519836713138) (lf 140751448440880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12684894363) (lf 138551552344110) (lf 12684894363) (lf 12684894363)) (node (lf 106115288670369) (lf 7527136373262611120182) (lf 106115288670369) (lf 106115288670369)) (node (lf 843877) (lf 792721504474628104) (lf 843877) (lf 843877)) (lf 1007675)) (node (node (lf 15637815461) (lf 1080987066810892384) (lf 15637815461) (lf 15637815461)) (node (lf 8560262142083443769540) (lf 7600977398250670227520) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227529) (lf 1098966279539032078) (lf 62129454227529) (lf 62129454227529)) (lf 3293453))) (node (node (node (lf 13490004103) (lf 3391829) (lf 13490004103) (lf 13490004103)) (node (lf 16443187379) (lf 1135023664531472468) (lf 16443187379) (lf 16443187379)) (node (lf 1990867) (lf 1004393985898496014) (lf 1990867) (lf 1990867)) (node (lf 132507192090831) (lf 1153019372147982372) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1243039678052057092) (lf 3408255) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136902151184537) (lf 1135030262943416416) (lf 136902151184537) (lf 136902151184537)) (node (lf 12765696388744587329562) (lf 140752455073840) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 139104933028069) (lf 1153029269363392572) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 19193348110) (lf 109955995164730) (lf 19193348110) (lf 19193348110)) (node (lf 46734412128261) (lf 8265096208204882935862) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 936852085713371144) (lf 1892515) (lf 1892515)) (lf 139105067245805)) (node (node (lf 10994520702000933650442) (lf 116559776514132) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 9150666030031676768320) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 936856484162600974) (lf 136904835899593) (lf 136904835899593)) (lf 3178789))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 94569476931722) (lf 100065759117358) (lf 94569476931722) (lf 94569476931722)) (node (lf 59928551661581) (lf 9150512912042392404040) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016073) (lf 140751448162318) (lf 16712016073) (lf 16712016073))) (node (node (lf 900803497552822404) (lf 3424599) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16443138197) (lf 1135039057694261360) (lf 16443138197) (lf 16443138197)) (node (lf 102762089264516544363790356) (lf 122608298344462) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131957436268750) (lf 1062953976670814244) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1220755) (lf 11544060056) (lf 1220755) (lf 1220755)) (node (lf 67624059232299) (lf 1080963973643681838) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810587) (lf 116012436881464) (lf 1810587) (lf 1810587)) (node (lf 16712114389) (lf 1153055657642852412) (lf 16712114389) (lf 16712114389))) (node (node (lf 15101075617) (lf 113262784528442) (lf 15101075617) (lf 15101075617)) (node (lf 125907840344261) (lf 9298167919530025418806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 1153029265873731592) (lf 1990819) (lf 1990819)) (lf 9445872513899808129212))) (node (node (node (lf 1597579) (lf 3227955) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 954863186761908278) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 9298113889528636407886) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 792724804620124198) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675520786580) (lf 927841590339813430) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 974871) (lf 122606553661476) (lf 974871) (lf 974871)) (node (lf 141303419363561) (lf 1153029267886997542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268893331) (lf 113259898847299) (lf 10268893331) (lf 10268893331)) (node (lf 1548461) (lf 1008916274136809518) (lf 1548461) (lf 1548461)) (node (lf 8389369933) (lf 14966980798) (lf 8389369933) (lf 8389369933)) (node (lf 16577880247) (lf 1062963874422947908) (lf 16577880247) (lf 16577880247))) (node (node (lf 1417381) (lf 1008911880586788928) (lf 1417381) (lf 1417381)) (node (lf 13490512007) (lf 1117002666804314170) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 140748226920460) (lf 15638241445) (lf 15638241445)) (lf 141303956119745))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 927847086555775040) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 1004403881100640264) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 104466222415932) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301985295) (lf 3375473) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 927847087897952320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 1004406082137194534) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8892402629997261095088) (lf 1153024870511509552) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7969822186296669536392) (lf 123158389948512) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691421857) (lf 1135039055815114798) (lf 106115691421857) (lf 106115691421857)) (node (lf 193520556802136) (lf 1071986468652433516) (lf 193520556802136) (lf 193520556802136)) (lf 9445854497302812360920)) (node (node (lf 12416508069) (lf 1008918479804039244) (lf 12416508069) (lf 12416508069)) (node (lf 128107132035271) (lf 1080987063388209210) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 140751448145932) (lf 16040927463) (lf 16040927463)) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3490121) (lf 11208302727) (lf 11208302727)) (node (lf 11289668611578869858322) (lf 1080976070956417100) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178579145) (lf 1004406080392364044) (lf 132505178579145) (lf 132505178579145)) (node (lf 8855504637150434525356) (lf 140753058922600) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 149536802701320) (lf 3506553) (lf 149536802701320) (lf 149536802701320)) (node (lf 12416639129) (lf 954876382243618894) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 1044957720505810986) (lf 14564270233) (lf 14564270233)) (node (lf 68727597867093) (lf 1153055656837546032) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14832378005) (lf 927841584031383587) (lf 14832378005) (lf 14832378005)) (node (lf 9445602264933595480224) (lf 7822320307239519846454) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 942187) (lf 1071944681372106760) (lf 942187) (lf 942187)) (lf 138555311407338)) (node (node (lf 15637881009) (lf 1135030264486920288) (lf 15637881009) (lf 15637881009)) (node (lf 8560262142083443753096) (lf 7822347334334842257472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196222757368004680) (lf 1153014972625010702) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654337392778) (lf 112160387203118) (lf 128654337392778) (lf 128654337392778)) (node (lf 12249124504285601153036) (lf 8855446071655795523656) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8255283307) (lf 1153055654555844622) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885804043) (lf 3490139) (lf 2885804043) (lf 2885804043)) (node (lf 12416491669) (lf 105564659515438) (lf 12416491669) (lf 12416491669)) (node (lf 8117540287063797563540) (lf 1044957718626762766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946281) (lf 1153029267752779812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295441557) (lf 100066498117686) (lf 14295441557) (lf 14295441557)) (node (lf 1548349) (lf 112155286781998) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1004410481660166204) (lf 2056403) (lf 2056403)) (node (lf 16443547861) (lf 129756332277868) (lf 16443547861) (lf 16443547861))) (node (node (lf 319523) (lf 116561319460922) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 918839882200645690) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 1098992667415445512) (lf 7852597349) (lf 7852597349)) (lf 25636585590))) (node (node (node (lf 872488965) (lf 3178809) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 1135007171857055798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 9298167936022699835476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 104465417109552) (lf 1941613) (lf 1941613))) (node (node (lf 1207006482449645572) (lf 3260777) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 65424767508519) (lf 1116992774689718326) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777863) (lf 14966833312) (lf 1777863) (lf 1777863)) (node (lf 141303419363505) (lf 1153024870108856362) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12282159239) (lf 131954482806896) (lf 12282159239) (lf 12282159239)) (node (lf 12886466742) (lf 1117004865827602478) (lf 12886466742) (lf 12886466742)) (node (lf 1843421) (lf 130856045232238) (lf 1843421) (lf 1843421)) (node (lf 66528440393833) (lf 140753059315816) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15369347237) (lf 1116999922857476160) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1008918473160097850) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1153012773467504652) (lf 16443547845) (lf 16443547845)) (lf 1157563659344150720))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 1116998270905679936) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 116012436488200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 13960200352) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113259295359110) (lf 3482023) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 1116998272247857216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 1071979318001647654) (lf 8120901717) (lf 8120901717)) (node (lf 7852679219) (lf 140750240481328) (lf 7852679219) (lf 7852679219))) (node (node (lf 221203) (lf 107215269134382) (lf 221203) (lf 221203)) (node (lf 141300197744801) (lf 918834384642457654) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345441441) (lf 936825697433911304) (lf 141302345441441) (lf 141302345441441)) (lf 9445854497302006923448)) (node (node (lf 11879637129) (lf 1135019269370642508) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 1135039055815114810) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 738678309348737038) (lf 16577847527) (lf 16577847527)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 3490125) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 1008919576429985870) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360118984) (lf 122609506287628) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1957999) (lf 140753461575790) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 12953526425) (lf 1135020367338766414) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 1098994318964588586) (lf 761883) (lf 761883)) (node (lf 13724936101522781798484) (lf 1153029268692303922) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 990879889287708812) (lf 1080963977066709046) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1614019) (lf 7822338321638029361206) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1153011673687425032) (lf 1925349) (lf 1925349)) (lf 14020088513050675347548)) (node (node (lf 1044936280432230564) (lf 11543969838) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5167996939) (lf 8265096213702441074752) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 1153022669206519822) (lf 132506789404873) (lf 132506789404873)) (lf 3293461)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 131951596797998) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 9298276015816687157320) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 114361961185300) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 16443220133) (lf 116559775957038) (lf 16443220133) (lf 16443220133)) (node (lf 729171) (lf 140752454795278) (lf 729171) (lf 729171)) (node (lf 1657386792662171752) (lf 1153055656032239652) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220741) (lf 10201096250) (lf 1220741) (lf 1220741)) (node (lf 173731159187514) (lf 136347495383086) (lf 173731159187514) (lf 173731159187514)) (node (lf 2056347) (lf 1062972120223285308) (lf 2056347) (lf 2056347)) (node (lf 8121147447) (lf 1062977068159828072) (lf 8121147447) (lf 8121147447))) (node (node (lf 1368227) (lf 131948912074810) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 1080969471201902650) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 1153055654153191432) (lf 7315693637) (lf 7315693637)) (lf 141304224751857))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 113259898847290) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 9298240000213807661152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429645) (lf 1062946279820984368) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13758472325) (lf 3195245) (lf 13758472325) (lf 13758472325)) (node (lf 105015777091763) (lf 113261241024570) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023635) (lf 17181179987) (lf 2023635) (lf 2023635)) (node (lf 132507057856689) (lf 1153029268155433002) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520954912905) (lf 11543101475) (lf 88520954912905) (lf 88520954912905)) (node (lf 12886466742) (lf 1117005965339246638) (lf 12886466742) (lf 12886466742)) (node (lf 16980353229) (lf 1062972120760156228) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466033208) (lf 1153051262549065832) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10847144907794593103878) (lf 954873085252239432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532535098123534404) (lf 1008919572671742010) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1892455) (lf 936852085981806604) (lf 1892455) (lf 1892455)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 7583834161) (lf 954873082366558280) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092016033906830) (lf 1099000913752653832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 134153170583668) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739465) (lf 3277173) (lf 1006739465) (lf 1006739465)) (node (lf 1405189058732695606) (lf 1008916279237279816) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101272277) (lf 950362886877184042) (lf 15101272277) (lf 15101272277)) (node (lf 16846348531) (lf 1062963873080770608) (lf 16846348531) (lf 16846348531))) (node (node (lf 1269899) (lf 123158389325870) (lf 1269899) (lf 1269899)) (node (lf 106115557105825) (lf 1080963973643714614) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005191840) (lf 1152999579059339272) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 8389615675)) (node (node (lf 15637733513) (lf 1080980471888609364) (lf 15637733513) (lf 15637733513)) (node (lf 128107668971721) (lf 8855337980866691924032) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 1044923084010487822) (lf 1908841) (lf 1908841)) (lf 3293449))) (node (node (node (lf 1188989884648439812) (lf 3457359) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12685090995) (lf 1008922874964869204) (lf 12685090995) (lf 12685090995)) (node (lf 696403) (lf 140751649472524) (lf 696403) (lf 696403)) (node (lf 7449960495) (lf 1153014974101405732) (lf 7449960495) (lf 7449960495))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 1135023665873649748) (lf 16711622809) (lf 16711622809)) (node (lf 1007691) (lf 122608298623024) (lf 1007691) (lf 1007691)) (node (lf 139104664576213) (lf 114361961513020) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 990895282853150860) (lf 105564055535674) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 46734412161093) (lf 7822347328837284118582) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1153018270757289992) (lf 1925351) (lf 1925351)) (lf 14020088509751603462204)) (node (node (lf 1044936280432214152) (lf 109962706747464) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772278987) (lf 8855446067257749012544) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 114361961136142) (lf 136905372803301) (lf 136905372803301)) (lf 3473695)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 864791194214334518) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 9298167931624653324364) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 104464611803172) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675520901284) (lf 138550008840238) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 680007) (lf 1004410478975811604) (lf 680007) (lf 680007)) (node (lf 1657386792527921200) (lf 1153024869840420902) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1237015) (lf 109961363914819) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 954868679756480558) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 140752455172156) (lf 6510321741) (lf 6510321741)) (node (lf 974903) (lf 140753327603820) (lf 974903) (lf 974903))) (node (node (lf 160531180961796) (lf 900827140743299136) (lf 160531180961796) (lf 160531180961796)) (node (lf 1630279) (lf 927851479636181050) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 738678309214519308) (lf 6778560549) (lf 6778560549)) (lf 141304224686273))) (node (node (node (lf 4630814725) (lf 3195197) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 136349643374650) (lf 26941189316623) (lf 26941189316623)) (node (lf 1504262753983479822) (lf 1004380791356112904) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 13429788191944845590604) (lf 104465551327282) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 122891) (lf 3162479) (lf 122891) (lf 122891)) (node (lf 105015777091751) (lf 136350985551930) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 140752454975524) (lf 1826967) (lf 1826967)) (node (lf 141303419314385) (lf 1153055656434892842) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 119307817394313) (lf 105564660326464) (lf 119307817394313) (lf 119307817394313)) (node (lf 175926223011896) (lf 1135023662652096558) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827023) (lf 17181573203) (lf 1827023) (lf 1827023)) (node (lf 141303956300009) (lf 1153055660864077932) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15503515783) (lf 1117002669690388552) (lf 15503515783) (lf 15503515783)) (node (lf 12101532535098123517960) (lf 1008922871206674490) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047274535) (lf 936856484028383244) (lf 7047274535) (lf 7047274535)) (lf 3227907))) (node (node (node (lf 2617434119) (lf 3375433) (lf 2617434119) (lf 2617434119)) (node (lf 132504104607917) (lf 1135017067461705800) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573321) (lf 122606285062156) (lf 123709085573321) (lf 123709085573321)) (node (lf 130307497500845) (lf 127557308776552) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 149534520999944) (lf 3408249) (lf 149534520999944) (lf 149534520999944)) (node (lf 12416639129) (lf 1008918478260535372) (lf 12416639129) (lf 12416639129)) (node (lf 15101272265) (lf 1004410480452206634) (lf 15101272265) (lf 15101272265)) (node (lf 2007157) (lf 8707908134668730171440) (lf 2007157) (lf 2007157))) (node (node (lf 10403094669) (lf 100066497347638) (lf 10403094669) (lf 10403094669)) (node (lf 141300197695665) (lf 7822284278442500816950) (lf 141300197695665) (lf 141300197695665)) (node (lf 876645) (lf 846764700003172360) (lf 876645) (lf 876645)) (lf 8255332411)) (node (node (lf 12416491657) (lf 1080987068958376032) (lf 12416491657) (lf 12416491657)) (node (lf 7969930299079227113608) (lf 8265060184905422045248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500738633) (lf 140748226936846) (lf 66527500738633) (lf 66527500738633)) (lf 3375377))) (node (node (node (lf 10268778629) (lf 3424597) (lf 10268778629) (lf 10268778629)) (node (lf 12685041829) (lf 1080987066072694880) (lf 12685041829) (lf 12685041829)) (node (lf 1728659) (lf 950352989393338382) (lf 1728659) (lf 1728659)) (node (lf 132507192058063) (lf 855787294299750436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678052057092) (lf 3441023) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622809) (lf 1117024660526923888) (lf 16711622809) (lf 16711622809)) (node (lf 1827037) (lf 116011228872754) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 140751448539196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 19193315342) (lf 112161125400634) (lf 19193315342) (lf 19193315342)) (node (lf 97926681079912863791333380) (lf 8855392018564662329398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1153024867827154952) (lf 1990891) (lf 1990891)) (lf 141304224719085)) (node (node (lf 10994736881380318601250) (lf 123156846280800) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928551710789) (lf 9298239982621621616704) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016101) (lf 1153029266276384782) (lf 16712016101) (lf 16712016101)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p29983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81a0ecc08d062607f47e5883c800300046c782d7052e35f46c5821d1ae6184c6b8818f0b2a35640ec8d7b03ba0a146c48d790b7e03bc155830104ce209441387bd0f82202c40b81b51f7a080a10ec0011b1e35c40c785951ab208740ec8d7b032a07741428d891af203bc15582070112027c04c8d551a9e016c01a83e710161ef43dd8825001e15a41354493904623a441742d79b22087416b40019ae2000424981dd1b1118e67e587d8892708747e18d791b0209fc6be84930eda362c6c882d7869a0b5a249c1d91af616fc398858f0b2a356431c85e7075e1fbc37888d30f7207646bd87310b1e16546ac85bf0c72179c1d787ef0de2235c3e288590bc60abc15686df107e150c2498d848a870dbc02885b30731124e2ca8d59075e1fbc10e81d91af61cc42c786df189a313c1b58375007a0ecc1d883830952221444387d50fa2224c47f849310a61b346c584030a862bdc6c8879915e11b36450868d0b7e163c0c785ad0cce182c2b586cd0f1d214e10e8af489271254249851b0a6614a426d8545187120fe2ca8d5907fa20fc6c2836b007a0e0a41fcd810b2a313c1b780510b660e6c298849109b6135c3468d91069a1eca3f7c481090636143f4c36f00a216cc1cd4639843a07646bd87310b1e3f0c6bc85951ab222ac3de883f116e235437886eb0902120c2b38d8506de01442d9839d07fa09fc31c863f1b1518e66be83190676364416bc6bb04c500066b88fc31af216546ac821d03b235ec0ee8d890b1e1cc42df80010902120c6c2836f00a216cc1ce839b07fa0ebc13f85e71afa22ac45787bd0f8a22dc4198d911f9a1a3435d86af1b1636343b6860d0c7100066b881dd1b1216fc0ec8d7b0e62163c36f85951ab2313c3f78d8506de01442d980010bc6179c34683af07360e64298849109b6135c3f482d710621ef446a86f10ed236446b183610f691fa6346833b0f663642000c18f115222ac3dc87bd10121fa41f3800110a51fbe0ee8d890b7e07646bd87310b1e063c2ca8d59007a1fbc34685e3115222ac3dc87bd10121fa41f38853801203fa3f7c5951ab200f40ee8d890b7e08740ec8d7b0e62163c0c787ef0f7220240da8fcd10621ef446a88530de13f366bd82d70676098a429c21d1f8635e43b488531b161db47c5c27f1af9214e2d686650c3618847c547ef86d6163c42988a911a60e0c2f186f107fa18d43b486691b151f263e487ee9f9723a44094fc3843a07646bd82ab031e1b3c2ca8d5901de09ac41187b9115220bc0ee8d890b1e1cc42df82d70bc60cec34682628b2b08740ec8d7b0b2a362c2d681c503ba0a54141829b1ae236246be8d791b1e063c2df82ab0b1e1b3c7e187691b221aec332861b0c4236346b98247060206d41348fc5901623ac4124fc38d9e064c0ec8fc31af516560ec8d7b052a0a0c14d8d7d1af2363c3b681930d9e16547e1c1c503ba35c46c482ab0e621bac46987b91012208c1f38437801209aa218c4370a0610c27d7cf7702e908767d78d850b6608846c5821d1afa087c6a782111ae606b404686131f8635647e28d79050a363c2ca8d8f0eda356401a808d0c26313c7e5863f015e22ec3eec8910fb93f2e1b783fd07320e747e4c4d91f8f14d42484fc5806a0dbc0468191060203bc10188130f721f643f380af01fe0ff4240839c9f87184c0c8828f05060a6c6bd8d791b1e0c042ca876d0d9e080c40988170f721f0441e88d3104e0c5437582d304d13ebe10f8d4f042235cc04682211b16184c0c8821d1afa165c20380391f8635e418082031f5e204a7e1c03906d60a0c1428d591b1e120c05783831f831f6c42bc8db10ad3ebe3dc8fae9f7f02340574fbd848e36347de86af1b213ef66c0808d1a9e087c1318fbb8696358a7dcc8b91f6f236c4004fb580da032a7d9c599007606927d8c62b014a08327d7c7d9015d3eb6313820a9f5716e42f1466d8a52135c2aa46698cd215bc3364fa98322016c12281b69f4f1f7c7d2c8fb0fe1034e25487f511c6221a068c0d10036034a7d1c0590b7e06da7d0c60903ba168411a4f9f864e06b408b82a69f3b1b542d187109f37027c310820e9f33174c30d868a9f2f1c547cac7391f270d0c7c8c8e111c6212a7c7c3011519219646788649f1b35c46ba82391ae53e2e6b982471b193e2612b8251142d3e1e12a8acc9f0b14f423c84d7098d3e0e29e84e10f46155a7b1c53d08b60fc422843d18a7e3d8a1e1c3d10786131a634cc6918d6131a7c0c2750afe083a7bfc6250d010f9e2df81b887c30f9c25783e09efb0dbc24585af0739189631286230a313dee1fb85190c46115a7bcc4e7028d3dde0aa815700553dd627381489ee722542f5c8f110f917a62f5855d0bd13dc647888949edf0fac2054f6d87f2115a43cc195032e07ca3e9c7d310f13dae1798115028d3da6253878e9ecf14fc1d183f108b211427b2c53d08be3d8e1d184549ec30e8c29e845f08a13d7e29e84650a56154a7aec3f108591a26313820e8d0f1a242bb86869eb714ec19681769eb30bac27481489eaf054c3ae817d1eab1e3c7a9c7f9113a240a0a5c7290b1105060a584b302813d46309863a8cb716e430b867a8c93192432d85889e9f192c32e85889e9b132c28e85469e97147c2a44f49824a05ea7a3c51f08153d166c68d8b0d2235d27a1c097013614627a0c18d0345) (ReplayFast.packedGroup 6 0xdac2418380857308ec047831284d309a415c83488ea3066c2bb857f0386007413a46ed8336006c01181c30af209d2134cd75033635c4134823f1f1a0904457426984d223a43fe80011ada159c13e8d8e8b8716a40008d6d005a00fc01d80371b0a35646a7836f09163f6a2b3c18d0b3a0682134cd7104d20d266c083491b210c56306863a84d3204c404819b000235b40c682a904d206cc2b185c1000e016c6c68d550402229c6b94313831a07f216bc20f1ae509a60008d6d031a0aa415c81b51ae1080e26c84c683f700dc0fac18d033d078601b81c7831a164c0d2409d809e3df2000c1a703ea158c04e81c71af6080c6b980011aea0b5c0fd81e11b020aa41898d790dda35f419e826885af02741018d7303ea185c6c685d30c26362c30586cd107e2a6a0fac09d039636240e38d7b000235d42b385b91b1a07d46be833d05ae0a1418a8d8083eb159c2b2855d013a072c6c481c71af6080c6b9819104fe0a5414b8d791ab2363c07787310ea2078415481f504d6208c3dc88a911a6170c2f44751813a071c6bd81cb1b120a5c6c78731052a159c2dc85bb153a1d243c98d6311f21f5444987510e9a13242a7854b15311d4625884c5028e27ba3a4c74909621d422b3c5671afa09fc6bc87bd03c20aa4376c2031ae6064414a82971ab2363c07786cf1fa61bb23dec5671afa09fc6bc809d039636241018d7303220a5414b8d591b1e1b3c2c786ed0f72204c4508201001a15aa376c09d038e35ec0e58d890e62163c45488d30bce170e37683af0fdd159e04e81cb1b12071c6bd80011aea0cf416b82851b1e163c3988d810582078418a8d8d0d2609642f188210a37236c4564315813a0b040f081c71af6072c6c48d8f0e6206542e98a8f153a070c00e82750afe1b6436687490f4a2a6a0f0c09d040635cc0008d75032a078216bc0011aea02740e38d7b067a080c6b98d7906020b5c1348d8085af06ac0008d75013a071c6bd833d039636241018d73032207fc40987b9103a20f412c83150d1a1a4c34a87691b1a362c30d866484d302740e582031ae600046ba823d1b1a2acc0fa8abd107e3fa20fac09d040635cc0008d75047a36342e981cb1b121a5416b86cc83c308f411d8d8d1aaa174c0ecc06d038502760d3809d040600047c68fec813b080c0008f8d1ae235cc0c88d7b03b202746bc82ab036a202c3de8815104a07846be830104d2159c0ff41e1840635cc0c882951ab203bc13586cf1fad02766c080011af635d40f081d9040600047c68d711ae609fc6be82851b1e02746c586130eda1f3c28d409d800207d404e84378b8e186c3508682813b069c0ec800103ea169c6bd809d04063e346b88d731aea313c6c68617086e09fc28d87b90fb21f9c40e883d04b23e3c7a281a905060a146ac8d8f1f863f7c05d8ac90a7210a424a451b8322202440981b7000e080221bc0011aea078619e8f8a83b3069c0d485650002080c7c68d711ae606440ec84371afa09fc14a8d791ab2078407780071f8910de0008d710b86158c1018f8d1ae6064421b81ff0402023c7ab4437800235d46bd833d03b2204c3dc882f05a907660ca800103ea169c6b885c11b1a170c2db85650ac615746bd82031f1a35cc0c88d75189e31441558fbd1af2356413f82851afa363c19e81d9060e0c1421b802904e603d42c4861b0c4a362c28d876d0f82080440987cf8f7220f418c47c1840635cc626809309fa222c3e788fd0f2510de0008d7b03ea35c42e08d8d032a0aac6bc82a904ea15fc7f241d9800235d419e82031ae606440ec81ff1a9e204c3dc883d1152234c18a8fe70c363f7c7d586ee83c3080c0008f8d1ae235cc0c885630aca16fc1008d89102a205c0f087bd0f8235ec4058827055610dc0d94ff1902e20347d4409d834e02727f7c57f0d053f9e3b68d8a9f7b0a0c1478d79055635ea04ec00104063e347f68d7b1ae235cc0c8809d1aaa016c7de8d7d052a0a5c13f8d591b1e35e407786cf05563f161358fc503653ef67f68d7b1b0200046ba833d151e3e3e7f38d628f6f1edc007409d840635cc6c081ab004e004c04a809d1fd62a3c7f78d7d1f1e35e414182851ab2363c0ba85350a723ef454b4fef868e358a7f6c2031ae60a2413c8d7d1f1e35e27f5c33b0669080e0008d751fd6069c1014feb8132027c6aa80d91a9d3fa6365834f1ac53f9e1a78d909fcb36447f1c5c70d4e1a0a134c18f055609a23ddc7bb001d3eae3b486651b221a3435186b31b1a36243988faa9fc318a428c4fdf8902120c6c28fdd86de3f6e214839c9fb30dac2cd848307053f5e14b8d8e8fd71fac46d87da9fab13642484425884a105c28c4fd38f72208c1354fd191d2208a1a4c34906611f2637780ff0f9223627e7c82711b6205a7e6c3311b011e0e3c185050f153f0e6a7808d0b5a35f46c780f9006a0c64057876907fa36447e186b30cc53f0e6a78d59006a160408084811f7b120c1ce8d8491af01bc26348d586de0e7245ec8c311ad22be6c68d55114f027c34447cd8f9a22f2429c8e9101120fe3518d90901b1f0440647d18ad61f3445347c58c2607fa366c68d0d05165633185698c3a187c28c43e78c361a0a189cf8d058236020e0c589005607042c4802b0e5204bc16742d78c36362a133c80b11d62052000c1c500010876310820a800300046c04203832a)) (q (ReplayFast.packedGroup 6 0x236c4134fe98e4a1c047f448378eba3dc2412c825106d3f167e2849d093641a2844c72505d61d3a843c70105ee1d22842c4d30eba3f127f6c4dd1fd9420e438885e890f11dc24347f18686211c42588fb11c61fc4470817b094e1ce2840c3a107793f7e26d8fdea0ff0ddc1db47c7801e22443e34fed8e1a3fb27d6c1991f5940f623c853320792a3e0618a8e91072274441507d81ce1f9642887e490e323ec43850798e2a41e210ec199043941ee3ce903aa0f319cc34e879320ef3e2c4634fdf88f23f7a246c47909191bb623c86ec919b233c4665075896613143a547478e4617b43a34fd588f214cc3868fd49fbf1bfc7ef4fed88f214cc7f643d188c20f4240dc8cf103541ce12880c31ff33fe41a050719ada2122804d04f0e6d047608e9008a0df0fc428c506d8a2a10d281fc4790a6a40fa835c5210eaa40b243ec4fb0f1d0b26292887c858f0b1c26282c890fb1d5438a8477099e1b9c43e5023a0461cca834cf5502f5419e0879065825613740a2506388ee1b9c24450618e1a124282fc4e320bb04ac16f9020a0b705ec3ecc7d90685416622580d0a0af1f541a050558e2a1d743c750538e2a1cda43ec48910fa220c478889d11be23f447a87330f1a1a3c3b750519eee05ba827c5eb11bd413638a883e9f9311e47e4504b91e220da824c47706ee1212823c041017520a647d88289efb14d47be488591f622142544d8d9b1a3ffa7e3c4791f8d411647d87f111f2410e7a484fb1ee1410623c903f821e40f626e8490a07714f423584df0aa536363f883111b19213e428884ea073043481a503784a20d0a81ac53b065605c2819c90110ef233c43b50318e1a14cc3c2502f85de0502816c78f1f1b3e342a3502b8f4214b42ab502989aa178439c50279e8600aa65ac687196940963b18784a047128c1de5021821a051280fc7250e9540763aa8f70a03714ac2348552a0330ddc72d50178eaa402e8058f48a02b13442a24fdf8a66124244dc847109a23ec44e87f111363f7c0bd47fb90a21fea415c8e31055404e31a8f3ea0231c8c3908588a01f14bc800500d867e1d740a98fc3108d402e7a98f70a013042401547ef8fde05ea803c847109a23ec44e87f1113605ec802c4ef0a8d363e6c78f708fab1f5447c4fcd9f9a1fc2801c4790a621242800c479092112361c2848c9fff04946ac4ffd8a423fee44985489ff321343fc817c9fef390419e8e2e9feb11e42464fe78a763f9a7f9c89d11353fb608784909fd30b843a54fe786561e127f2c66f0d393f7e24e85469fb71d5c18887729faf13a40a24fd38ce61e427e6c8fb11253f162a388931f8723ec3f888f910453ef627488129f7706142978170901314f40c288089f631394300874e9f57209443e4f8f824e04a40154c4d8a7a13846264f8d91263e2e47d88f88e8714dc32a878686cf0d9c3a183629efb043c0b84f718e3e1e3a626c18718993d163c78d8f91f2363647d8847067d23be29087c18f8220fc477849b11e2362644a85468207042c081802a9af714f44044d7187460f926b6c8f111dd35660a9817a989b14bc3d38556915f0efc456c87d114f23c4430487f91c621fa42dc47709961224421cf731e9920fe3aa87c1105f1e3c477882591e223f2411cf6902f520262708808902b3dc4477481382560512379c6f30dfa16223fcc89d0ff1202629687990aad200644d889d11cd1fbe19f87d98fe21f5647d88468f9f0b4c72047c18eaa1dca336c53d0cd9068e01f81a28ea3136429a848e8ddb14c41c2848e873b1d543c841d981323eb20cfc6270d0500362d08666800300041ce800d03da067c3fe88e910260e74006819b000235b40c68d8105821d4437681d9041e35546b986e31b1a3f940fb41d983ee17340ec40a3814614623dec62104111ee630d82348dc7185c124808f040109d60cd82748c17022406545c3868a0cc20cfc0011ada06340cf424580b609140c685c3036e15742b181a1056e0d222e1c18d1012202c47488eb0ffa20540d0855f0691067e0d08567033e16646c785c31b1510ae1548336884f01ac26344199186210a1cecd811f760cd21a4c08f048a080218cc7ed1186200a16bc4e50c0e1d3215bcfcb0ff909a600880ca841b224442d41a590a61ff207ac80111b6210418b4023883210ac28c400d84fa363c13d8d5904ee35f4134819b0f7200340118275056e3602011c0011ada06342ce803b034a200c46187ed033603a407a826f01fe00a400a8023189e314424084831b0a083416b8d72841b084c1068fb10ade18a41ce84270a310b5e2418d85000235b40c6859d0076069440088db108222e416b85ab1b161db418c833b1f990b5e2418d85090200a400a80011ada16741ce8fdf07fa362c3b686130c7d00366a7827b1ab209dc6be87b9000235b40c6827d1b1e167401d81a51006230c3f6880111b61f6c3ff88eb11561ff447488a104d2066c0f381cd05ba36246b882750b7e005401480e901fe12042418d8505ae15bc305839d07360ff41d780af0bce0034371856a85af120c6c284810b7e00046b6818d0b3a00ec0d2880111b61f6c3ff88eb11560b5c05783fd073a0e5c2b685ab075e362c2f2876d0d1a0d223dcc2ed04e23f3216bc089011a0b5a106c21304190d260008d6d031a00ec0d2880111b622e418a86831b190c5634783148627) (ReplayFast.packedGroup 6 0x23d47f98548a31b1244547518b80f204a48b15189809a0e5a8c3c4c50289461628a8432a30716bc1cd5181818a05f28bfc3a11f0d45f6274860305fe1d3a6c4c51d09960ddc6c4517b873616ac21951798a7645de81a832b211945d629c91739eee05c28b8d01d154545be8978788a2db458c262874e9ebb11747ae48c393ea121c24280f90dbe0bdc461516b895e130c0a34a8f95962b24265851d0a8a224c7d28a8f156645a60a9817ca2cf17fc2c451658e2e2a8a878c863114243c28b1c4e905fe051a7cec29d1f3a0a9a8b0c8771131457e252843ca2bb054c559514d821a45328adc51d099645662a29045112542f609490bca2af1c043a651558ce2110421f84a509f205e28a9cf8b10e21d548a8c6710f1a128c220514f8c36199a8a6c2f70281452e03381eea293144c3c448af86ee148c4578486a28f03147ab5145a01212228a1c04d07314506242901b0edd42de05490b6a21f443c480513f887644f6819878ca27714bc0b9510188c2440289cc46b0a5e137c2aa513790c60ee289ac4f70edd44ce149828d02e144c62a0818aa25f144c21a45d5837a1ca42ea512d8e4a1d3a851c0a9214544ae0238086a147428c0ba512980c6021a891c7550e2a448a893c8770fed44962538736a24719c43c6464f8caa0cac3a1864f0a2610cc216804d073544861f98588a23f1c9c13886dca23b10ec88dc4f70f1944667a180baa22f135c3c548cf89ae233a88ac58922270fdc33e844ea22318342c685e50c7a228e45188aaa21f21dc21f510d8eaa442e38a878c9eab030c7aa817e84df15e4388412d825a09ba87bc0b321ed442604f8faca15f1fd443a90aea1df43bc7b85107808202ec00d8086a20b18bc34d51038e2a1e3a880c3a308a143fe26c878aa1fb0cac3c450fb816600aa87cc7550edd43de1fa842ea1eb0e8421e50f3808e0e5a878c6e72047178481148c5825e2312877c90321db1fe40bf50eb89c21e8c2a950e989c21e642a950e791aa16ac2d78788a1cb3e9444985469ee73d347b98484a1c7110481987909b13121c2f58d889113222448147d38fa62342828c52f20a1438638a90df8eaa1e3a86ec6350d35436e2eb874c84df09bc07b50d98b5e0e6286bc3f1089d435633a8440a1a714bc2aa50d18a3a1b9c867c5451ee61222866c4950a860a9a446c7c71119432e2d28398a18f431c39950c58bc20efa7d9c8a11f6643141ba86df092943263db87e6a18f128c1db50c58bc21cea853cfa5210b224c2a54fb390c622842f083b709461ce27c3c3eb08753e0602783989ef719cc3c94f6b8eaa3f4a47dc5a5072923c60d581a911a923ae392874c91d30e8c1ee48e38086011c24748e1825e236e03484c6919f14a42a948c5825a00aa461c4e9214d22fe0a9908490b7147442d48b78a7e3dea459c19b1f01068e2cf81a2862b163418a47bd83321ef21a4c18f069122961288f868f8b06443e2489d831a3eca428c4dd1ed506ce0c781b284d7064c135426d832609b20dbc18f036d06d60c781b48403064410041fd832207f20ffc19103fd0dfe1b5837e87030dac1c0438386d60e0a0d0c18d0341122623b8488890b11dc242483b90a220ea444c89d1111219e44e88668f7f236c3df488b91d6222a3ddc8eb0f75215647588548fff23ac3ff48a391d622da436c8cf10d91f8e46787e28953238c25448a191c623823e5c8f10f9521ae478886a910f23ec443483591f620d2422c8451189224642288b290bb211442e47d791221f5a419c8c310651fb646187ec8ad723a42b547b791d21eda447c8e9117d15ae450856a911b22942b5488b914615aa27ec88d09f9222644784fc910f222427e47cb911613f2254c8870951003e3e5800e8f871f0c00747bf8f7e003a861c71521831d740a99068a17f16fc0dcc18f0371123626c8531091942262749088a0bf061482f4fbd85d63ef23a8c4790ea140ae29e902a9fb300f47ec46e383221b8a0ecc19903b13e6e0cc8f9a9edb14fc7b6468983321a221cac36f07290e6e1b7839a8dbb11f436e40f788fe03da0e1c1970385081e0cc82068ab314f42ac45578a7a155a2aac53d0aa9154e29e8552892b11e424a448f88f2123a1fdc37307f50e5e1b7839687330dbc1cc44518a7e11422adc53d0ab50eb61b883ac841f0664107420983320822105c1990415114e29f8452889f14fc22744558a7e115222bc53f08ad35e60008d789eb304ac7ac50a589be42927afc4df1ebd42f60158103024e050a85dc047085d42e600980cca16f03e40b750b58152039a859c5210a8d124626d853508f2046c24850b186ee0ee2857c179215b13e421e44918e0e1242855c3f108651d1e3cb853b0e020cac3a387850c9e424284ec46708c2427456250a3861e428c3b950618a6a1b7c08d84908f1714d423c811b20c1193e327870b0f1542a629f83a3098d429e0a28141098a01d43a685d7077d429629e852b08ca1552851c7571565428647a886f913a21ba80dc88311e93dbe29e901a914f0e847b783b9114e21aa84fc12b028d42767b78ac6a13714ac22d842ca1330b7c83350978e021d2a3eac7d50685425607c81448fe312743f85093908e0d02848c7650ec61622847c507211b145c3c4486391c6218a321c64f0c8541ee296907a8c87190c2c4508b8a7a14b43ce855691f323ec47c878e904f))) (q (q (ReplayFast.packedGroup 6 0x49e629f86270b8e1a2a93bc09f0d1149d662d809f233d49ce0688c8ca4e3174c345526f8a7e0342936c891102149ae28584ff064e05c2934c53f24cf1a343435265856e0802931c53f013e498603680d4a4bf138c2ab525d89d21d3a92dc29f09160a7292cc0311e81495e2cc925124ab3ee431e52538b72164c8fb9251806e3d02927c3cf0a8515762ae85630c79493604682390401492e0c1816ca4930314853817ca48f19e43c8524589c606240a2467f8c36198a328c4db0a661bfc7fa45318cfe0ea4227442d8a620fc422e8651071e10b2921c3d50b4a011c1cd5241830a44e291fc4d1216548f6268854aa4771d747e951918a7202e40ba516189aa17848c8443b8ce248ec3c6849b094615148b0843aa477240448188771fe610ec24c8544841308241078099046d48e62ff874ca46f011c2d283d5073148d631085ad0432199a919c10f091d48c64668898a45f0ebc304522d8b5616bc3c1522b854e03c60788274a453060c82741ab83561c2c14f522793c617844de5225884611c2911c3011d6548863f2889ea43f116c2a9521d831240aa90dc195033239da90cc07f242f01e401552158a52135c2ab521387ba07ac1ef521189a6151a8e3c605238d483e28f8544a41b036c6ef520b88da1b2e365844b0d8948260cb819503e1481e2b78684a0d3049438b84d320d24562159c18f03260aca902c7f710ee1fd406283a1095213c421e520389ee10ea1aac7551ea90d4e1a98354a4030fe401546ed89b21bb28ffc61f07f505de024804d091d05b60b6850702ed47f63ab8772a3f7025406751f99dba03746e351f78bca224440351f58eba40b28f9c4b309860f8a8f8cfcd1e91433e28e90cea3df14dc8f6c6610f0d47ae2258470a3d30fac21f51e78cae1e1a8f2c4cf09aa295a804c6e7201136662958d98a3c718d43ab8774a013402424251ada35a06026eec0db1bb947867db87daa3bf08b47cd8236a3bb195c11b51d789a6475a8edc04f11a947662768546a3af133c53b51d58a4612221e3c3d7078e131a2e5c5cb0b92131a8e9c51d0911474622c842ea39f06440d151cd86ee121a8e5c4630ab1087610d821ca0d313bc2769068a393096c11b435586aa155a8a2c4cf0dce14948a24d9988d215626a9cd991aa603746e851c7874611841f251c5824a401c19f51c3810a0b9c0958f748ea30e3408c8750a35346a41ee51c18f9a18f28dfcfcb040146f67ff8ac09f630b943928fb0a37714dc32a842ca373004c043501f85ca407a8dbc2550ce61a728dac07d005546ce31a840ea363112c23951af8c0e11d28d6d127088146ae22e8452a353011c46a51a7818a11028d2c51d23493ec63d28fb0a34b2b3c55e4fcd9f9a3d32827c8c3030e413a8d1cf530f2546762fa9090a33709548b2c0c301c945761878772a23b030c0bf4acb94061474565504fa09e27fa415c82d10561fe4821c8ff2085413e4fe8ad18a3a27cc567c1530eba3f12566ca03159722fc4f94ac98b52186c2c44ac78eaa3f12559c0130a7202cc7d74aa38c0e1d3a547c0c501bd27d67a0885d90ba201a4a0c6030e9124fe2d58398918727d4461810f1566230c54789f522ca24fc4a0852909c6123c80085af15460e644718acb02812a8e29484e32002123c336838d079e2a8c0a080bb02ae44ca559c941127e27d45479165118614a427190010cda123c20f83911547138c0bb905102520a340a248c3918645944fa8a8f156635ec567871520be2a8c562c12521812b0e06290f491872b44564911d158a148c23b916513ea2a3c271852f20be45742aa8aa311861334561845f158e0fac8ce48c3a2ca27d454784e30a5e155482f8aa30a46468c563845f08c62b0c56683772336128c4618acf0dce1784242904f0e65230e8b2901d11fa23fc2f588631185468e1f5852308ee27d4547905f22ba467455151a18eae221a8cec755111240728cdca8f233627d288ecac908ee45944fa8a8f09c614ac8528555158611a422d84cd159a2b1c1d0919d1af62b3c2f087150ce2466443a88ff22394666450886309521ce41de811f05a246628cecac9233a2b428cfc063019d46768b28a8f214a2b0c4fa84e30a56155422d8ac7074213348cdc47720be2a8c092901d0e3e463625488fea2cb2a3c0c289f4a2bf457c0bc51358b5e0e5241dc309107623da851c3f5086942761798140959714d4800848f009a0a340bb4a8f93ea2a3c7f68acaa0c3228439b4acb95a246345678acb0a42427456184d10a8e225c43188a111263e2c4fa8a8f09ba11e48309165214644d28b8d14302e944d64fa8a8f021e137429a9001091e16bc1ba8acb1586134489a8479127e25040a3807500fe01e41dc8f7707320e7c1d08ac70a7e11741f884c7089e146436886250ecd428e4fa812b22e142765658521231a2b3c2698547112a225c4358d6d11422b2c26989f5010a44d43028521151e137423c893f1282043c29a875120c20dd41c6916522d6051c1f28129213a3ddc851519980ea05228b2c9f505a20b9c8b28736a32f0e8c227519580f204a40a15135a26a2a3c7f689f4a26b27d4547810f2269464e27b840ea26b2b2c5668ad10a4227d454784dd0a6a123c80083750dbe463456784d3226a2b143768ac3202a178444b91919142218c86351358a42151444a886b1ada18d489a8408a31f) (ReplayFast.packedGroup 6 0xc0d382bf04b60c9c054881d04591a8604f86a0903b33dc40e809f01b2321a40ec53f01b2321c06e80cd00c6312a371c71f15891a8629f9263233e07b2125c1a5049515862908ace857f0c9c00180a9057e157e28584ff02ea12ee29e82cb821a062a15fc003064e13fc28580a902e50ae628e8ace84b30cd416541b980b232fa002c56f041d000e19382bf0006001429f80db0abe034464986870d5a325a005c0590371001600182bf049e329c0d38005045e08b4005926f0a7e09647cc82b9190208e463e42b9847608fc661425999da08ec649400b801633b468c8c5524de324c1228ccf0a7e14f40eb8d430b2606843fe87ff1f96207c15c83011a0634c416083330676096434692251a79002e29f800b0ac2034425d45618a7e14f421186a508e112ee6718c8d048a3332005c53f1f31001600182bf194e001410d8c73187a1a84638859303421ff4429800b097649fc63044bb8a7e16fc0db805500b6316c215c09f01a9002e29f8f9918c208fc93a400580060afc1278ca7034e08dc04c8c410ffe207c002824318aa002c0618c9284870264344400b8a7e467a002c53f0a7a001412c868d24d231546a386951a8634f41ed8472800b14fc19d80051a2e346468685990c4e49fc34583370342331c2db82a90ffa214c0da400586760cf419a8004800714fc0688002800b14f46578c4b0ac23412001c1a7194e0afc215881d0006086c00582430a7a1b8c25d800504b20cec61f833d18821ff4429824b104131060c681a303ea06842b3803b0b26166462e4c3f9a2e32142cc824b034a0682410cc7b1906158609e818a800b0afc653842b103a000c10d800b034e090c37184bb000a0964663833b067a33242b08cc48dc73124629869104b20cec19e8c4b188e158616e8336800b069c65382bf08562074001821b0016090c25d800504b112ee29f853d0d1a1a4434984bb08e60f6c6a04005994e0afc215833b03ae074c002833d066a3412002cd151a2631941d78004848702640cc824f0a1613fc120824324de30fc63e8c870082019c64b8209066a16041a7802b020e05c2005c21b0a7e002c12180d1006207d440387cd0a7e14f464886910b32183431e8c970abe0ff42368471075e1afc6328c8e8abf14fc939400b8a7e002c06d927289771a4469d400b8436207400283af18ca02e401881f5100e1f3429f853d08e21a3412c80db00161664306863b0ed2352419d853d067a07fc3d786bf196631b468441ff8a7e4a1a005cd410d7e352a002c0b90a7e14f42364003994e0afc215824f034e08bc00287fd100a214c7e5820d0006002c0ff8c410a7e157c06d8c8d012a033402a806d197e3332136c617040107fe03a853f097614f425683df07c6108c35a84708017002c01f859f0c5e09b41d78c6503fd09b6620826d0abf14fc29e842308d909b629f8ce318a2185c3718201191a02248cf41ff80160ebc1c0837f08ee148c620826d0c2e07fc10080930122103c434875d110d09b66228ce707b6338a005c55f0c2e337a001c005009a10a42d58fdd07320ebc0058c65000500160fa80050341000e62085ab009a10a41cc85610c2e3f743fe88031f961fb4100800304da046c410400b875e31942b086170062002c15b81f498cb164c34985b923ee0682005c3af188200c40fa8803100e1fb4448800b0b26317e3498c578b721792620c53f047a09041218cc31902209e03691fa8017002c2b0cce7079a338a005c4810016046c65183cd1941157e29f8cdf047a1b8c1008c890112001c65f9261199509b602684291fba0e64240826d047a002a136cc4507aa339a005c201001603fa002c59d0b26167c2b0855f0b1600b40018005006200ec62f823d0402205c4138c411a1e327c69c82871a020c041364c4188520e64410809d1a8a48dc62b482198820f54651481d831a208440e8fb71f96068c0fa81a1000600c401d858b0abe164c2ce859918ba086c62f823d0401317e66f8c9b19e210a424591da98bb32946a0442b857e093c65381a7046e319c1168c6918ba1a348ee8c5f10423edc0fa842b0341317e29e825918f20cec19e87af18ca317c636c2f70315317662e81a1100a083429f853d18de11cc238841d075e0ff4636803f06fd31a6120824318c2498c62d4c5d8a7a164c2ce8c7118ea31e43a0877f0f5510ae2ce8c750b2631c42cf8c6d006200ec61e928b18b90afe65381a7097612f429e84bf095a33f469b87fd10a632d41098c690856318463c834d066e0b0415f829f19b61ec438087b299b71b0c637442b842614fc9378c5b00b6092c63992790d0e31c412f842b217d092e02d824b197d32d66538cfd1a6e1ff47e5853f196a336c67a8d310dc603446434cf58a7e1a1c3578d34996b329c69b87fd1f9614fc19a825f06960d340688cb519ea1b8c64b4cfd99ee0cd4655ccab069e33f26a4c0d1190934de0c681a303ea0684018803b0b2616742cc9289194a089c6368c3d18ba4a2c63a4ca598a632946a48d372517122c92152899a82089c638528781a2325a935c80d036d32fe2e081b68d4314fc3508686994f069c653926b066a32f2653c53d197e062c6534cbf994e32fc65e467f8d1a19fa65fc34f197d49ae086818324d54a163268588a507195c3d952818b7e06da93fc53f24e149f6176927b85e6062a938c62724e1)) (q (ReplayFast.packedGroup 6 0x4a7626784d518114a6e1d383e48133026405d529982a61d5c941435586aa285290fcfc9243d4a5e2d48710a0871fd4821529584ca0a82949c3ab08ad4a4629a8518a37746ec946528f81863d5a946ca3b0e2a3d5c0618a14a5170c841928afc840714fc1d18202a51321ac20552878a6a12528a5d14b03ed4a0e91388fd21c128969248a24a4ff06f493dc6470b1149e662a81a72297452c043412d82aa04b293ac51f23ea2872939d10321c21d7452051bb8a3e134c2a388931f4a1c5456791bb14113ba61428ee8a43b012c0d380baa3c725bc4b8802a987b30f4461501985ce051a4eec9dd17ee147c45f8b9693bb40644ee91e2a05f060c086902ea0fb16ac8ed49dd83061da41fe872d021a0c7492589dd2132417427391890f5611d490e8c2d181e343e1bb8f2886330c641b149dd863a0434925818305de050402085270ed20ff439687ab06d2093c83e89df13ba2e0c937901d185a23f426786e70bd612141bb8d0f181d41f6086814100ea02a429384d30a8e41f444f526f821a49ba913cd6d0bd6149c26786e7090a489c39d4f7386ee3dca937c4dd1a763df46898f7696831d547aa8b40a4c7114c22b83a308e948ce7c590e0a19b4334800522787fe1dba866c4d92199489603381c2a033406461b8a87244a060c171906718620ff418e905d09ce30547de837708ea396a912d0691715487e2a18494a03340648f15201832a0a7280cd20103060b8c192906707fa41742738fbd08ea48746169019181d487628f8acf178240645d2520183060c941fe810d207234de177924b028205540ab8d36a3f713ec8fbc0c302f947a631786df0f11478e53f8a3d23af147c45f51bf876a039a8ddc0c3205a13ec0be51739f9a0c9c8b94fbda3123ef41cb507382a60c4483951a18eaa438447e8901120a35b4466884f0ede1a7c3988342a33f1f4c34d51938a4e0c446559187a0e20d02779c0110026032a6b8c4df08be35c23ecc0c30fb205fa720ce410aa23bca874c8f9093a3e5a3f8c1530fe243a28bbc88b1181459e1f580c502f243de893843ca1df1fbc27d8f44a1d3054c82d50d19c6e154476b50bd89da464a47cc7150686416c42384fb11f11f563ea9054a16b038c3ef909b9f4a3e2c0be84fb220532ce29784d7196540862038ed0a0370664828809900553f760868d0e9f9b02d41938fbd822e05b27d1c157016205ca7ccc37108f6131a76fc6bf0d723b7a6a5cc6909ba43646864d49896642f26a3c4ab097205126a2c4b1230d350e0cd819705991dee29d85170ef605ca6a0c5a511a934ee0868c690a6a137468685af0732238c0bb8141051a05b269cc15702aa043417981411a6f010468b4d3582aa066c13a85851eed34c62738c69021e0f3c0a1473b88ee148c3e547358e6a126c39d48af8bc222ba695c7151a4f19c43c9903323d134660a991a09a2f058405d81a71a2b0a9c14e86d504e9344e094807b0285343e042909c9a1b043c7e34d09821a0bcc0a2483f862220fa682c11b02e120fe38a85230dce20fa681c4df08be1552680c6df19ef14bc67b4cfd8a4e1b9c1bb8fdb2036121267bc4d70236400267ac523239933c61ba8c9099db049487748af899a22ba62ac2ed18a9339e38f8f7a99bf164c0d04cdba3ae29ea667c1252239329e18f8ca68eef16bc3bb4ccd8a56487a103c09f040d332e29c90f6834706340d14c4b89ae312a624c18518913326271921c998f14b48744cc585c604ac9224839861220e482587f911fa31d2661c45508a60eac9004cbfa02a2264466869e840711e41014cbd9f4a1d5c6ac81530942221a65cc2a7053a1b543884cb586de14d4659c11b091d32be1f590f488771d7421d4cab8622478a653c79b194b1c043c14ca38dc625b2650c7a506d1327e29d8172993b02a40b64c9b821a3ef2634c53518d1324e1b783732135324626b85291fe9323e1b78c6899131d9c28c4c878a76046c3869176990b04340b64c838d06115a640c6710cf2256263ed22713bd31ee28e902c98f30dbc1b884e707c531d60a9882298e7129c0bd4c7184c20da2637c209045d31b622e8c6b86de0dcc8dd4c6989ba48ca633c4e91fd1318629a848e98bb13a423d83710e4a04ac2634c5b9f9a05ea62ac1a704b607da629c1a7053d23a623088e898a342d47d74c4b8a52123a3bbc48b073517d62fa91668ee31dc42768776989314bc92f4c47818a030c54a47c989a643422afc04d0b563f7227fc2ef2041000e07480031185087604c821c897b063c7d144bb8d9e1f22074c33b066a03a2256c51f159d03a6657833b0a7a49ec19d853d097e12b40c584bb01d2051a18cc1cf059d03a627f855f097a12fc0e781e9059e34ac0ed8c9d197a0a9c14e803b0daa09d42c980e91e820c6407d4c3f988a3d0227fcfeb09fe05a465744ff89fe0cec9378335190d157e6868cf7067a341227fc33b09fe0cd4635855f01b233da2afc33b0abe0cac69a8c3f1a4d31163eb8804988315dc33344ff8676142c25e853d09fe12b40b9816f06560a2c14c8cb90f5e1ec4301874c987f14f436187b0987b02c40154b358f0a4a0c3c44ac5818a31ea410cfcf04d5207e3098200903b19c459c46a18c2e091c8df42bf8a7e031459a41ff8c1a18f2001c81d057e0c9c00180a9034e096c176822d0d42207c0ff834f18f5207e06c8caa903b) (ReplayFast.packedGroup 6 0x52a2bec32503060da429d924b028205c46a380410a16145c88c82270f0d052e0c181410082021403c814b0aea15f40cb81950c1207ba0a5c3fd08ea055c0aa802b0ae615ec63e86091cbd026e016818307fa052c18e809b05de0da44538c2f04c234247de8c1308ea343a684c1831fb9229e016818305de043418e809b06d240bc19d88a713ba4aac36f81db054d229e18e802d0136060c1778c7081370c74016810d249640bc020807505de052c69a8c2f099e060c39687ab258a0a9c054852307fa3f740d38c1301760ddc04a809b114e30a496484af09863422964c4570d5a1142962cd35063a00b40a58c2f0dbe4b12963c09511654b16086924b0152148c26781831fba304c1bb848510f622047c5886d22064b0e27b840a9a6b00b4177872d1a6a1eaa94cc377174540ae09582ce9a6b00b418e814b03060ff4396826106c634d48158338a43b054c3ab9226a057043492580b103060d8c096921c9a6b2aec94c8af09167018c065414b805a060c0878535191e137463483fd11660ff40a5802c91671d44689831d1efa0bbc84c926f1a6a065492d414b830634ea078c10f18d2060c17c8141010a011c6a5402d805a03c48dd814b1166061c3d0902b09be0c941768d2b1056093c4fb85e120f227ba695c2ed04b60da2459c02d01e246ec0a5852f030e22cc6818d2b14e922ce01680f12376052c52f85e11166286a960c397072a150c02385a503ed052e0a58187258240ac3d084df07fa0c9495b826104b62b6472e837715e54b060a58261150d4aee1bb8a3882970bb40a544fd895213f295bd22d0729052e4158187150e1ea40a5482b830e0c943d08368861b20ac158419385361e220c8c19103260c32951c1a7054d48ae915829ea2e315bc2b88766a19b01340ba4c558a6a12547e492a522e10d6629a84951f9205b4952914286a714d418e811b2199052e18e836881e300b40a580f0858b1784459414b823614d426b814b06a6061c1fe866d0a7a11e48078c4b02da05c42d781770a2e4a3c1608c552231070626b900f21b2312a0a5c3fd0296046c0c39215069a0d643d484d7205632d429e853508f2403c625816d02e216bc16281772286145428b815502ae340c88c86fb0381345e08d816c8297046c0a583fd09ae061c8158535140a0c847d1816d1a2e05c2695c0c51a55345e0aa84d70a6a05dc68b528f879e238c1cc414b8236061c90a87a909ae40ac65a866d0a7a14d423c83fd201e312c2d782c5063a0d8c0b6817102ee450c28a851702ae446468183c1029503c608d80f0a517029410741ed837607b2208c195033208b2206c40d09d610428dacf8b220503c61768535005a0ff494580f11505432e38a928e81e31c34866402d805a4b0495b80f1219522ce12a9078904b3d4c87040f18dce1b7c17680f1063a4aec12d81a7053e08bc13281f9147222cc41290e09167054c3ab830c81e30bb429781870dbe22cc346876907fa1cb433492a30642096c7d180f106c5432e96086e7256e29da160c3cd219503c60838117034e0a7c0cd80f1058207b40f785a10cc615dc2c091b50c11418e2679062a393069c8e452c1805a4aac45952bf8d1a1eaa95cc0c304aa038a30fc5ab0c3e198a95bc11b0059408e26a9022870300fc2cf89f507014a863108662a50715dc33148b385da22ca906c621041d311e6b5920d1c7922ce08d91bb030e311c19091cb256e311c9508107022e149c8dd81870642472c87c862f0a5e3e8c396825b034e0d8c95c822f053e15bc2bb85830b0222cc160802b03da07bc03e8608a3971ea46f7c25f06d1311e08d9283254246ec29781870f52472c2ac831d06d21af43608def188e1cc478092bd8eda3cda623c0d1188e383a950c72d0ed2046c14d831d256646ec297818707fa4a847c292831f46096c95cc20f045d4a0e3aa8abd02a64a0a950c293063a46ec0c387a918e137be0688c471bdd390e36987668c5b031421e402d8c5a46ec0168e4305da061c18e816d054e0ff43b492a1256a069c95c92bb8dce27f295cc6351cd1390e8dd81870a5e18b495c82d1063a05c40a692a1256e390a95cc02d237618b42978187063a05c40a692a10eaa0a9c0d39283a5062bca95bc6e714f14ad61158668805b0bb401652b38ade15fc3884e439c421d5438a873711be489c53c4e21899e29e2016d1bb0a5e061c396862d0ed20c740b8815702aa0ff40b692a11f0a4acc3b4833b07fa1cb412d80bb005a012c65c829d0ae2162c13a82a9140218d472182d510621ffc7a08e20a567061c3968769063a0d8c297817102ae05541fe816d243b487465c8f9d053a07bc2b882c104e94ac665c92b1045d48960f7922503ed4ac62b78208a55f084c04c52978b5e013446a4f85a5464a5a316d1bb09ae403c62585af030e19b429a83fd063a05b40b881772286055c1e783cd18aa02ea0e0c363043e084c343829d0c5a066c0e082748297135c80786fb189616bc29e84790d0e0b0c14e8195042e2314316814b1f094286293841121421dba162c5af0cd24a8c33183210b0605b40b89173254e08ac8a1815506c60a741d3827505870b1416184c6a43f14d4148921ea55b095450a52ab8c6a4aa629390f9a46623b487c52a7844e19a2952c5a90b561252951c5710afe198a950d1bb030e1ea418e82ed18e14a7e536904914a9)))) (q (q (q (ReplayFast.packedGroup 6 0x1efe26a87be941b0cac0b6492780ea0502425c71521de0cfc24e90611095242e095808505ce3de2444c3331cb11fc62938fda8bb7043c2ecc12b203106ae01681ab2519128606190f6876f1c2c37c8588835733f486581510a5e0edc25087f10bb20b4c7c48a3d0e2a14bc1fe8a331472249c50e8889099e0cac22f81ab11ba231c34e87330d3e19bc36f862f2292465a2ecc71511a241c412b90e911f20d0c2ed85d90242048c42388491f16426c43591030f2602fc27684f70eb61d643478409081e0dac01c890b1119222638a8a331a02249a3f8c52f02a2432c67e83b7094241ec51944a187fa1fc444482d30e2a41548618f571202241425080bd01860314466884f1e26095c1a0830f1ec2148c5068f4514213d8652b8a2714da06ac7f28f649e27430c2508a5b14f229c42918f4483570e8c22f84df05a214f42eb873123523d8438581ab0a1e0b0c78948899f121f523f8d07b0e2a431c7ab43b7a1960edc3f88a3d04ae178483c8a088fe30edc67e81510fe2118c44447f18f3a1fc2444ca39122e244c51b87151f251fc61d783fd14720ddc19592b71e510ede26a8cfd2196054c8b387f120aa430c47e88ff1202128425285eb10c623348d08a7904ae178434f83b707fe100c44451a189aa148c1bb84850e620eda3f8c4d50fe229e438a905521861f541bb8f57226f23fc25280db226d1fc612b85e10fe1459e1d78cfd02a20ff43ce916706564adc8d083351e1546861bb90b514d9459e3ce914788c60cd478a50f7818a2842493ca3d124e28da863c0c3141942d638a9146a0e3234450b50238f3a118c4674f938a46133c23b83eb07420ddc561887310ea21ac2f584a9081647340908123015a02ac3e14f618746117c26f91a907ba16bc96b87889e8b1c540a9875d1eae440c05e88fd1ec20fa43e54d2786561e1a680c7151f16426c96a879299fb445c0a84cf189be117c2a94927818a349a0a8c1510e2a29047ab80c31435249627784ed02fa3d4c881491f8e2a415486088ff093a4182468c25101860d0c84d884690df43dc0bf47bf890a22042f5886511be431a0a8d0cb10de054437390e1120a213c4688341062228e21b6cf930e6d054643790cb06da247c492892702a229b21b6c36d10de432c29387bf1472245c4898151899e0542437cd0110dd247e06283eb21c2240448188770ff210f4252817e91ef0c447ed88cba0e20cfa464c62b07f521be4648527219621bc87c863514792326464836d09be32d4865886f11960b4416988f6923b094407148f799ee1bec26f811b0e1e44e423c8915143a459c4f948cb90de28dc1f580c50e2a438447f8901114221dc39b8499087921be293886e919334041b6845f119e1cb446487ac8f7f054c7ed88ed1f4a1efc65e48c986da11e4865852710de43e4317852f1a064b4c4f9486f862241323dfc3e925a205f21b6d0cb06da47943df8a57123a247c0a8c6e70a4e1c543aa90f9209a438447e88ff0bd6489c4509063090a053c0a88737007a03ec203833d0fce42d43dbc0c10f6d1efe3df886f0dce29b4561887712024382437d1e50a4e21bc87047d984a20b4c09287d890df23f448085eb10ee2b0c94f47bfa3ca149c43787bf0dce29e412b863523411efe29387bf119229e2437c46311961b9c8f2886f147123461288a129197479429383fd25521c54870904d11fa23fc48085eb11421f8c39b873305a20cf44658407237d232e24289fd04ba4b0476848c986ee4bb2437d07319fa284a433c863076d05e606283eb0a4e054c3ab817d02f21fcc25087ca86db149c865836d21c223f46b68cf70dbe3f6c519436da1960db468087bf84ae18d42f0869f119622844688867119235b443588c71f4a149c3b7902309f642f406b817c86db0db451e8d010f7e18bc1b685270a5e0ff44f9904d061e32cc08d85430382097411b47bf9a024aa21b6c5270eae0c4426a871520aa41347a290c311fe1b7c39884a510c633c20c8d0730eae0c440a985270eea23b447a88f71f4a20d465e886f109e05ec0be819106160db41f683ef0682048409180d90402103440b837b0f7d4bb68708fab09094bae07c817495870fac56150cb9462432c50552e98e2a3d5a15dc2bb098d4b9e26b900ea5cb128c7c3528989de1f8694487e099e333c41db51e78f3a479a971c7df01c94b8670692df9c0a15446ed52dd834e230a0e0c4d702ee070296dc25711f14b662919048a353117c1d184df235235c296bc5ab0b420f7296ac0bd0cde3d9293fcfa701c5459e0d3860504ba4b4c93f81ee82f30fac062916702f2127c3e587f2a5a711ac193852f0a7a069c12e8605046e08bc363820902b61892968c0bd1ec1017602e814f02a21f0e3e187ed01f54b3e16892cd834e0a72965c71705a61cda962c3eb0e754aae08d870e8137141404d5283854e16a465c4e5f8dce1dca69bc51502e91c3e3878fc69a6b09443ec4d098e1219743c448898eba222482a4c898d124a2c641c1570a31026e28b8174805b0ff401681830136417c086831d1a6e3eea470c1c30752174c22b48a78ada4a0a2bec5850b020dcc644434d8b96182218cc1570a2204ac6a18f9911c2040a0a5c57b06e216041b98c82813700b40c183fd01360c940869039249634e41fe810d05de15f43cf818320720c94925902f1a8a1cb40958319069a) (ReplayFast.packedGroup 6 0x2d9e87089030ff215045bc8b670cda118c00a8a3514c22df60a9918096f3150419d872d0f5a48545b3c19114c52cee06280d11bbd26ee2cf8f4093733d0c1fd48df8a56237a4d8c52520c523961c28c6891bf497c4328554915b19b490a886588d21eb239ac6e70a4a0e8426a88650e6a0b440a2814901f201d483188ad0779219629284d511be23942f5886520c6420407c80750285262e2928fda92f30b4c6c6497584ae03147fc491f84a24592468c11f212920b622d855485631c5c09282b1105a3fcc3fc88d091cf4b2c46e88e71f4a3fcc468d0051e91220629c80b902e5212e32c80b9086520fe42288068fa71a743e984408fab031426a8717024a48140bf47c3893a44920d5cfcf040100b626982d3238900560d587c31fda06ac00a87c3030a0ff40c8802d1a76138c087818507fa31a42978555201e16bc94781430252050436f837506de44e43a89133051a3ddc0b68977135626c405487570c6a42823e1c015035606141fe810d20be212c016883f032206ac00a81850a5e2e4c0a9905f16be049438b84e30aaa312439687c317a613543d6846317ce0314387d205030106460d5801509c614bc0c2855507fa04340c88c69222e403c69d8c8f0ea234c438783cf2272344c08f81270282406c168921f22660a340a681571eee05b405d85830cc608bc127905a832306ac00a818520be04341fe884b035600540c2852f20be20fc2718555005a1f54468888105a62e045b38b530c6a0642440c02d035600540c284e30a5e155441f905f0faa23440d58015030a14bc82f810d107e138c12b8881232646544c5898f22e62ae2468c91f05a62dfc23188d0923f247c6188b7f1b1a2f0248fc46306662344479c2f30f9d23465c08b7702f22d4a440cc0d170213542f087171f2921b61d0886e90cf0b443f7483f83560054271852f030a1554624802d07fa1cb441f810d20be1f54433871508c61e744368979171a2e444ba8f9290db054c3ae878f11fa487439d83eb17d920fe00a81ab20be00b40c2852f06660434271855518920ff4396883f05a2051408f88670a461e7435f86c305a60b4438a8e511fee4304398904d16b520fe00a81ab20be00b4199883f1891219e3d6884b865640d469c816c907f0bcc72047d5835600543e1c1851fb91efe1bb830c87270bcc951430d899e148c2424015861a00540d5883f07261b7c81f929d0f7e1f0c169873116aa2df41bb88668f870054186883f0f7e06ac1c986df207e4a7478987c30dc633f41bb8b7c8f870c340d583930dbe40fc41f87bf177e0bcc3ea47bf97461b8c5b44393907e1c54186801503560ff43e1839305a20b4c4798b55023e43021c9c3fd03560054186883f0f86352c63483932286150c789884b0f7e247c1278257061e05345aa8abb178e405c8ee8bca8f874a7444086e30f8621b45be4881a53a2e8c4368bbe907f1c5418681ab07fa04ac46882d111e6220441f88d107fa06ac186812b05a223cc4dc87310dbe4a74373837710ce2f2c0868d7690cf1c5482a90c111fe1294433483f87fa06ac186812b11a20b4447989b90dbe00545d18c09107e0434609832b054e069c56b48f3821e23ca4dcc715061a4a743e1886d11032efc7ab80c3167521b638a852306ee121443d888110da3e947c5909b10ca035c3c783b909f612940bd47c3a53a1c544dc8ba31376302482a8f572182148c47e80c1017e04842f5848523aa0df43e148d1861a00540d588d116f21b7c81f82df176e2cec3eac015061a06ac36f903f021a4a7446886e706ee1f5467e8bcb1aef2aec19592a299fb1c5482a8f57226e43023eac7d516252ede4688b2696f31c5418681ab07fa247c5d184d50e6e33f446f8bbf0bd64b62436c87b11023e2c43692c30f1d1efe00a871503560ff4425830f0f7e4a7439b88dd11be22847c585eb20861e3c5be8b6909da41223dfcc691a9614d408790cc86db36d46bb80d71bd90c3600a81ab06da1b7c3df8715176e06ac00a810d1e262de455d832706192de612b84e71eae1b8c0628b831e8a2de2186cb55024a0c347b0c2f325293c4e3ea88f9024a2d521b6c01503561efc1b68bb785a20b4c5aa80852186043408f8f7886db139c789891f06da127424c825710de2f1c5db8f45810a471a1b6c71511f212741b64f138e2a139c7a28737010a471c78947bf8f7e06aa437c0c507d621ba7a2c7150e6e0db4450825720862e0a789c8a111ba410c84d80c516f1343609080fa987b085c04c40158356343400a853b005a2e5419586e316c204344d489a7025604b416f8f79010201ec61e8fae9a1b00b45ca8bd5035600547f68bef06ee148c195810d09aa1d7488188fd0bd6121436f82f325ba0a9a680c0c3213500560168bfb002a2d8480e89030ff2340200ac1ab002a1efe086890a802b00b45fd852703560ff45ea84d50f7e2d8400a8bef06ee1b9c242887b1f4a34066678b20802b2d8438b8bd509aa31a426e8d0d1a96150c36f86fb002a2e547ff8d010fea0b448304d018eae3ffc13a87f324b635b48ae48f38a6a13746a5887f91c6051a3dfc02d03562f5426a8bfb0a4e0ff467e8bef06ee1b9c24287bf10fe17844798bf7172a00b45fd8bef0dce06ac16f810d0a4e1cb43ab87730ede230c187862f034e09749584cfd8a6a13740878d4b11c61762508c5ab0729)) (q (ReplayFast.packedGroup 6 0x239c158830f0dbe09940c5810d2119122649381bd0a82062c7f6810d065614e426987bb09661b7c244854a8f7719542698aa91e9a224c2448f8b0dbe440c3a987888913224c24480c12135122638a868d1126225444b8fa51f16340484d85eb1142440c3c980bd018a02fc39984fb09da1d6c33785b90cf605ec4608121201e2ddc4b38969090a122401e87ba96bf41a40de89270a82062c7f68b5f0a3a2b3c5a549278e2a15040de818b021a134c82d8b9b124e0b4c01688e705620c3c7b0492796b6249c7ab4b9b96ca2e6c8538ffe9ec31b7c7b0508d85e60a82258c33d01cd06f62a0818323761c540de8a351eae030c50741bd837a12c484650959e9a28e2512ca090572284a0ded08d037a1e7c834818309a624444878a1d20c2054c512508d8306134c939906f92063fcc2a5505b8e2a409e269906aa0371c343c1500f87e246aa801c53f20dd1d0e06288711f4a13ec27b915e896314ec0de83250f3e19543c1874320b602e40c1833b0962413a0dec18309a606f450b89258186340444989250a8d19261f88459204d0d4e0629154849b09540618673049906f60c184d3037a41a41a9871524ea288a1a9c4d30306152c4498f8b24e606f41a9818309a6152c4498f8b0c910d4e3868352837b060c26981bd0a96224c7c5906920aa28720dec18309a6152c4498f8b24e606f43868648837b134c2a588931f16060c0de8649a00614743245003a0aa28e2324c4d30a96224c7c5900e871f14e41c744b38a721984846919089631c340de438f8a2a056c21a41bd8a72046c24a838f200612cc25882db063a0a840cd81bd059e0d3c80d87830a2e10a40ba41bd86de14e432481bd212119261b781bd0c91215642a88aa825b041c096435385b60d4a840c3212391418e1f8845920c610cc3379104a0f314e405c865f046e16cc21a4bb7976e05d2838c15323ed418e1f88459232d2c160bf80c316093f3e1f8853b0cc202e43c38783086611647e750618a7619541f8845d1eba14c421981690e8648b4848505b8a2610cc2338fcf8a2e144c7e78174a0a3147c2a288931f4a21c41f59035818a457a813c539070a1bb40b1842ea03314e480c501b865640c280cc48509120dd407c8d379a6e10ba62ac32b0e1a046c81887830a2e3152807c4d30e2a1e4c8fa8673141125e61798978a01312e40949026a00b0ea42634ff985be04340a04ff78b5623527fac07507793fae2cc81a09fcb0ddc53b4fcf886a1dde02787769f5706ec0394f95802a27e27c9c89b06813e1e4228810891f123c86c90009ecb0e8491e889310e23e1a324d11f0c921e227a2d2bb1469237646e84ed23693c4e0868a0c9c8348c434e4a53802a294a6f6cb0d04a62e926c6cff71c8d35de91688d49a730cb47d1435982361c341958359190d34c603a80f9028133f61d083b899bf16ac2d48ff48fa719d43e94cbd8b561992604c10d063a492a5f6c8ff11421cca5f3d0e11f5626c25dbc5390a2a42ec7bb4b098a2a05ca46fc5830cc91fd61d090d4884f01bc21347cf8b121bec88f419180c600aa0a8d0fb20a101763fa85411612017419d872d0666054417988df0f9e06425bac125145d2c260a8905f0fe9237e27188de82a301745208b090fea017449989350e2a0cec7ab9055017a24144278341061e281429781511f9a3e8c53586e1020e00ac0628a7507563d8a584c05d16111fd619d872d0fe906460c88b7496f345ec2174b0984a2286a4bfccdf034a42fa4bcc07f022205024b2c41f2311249e0618b0891ef211c81b48d1866a3962456c0c51671219e93f817c80bb0cec396805d0feb1ebc7f58e588fdf14943738fda835725e40d540e584a203920d5c4d32166227c42788951ada224c41a8fa50a42054c18881aa8dc302e4193816c822b0c9c500405d8a8222b427190e111fa17ac08a82b30fde1494370906300ba03e44098bb68fdf138c869905f0a8211ac00a8d3b0e6b2dbc3718bac822b22b42718541022a133c02e905f0dc22edc5ab90a50a5604345a685550bc2116c5a883a1018a1cd408f90af05e6249c87846e18dce14947ed88f711da23d41688fa5110635644689062822b22b4271905f0dc214ac2aa845b0fde054c1888979022a2de45bf411592f222b4271852b0aaa429408a9003191e312c36f83750722107c0b6816f051a055c0aa8145232a047c7bb91e31ab225948b087f48fdf1b8445684e30a56155422d90a520be1fbc5d08bb50faa2d4a3f7c6e1115a138c295855520be04546478c4b0722107c43382d3024a05b40b7830f029a1fba433c4e312be465482846e1915a138c86988ad20be15043708153062225e4433801516dd219e2718529022a312c80085af251e050c0a0811f10cd1b862a086e10a8222b42718529022a323c62590010b5e4a3c0a0828d1a760e3400a897f24dd2ede0c88b4e8dc306445d641ab8eae3f6c65e8d59061605f41a083090eea1b843088121011e08ec0d5826a96f325d45bb4b6784ae0d02159c52b08d2155202ec6e70a4a133c23b871705a604949659009228a23741b5803d1f4a20a44428f4902fe0acc02e481385be204a456d0e111fa35b42f58541115a14943739063209a3f6c07c830f02da27cc00a80b9146922b68708905109e23f482587550e2a0cec3968b67115a28e40a983111eae0c2c1a0823b1425) (ReplayFast.packedGroup 6 0x1d544c48b16837b06f4324845d07e215040c58539085a0d5c1ad81691dba47e46e3842f1b2203641c8808700c6381a216c00f037a19245b68541031610b429f84790a72145c2be845d05b604b408d892702ea02cc05b802b0756444c72187670db60a82216c42d08f20fc422e85310a72400c0ac815b085e10cc1b7864505b6249c3e74b6d947e054c7fe8fa5112648f45b69017182d3ff67ff8a2c837b003c7fe81bd11263e945be8a3e9ffb2eec2b08c2a9feb19c45e74b37818a030c59b4bd38fbe224c4638f4d247a2fc458f8bd304aa4ae405490629a033e948fd8988980f239460344eb818a34042a584ef09d612640be91270c593f3e0878fde97b33d3491e8bf311ca2f627b4c65908693d9e9218047073616bc3a64f6182fa05fc27d8f689a0334042a44f47a08a3fea70cc65908ce10ca680c30d112531ce301874e979f3d344498b319f4a3e2c3c8879309f631ca4cbcf8b1ff92656423884d200e3e2c7f991d91ed12636174874c93133e2c7d28f69223917de00787690eaa06f44498f8b0bed25a61b9836f0869259e3aa8774924b366c06e8de892171e443c984fb094e128c8d648d98eaa491c3f38903093a1fae7f990b28fcf491c48180c921d91f1e1d484508e870fc494946ef8a42147461945f794323f4c542437b8042009c1b880cb08a10de62fb8748861b21c47d280c5056b05fc0be84a5215906f62a485211511048e3d282f106c900b60428924801f1f9c195853b001e00b43f5810d12163fb415a84d30a3e151c44b8863114222542f5886b11263e2c7d287690e2a2b3c84d91030f2613ec27b87590eb605ec252812302420c347c591030ea613dc0de83771a022c32186c51f09a62e844c68989017e0c341bd83790f8e223446c85b90dde1cca186c3b901ae102a15ac2b50a3a3d3456788931a022c3a15ac4d3175a41bc82a41bd861a47a4204402d92d21f9c3b4800f037a134c8988fed12ce147c2a388931f162dbc0de800f12d244c43f3899709ce1da47f6896709a6147c2a388931f4a0434199832b0a761cb42a0802d0f661e1c7f38f151a6618bc37c847107460ad40ba814d0a2a05ec0be811f017a42a422b85cf0e550ad60548742805b134c3b48fed12ce147c2a3802d11263e2c4ca8fa5021a0cac29d82b502ea053428a817d249202f4880905516a10ad605482b4932f134c3b48fed12ce147c2a3802d11263e2c4ca8333065614ec3968541132e0ddc7b986df16622dbe3a9910296631e143c487b314221ae47844997a0aa2d324cad05516a5259e4ca851d1e9a00b45678b4e923b030c48e474389a6147c2a3889510d6224c7c590bd22050df617980850c0a249215ac4d30a3e151c44b88a1112a21ac4498f8b1f4a1c548818793213613ec27b87430eb21d6c85e866f017a030405f817b1e8e18bc2cb83d102420dac1be878912ce223436f85b90e6500b6269812505a600b469a82b4932b41a45b745f9809a439a2f7c5f90bdd260e1bb90c4924b139c8f9814691cf035c6c147e7801e416c3f3885b89a624923f3cb310a3e2b3c58c47d18a3e439483845ef8bde162239bc2d30685177e0948146806b198411a400f979e1cdc3f58035037a1f9c39685410f661c54269810d001e1b7c4c18fe6801f0ff4269854b0e2a134c4498895112e3e947c5909b0bd6228488190550f261ccc27d87590eb616e40bd81230242239c2f085df178226544cb87d110b6230405f803d001d1f9e5e787370fd600d432a87150a72134c19587e70dbe1e244c1c75320de1e3a2d9c5b312160e6a3f3c10d09a6152c38a83fd09a6224c44a88971f4a3e2c84d85eb1142440c82a8793017a1ccc27d87590eb619bc80785b902f6048447385df1c32216c460836b007a03ec3f3856b018a260a70cc0c51769239e70c885b118200f42c888e69c33242c5d04bcf8fd600d47b084d30e2a41ac2a588931f4a3e2c88184fb02f612943c9866f213602f482a889710c6043416f8bcf1ece38641f884571fea45aa5e7cf8b20aa3d9c2f08bce9ecf3e2c84d9055017a38647b38ba89ec3134c38a906b0a961c544498f8b213641543c980bd0cde403c70cc0c517791cde3f58fed0fd600d46348375207e1b7c08784dd0256134c70c854b09a61c5444988971f4a3e2c450886322061cdc27d82d102f6051c252807507713866269871520d623948428f8b20aa2ea25edc32d1f9d2e6e634838517b517462e886848d2f178434b4b7780f217625afc38f02e925a6269854b12d22aa64498f8b20a925a60de88931a022c2a493c19b240120a619391908e730fc422942b58e2e049444988971f4a20a44508fff02fe0ad439c831700b616fc9358840806b41a401a47eb837a44c23ddc4310866122c8a442b1864e1c3425940358a8206f40c5810d0f7600d419584d30966464436f86f9029a055413a854b1126225c7d288a102f64b3c3e14035821a0ac40de84d30e5a15042a588931f4a1fac0a6815b0069239e1bf80fb10b31fb442c48c18a3a121201ac3fd0f6600d23f5c4d3155a152c44f87e50656043429c817501524ae454547bb837a0ac42a0818b021a0ff4269872d0f6a152c4498fa50f7602e41939191029a00d6199817d02f636f470c80bf024200d407d87eb015d1eee269871520d62ac2244c25715590ac60de84d30a822d7c24482d3005a))) (q (q (ReplayFast.packedGroup 6 0x3122278c2c9153a2a6c45784f111850b26297893b05922a2c54d84f111860b4c4bc8939152125e612b8cdb152e133c2f08f969277138c845852f130a155a164ca9b10522a7427882c9118520a62718829153613c446188af0a5624ea457cd7b12f22a7a414c7250f4645f2164d1c315220cec09584e305ce051407c814900ea433454d826304ae336c54b88af05922a4c4148a9ea19b138c845805c98e312fc63850cb821a40bc0ed829c97db1c545f69054a1934af479d50c79e0e1cc478050c593ea0dfa861c67d232d1b3e1d080c52359124e16c84930d9d06960d28f40a183430474885971d1943062cf85991e4d42f6120867aa17719e4063910f0f1942de338875521ba231c636c8711f1631b2416c52b10591fae3f588f4a15f1ea46cc48398eba054c41c4bbd8cae1e5c5de50ad85c204349664f8f830630247eb8fcd01623e3a41dc75710761dca7f4c4e321a53f5e086899585ee3f5a43ec847132a226c7c5849b10f93dd6270874b8f323fa22e4c7850e921d2c2e4909091bb04a403d8f749003134c38a85e1100223743994b7788ce1dda46ccb7711b1429e38285a10e913fc67f88348a0034a9424a9001085213648a150a18b4a0e6a2adc4e30ab538a61808e288497092c7a0509b9c7a377c06c8da6a11b16647a087fd1f96184c1a450858d2207fa837c6d10db20a92367c6cf04d5419e2ce803b1e812066408881920c706dc0038200a0c33c4472a85511e45407e092817ea037137c2a944ff898612bc27f440b90d617ac205500f883e05b247bcd0111ed401e07780faa00735fc1da8efc9ffb16bc8a14fc587ee115a79ec6930d2a3cf27d9c40724ad3d8611787890eca083a7a4cf4b1dbf4884071480189a6178480a88010e65344e76e86931e5d102e1bb8b6d216e102a0c0c153024a0602425c53907e211744254cf5813e083a49cc8c30d1a340c49c4cdb8d1a1cb490a8cdb0f5a13c44f7493984c624e266dcfed13dd32f655484d30a9532964388f8b087d0b8e0c182e320cd0e4663484dd021e060c29a831d1a760bbc604817107220514638c51702aa40221bcc7230e421624379837898db4b943c64c5189c214bc2a94c07889e114c1d580ca97eb13a43a54bd980b608fc0db40fda19203f25e9c09b0f0d2ef61948ca4887f110421f84a32235034e069878f11fe240c25487f909ea0602069c4fb09e6034c0c044a582fe05f425284a709f213ec89e8442977314bc0c38556805f00bc2c6840717370ed41bf4a2585f631c2414c53709c60acc2aa845b10522a6a4c2c7a900ba230a4bcc33b0ed22a4c54d866904c618d412b8e3692772a6c19d855504c6116c49cc25710532a5434386711c7106ae4f7800f035620a48348a8a83572a344f788c303562a7c0a9893b127226144498fa51e922a2c16f800f207204344bc814100f23dda4c2c4d30a8e48f47a6851f15222a5c4728a9290531c541719067152e133c4148a990a3a47d45464961959e2a32414c4f118921ea454d44f189e2313454e44f199922a7c3aa84e30e2a258454b866d1052429422d8a91152a17843389123074223fc89f84f1144920a62a0882892c3332454f85250dce0b2426780f9198a2a2c38a901d21f223fc31a88a115261ccc85285e1152120a600a8a92837b003c2758b9b037a2ee40c18539247a3d345de835b0dc625844148fcf17a61e5c4c24bbd971a23945c94bb983062f624c2cc6d20c125864b0812b0e4a26125cdc89306b606f40c18c0711252e4629c8661065a1e225bbc35b112526161758d4290533d342a4923d0a422e6c5fa44eb837a0c342758f4d11b22ed4472923d173d13ae449835b113e1f944278893037a060c18684eb09d214e45c88987130a41145a882eb10522ef465e8bb904ae0d04187810d0256051c5bb807500fe314265ec985130e13a43a34c259f163e947b04829837a192455b814d021a20a2603cd01161513ae0078cdb09d6003c0de8cdb02a61d747e28fc30a3a224c612923d180d13ae65e84ea99b72eec186c30d09d7224c2754cbd9f4a2df2655c6c31dbd230626591d28c3f132c4604417882e187a5b6c4cd19e92b1e2738d128c5718ac9454a2589aa46624c4c4d51f65193e29d864e8c93148456346458a4e32aa1abccbd085d06f60de83570c8a13942a0818b0dc62b3c1ad85210a3a224c275864914fa289c3cd8fe88c9319241c2865114e919161ab81bd0a82062c3718acf06b6148428e8893247a295c5108a5f085b136c322435786ae06f421689891472242c7a649898c920e143288a3d146e2904062852122a63fea216c42d1217224c6808a088f6f02fc3db46458f361bfc80f435786ae224c32288d98a96127424d90c08c8b0d5c4498f4d037a15040c5842d0c8a28e21abc35b06ad1f3e0688e0686af15040c581bd0f4a0d5c3e78c6d122a41823e7c7cf14821d544c48a2486af0d5c32a8ca68f9f12440de464589b61e942338601070a0f7426082fb0e9d10b691e8a3286af28dc52088d9141106f62a081bd06ae224c7a68cdb0a9506f600781bd06ae224c91e8a5d0c9228fc21687fb120a29cc54285f7818a19c4485442d96fa29ca1abc35706b7054c7c58fa50eba208a1abc00f147d06f62a0818b037a0c9432a879f203506f60de800f0bee2a220dec00f037a1bbc1ab88931e9a29ea1abcacf17a2) (ReplayFast.packedGroup 6 0x3c4557843f002a2a9c22d8aa48e2f14b42718555211633244618d7b0f4e1c5c3718abe8e2f04942a084d50e2e1cdc56a845b15d60e8406280d28e6f1c5c169825720523e4439b48f9831235ec3678a0313e242a450287a10f3a230c47c8a00940b15046bd8a03002a27e438b87a709aa14b42ac845b13f627cc9028ffe8ec70e8433892032215105628c841522311be637c87628d9f1b3c0c448a586ee3b4a367ca050d9e1e7462484f114051b3e502854105921b3c66481851012098c57f90e915b11b3e2a082c9140628043cc8c4d114a1b3a502c7150a820b24502879d20be28047bd89030ff241c44f94a058a820b24624871501863d5c4f946cf8d1a098c19a8ece89e31c941748ae085cf1c9430182e90e9d062650282e703122a7c57e42e79582062457e82e7095a2b92173caf705ce239456e42e783122bf491e88931f4a0b9c17191bd15610b9e81f86df112e22840c48afd09a2230c17384f109222c0a278d03f0dbe043c0c48afd2596003c8328ab085cf0b9c17f8b0285cf062457e84d125960b9c5584189831213c40c28f550f8506267198ae50a5606247aa8b0109c6155422d8aef0ce21e9c82f8ac11562054c09286ce9eab138c1598ae51c6713c45818c738a8200525dcc4e30f522ee254fcf4d153e224a278c4f1030a2812570c4e10f4631ca54fcd01153d2b6e1ad909289e331344618adb09e22c0256dc33b09c21a3412b90d30a5e155c5808a9f10522b6606186731c652b4e57e8aab0eaa049438f8f5491f3095c16988f88f4f1e9c7ee8ad295ab2bfc00a8ae095a743c456d87a70e2a3154271854121f62b64159908b08c62b4c56e90bb15a943ee3d38c5521e22b6c2a0801521f62b4a878c7a7189231543d18ad921e243ee22d8ad5087f19c421f80c5094943c662688c30f4e31243d18ad904ae35ec56e8ad30cd218d413190d08f4f1e9c4fb50ef84a20b223d3d0f10f4e42944fc88c30a5e340c4fd825721de42dc50250ef93f215046bd90eea1ef415c3c847a7a1e244e42978d030a822bac46182c904c61e9c06382511c6543c687889f6a1771d541f590bb059143c6852854113f23134877c01514053d567aa82c88e1f031438750d5a1aa43cc0a050e984aa2bfa872c3db08e90df61be8ad68bdb1c8c2f6874e993b03e464e4b9b80662e6a871c10d063a249a86ac04f072d433e2309196a15304944f842a39c861d9c36d82a2a13b301c06842c1883e0b02820c5a5228540c62df85e524da3ea27f4c88f0cf53f2636187b49c67374471c909d1c650c4e01e831291a7214c4694859890621627d3c04d07323f2446a400d8d6e00327a1c047127d391673387311c89216642c81009dbf0ebc0434e5b8cd2199c29d87651e8512ee241803d01de12ea63acd4b072d31560c28fe8887f1fec48287f710ee0314338843e971747dc7a98fd2971323f43f9875d18e90ad643987f305692e0e42e81a296ff0d6c188909296f734043ef919a96e7043c26e8146829313a40a4470f824a1c7c3874441874211025b5c67921c5052617f814896c709441a04b578e2a3dea3b1c763223d2c1e29d870d02361254195903118aa1e0c214809a892704842494aad80fe051a515c707208125c613a82a292df3b7c2a4483ba3ee3e9c48e44898e020cac3c18fe7214e46743a440f189122dfc51580f11fda2e2a244cb7b0a8203c45c584890e022e2451581851e2600545b980b91559122651580f1171615040c28fe9101204347898b8922f2108c00a8b728663046c7e340f196ae054c19880f116c60c445158185021a2e0c290889b067e0d041688489064e069c14e82a704ca1b7c41d433181e22d8c1888aad064e0cc472347c38f5a3122078c0f114550e4627290a881e30e445b990e501e22dfc1c88b7312de2dac1bb854108ea060c72d87c31f7925be08684e703062b1c3e1816d155a02c405a91e3024e0bbc0a247c386422ab2078c0f1072325bc4b887c307222c1c5c1439191ca14f41c84b078f8623945b58b5709a2152c4498fa5160d1f0e5bf87c3171633245bdcb831e9a224c7d290d48f872dfc0c190e917121b9c26790cf17063fa4852845b16d62dec1d080c50f862f9e07c8be68f871c545ab905511fe034c450811f0f860b4492250cf96fe43a45c484cf0dce060c4b789711812433c05b80f9205e0c74876c07922e943a60c1896f12e2302418e8fd7021a02dc0949174a1cf35240a450e59706313400a8b88a1ab2d5c583d071160d1e5633c875d0f29433629b866122dd42762258686a0c714e4584843497a714ec5e942c78336065c1634b9b8b222e6a826c5c10c2e091c8314dc3a09a3a4410f8dc2a09b089c1108da88693214c7e58fa90ac60d227e0cfc11c01402638a87929f8335541da8dfc9f2f3ad41da8d729d9b003c00a4ecb8a4a1b9c8264995824e04144ca4ec98e020bd44a04d8f85a6363a6d0c311157d34ee0c28d3a8fa7031c3e94cdb80ba252254ccbe1002a2ff24c2c10d213925e66d080d71ab924ee7648ecd0d1e3b2a49ccfc1015d174626386250ba11116093900887f7189422283fa90531b0c13147a78ce619e457542c995320b240c289ee85930b244f744f18a5e3e0a164c2c9153a20a427184f1056614ac54d85550aae116c3d38687152a230c131867104ae0cdc76644f185922a7427888af8f46)) (q (ReplayFast.packedGroup 6 0x228448689550dce14943b7862f1306133c39989530bae1efc8d48950921b2b8448647bf8dce1efa4acc1a72449052e0a58021804e0084065494f92b226b412a894e92b3095c1288958914702542259260862b16342dc8315114617924c9c6b123d506ae0d582c8923300fc48c4987813e22ca483c187120d12ee2cd84ba92e71e94512449f8a3e127a4b6c02712e523262cf896c87ef0fdc86143138b360c4a27fc18309fd0dee1b9837a80bb1da402e414b82960352052c0a51191260e64980d49303096c93c43198a160c624bac62719111eee29987ba8b67133c4c1405180a216ca2bec47b0af925ce0128ab286f70dec06a42b182360ac2259c32d096525c629691e6838314a40e0496d807e0e0a3c6c78d12c740cc220492f83de04f40f8492982a614841888f929233167c86248758b323d023c8c23b011e207a3a5c74112e11a2e2cc9258875b0ebc1d642b3925e279a074cf2f1e621a3c79940d581d2035449482b3061a264a159c91909c6150400a818513020acc21f89988d03312c1498c90887721d447f876286cf19e43c94249887626da06ac0d512c60d9c4948581004e15ec01082490d161e8c4d686810ce2033406292de8d17092406a89631892246a124c367189a258a06ac36712c60354074824909c21d2c4ce42498eaa258c1b380d515ba047c49480c50fce05fc3fd890521be1e44251886f19022bac4a940d581d2252c49480c9067600842bd802701aa24a42c0868b066e09224b1c96301d2264a4b5cca51ff5258e186892881bf227c3f280de929313941f1412384be048a4a1c89324792446064817c8c5b3e2c80e436781d2266a124c6791bf103a631680e9125209241b3893106de33244f18c6912210d9e31680e906ce278c124892912620dbc63489d91e9a227c604902f0fca02a403a8a8e86cf18b412480e9125211ec29e852f12862ee44f4857d029a03141b3817c928718b40748930925f1b9c4ea490993ae1b9c4f5443b8dce270a124c62d01d224244f18929049210ec488c9d91e9a224c7c5875d248e256a484c0e9125209244989241087e27a224ac015138d0d4e08d853306de1c3424a4249849203a44948353216a27a21a9c0e912520d4c4e083a112d619c44808877234d0d4e49490551202240c43b87f906a509264848911125203a4497879d0492250c4e5817913d9250e2a0801500ba061449142498a5e11ec29e857d06de0dcc2348249085e056c66d492f8a5e14f41b7837308f624bc4c38469085e36640ad857c925f03a4624854112460054498491181d224444e089bd09a641544818ff3241e26d4124894292232444497892901d21344907889310e232bc4a480c712b525262688aa9241d24be48880e9125e32f44e5492f922209240748cbd129124ae08d9286922324444e38249128d2446074801513c5242607489af0c5b42d4494443b89b232d2178c4d71969092629c836f06e602e47b4418189ca0bec55140e9830203a41788249126a248c6538661121106062b0818081d30924074891a85e30924074891b030224a4124851f07d610ec49782f10f4a250412489290eba1c1c495449f89963dca0c0c181049224b224bce471c5238fa1b3c0c50eba2442124c497063a125c1248367021a060c17e80290b0a0aa413a814103c60a721b3c49703060bf4014858504920aa413a84e9093e13143a6831d21960ce41b3449f892e060c7eb449784920604074836f13521d7438f8c69134a132c63d4249830203a44948027004209244d4896318ba03343ae8ac5092e06f44d14249830224a42c080270af600843168c5d0e4a127c066820f0d160afc2398248857f02143038c78849334f46468ce30ce2092415f462d92520c344b6449f8f4a45f224bc51f07d6054c06282b520a2125c3e5418181d224a43168c4d030220244d941818a7a31744b180c503021fdc43b87f302a61d5c4b989a307d6149c24f49738eae14f462e8963018a06045758911135924ae1f5815312561cec3f98b7c8c5b03a431649118ff624143fb887722a118b6626891a81d303a4270862d0dc625cc49a874b122125ce371862d01d214f462e880912e518b607489290c5a0c440a9817912462bac4ba892e8c5b03a4494862d0622054c29e8c5d18921e8c4ba80f08c5b054c80b40e991b224b40748ca2893f1f2c24f862c95d713843d18f6e92d71d743388790925325ac4944add8e4a2b72572c90313a71fe488e49d19a02224a4c3c46918d525ae4b5898720be274a074c0e918b9261e1b78c6913a23d34449835b130d2b862948c8e92d725ac371898695bb14f42708f9895b31dfc33145098a1e14242634ad58c1a166431d8fb924b12b0629585529563194c93d458f8b1e0ed41894aa78c264932552c53902e52a7e06c8df2940b03646a649078642472a21ec3a106ee0fac67e90830879126e859849b21bd23e617790e28e6f06540cd8e7d032a3a0c180921a8e2f19c463646cf84a643da327c90110ee45fa169c2d31405122638b81870e2e1b3c0c4818509121cdc0928541140241ec4fb864f13f200545018cc708c621b44fd464f8f3a41ec7b7846909ae193a39bc18513e11226461848913e2230c169812525b512264f88909120e280c3cc873705a2122239bc1251a6a27ba38bc1890d9e23e429684e30aaa422c6bd85410e2e) (q (ReplayFast.packedGroup 6 0x33942df81c3008e1ff4429800b033a11e46688bd918fe08c40d8839a846315d42d58191046109de0e1800903a6335207fc5930b7e1792077c00b007609ac67285931e82201410688030fda1ff442981c3001233540ce848306260ebc0f281d319a233042df8bd918fe0a04894804101fe03bc669827704590a060048cd50386074c0f2826b033a24bc654426b838600240f58cd48387070c1978cd10012079c66a41c3865e33441408c430062002c0048cd5033a33942c981f5100e22441af83af0386338463180d705aa31fc674823506a212f413585e319e61cb436187b2897b1a343478473089633aa1afcce5188600c40fa88071122164c1978cd10502002466a8ce1097a33ac2dc85e50bce1a343968cf306be1eca25ecc43006207d440287d7097a31fc2e1c05700ed12f61978cd10d62310c14091eb06ba11ee56e8c62865f3384621832f01b631fa197cc43049e12f423d8ce5065e1aa41d7828123610cbe621824f097a11ec19744bd988612f406e8c62897b310c06d8c7f050212f4672835d065e167635491ea865f3394621803103ea1ff4429800919aa33ac0dc832e897b00c40fa80db18fe201c44887fd10a6164c62f8ceb114633042df84bd04aa179223dc00b033a070c16a823086bb0ff420f891919b90d162a88cf2837309040dc432f83aa3302140cce1050233ca16ac479075e0ed466e841d14210a062a88ca8838711e4197400b99e6002c2e1800b0386098a135c5bf039a33020e1c00b001233541ae8ca880b7144428081748017002466a8cd10016016c1468cee80b73344005859d001233540d088030fda0a2c64c803b00b609dc669405b99aa0a2c8038c988017002466a82f519ae002466a82ed19e6143c280805b19d6002c67781c30ed21e2424486a30f65070e67981890f5a1db43518ce8801711e40048cd50016339402d85930342200c3f6847d03861c442d7829304fa337464c8cd3007e401a0e1cceb19aa0bb4679876909121ecc3568ce080b7002c6728593001233540d088071122200c3f686930b72178c179805b052609f464c8cd30076401a02dccf319ae11e467781c303121db43738ce900b62bca0e1ccf30a1e14043c48a0100b71ae4670400b99e6002466a8745001633040f582ed188600c402d8ceb048206e440587ff03e9016e35387ad0f661da4244400b8012075466a40098012330402d834500162aa4401883319a209ac0e18c7e84d7036c0eb8c428387335c668833d00da17340e182a905a9002e1a28cd100b6335c19e819d001608bc461802d99e632a41a78cd8801700b40058ca8805b11e401f803719ba157c631400b92ca310c1a28cd119ca164c0d0880711221f341358009198225946218067068a334402d8cd719ca164c0d088050fba0cf40cb82d1033a11ec23c847f19ba002c631822d209e33cc03f8137005a00ac1408089015d002e0048cc1032e06440b18c99144a0ebc6708423001633ca512c34519a2164c0d08805041a0024660819708fa11ec632831319d633bc2e98ac892cb0d14168819d00ea07da355c61b0d09170e3618ce0868b170c679834505a212dc2558ca919c21b0c2a887b322ae1ec22e1ca2519510d1e654895519b10d1600481d119810cbe1d783b519ba2594670428187fa101c6708ce90aa21ae423a426b8362011c23c918321e60e6c67783fd0b561cc467486950aba178a11fccd118c6037462141b1879e338202dc31d066a3362005c50d096a154423692c908e9002666c84790012167c2cc859319ba33a4672855f24862b84631400980120aac669847d05522a3a004c28118c62aa43fe8fd110a63364168819d065e335c0d880091886016400581b30b8233ac02d8c7f047e33441a282230d55016e82c8ce0801307a46688347036a06cc2b2800900b609ac63f8cd3033606421a3c23f258e31fa0d8c1b1096e12e467285bf217e002c02d8c4318fe06446a185c303dd0cbe6548aa9100620cc16a834719b10a060ce8cd915522acc66e803f10061fb41978280868f0cf4562432f865e3264054830f0a2211e42808173021a25541168cd1067a413a197c30f0152144428092ea8503335c654834702ca3264197828119de120c080432f83620b4425b84b9059a0cba559cab318c62bbc403889108f2338456e8c4324860f3c8798ce523060e6c20e85bf19de15b42b78ce90e62178c346868f0d0633aa56ecadd19b12bbe66c804715c3310c56ec0dd19522b164aa8cd09567201c4488ce1009a11e4160841f19ca4a5c1cb85bf19de0ebc39885e695532aa423c859f0b323374674855f03f6318a554cf41007600dc64c8c631547058c6544a8f88fe09d2355c6ab04c528961b08cf28323010423d847f012a06424e8c56d0ade1a0a4dbc0951f6926d623c9290933b1334824498393a23d324aec53916f1256e7948f31080e371a4abc539086525561a583348f731a0c0cf87b892a700c40fa8c4500ed24fe1d7893e92a3183492b42678c2e091c0dc8267040122b606188ac9297094468080c325c51efe3df895701aa052c1bd845d12a6147c567894a921b14842698f8d22191efe0a587bf01aa23fe231852f21d51efe06a814b08c60dbc3df8c6b20461e7483d895312aa343c4a847bf81aa052c4ad871506e20dcc231844f0cde15cc4ae8755221a23f447f85eb1ada) (ReplayFast.packedGroup 6 0x14ac11282230d091e3661a825516851d8e3d282e68877118457e8202877b178426a87150f1a10ec1d0876310c6036c1de498184be1e941b2497984be32824b6c25115350f1e1e3860892a701644a947638bc21d8a3e9c5e10fa521c678d8f0d0aa239423b1c6710d3a231c4388f8b0ec50c5634783148b83170485e43198a1a0c6209dc139027521364268cc283a71c140e941ff8b1a07fa36ec32d0db9243e01881c68537101c14d46ed803625b2160c04d05810fde23083f68817148c20544bf8162396a222c2ed13010fee25f84448633140c1fd413b82760c6214ac5b9052912366a9897901b6281214cc6ed05321232163c2c7121d2bf6260872722290a3606c8d5685170a2c14692e68927124c18444418cf21102394c53f0e52401257bc449098d2bbe12b8ada85b70dc41b982da95cb2b3c51f42cd825e06ec1664ae186663be256ec74110f12b663cb8ec88c9f19e43279246931b1c944c64ac988f2337c2ca4ac588a2035221ec4cd08792ace2838517166924be12e892e955b0ba44a0435184a20d42554c12111190ca60888329035a0a9a551c32918a52a3e4ce843108660e1c8904a638d0e03446f54a2588b6435a4f8d0db0d3d274e92392c511f91b3e33987550d9d267632f92848bf715b42fd922492cb094454e432f82220cba4b1c52b0d0b116c85545798af215fc3424441818e11024acc8ed12cd1f4e1d087d2925f180c4ac48dd9cd6089c6d34825864637ba2cdc2550b351e563ca8679018e258a3fac82523ed0d867799128869f0d3c763834b1df10d3e1a783608f1b19c43c647d384aa1f4a2d8c2eb0e4a2fd22d3c5050a2610ba028c2df00a20a9c2d78cb886c30d84761431f81921fd218dc5a70b621d3216dc45701a9048e18d8122859f0c7c16d879b0e0241d416748d3883e08da167c2db0f361c94380874906ca074416748c98ce62cc2458c1831c951cd65d6873511b2306a378c1250de11cd639a905f14c5126e6808893093642cc481849d13a52076339881c91372e0c4644855830e42ba368c6d10e55029e2818507014d21361b88373089e03522f8c5f10b111bce291899c86f313a42f686f306f22fd2206c377081920ce8fc8d90902b093c06d892484df15b4137480b84b60d8a398c145024e3452378cae519cd12de33984b68dbb173444044bd82a612f22e6c5170a0e47b22d9c5791fdd166e6808673118e1a6a25ec75d171512ee27388dd0206051225bd07721b911ee35c8ad88787031c5b543b78aaa156427087ac86bf14848c7864485f30be490c814086bb224c7a540df81be3d321abcd310b650d461a08847109a0d1e7c58ff309350d16128833fa0ae4382197c2f315590c4e0a9889b067d0bee1db90911fcd0b5617d85f50e910b4e6488f8125cd0ade27482f7212d0aae031844b085507fe34781fe8537165c01c837e852b1a3c888428f8fb63edc0e342898ada3102142c08d04cd0a0e607837718590a062d283c3098e182426d839a84e709cc36e427f89b6131a13cc75519d909b62df8ff084d720543b7423f89a6132c619422986ae19a20fac59924aa22720e9c2f52471070e153877f250500b6120802c836b0b4c4f84165848205920d8c2b7103d0596155802d8b8206d2005c23d04d900260048cbb005a078c0058ca902ca32640d88cdd19ca002465d8479096e12ac14b828919de33543a684830e62069c57a41b1801232ec0168479036100b60058009197600b41448cd48323083445d88b10aba179201dc8550bc900b60168ce5001232ec00582d1052a12ac25c8147096e0a5c677874d0e62069c501402d988611ec0048cbb05a2002c25b84b9095608a414a81cb04fe051c66082cd19a60aac4f8400b80162a8c01d400b8076335c1a38cd1001232ec23c8c99001600b419e831119aa0a44677876d19d208ac2af8ab909063372016c02d00124b7465d40ef8d1a4ad2005c02d19ae0d1c66880091976002c64c8191001232ec13c8cd30a1e0a4467785010f12062401d800901de32ea0c8cc990076002465d84790abe33740c882790522334c25d8cee8323002465d802d19ae0d1c66884b70972335419e8191050a334c0e981c919820b3415581c316c9074e0c8802d19ae0d1c6688cd5067a12e4255814714a2070e3bf8cf28323335c1a38cd119aa0cf401d84790abe33740168c99097212ac67784830b3629240a3803b068e33440048cbb032a06440f181c918fe339466087310462234c37841b183621fa2077c4790976337405c88f0807703bc01d80091976144428081a705da07240f1817519ca330466a8009197612dc25c84ab05360a0c677874d19a60b3439882ab155d03be1a3823e80770d1c6688cd7001232ec02d828f0017335419e92dc8013002466a81c303ca00ec64c800919aa0a2c005819d154608b201dc1c3001233540f2800919aa070c0778c7f007609ac6728cd103ea1ff442981d3046316fc5ec40ef81de33bc01d826b19ca164c0e1800b001233540ce84b5095608c4654813d05aa33440fa880711220a0402081912252065c1d792131982317c1ae80ff19d61a341a291ea85ab002466a81e5038508c60048cd5038600ec0f281c3001233540fa823103a7074c6604281851a08b213bc0471fed03be01d826b19ca164c7a081c3001233540778cdd04ee33040f2823184d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77c74f88a31e0a1b1462f85b9047a11c445484391fd1077e11c85bf0bca224440c413f9d8e077c6bf40ffa41611d2019cf031dfe3b1c6bf8a530a8235fc07f83af05823bf4019859d1e0a04fc02c81b9101e1f5c03b40ff94a611d4236859d0d1a10e4782860d01fe04fe0e58e9e81ff06e47c385c081fb35fc781802f03023a0c2cc80fd1d8e1a2c4038891027e0ebc06d8df305363c0434a8c5f01fe3c1474f88a31dfd0a6e77f80db1be602542a0859d1e0a1a2c06d8df30ffa214c0dc8fb51d3d04fe6bf8181005e03f42a08eff027e3b1c0efc47508da1b2c529413f830200bc7418ec71e061a2c77f87fd10a615048208efd027e0e0424084750d1a1aa478281b915aa3a7c3b4860303aa392c0b18f9c827f3a0c7818eff005e410477e868b100e1f3440187ed0b3206042a084750d1a1aa4782860d0c7a0ddc0188e4b02c6040470a40fd9e063a0c2cc8d7f0a82347477f868b01fa1ff440382c1009a1f344488f01255e3abc09f83af078204e478286b1132611c46f983491d3e174c725816b02b622dc341413f9dfe150486c84751e0e1a343588f511e0a14843b585b90272178c268872f205904e63478c5681fb3bf477f85411afe16640d18807112203f423a83af070220143eb80311dfe3d3444f87e50a8211d41d7824f0152170c07140fd8d1a1b043588f011e0a0ed462b402f805e04e477e813f01f906d60e48e9e827f0f3c77f4139805e03f41d7813f0c1636e476381391e063bfc1ed8f010b2206042a081b51d5e023406c8df30c2a3c1400588170a36317a0dac3db079216b402281950c4248d410c866b08c21a9429d90ff15b20354042807d03be0bec7bb8ef10baa05cc0da904e82730ebc55685970536083403980d911763bfc0468df302723aba305c13f03b603f209fc0fd1b7200bc1d781810a823a0c2cf813f1e06182c7638eff07b63c040f08807112203643decc5f1be63c1430ac6a523d5182e6dc802f01fa04fc7818e830302150477f81651d5e112478281a30ffa214c7e5904d039e3a7a224c993039e37cc74f826186921ff40d14165842a1ef2039c03900e504fe741859f00720ebc4fa829a82730f6c1558f0103fe3c1207ecdb91afe03ac06e8ec681d7392c4aa8ef8805f36e40178ec7027203ac77e90f3008e352c06c91291be503ae09c802f1d8e36e41308aff12721a3477f86b50d4a3c04782859101d61f6c28d880d1e0216e40ef81c91de2178c74f81651dd2431a075c0450302150406c8df3225211b40e4843908923a7c01c80d91be6018c2c881811a3a346c68f8e4b026e04fc0998e15098e1c4c30580ab1e96224c7c580eb18be22a4429888f005a170430a8f7081d7063c1b584d107620ddc442805f01d603f2305c0d91be6182c057493995fe09846dc8139005e3b1c45887fd100a3f2c3ee8eff0d4a3c1406c8df3166202ac0058938966300e44a8c0d91be602bc0468939930e3aba458ce830b3e00e47a042619b7204e40178eff15fe098476381810a8211b454f82a983c61b2a130caff1b7200bc0c08e831e06101c763868d1dfe150423680d91be6112c4a88f04827300bc7638b6b1b7100be57f82a9005d01ce49c837e805f2bfc346802f030215047818eff0d6211b4782860d03b63a0c09c8efd008e31d486c91292256097413081e500e6230c7788941036904e67d98db8807704f409c816c805f36e457f88b10d1a3bfc36086b11e0a3c042dc858d1afe06040178efd0a863a0c3458ad524a6201c91f8891112648cc2f1402f8b7216341da803b005d2bfe0c0854108ea3bfa570c5ab22852ab62038eff079e3bf253bcf05055637ca529c0db1be525fe06e8db892b302546f948b19e060aa635e8efe80e70aa402a812f03760eac74f807303d2076c780897f1d0517161d7846c80c3171403081b68f1b08c474f4763965a00545a146718e0a235226dc6730ce106060c08afe86c3294c52e431994ca3f9452c42e596e200545c2418183020c646268ef906723ec41728e4b03060d2c55687630c061b7c26d8f0125823bf41b0878d17710d865968c030186400c1b08df28f1b0d6c43d8a590de629da18cc9591c96060c5814181863222c40c08b310f1a3dd4570478d91620604216878d147e2bbc542478d802a299c5778a34885b291400a8a4e869f2ebc00a8bc8830325640c04283941e005450c418191620c64725878d1df20d3c19c8bf5085a1c949568181256e0a0c77e478d9c960d3c5fa80150f192fd660e825516592f6631080a38c56028c10748b191622bfa18ccaff11620c625dcd299177d06962c981a486330c6457f4bad8a4e259a5b5c0dd1afd2cd61ff87ca90e70fac4394319863225660c38e4a86332bfc5b5862f1c962cd47638959175a0c646dc4bad81b2037477f8df31afe11d48f583db1e0a1a4c78043198cd2347468f80b102d6056c2ca91710b42146478086931e0a0c6477f4959983a2f1c61b852706b625625b5caff1e06392c59a8ec715062dac53f86951dfe46bc7804b838c563f825b5ca650c6a005461a4b35849e0d3a580cb0103112cc60c58e4a8c7318e40054b0394ca00545404b0195f218d456f4aff866a3be22fbc75d258a23f42fb48738f961fcc439903495fb01048a546718ce22cca54dc9110cf2468a502cafb20aa240c3fc907105910d5e1ab8b6c8447) (ReplayFast.packedGroup 6 0x1a220c0c6230d0504fe23c827e81ff1bb410740fd82d626e402f40918122374a07dcafd03ed03b6174912c81d728942578ccc8127033404988d68133031421e409380d60332048c0db1abd01861d7839880bf05ac0ad851880ab002c8f081a2801b00fc006403380164784928402d851e02ba006cfb71375002e01b8fbe800f03ac77f8007005a003400584231b72107477e80391d8e0ff40198f0503c63c0402a8eaf011a02bc3ed880d03923a7c11890591be5015600680331e0a001c00584231b72017c7634033800e00b400584231b72107477e80391d8e0ff40178eaf0432081c54f402f811a18e4057402d800e002c2118db9083a3bf401c800d1d8e0ff445888050fba2542003ceff1e0600cc780858d1d8e1a54003800d00160ff40168db900aa3c140e48e9f0b7e00bc757805f85562a7a02acf030016003400380331d8e3c0434a83fd0c1a16e40ff88b510a63f2c44781c91d3e0904118904d0b8206dc6f98eaf08720154215402d9e063c041fe841f005a1634763869507fa072474f85bf005e3abc10b81d8805b3bf47818f011d8e346c78281c91d3e09040c785b90c1a0dac2c68695052a07fc1d983b1116a22e4429856b0a3600b40db871b0eb2178c02f918d220500ce00381e30019001e0038efe805f184c11c91c11031001e7818ec71d06002c1fe80071b7208dc01b802f1d3e00cc780869503c2495c402860d0c261f747828eaf015e02247d6402f806e3b1c2cc800d00160ff443a87fd100e3f2c3e68aa7005d00ce0eb800c805f03648428a771d5d001e7818ec71d061664006800b07fa346c20f8efd007e001c780869510ea226c40188070fda1f34448855d0c8218f42f185250c1e184472f88ed11ea221c44189b101da03ea003ce83007e3c0c76385991a36075c74f88751232226c3fe8807099a214c7e587cd210a3c141218eaf0472207c03081eb000e00cc778400d801a35fc7638eff0016108c4bf400d9afe3b1c4bf8eff1e0600346bf8ec700160ff420f8efd0b2e00bc7808695200606445cd402f9d8e3c0c0178f050d52171c20f84211a3a347c06d8e4b1be6112c1c78f7e8067184c2cb87fd100a201c4298fcb041a1f340d9881f0f8a0e0c31f82af055a024404985250eae13f2017c41f1dfa165c1fe9085116a22e4429885703722e6c74f81cb1e0100366bf8ec7001600344bf84231dfd00366bf8ec712fe3bfc00583fd1d8e3c0c74185991afe00c443a88070f9a42147828805041a1ff47e5841f1dfa0dfc5cd83af1e02003401780331be61e440ec8eae80673b1c884844b11463abc2398e9f0a8208e4164402f8172002a006c68d0d5218f43068f048017060401780330016003404c81db1d05026677f800d044e002c02080bb012a37cc9578eaf0a82347468f86bd01fe03f49538f01245a3bf40e7803f1d3e16fc0d28fa8801b002c006822b03c63c040e48e9f0b5a3b1c02085411a3a347c61e80bb1d5e025425f82391be61a341188811108a3bfc0f18f010b5a493c09f8efd1e0a164432d903108721712006c00b1dfe3a0c76380410c5e02a42a081df013202ec7578089012a00346f98f0504761a948a784750cd248b41d781b483bf150431780a904363abc0068f050d4a47ac23a8df3075e0f3c11d808f036b3bf48e7838112321ff428e8f4d1f962254100886b0c32103a006c00d1e02164c0da83af079e317c77e88ab0ffe473a0dac23d001a3c04349846d1e8610e477e865b107e473a006c6b521c9002e68e8d1f0016003402585ad1dfe03f611386bd097e02ea006ceff1d06002c11385410d7a11c414483e71afe4a9c29d800d1e02089c07e85a9245a3c1c3c28efd0a26498c04a80bb00923854833885d0b1d03f6953853b044e347468f80fd0ccd00361138d1d1a3e003407ec56902b6392a005c0fd001504fe352914e81fb012c1158ec71afe02ec04a8a5280173bfc6bf8ec71d0615040058f0101fa0ebc4878593100e224406d87bc81fb3a0c2c98ec708ea1a947828ae11dfa400c62f88ab0ffe068a005ce831d8e0b0477e859f0a821ad423a83af0c5e02a492c838112321ff428e8f4d1f96225406d886b1be6103c30a83ef1e0a002c10e8eae806700bc0c0803301fa076c7418f030a823bfc02092af1d5e166430980ff1e0204fc1d783cf1dfa11240d18f05100e224409c413f81fe3c0423a86b11e0a16e402092af1d5e073c12e8e9f01763fc44ac40ff8d82439207ec02f0066060407e85411dfe3b1c0208f03249e3bf42cb8c3d1d5e03fc1d783db03be3c046f98695206206d207fc041187a3abc7638f0308ea11b41548df303c61e447808817101a07243c640fd9e063b1c7418033005e060407e8eff075e166468d83cf07b63bf4780803f03460e0434a8803100e132c7a687ed0f9a224444985e50bd2158c2dd85bd0c76221468687c881fb3bfc7818ec71d0601042a0847508da10e407e80ff1be604fc04c91071d5e31d4634823b1dfa2a5c54881c586ee2a4a09fc54108ea11b47818ec71d0610e407e86c50cfa31ba07ec68d246e1aa477e8f05034618343fe888f0b82075c74f4033805e03f40198f0303ba3c0410f804b255e02ec75780950c2637cc0e2826d1d3d00ce01780fd030215040198eff1d8e35fc09f83af14a6077e7818f010b1a3b1c34a804b012a02ec10b8eaf0c26)) (q (ReplayFast.packedGroup 6 0x475c53544bf821e1d4425f44fd9506236452044f1802a307a25fcac71eed12e69118eec88df1074469446d983e005461c44499b961db46e6443da0d22a221aecd0106b910ee7a38a2c8857357c6b4876d1ac9108e6808b188843340458b4415a2b203c21d8cc670e020adc390834120ea078c8b1437f9c82151a088c1110282011402182a6865f1374428832f242d06a608881a8818f031c1bf43938336065414f43838f3e20921bfc67912d50b5e17a81a70e022a8c1a086d905ad0de617a82a6852f069c2fd8296835306a415343518dbe099415043478dbe03e41534345899a41fa1a0c24324550cfe1218d148273163409c432b825e3eaa193c24307250c76121906e861701944b8430980ca3eea152c24305490a8612182a0854f090c153429f84860a7a14ec243053905be121892680a305bc02842fb90261cc2174c32721590b1e121926e85570bd449742a38f2e0de20e1c24303850a6e12185f88533090c941429782de32e214ac6612101090e195816f82de090a118c00f17a105be14a830f064e08c40b7429582de1584187832706a22a32111c92902a61d5c29084cb1e9a47c41118893112a1b947d288351ada35648b4830b06121dd409088210f210a36476834711e90a2e283906c84db0d04120c84710fa3e947c584ef09da208a111c521044508a637a911e84471fac8fe416988ee14943e5415d9b6a08a4771406582ba31340324115a26a23ec3a440658656088c0b4806504da0902032c0651892045418782fb149909b60328c49064e0ec4500424180ca31241558a5082d305740328c5108c614bc81d8c490482019462884630a5e40ec624832713ee05a44fd424194be29d41d0886f09e22dd211ec3331e1508ee1468d508473361c6a884071b2908c611882c88453101c7694223822a0194624832713f1057618e8065189205720b4c3a1158621bc43b84a71202437a0aec23904da0c3c11d8327068a27ba08ac06518920c740ae8065022a314422d8a471ebe290c57580c5149a28c4505831f224e45a208ac15d022a05a452380651ebe290c1c18a4e82bb0cac0ae811500ca314422d830f087e2bbc51b415d822a095c346830f087e05741148a7282bb14ac032845b0ab23b74111815c84530cfc53a4115865608a45758114845305a40328229119e11a45428a710e2a03147ab8a3c84530c3c1148a7314ea3b2c5364229861e08a42348a87150a3b2c53c4229818a01943e740d981b2381a0b4c065199a12bc7b1845b119e14ac2ac83f11ebe3bcc0b48b7883a71c543ca406980d23d8a0bcc52504810196032816f863a08e20aec45b0a5e05720b0c29b151105461bf8a8680cb0cac03240998eba0c2a032c2290132054418e853d047a14bc27181850f5a41744168c55064e3f5c086899505ee12e426184c500ca05e40b7851502ae058441480cb08ae23842d9874b03dd058614b816082f3010405d9119012a3db43118e43054605860f1874c82a308a462a809902a211bc1d78185058d0546114810d0452026406a8327063a1eb40c290a518aa138c297823d1fae12444ca82f7097213140328f6702f214540b0843500fe05440e988de82f314bc29e816f008210540a881950b060a8a04cc22918aa0a2c11e80750f46490423484630532026419381788133305c6118c2b013230ca114c421061e0c9c1148aef140108a6210823b064e0c743d684e10a5e0c3c14a8a3d05d220b422d815d82d205741144421864e1e8c1458a0282f32afc571817915d90b1e19387a685333154271852f063a08f481f8c6911c61e041e7886521b10a2e145818505310a2e195828b05330c9c02e8488851714bc29e815d0afa05a42a78551063a1cb43d6823d0a820c3c19384890eaa363c2108cf72556238c14586df052e1bec19a90e1067e23f412782c71ada1dc43178f95053210cc1f985f12295108676589fc87df17845f643c982a617da17dca3114a20d6c52288ed05f50f0e5188837143d0ece00a8734847b0c7411e823887071f4c505434985d6427a156c05d157d08f611d8769067608f43d683270a5e08ec3b4823d06920e0c1e1855102d205741d982298a7a0fc434282290c360ab42b443c389c220b41d9c32704ae2dfc21f8ab687070d24193823b047a0e0c0c28a0087071d54270914d214a20b452d8a7107420f0c50b4349864e08ec11e8383069206141d8c25716fe27ca1a4c327061e45343b48669076218d419d825706910ec63678a0e87070c9c11e830f070625b41a04383908e0d6c55e42a985522a121bfc05d15090d261318e3685f718d45d642e9946a2d9c31a88491ada2eb2157c25716fd0ab625a90d685570c3c1188a1a85530054533429b802a29aa14aca3d051f10fc51b4289871610ea11ec327047a1ea4461427f9aba38c41da8e34847b08f43d1830f064e2afc4b28ada84db0c9c5014243864e0622120c5270e6908f6193823b0a820c3c1a282c884770c9c2444239864e230a118cd01108e2d8a10dc45508a612bc2818554842f381406b8dc4841b36c406b8de4839319540e442078a7234da0ffc37106e62b120efc01b2371076629c8bb683af062c0b641c98a764462081c0b3020645d20dbc1b71abd02460488e2c83730ebc23a41b79b46035c6e941b580ca236a0d9c787034b141489741918a0e46120c7c5391f46) (ReplayFast.packedGroup 6 0x1d321becafb06fa005456f437d86fa02dc1218945128e27fc817807902050df660489fe809702dc025804115be043400a8afb05ee13a415385d90e022b4a059c6df128a251c248870123160c640c4802b0eaa1494059876f15be235458086f306f90d461a891fc86d3383c3b68e0a86271484188831286cb1b7c3b689f086af491c1aacf5309490d2e1a58318838301940c2810f0f4e05b41a683af03810d2e19188c3030e1e9c1d7834a869b19b4032900f18950d2e3368065023632cc0b6841f03810c8e244805d0a820614190c9f320e60b2218cc31915e20c840c289fc86430c6457883210a5e122402e8af51f062ae41578af28643230c18c8af1189a2bd40c387a709121d5400a8735215e2bcc1de8ae708b631544fe431991b22ae20d5c1ab153900d605c803485f314cc68442d59a263cca167c00f17c50b361f9843282271374089887e852b0a1c166425b8a421d54146876e849b140c584419397a22ec458b8ba717761d5432741238b9a464208ac11503261e6c091832305da14ec12d834b0e020b3c65382210499096e0c981150f360c8c176836506721c045de8ca70df20e4c0a5864b05a9064e09181870326096c09181831501096e0c98123067606f420641938246060c08a825b03262c0a12dc00f024509368128340832702e414a41698dc628fa09dc4ed2015048e08a832302461e6c695412385da04541c183230246064c0b4824d027630d2126c11506460bb40918193027612f45e4419391b2108458b889306ba3d345d8848b1785048e08a812305da0e0c0a583190642064c50b8193022a0c6438a82f88327045409182ed0706052c18c83210326096c50a4193822a048c176838302960c6419087151ef6096c480881b049a07e4581853b064602e433086dd1eb61dec0c982348643005417683830676332409583210b762cb46648015064614ec7d182ed058a0c8460189c509750c8605c8f1286330454091831909a62364485854a86331c54176838305c60c641908b1505722cf2190c0c31a023d5c4498f4d17810c6617184d305da23642a58893112a225c7c58d010bd6218c58891c322062c343a9880106ae1b7c5c88b0e82d30c8c0b48b4285f30bb41c1832301863d5c0b48bc684b70c8c0b4c7a11a5504ee12d882a824704541918354822b04ec0918115189a15040b4905f02c105a612d81688277096c08a812320be0bb40c38907189a15040b482a902761504154852f002a283c06182550ce60b141b08d0314c505a608a818705da0c841b481231f9a417c483814b0a5e3e8c626853d0172429444086e10822144428a811b118a41e44ae854d069a111209dca19147e108c5344115827604544f289e702d230e47c78a82847714d405a8163091d045611d813b02460bb4248843b1476285406182f914ca108c53f87a51f62045418c8dff1de6180c2224423887a48ea17cc0c302a61d545c58f5714fe129c42587e714dd08ee09d8169024627844f18a81030604b4604810d01620be209dc1690476048c211813b097e2b3c22044bf8a3e15741718a6a88832ecc1ae8b188277048c190833b027613f2211ca8905c61bbc5678bd08477108c290832105da0cec21d823b12f206f45678a0906ba28d211dc521047504ee39280b9037a22040b6813b1eb108ee5678a3d04762822211c52102d2048c5728183021a204c26490b311262b3c210440d830628641ae8a6882d305a40c18423081a2a0a211c40d02d2060c50a85631475097e37385250a7217ac6b6825e881b003c0b4425f936212143b780f906ea18bc5af4169824610340b484f109a6146c171855d0a8e224c567842282d31034396905b1606416c396840d02460bb419d859d0b76097c1a7832121c223f4171890110ee1d541b484bf0ec600540a98c030e6a05a42208c09205e13fc1f48c19016222cc96445bb93ba307225fc40d02461cb482d91c31605103619080b902da103425f825f0cb208dc831811b0fd116b65678a3c881b0c8439688810a2a14e405c8e19081912fe19084be8b3b0c8434684bf8e5a10363d58d2a86ab0ce41aa4363834e0cfa14bc40d193a2db2091c123030e0bb412d83628247048c14b8b8711b22d6a14bc123052e12fc21d8a28897f048c14b859d01e210ec503823b8eaa265c7e94123847612fc14b8b45199e1fec48283390246339c61b459d86420bb419c89808ab3055419f44bf84760a5c19082ed0ab225e40c184be8ab308ec2ac8297087628545328a7f087a40722acc0b9181212fe80e89030ff2333c50a443d84aa12da1b6c4bf1ef90d1e37983471b1108ee14b843b09220db411d443b86420bb40c1855918123f5c47c899512f202c4094814b00550db62908f4686ab0bb4405423b8476054c520423b824a316c53e40dd86da08ec06d80dd1b390a5e1aa829715020a5c1aa8a890a4210ea163c0b9058e46421aac43d052e28a421e8715052e2a0c0928354887b10f414b905b145d10f614b905b08790b1e32c8190852f060c2ac8c0911f202e414b8535191e0b1a14bc25b021a060c19082ed06d20a5c3d5426b8c6a09ac907458f9706083a2c6c07d253515f61b8837301aa0084964456382a61fd22b0c9d108ad0d8e032833906c5157628f851d0e69122e33080b920c622047ad848b211d156619080b50216492a28dca411506))) (q (q (ReplayFast.packedGroup 6 0x15144498f8b06de1b9c7968f3f00723dac4e4403985b602f4203896e805f009c10a8019017627644f689cb099600bc4f4920f0392224a017c215003227642658027139602ec4f685850ae61c4406a8373009642cc4498f8b005e433c4e08d8901f20c9c498402f8cde0e72013c2ab0b0215cc05d80270cca18bc1fe80b903b600bc1128585003215cc05d87110af6182408a87b51e76373410a826309a6151444a8d6d007226b44f589d70fde266201cc36f1e5a16442f0899f00e6246412b808d1d2e3b9c1088ebe805f15cc2bd80190c12045405d87b5042a098c1b7858104160894269823304923cac6e480390a8a32fc44c88cd0d2e19bc01782db19ea3af2131c0bb0a3a14844ed4225803202ec2c285730e2224c40868326842b098c10a8027804e012a10ac019017604544d482ad13be095c4f182b30b0a15cc38887b51dce098c2c0857b0cca089c10a822503b63e8463e8f3a855b098c155c0d504d7212c0254263803202ec08a89d513c60acc2c285730e22271c13187af01aa0dbc79683771e6a11844de4263938e00644f180bb0566279c08a85850ae61c442c089df0cc61ed4809423381761784124420b8176006448489e88177035405d814b03c7118c1bd40bb8176078c02540bb84661574567898f01762f3c449866f0416309211ac243193d08ce00c849513c5006600c80d5029623fc496804b1096248c1ae87be841702f416d41e38cc2009e05c802683b703541b783730a7202e48e841c99f163daa013c53912d100660138019038b090c642418980ca44ea014c32d0095009e06a853f18ba1614014802704ea0622013c185004e043417b80d50a7e31740148362804f0064121810d05ee0dbc06a83730b0215cc013853912d210bc22e8664804f00642c085730cd6009c0e2837a804f1604013820b030507162b985810cd60afc23a860300321604013820b0afa07040ed84e922d90706119804a83570614416418985ee043438082a0817715742a4401981aa14fc62e8019004e15ec0a58189055602ea0c4c0d5029611741bd4115822a012a0c1c235009505ee382831b054d05167fe816c80a323c494b82a68097014418c804b0a8212440a288c302f6062c007903f1fda1b7c0c48da111dd05ee0288319023614d40258111029e053432481890e1a05ea0a2c0510632012c0a2818309b227cc4fb818786b6250a0c1c04b00a20c643c581890a4205142488acc828b046c29a84dd18d20bbc604818311f205dc1b7814518e2053a0bdd00122f1053e29a82431a0904461218d16812f090c72540518096132c28e8acf22b22a8404b8051193627ca04bc04b099614742a388950bd6025c36f848506d6230401e88971142224c6128f8b1f4a2b3c5e7893d157e1c54881873309f61d6c3ac85910b7202fc0608aa902f5025e02584cb0a3a025c461854711263e2c8ac8acf00a215045508abf055a440c0c489f30ea614ec78982430006417416f87850f1212ac08881c90f650146025851d030e0704028804b099614742a3814f11261c0468081aa829f012c0e081870a3a053c028c00f159e04ac16f810d157e13a40289162829f062436f804b099614742a388950bd612143aa8d6d0ede165c1b588c1007a224c5e78c251a021924835860d017e03040a7871d0e3224dc4464187809644c404bc481067648a4025851d012e07140c38ab4838b07048e181c483a7132c28e826a838b2b4402541c18382456c02541c180963d344498d011515025e04b804b0a3a405444988c912c1025e04b872d03822b2c0254097812e07143d2804b0a3a25cc1768941061e0c9436f87c103110716025851d159e2afa0e0c0970096147480a88931a0206ac1d784810f4a0bf473181c1152a117486a81c51cb9070621c8b3a830f2b3c0254097a34a012e025848903c60d2c5f3804b03a6230c0c380650a5e05c428b816d012e215405b81c111f2138c177882d248a03541fd41c1809612240f1834b0dce07040e988c3030e1e9c50083ef13e5025e0f180150096074c461818700ca05b42978171012e02ec020902f13f1078e0e0804b03a6230c0c387a7189a019450184e303c60c24662816d029a025c557870f15da20b4823902e83c7012c0e988c3189a043450141c18096074c46181870f4e313426684d50632070450141d3856e098c0f1804b09121d540e9852f140631540c281c108d2118c18c8ae302f22bb423b83eb018a21cc15a814d08150ade0e981e300961e9c0c28a0284c7074c0f1833b009612243b487c31405078e025848903c6315419041e38096078c2448263030a280421f89fb08b60adc4fc42638096078c19d90ef04c60cd471742b78c6a166c16441e389c214bc45787a315d643ac231903b05ce42a44fc89fb10da27da0e9c323009502ce121816c80972aec02586e31555012e55d8a050096230c55d8b891ada27fc17584e90256043424891630632014436f870113160622028c2a703c62632025c04b030627fa025c9ff021a0bbc6a2804b03120df43cd82b680971da481782ef1812043455d804b15560b8c64d905d06322bec02884e70a4a1b9c00a82c915ae43e456f81d3058a18bc29c8ae91eba2be2025c04b021a090c55d8945128e20dc47e80b315f600548768ade816735b42f5804b021a351412184e9132a0bec18d81e30166) (ReplayFast.packedGroup 6 0x122c0328921023618142c68225016200ac0968a230fb20a0a252c79d0f46122c69d84958a820a0c0b0907314690a0e2a082828903118c47f852f091612042a9448f892a312424788ff09c21d5452a80c519da0b9c51044958f46123e5d3907316510d5633c83550f2507b616f825d034e01e40f6448b80ca009c039825d034e08da242cd7f1b2e1db46ca42098c56118c104809f24ee301a104c485075612bc2318065033214bc2a982090d5e084c245420988c61214257852f0aa60eac032819904120874351848b88a614541fc810702e9082624284af08c614bc2a982090d4e18ac229420988c61b1c3138065034e0822244c0b5035a08da242c4630c561142240c54109c60a0a083c117020e00aa23bc32f0861025604a806d00550bb62e382ec88eb1c041bc446f9732003c5ca44698e4a078a034c06300d10ec679886911e650d9e17f81e2864b476c50882771ef10c6e3cb82e68633205449280d71b650b8e34f92310a950aa6255847d0631097e1ba81879086187a0bec24302e505461218d1081e328f40c386e306b603c4449817d02a23d347ba82f0830f2a1c51e81530dc6192407882f102fa01942928115149a054c5c4831116fe412c6b6809912ce093c0fc862f034e02e20a8c151030e0cec3d68a850f6615041548a3d25d2031453881ab80e60cbc4b1415182a2061e08a8a4c82a32a140c3815103560aa4533835d142d06ae0d590551479061e542833b0e2a05f42408e210316003c03282a9030e2a1c0d590090cde03ac5388367142d06ae48187f9070629c45be8a3c830f1d5487088fd00e6097a0bec18703560bc408a905f150e29e426b82e3150a1eb415490e1199a3d7c480890314e2296c43b87f9018a43d427c817c85c706ac178905f092229e20d5c18703560a366188521159e2f020d5c53503560b8c81f86df1456426418d87550a420a3482d877317fa0c445e6431b801e30ea0d5ca870a4216b20c3c0d314f2061c88b82f0830f034c08d8fd5147a061c52d4123960e12443d940d3822a048c5cb80d305e2048c567851d0a3e0d6c5f88be11126239491e8bd681a7048c4d5854110123154271818517fa0c6c38a8a9917e206ac23284cf17d62f5c06283a101a60494192412382460614404905f01e20ccc37188f31799048e09182fd0f650c3e3908723046608443c441239892048c003c243000d048e19082f102460ec45e684ad1841048e187810d02450ec600788d08643043484382f70761012e190804a85fb0bf402541238246012a17cc2f900950b6e16d804a847708ec025445d9c32012a163c2c7009511168ef804a888311bc02542d785ae012a0c7c18f009510f6559804a864f0c9c02542c5858a012a194c329009510ee46e804a887347bc02544239102012a210c6dd009510463dc804a856f0adc025440d98de012a205cdc300950fee866804a85d30ba402543ef9ec2012a158c2b100950ef6259804a87072f6c025437d8dc2012a185c30b00950dee7e6804a86e746440254371a3ba012a1b7cf9f00950846108804a86db1934025422b8456012a110c221009506b60d6804a843f087c0254227844e012a05ac0b50095086610c804a8427084c0254205840a012a058c0b10095069e0d3804a86c7191c025425d84ba012a11bc23700950d4e32f804a869b1974025434b8ca6012a0d7c1af009508b6116804a865f198402542d380ca1bfc328922d05a50cb60cd8195021a0bdc14e4325a0be03c2178c11514fe0bc407881250e3e0c945a08c36864b012c086832485e3012c0868bc705e20c9617e8243009630d43d9801502463072178cbf7009630dc188883904ca0bc201ac03500950c8e121817082071f0c3da40b7816e040a190c53b1a710c6e032903f18d2043c00c816d069a3ff218cc24906130afc3a642fd821a1c0419342f1834e0b7414e42ef987e01da176c6270415006600c836c85b7006454742c980320cba144c0190511040e00c810283b300640ec42c580322672151c01905450afe00c9010856f006455842b58032190a159c01921cd0ab600c83fa855700642f7429780323522131c0191189092600c85f484670064848422f80321d1a08ec0190239089600c8fae842b00647bb421180323d3a105c0190b1100ae00c802a83ff21ac2f5829683c713a43a641db90b23f620e4c6570095052e2e6804a81ab1af40c140bb8822012a05cc22f009501767d1804a805f15b4903402180321e0c853852d09c2172200cc02f00420dbc00c8c6912690066010836f18d2045448d811500420dbc63482f10032062c02e40738172012a01cc1150f5d006600c802f13da00841b78cb505e213244f1852112561b7c08a89af216622546b68fdb133500be1a98021829603540f18020804f196402540218176006406a8373022a08540138021136626bc4d289a30dce127c4cf802f00e6433a017c0bb022a00844d98019135e26943738027134616142b987110b02198c3da9013135900863df8027017603541b7837306e200e401789db139e0944010845703fe4b2488086b1114a270a017c02f20b60852039c66f121a085201cc5810af61a0c10a802f09a6098c05d854511263e2c01c8b5713d500e600c80bb022a0854131802f09a615144498f8b0f6a15cc01385810cc61614388894f00723dac4eb403989a6)) (q (ReplayFast.packedGroup 6 0x99441c831105fa304a0ddc1bb016b02d416945c1834e452a2dfc311012d16f61288b0c8b7716ec602806514a916ee46c8b9e8b5b1b6c36982a486f3069c1bc425f8dbe097a111c311044509061208342884301cc7d343e7897a0f9c39c4105824e04140a34193822a01cc2118421065e28342bd819303222ddc3d9459d968a019450d4597832a0664014459182620ad22c4c515056907360e881cd0e9d161604f909c8487372c70580d71b29081e12182068367090c0d940d5848603520a2c243028905de12181768217090c0854175848605d2177c24305dd160e1218d76834b090c0d2401984860062155c2430555122612184888077090c01d42a984860aa2242c2430909029612180a48133090c04c414b8486052a1b9c24306e502de12180b686e3090c1b8430f84860c3a02ec24300b90fee12183fa8043090c01041ff848607fa0ebc24303ad02ee12180ba85f3090c17c424d84860932163c243058d111612184448883090c220442b848610aa0c7c243031d06de12181b683b3090c0ec40ff848603fa2c0c243211d064e12181928847090c2114411848610422bfc2430e6d125e12184968afb090c552457b8486418a2b9c24317a50fbe12183ee846f090c11b456984861eea04dc2430135158e1219018881b090c206422d848608b22a5c2430dd9089612182248a8f090c77d4545848637c2299c2431cfd060e12181828173090c05c452d84863bda294c2431a15146e1218ec489ff090c74e44fd848636da27ac2431d0113ce1218d7c89e3090c75644ed84863bfa26ac2431e01133e1218ef8897f003c5ac43f587ea320a25ec3f10f8d0e3e0cd82a482db090c0b6838f06e5024612180908977019407844b3875e1dda254c129036a051a17dc2a5054e1b6c17d433b84860cea253cd85080e362a252c4a51e723cdc3488ee0894b3cf4771868f0d2a3b920a2c5750b06198c0a244959d323a6c2a88e26891f2554730417780ba04740bb44839b023c241da8f0c89031bdc384820a88d3189c7f14443801e2fea1d9c93b07661a543488f1887670ecc78b443d8a7e2bda21ccdd71bb61a3c6ec43f785d611a21d9c6931e3904ee7a384ef02750ec629c831a8743090c6dc435787623b720d2c439065e06921aac61d0ecd0bee16e827485df08b45ec8236830b00c4177406585e601920b9cd291a5e1a3c696406580ca05c6086816e80cb04340c284e30a5e019429e816d02e2351c6a2814100920bea0a2c195033202e208cc07f0429042e29a8011023205da00cd03f021e31a400c8144816f02dc0b9810b02d905de0b6817102ee085219dc53b0f11008e0b58569004603f2167c2cf17bd05d622985030a2a09341658174849700c4125433782c63892073c0e70fc622647a5433390ee110a18dc07308690c2628882fb836a0852101c12b0406352a176c1a7068d0b9e03c802a85a702c4015405b8486016a15ac24302e90aae0b68aa5008608520b9c539016e08540b940d581aa08b2024c04100920502154c2eb01310a8e381903e813313a429d8797054617b42b7857f0131029605291ff01710a2631a860d0c6e45dc33d420387ee11e426c82030e521c9c14482ab11d10a0e1c982a88247445c091423b80e608ea01ac393061100863cc8020805300a401a423d822a0cda04ac197012907e60cc82ec83530bcc0d441f583361b5410541c184861e0a0c9c115087905a612182fa82c3032433c835681330ad41198786807b026401e8c49091615040b4819302c105a60b4803d0a5e40ec624848b00ca15040fa81c108c623fc81192b703f229a438a8a351eae030c24041f9802a343c53d41f5891615041b08a2109c20c6a0e0c03d160e07d401e852f2076312424580650a824adc0e083b314f50706245803d189207045348a610e2a03141aa8a0e8383150400a8377038107d60b4803d0a5e40ec624833b09160194270831b05a6288c95b8a2706ee08f20b4c099007a14bc624848b024a07d426484990aa6118c0b48a6b10de29d20fac1f502d32b6401e8c49091615040b480150fb2283a0b4cc4902d107d604c803d1892122c2a08161024a07d404c803d0a5e40ec62488ff14be0e8453a41f583ea13d4279900a83eb1c7c2549042813302640c9c03d09c223fc624833b01a212846fd82e7066d026601e852f207602642478c490ed20cec245806514d207d4467846303260cd41888ef883eb00f4624852f2076122c03281f503820ddc53d41f5942223c41cb9189072a060c0edc01300090706794846301a22cdc6ff40998ed200f4624848b0a82005424a403d83b600f43d18c73147e122c01e81db00ca1d741ad8b8902a623b482581f50a4e0c445bf87f1175a403441c8099049e1b7c31782d104ca07e467b82a10172070447881631c9232b459a41f58f3a1e8c245854102c1076e3ce87a30916315492084630d721b0c0c280651a763ef419d905f0666363408681f51cae391c7268e5303b638420fac06525660a4420641db8eda120c5c08c27181a1f54619403d89160a0c19d868d00ca129462a818524821ab435c86c31f7a043482f83331b1a394c72a8e4d1c22183401e81db03ea395c1488e1e894b122c14187350f3a1e8c2a084a502c23b2c1888a34894b122c3d18a6885071e8c24584a5248229a42528751248211ac26b85290f46) (ReplayFast.packedGroup 6 0x13f630582e887c30f8401084fd1ae916462c88d608c2b10747fb43b59e5e0ed47944613883e23522accdbf1a9e37041f0855888bf117c01046119aae15446aa460f9c3a356c06d8dce8c1b35a46ee8e3a89cf01cc0b6446389ce008208ac11508c5182e14e902a8c131c9416544838906062a302c949004117ee083822489fb3b441da8ed489e713cc27e854489c7124427145698a6a06442b482b489fb035c27e43e387c600822a1c54321fe23c2233c467004117e667880208bef08dc2d482da8beb1ae416345f1881e18d41e845919baa035c6d240f581ea068a052c0b9014a1de428c4559876a0082243c373034e1562156c1290a760854156859104690e4e87f802085b708dc950822c854304341b9854b067e14440d684a9005509c603e802084c70b841c9836f131a01cc13183752142121c2f980f905b609c4150426380e6169c2188ccb085e08a416282630a1a172a14ac17d0166055c14a810688532b741c943a3874600821acc70d190e0444495842906b10e461c8802089bf137c01045efa0360082221c96301a10826013832f0595011610481a7008a097405c4115822a110a167c115059d11be08a846e8bdb04547e44103822a040a0ebc11503ad0f0e08a83c2885b045421643b7822a0eda12cc11504b1000e08a80028bd304544a645e1822a269a2eec11516c9170e08a8bdc8b8304545f145bf822a2d722dec11517bd16ee08a89a08b63045458e4587822a291a2c2c11517d1156e08a8b928a6304545244513822a2fba27dc11517e5138e08a87b4898704545ff44c1822a2fea231c1151801117608a8be4881f045452243f9822a293a1e8c11514a10e3e08a8a4a86cb04545a54361822a2e3a19ac11514610cce08a8b94863704544bb42cb822a1eb2163c1150f610ade08a87b2853b045419a4273822a2c2a11dc115163508ae08a8b1e8437045459041df822a2c8a0e1c1151415047608a8bf881ef04545f84087822a2d82022c115066a118c02286b31e2901162318087091601146b888cf1422008408a83350905021e23186bb0d46021c0d3822d01ee161422940f78c5608b2043c0450d76021c11589b703e1021e23180451ae21a8c35d845508a6086c1d583a90a26145490484c1098612bc115834b06c61e8c15b823b02c602d40e18273052607d407b404588c6011402082c70d4604740328086823b011416386a3258e0f42022c46309160d8c1a58045119e46a40d3811d03be097436486890459047623184e30ab6154c09e81370a060a9c14e853103e901161a5846309161aec35180bb05960114032852f010e0f448d490cf00c60fe408e8224810f021c89483ab08a90b2e35d822d0d460d8c1658013041d0b2e4c3846307a211541d58065010d0b1e08a9146855f009c2458539058e01cc219824d05530454165428982520b22136c2f5006905de29a817684cb10ac35c8d62845f069c16e82a683170f840104175865a15d40ca85870e220e3a0b4c5150a0e01cc22e85150a0e01cc18d84330fd21b0c22041618a06144c6934085810a0082064c16109f60322091d0a500410326064816112222a6c27b87f709460cca08bc3f101f7465c0104099834e07da024c115164900f62ee8032804300f4010804904ca35ec1b040498a82012401e809901f6297456c80f081f702642a08049007a008406980fb174e26fc15c81930032302a07dc1150f2e0cb4154888881330454346803d013228cc15c812314ad026634685410092008404c818b057214742658ba722b2326c5a64099822a048c01ec03d013201942e185e3055e28ca04cc03d00ca297a01ec265009203ec08b803d0922178201ec5c3009203ec08b803d04ca0c445d2849117423d344498f8b0131045e2e18c1706222e9a07dc115007a1ec40108096807b00f412e80fa807b045401085c3007a01243d78c170b7e2e9a07dc02101f602cc08b81c50c060bd42e040fb8042180c17a81a701f613a4086816880430084117817500ca099446c8ded0b8505d60108175045f0d842e1803d04ca12441178a330572295a117c5c3007a0d842488265004213a4196822f0bc2148456785bc82eb3e242e140999ed62c32010c361092204542e1802100ca099412082d104da0d8427480990bc20c44290864912f625f45d0814d09f20c348ad84cb1e9a2f3c08683730b762d348358893112a22643378b9d0e4a1c7438c8d01184a21ac4668289017a096c20786df06ca02a42d883f7174a05d42eb8caa8bc32ea415c8c0c813301941328099031723645d0409986c20cb4168809901a6019413282b9179e19cc5864021831628cc0a985c316fe1d741b0835b108e0d0c16885e104ca008460a8b8b1655008638083930041178608a9130831704542e1803d03150d861b085c30bc2178e01e84ba86c3170c2f0854100ca0d845198257087e2dfc2dd81ab14bd1786132804911b22e9a2eaccb11a4a255467d45d38c6e1ba412d45cd804e17260d382368b8704542e1826511b22e322e1c11500ca290a0a0c70105ea0082024c0490b92170a024c5cd04ca003c08681c5207205540ab82f302de012417381408b87170c13245cd946632f413245c9a0b609922e1c85b165509965d18a590b863044371826516d1170e82a89030ff241c459342e9822a062a169c5130675099608a8bd505d2)))) (q (q (q (ReplayFast.packedGroup 6 0x96206fc0b3015201d406f80c304e5031e0a08a35026604140638a410562054484a40c7818e28fc38a8133204e0412063c133020a03e40698ad9148214840a08a3504d628dc0638a08828304cc08280f901a605045208ad9147e134c907815181f2034c56c8a3f0392224c44b8f8b1142054436f8b6f0675054609982a1143a04b407c80d315b228fc38a810509a6072448a90530e660b442eb81a704ba07bc0dd8236828304cc08283351e96227c42788931f160a8448b891320b6437c1ce8a3f0e321c742488a390ba6282412886770686222c41882d8826703e42f1833481f30cd407c81331482050451a8a0904a612dc7b540f9828228d4082851f01f229040bd854881f304140a88a391e9a226446688931f1603e41508a1d14122d5c8db8a3f0bae1c0407b898c82a30e4c07cc0f90236050451a8fdf147e3b341ac40f9820a050451a923d112a21ac449851f14723d146c4818701f21b7c0a8814d0b0218bc20484f71f85054629d82e9064505060a88141148105460b68151020a48fc0bdc8931f163dac504416d80e60a3c22d8539215618bc2cd8a0882a30a3c1f8853f0a721a341d183c521ae114433780bd02a204cc26f8ac114820e7416588fd120612442f587f91472407c0bf8525143a127403982630dbe158a0a8c3c5074604140a880f702da0a9c1e6416d878a0e8c86b866f070a2f3c51c4151820a0f141d190d70cde28fc15b8383121a29020a0c073065e04cc0a0843f05d228dc11a8a0d0af6064c1e28581009e1bfc37e839a828301cc1978133020a14ec1e990ab14723fd451b4133826628d40d5828e826724546398141147d047e26e85da814f13a41a44067820a05b417b84910102019c64d82c4810304140b6810d09d20a842ec9163169e047c7a588931f4a2c12033c105054204cc0338081061a2d42040c067020a05b417b8491021a000c19684e90e4a04b40bd81510136016c11484c7095206b404081cd044a00ac105820501a2029a0d6c72509d2131c082923d075a22542e585eb07ee1b7c1868bab0de62ed20a8c075015202d403d81b5247a171444f81511a0e1f942584067820a05b417b8491065a06b402080b1058a1c94096802b00ce182a162c2a1020a2d3c5a98f4b112a17ac0d38347010906b603a8105066605b4248810d000613a4150805b035a2d3c5a98f4b0996225c43182c5098e1c4c83542c5873e42c41d141ad89d21c9403a810502da124400184c7073e0e8c268923d112e227c43187e50772247c5888377161d05b6086832d09d201cc0d6837306fa026c09587250bb208a428884eb06121ca402382c502d90cce0828491178a3d3444a85eb05422d6c08684e90bb212445e282f7065a04640d38085068e2eca150c13b020906b6086837302aa01cc29c800309220cb427482f705420cfc26287210e4606b40d79163058a0894273839b00f50bfe039806084b30f041d183cc820b041451d416984ba034a082c16917920f7c0b48bc905fe13a41a78baf04b22d54822887b092204340d38bbf067e0c9c08286df0de6021212cc16917920bfc274833302561c9412c83e50c060fdc14385d900ea252c58943e5869e2ebc5e580d30c6a166c589434f82d22f244c8811985fe13a4086918b090e0dcc08c85d882d31cb41a781691796438448187f9021a0dcc0a691f7162505a6396834f065e01cc7f6810d0ae60dcc0b482b687bf0bf451d43dd8a6a0ad21edc3a308a90f6607b83a3004108be36f822e879700846a083ca87af0e8c228402382b6008a184c50b06110f567e0818a82d3009c0b443258b560c921d0c44907410f4e1978568836714e41fa414b829606ca1e7c04d0c25042e00b810a875f0ebc2394395875e0e521cdc3af07350e5e1d7839680430f9401043cd87ba00821e5c3df00410e361c68020878b116401043c188c200821dac3cd00410e9e1e78020870b0e140104389871200821d2c3c100410e6630080208107020c010438b871600821c3c38700410d062f98020867b17f401042fb87ae008217cc3d500410bc61ed802085af0f2c01042b387b2008203dc07b004102060408020851b136401041df874e00820e6c3a5004103de272802081e305c415940d38976034c07882f10a42416c5678bcc81a703c406982f11876216c5a340f185e21244069828d05e21474265841505c21c9407880d3058e0a742678e591dea0ba427e833d09d2073476740f189220bc406984c301ee132c85988931a02077a069c0d301e106ce29d8073065e06cc7af83730eee0702161c13704490af61da8d90854f181c010429b88d60082144c01d0511032633c80c884ef1194010416f9b7a239c6fd40f39bee36ec06b8d8080fb08cc10890fc80a301f4086807d0a76014401d813d0646145c7f6829a80a301f40238c7500f614ec0b782251fda014203ec543008e01f41cc90d921e60be408d912b003a0bea03ec53b078a0f4c1e782770a8648dc02390ff11aa160c2b685710aea1c2c87e850f054e0af416b80030e5601f40f284c7046e02c405a810701e60a9215ec047246e150c13b83cf07a60f1487f88d50b060b7415342bb857a0aea153c70b053e0a9c00190fd0a1e15c41a082c3131a15d42b683af0c321e74174805d0b1a041a30cc2b70aaa058c0c1819f0ed23c3c43883151e2109de13b90ff1e85) (ReplayFast.packedGroup 6 0x69c0c1809f0196004400288d4835709d403c83a7058611c420f82c703550b0e13a828f019e01e40d382a504260a7415dc2c704890a961e283a5030618ac22b86890026274446a428f819e069c05c8237079e02c40024275819e01e41da83a7034e0f040d480d10ade162c2d782a504ea0a3c15d86c3066e042a15dc23702c6183a147c2a505760a3c15286b10d860684086880705d2224409c8e6e85770a3c361824302c639aa147c68d046e058c623860d0d5a159c40388910bca16e406d4275881a1a3435886c31d2a13548648f371b262b5479c41a9819e069c1e7825d046d042e6f08d6f01ae36aa084c4850742035c1b440cf8b56042c1e7811b019e04242d583cf00f20f0420e8fa70efe138a085c10900f2033c1e081a904ea0ba420e810f02160b1c0ab877f207a032c0088614821f043c83e4275883a07c20d4c41d03520ba40f8c2c3016506a608485ab00f2033c20e83a503e211ec81f81a90c29042603c841d074e0b5c084855f0c2a41f40088013019602cc17485d9047a05ba084c079019e0f0420e85ab074a0b5c08481f10f16198a0f8c61b1f89072621d8d6b01ae377a084c109044e01e40678165071a11e41d380070a7e0ed41d282d7034e07240f982d902ae0a740aa80cb051e109c36c82bb04e90726113806d032e05dc10a811f05d1042603c838d08f2033c1e0853f083a16ac1da83a705ae069c0e485350666111c0f8809502aa04242ca89b50efa3f1a199c53508f214fc623815b0f1616520e4c079074e069c22280dc819f107403c83a708e21af435c80cf0c2a11e403c83a7083a11c435e86b9034e03440018c4701ba058c01185ad06c607243b340cf8022004c02680cf01b9036e6ed8d6701b638e2191ce2f1ac2036c6ea431b8172157c11642ff9e363c8c3478f1e831f145428191db079e0ad2085c2b50a760b1a06ac47923b6016a03cc18f00f2069c06a82ff0ade0d2c20640d5831e042c03c81a7046e03542d583630d7201840238cf501b9076e0d3830d03b6060a16cc535023e0b620c7c25d00f1042e03c81a704ba110203cc10b075e06e420e841b00f104a663b8c5901ae325203cc1a700e6060c03c829d02520044009804f019605bc1638475056d04a60d38073030601e414e8199031e0ba408680ff044a15bc09488510735063e059817d096616041638e5880f30664039804700f23b7c03182e9031d05ce10782a900b9042e0b985ab083a0bfc03083950022004c02384d70216154418d43159b92382406b8d9282e705cc25985af05fe02cc2a8852f056a055c04d805b034e060c29e8975053a083c2bb83150022011c18dc0cb03550c562d7839b00c2122c0698707245e3c7c830868f10e10bfe02682fe82e7069c67b830d030614bc0b9805d06f6083c2b7839a82e7069c67b830d030614f42a881c1053a076c245845b0886034c34381730736011c0b741738ade16948b8820f02e606ca0edc39703b60e52186c04d00e60e5a16ac2d501a50bf64568dd71bb60c546ec426584ca1db406d8dd8803b00740848224831f063c3a142ed8bbe0892173c3c101a50b7e31285cf04150b66174817c85930eec24c83be858b03440d542bf857e0b2a158c2b103150b0e08d907c857b0a6c06942b19f2e3ae2098c13105d10a860218308851f12e4020427382360e6a135c701056d098e17a82a703e50536315814c84bf0af40c542599d6e246473b42538b2600ca122c0410972133a11ac06b019508c626f84d7073508be7028e010d1e380a114c23d0d120eca0f7c2b703810266179808501310736109821f0051071626f83a30795011602280d2837b095c12a85b0837701042798d79189e0c0428c862b1ae506b610b81ad062229d433a859c835b161c33a81c283570a740b741939bee3a1475882451d4105fe0d3822c8283069c0a0417b894a1b140694141888a123204bc0970b42168c0a0416d853a393a0a8c52f09be15520a6d277089d0506735876d1ce104ce24b8040820b0e6406940df8a061622028c3cd00a20082063c53502360ad205bc2770bdd02061f883d680ff14948a04041818e0104032810480cf122c06940418a82031c06f808100820bf4033407980fe01e429c82c3016d047e08783dc80830104025811f021a04b416f814102663d3444a85eb00f2021403f802b0a960bb40a841418082012c09681c500f202d208fc4dd021e4aac29a88e318d20104025812b025a0214164854b00c1012e16f817080831504150811f0a7612fc025810d12be02cc191804102aa0b9a08fc541054205045ac4081818e020408f4141a0b62d6a08fc5410542047c25f8984823f0434117811f029a3fe40b68f4d113e213c09580df093e118c0a382d1001e05020b6c10d02a20cbc1de825f09cd05460078bb0829b3fe408f8fed0265050681b8b168267003c5e1411f8266047c5e2905b178504ce099810d1e9a224c7d28ff90462416c5d88373029a47dc58b4133821a3d3444a85eb0bb20b7c17684628103031c2a0808081bf1504099846f01be043424880a70ab60d947a688931f4a333c1394127824e04a405a4133930a037e086813301be0df41b040df863604cc1fe80190ab6043406f4133826606f41b041338a8211bc248855b00ea02147a6889710c6132c24f83770dbe0efc2eb83f702760d9207cc0d30732)) (q (ReplayFast.packedGroup 6 0x9c2bd822101460502013c02705d1014e01382e900da060c1b683530106014c01381d7000e008c2338423014a0acc0218309057e3892052c023078a014c0688d5b1b9e035c6cf40a384e20aaa036c02705d214e4002806c80a7014c00280830046119c1fe8919058e3c2a029c02705d214e402e819d00460f14068823d00a6077c138832a8107008c233800507f609ac0d2406d8af601749064053800e008c29c8005020e17ec0418052800f06540cc81830b2e066c011800507fa17d40038259008215fc18089191ddd009e0028c69004e165c0524027800a31a4086806d09cd008e29c8005004e0ebc1f88435065e008c63480a3014b04340ba40a3804e14e400283af07e210d40118c69021a01b61978119034e0bcc14c402385d214e40028027075e0fc421a832f0bea008c05980431dbe018c84d8023004e0ebc1f88539000a10d406983fd044205940f48e671c4a38ac01e8da6804714e40028027075e0fc421a862f05d2028c01181c90919008e01380a30a720ba402e8005075e0fc421a844b02820594065806d0045028e29c8005004e0ebc1f88435065e17d2013c005004e139c0868005004e0ba42bd4023853a008a048c02f0af2171c0fc86ab01210276280850d085d02663a282088123069c0c1408f809e09ca014c065000a00a405e8739094100b610781828053034c016807300ca1504002808f012200a446780eb02960e6c068804701321512048c01f032e009400b819901963b7c6f28d9b1c0a378c1428d54811f16ac2d28443045d00a629e8005011601bc014854f06f608c2037c73921ae12d403783a90196082c04f81b30db60a740478040811714e4039836d059900a603980d1000a034c016854500ca15040d3808b008e013c6aa80ff00520242045c0d101a6151464580650a7a15041cd83d3057e022c04ccd55012306b4020408b836a3b7a016c07301a60ff40028123022e03440488319005a37a470286110d260be4700402d800a034418c81a7012a35d46d98e7905f2022c01b802d1da9025606281bc8123001408b80d1053a14e40398005012205943158432812301cc00281a701e6073c0c9408f9dd614b41808eb0811b085c106809104ce023c0468d9a8123378c06b8dac80f31b2416a407189ae137417440239b7a3c8c6c18ea3050a3aca002c29d00f2001422f807101a21544297829b04ee14f41da83a705ae024404a816f0abe058c0ad80231f8e1df4564409588f2157c094409181a61a1c17f407180e201e416b80050a5e155c02e829b08be09dc29e83a5074e069c9068091045a0c6c23c809502be3f1c3bf814502ee02640978609098d0266068823d0645025623c80a51591024603c800504ee089c0f8407180f2001414d807101a6117c1da86870942034421c407180ca001604a807100f20b5c0028099034e01e41d380cf000a0e3404882e881330b743c5823d0072396204ac491000901c6002849100f200141c283a7034e0ed40fb825d08e214fc43c81f301320e341c58479074a0b5c04e815502be085404a8fa700e20cac0df86d1098d027603c8005074e069c067838d01220ba40a74099834e01e41d380cf000a0e3404882e9022102460488183023e06640ab8289042902461798171024e2dca002c079076a0244002825d0131024605183cf0ada02c4039809d019e01e41d283a7034e0ba40268091067614ec16983ef0d8611c415b818108ae032c036826281230ba402680a3079e02740678079076a0e9c0d380d5085602447328e691c46243c4038891027239b435689d0812301e41d383b5019e0274174804d01aa042406983c10d860344048876d04ca38da084c2e9009a03c634682c681ab0ba416383c10d5a034417e404d853a3962002c0d501460f3c2ba80b1009a027403c83b5074e0b5c14b814301e2052413d82b7000a399a06ac0a3013a0ba40b183268147033c03c83a5034e060c05181a901aa0f1446a818f0022004c06584570c4e16cc08440d58006028c0d484710826106c03c80cf013a069c06a8183074a0e9c16b8173056a05f428c81310c52142436b810882e7160416382c48147069c067823704ba01e41c3856f034e033c0c18471034214fc0b9809b00b6028a0b9c1a1034e033c2b781730305068603c838708e2069c0678183074a140c2b0856f19e9042604e810923b602cc19382e8821301e4067809d0352069c06a818303320ed41d382d708360f1407f810904da07ba084c0d101a60b1c00383150486042434788ad1bbe325c706815902620b7c2e840d5874e143c06a833b078a0b1c0688128813b06840d380cf0b5e0f3c0c181990352034c03c83b5074a0e9c16b8627040a0a7417f82c70a76027405982e9038211c446a82691f8907061c482f305d902762d783cf053a01e41d3809d078a06ac06881590b2106860d380cf0b5e0f3c0c181a900f20e9c14e81a0835715f41548372834333d40b7826b058d001614e800504ea069c0d082c71d150686002827501a6033c03c81a706761d94020840d0a663a1c73d868f06023a2473986870896084c152400584ea033c03c8593000a1da40e0833b056e1cb414e81a11006201c45e88910bce16dc2b285b903021bac790400584ea0a3c03c83b5074e069c0d580050162084c065806d03e60aec16e823c800b01e406883c5019e) (ReplayFast.packedGroup 6 0x8e7a58893112a3e9441a8d6d0082054c1898d5906221d5c2498fda80330114000806309223fb44e680230031018e000873505720102029c001006e0b92023c001006e1d8a007c037001e00240238053010d01560868fd7024e02ca029c037019e130480e89030ff2049401b911d0435011e01b800f0012124401b800f0436000401b800f001201040a985130e4a0bac09580cf09821d5427485bd0186274c14e858500160ddc0238f091bea348421e404780020c940ed400f8002003c11d80458a3e0112007c00f0186011c1ae80010b8216fc067827908b9011e000800f009604ac023853506ba170417581130192048c2e1404786ba00044c18734801f0004007855d008b2b3c020400f8002003c26980190bd216ec3e88040801713a4173800a803f000401b801f071e103c1ae81c2803f00dc174803d02da001401b801f142a0b9c128894b02d238f403a806d04fd00f646c8040806f0004032852f006e028c2a085e3085900de2f1800100ca103c03280450b0e0af4561803710ee24040329247038500de03287530eaa045c1e8400b800204ac1d1853f020a002c1ec872505d623ac023813f0ce100d614e8dfa8067000449f402994ea032450d40238002003c611401f942a03245374009800200242de400b81ee03e2004c0150239001e08e8001095a0b3a000c0d9001201cc0008007003e034401a8029086200dc0b2800b1c0a37a43498e008017001c0398009006a00a4218803702ca069c29c842f049a081c00f80d10a7a002c0218353013a01940458067012a00cc0b0854f00463b7a01bc07302fe002400f80d1034e14e401a853d0052002c0e7829d000e064a01ac00900ce03c4019c0730002001c1fe807901d2371c79781a702ca3a4c1298eba803f001c0458539001201cc29f873921ae42ac1d5835301960094037400980ce0024078800700023cbc0398dc707fa069c74980370b26078401988051d761f7405780890d11002e0398001000e169c21783d50ab2145406b81ba8013499c2958073000e0fc44b1842f06a6069c00580470462155400f844512aa002200fc0070a5601cc1f8842f008e01a404080651dbd002600380730a560fc4217800b008e258c1a9823100d2069c020844503ca3e6c2a980cb0a96055c1b6835324d2000403380eb005e0d5401a8425050e0022005c52b00ce001c00f810900e6069c25e8963088a3e6c4aa800a803f01cc4b1836d0d99002e0038073034e0004079800b089a137c010400b80e6000400383fd1e1a36ec758803d1d090006005800100e6079c2e4400b800202640f38073000207ac00388328003014c0f48073000e000427980d10016018a000c0730a7201540038063000242ac097800b8a72001c03990ab0b420fc421780550116019c0058131011a14440ab80cb0022007c03583ab029e01bc2e38106811b14e40038073215616841f8842f011e0dca000c0d1000e022c020805500a6002c0398063012202342ff8741050610a412481a703a2019c098853909220dbc14f839b0db600045ec8430811b019c00392bf0206150425080d1035a3552031c2a70016019c01780548017001c0d38e9307fa01cc0458dc7006e07ec40287dd001602bc75d8089041d014e02a80d3011a018c00385390aa612bc05b8c5100ca01cc2e485a1028a171c86b80531065018e04680d3000e01cc05d883300c60aac0ec813705d10236069800700e60232098c53d01e1034e039817f00e6057c29c8055000e18ac21780d3086e00a2069c05500ce03c202ac0d3000e01540d38073030618ac4ab40d380e6034a06cc0070261023676e80d91b8d000600381e9012202340004161800e0ff473c89191da1019e197800702de07340c8816100ce06aa0b0c00702de07341978537215611dc0b092670051058629b8007065e05bc0e6843305a61c04013816082df0cbc0afc0730b91001e039800680471a3401140d38b9a034a048c68d012100a63468028829f1a3415f414b8d1a06e20a4c68d08e10516346922e82871a342fb41398d1a0b6a098c2af01a504be34683e682531a340a241238406034a08fc1ed01a5040e346810282330dc406941178616034a088c68d078d042e3468ac882131a341db41078d1a0a0207fc68d13a103ae34685b281bb1a3420840d58d1a1652067cad901a5033634688a6818b1a3420b40a58d1a3e12051d0eb01a5020e346819e80db1afc06940558d6e034a017c68d0595009e34682b6801314a4004830119fd008e00f82bf0369001e002800704ee01940118055005e009c1b683f3076100be003827708b6019401180530916034c0028353035e00bc2bd82370aa207a42508e0b1c121a3c7064055803e005c76f4027804e001c13b845b00ca008c029829d094237ea013c023004e001c24585510a9a0afc21182a10165014e03190b91dbd008e0118027800e00140a5832f0aa215ea011c0050046001c0d3853921460a2c0c1853d076214342c74023800e116c0d3802301a2019400283fd021603740b284a11b3a37fc02a8de68047001c22d848b0a7a14e400285510a9a108c2bd805d0a220d4c1b68023019a024c00f82be8047001c2a88041000a15ec317848b01a6019422d8277091a06dc1278023004e29d41888586804f19d48cf831e8047070c1888a1a800f0014011800700a6))) (q (q (ReplayFast.packedGroup 6 0x148c037804a800700ac01d806500aa000c02982a72111020e1789162800700dc015803b00aa3f3c03d852300de012c1d1800280df00dc07b8040809700ac0328041159e1612001c53b005600ec02a806f0e4a04ac02584630a12020c0478003098d023e23e870100f901be032834107ee4224380805280ab00dc015802500ca0154020403b806e00940158065008200ec02ac00723ae002201dc02b00aa04ac175803b0a6a31a408982a300c100ee01b802b00ca04bc03d803b06ee0a747844055806e00ac032812f06723c540298fcf00f60ddc784803b861a01ba015c04102a61d7406281c2804b010402a80930a6200941c78f4d11263e2c04781c2804b00dc2a08055012614c4020875d01fa00ec27083d1022200ac01281ff0dbe218447e83c30f1e0b8447584a30bae0d12049c11b00aa010446c838f0cda0014625405580822364032800900ca178402a407b80ca010446c85128077150403d402b87a200ec0158586803f00dc3aa852700da1dbc12d801f11d9023601b87550a4e01b4074813d0e92497436f8713105e1dba045c4c102761772041c34d0dfa0cea03fc12f072204b2017c02f004101ee6bd80fc803300dc00c811480df069c092802d0ada16942d585af0136060c19d808300a6002a02ec12d01123b62010c021000a0f8a021c6df06f100ae01b87550a4e14bc1f580bb01fe093c02e8869021a04c405480b3031205040aa804304e200aa024c2a7008900ee22f8150805f175c04a4019807600bc00c808d168500ee00c8014805f002400cc04101b2010400c8f4b11263e948388048803301043ab80190ed200e4293806d2422224c44a8d6d243a1dbc766852700da1da40b68e6b196e391400280b51a32025c72e84010246369c1c080a71c4900660208769003200bc01d806f00f613ec81f83f880f700bc01d800909a61f42037c0090eae01bc373810680df047426587d080771da40178019007601bc373804880df1da400c802f009208ac29382d1066214d408d828d00124844045889680771d5c293806d0ede23d47f9821b241e3d3490884c9066213ea017c2d10622232c04e400f825a01141d1807b026a00ec00784c6805b013c0944025899a01b41bb807f0eae010200dc15902ce034a00cc01903ce00642d182f505260a4413e8119003600e401286fb021e02e401181f9026d009600d8291052600642d182f504de1c440f582f308fa0c7417481190162168c01c8003188e08d4078816c80370a4408c8293000600642d182f50a5e006c95980a504de1c4405c812303d6075423e831d0da6122405884df014603cc04985570c1e11a4032854101b603f404390d1092a37446ae85990495006e148811900320bd434082c1005e233a00cc2f5005e01bc297853d00320bd400d88cf0aa6029425582930522060c04d89750015006e148800500de006417a801b0526312c95980a50059006e00c806f0a5e006c009802505260892037c019052649f4059401985260bd400c8039052209f407d806f021f087414e824480df00e405c817b010601bc011826e81f7006417a803904fa0b7410983390489008e0978005004501be7988edd00de3cba00cc0b105ba09f4148852f0a7a0bd400c815b01f6043c2d480a508f2034a087c133017103ee1098339005e091200cc2dd04fa0a4417a80fb256602942068213003103ee34080050cd903a612f8045825e0112046c08701020232051c45f023d02360519077011902be2d580af013203ea022c12d000a0e8c302403d874604b201bc03d006e01043ae8153018a011201bc04100ca1d740a980c5006d002e074800a80030004087413786ae002a099c229001504c68d9800a80c30004030412f8002052c005412d801600040a4412980020e5a092c00107290146000805082470514005411f8002071208cc00b0002050a08bc00b000204e2088c0010be2002a086c00b000204a2085c6f100150426171800a820f074c0054105800211b2081c37f001503fe38b800a81fb000421640f989b6002a07bc3c9001503ce00080fc81e3044400540ef8016000408540eb903a002a06ec0ff001503661af800a81ab037400540d38016000406a40cf800241f2066c43f001503265bd800a818b2e2c00540bba16e002a05bc0011fed02d60058001019902be062800a814b0004052800a814f002c00080ee81474374005409d8c8a002a04cc00b000219fa04ad1b70015024600091da811f48ec005408d9ed6002a045c9890015020e041800a8113499c005408784ae002a040c673001501e6319800a80e718c4005406f8d2a002a036c635001501ae34c800a80d31a6c00540678d3a002a031c255001500be017800a80a703c40054027804e002a023c69f001501160008a0e806f00045964023851a318200fc62d010d006619c8132801f11fc05a400b803e0064005802300820bdc086800f000212440bc831106b620e447683508047002c007804120e6011a005c001021a00dc02081530046307c23684910dc60d6c5c4875d185e2e1c42f887b258a1c940538c2900ea002c1bb86f305921b7c2eb83668047033c3718053025a012c08f81a702d202d408c4019803e003c09d80190a42416c02280230002416c24d8b2e808b000400f8019001e1244022873504460102022c01f001e006482d85210276) (ReplayFast.packedGroup 6 0xb40068817108200cc3fe885300460c1c1828029110e3aa446381cf004100ce7a08e92801b001c09681a71d2600347944029860e0c1444381a3118e1ff43508068803f001c0968019034e3a4c794803f09da34fc1278f31006e00f4019801f04263aec0d187fd1006214c7e5841900460c1c18288870fbe231c0108075039e03848468ea88043093c0c585d703a2019c8268ea88033001c010812d003100960128028808f00944564045804a03aa01bc95b006d010e7b28036800723dc0014015802a00da01ec407006d00ee055803680730ddc01b403387fe00da016c401006d00ae2028036804f00944994023804a0c5a00fc403006d00760128a88802f009450d4013804a28ba008c0251671003e0128b44800f00dc009800f0002117c1d18053002e02d400e822102ca03540088007015602b41748e671c4a38ac73781c70c2e1ff47e580810401005e000845f0026014c007801f002e39aa00fc037003e001420380171cb9007e00b8da68027003c000845f0026014c00ec003010e38f400bc01f05d1004e00080a9001e117c1d1821f0023000c0128037010e001c174801100ea011401c8105087638947a4807900ae0612008c037004a000c04380e71505003e000845f05e20ed40078011004a000c01b85d7010e0a9c01c81050a3e152444c88cd008e18bc203815d047207440ee8ea712a63a3a008c00108be0bc400782a7002200e401182d902b2369a008c003004a00dc2eb8087054e00e4082823f1b6a354428f8f49020604240e881dd00f236bc1258daa801f000c01b802501520004043845f001e0a9c2f681051e92009401b80c316923b34026400f804a000c086800f00020bec178808708be0a9c01c8105188e0ba40b18127028e0b44120400f800600dc01280a90002021c22f80bd1e920a9c0824001834e003c00080110236033a008c00f000216ac00982270136037c008845307ae114430d809900c2049425783a9002e12047e340118002004400740018082000c0438001003a05b40c181630152054c43380bf053a3c3c7588e851c2e06c444e401d802605b40158167001e084c0cc8027003a046c06e8090803b013c42683db003a00b2015c0130426003c1ba80010a7e016c04d80df0056141c4ba802708a500ae01b802501be026c0b682b5136a14bc29d8b45167e3b340c380431691004e001800f02da021c29f8cfb0026000c0438cfb0a7e16ac015821d022e00cc0ac80c7019d00ce29d809b05dd00ae00185ab010e14fc18d822d0a6a01c40b1815b084203bc3bf8edc801f00940018037000205b4043800f0a363b4473c836b031a00fc01580331d5608b405481631c26068c3fe88031f961fb420c831702a60c1c43380bf0f6e080409083ed1ab21fcc39d81008067000c01280871cf2146c07a8003006e0094043821d1b66100420286211cf200fc0c6859f06d633e428d8153088a068c6f487fd10061edc45e81211ab21fcc7d287cb11260c0c3af87610a923b042b580150b6e1bac76d85a903e900ae0018087001e33ec0b6853f002708dc05c80b102b605ac2c7400f8002004c015822702ca00cc01d81cf001d00ee009802b02ca0a740c9400f83a20f54158855901ae36146bc8301001d00ce009802b02ca089c2a384f50a8a13cc27881cf04c213fa015c037218205b4000802b1d1a37f479380c1017e00cc6df80ad01ae3d0425387fd03d2073c4298f2525023a92019c03700e6058c1098e1b1d6a499444e400f804a0c5c420883d1f6e3f2c0d1800e8057000414e80371bee3a1478780bf0346101c3fe8dbb1f96084c40f8eb08027000c01b816d12aa02f4043801302a645a47848d230a5a219c3f984050802101c3e58f0f060e0594758401382da2554296802502da25540008317108220f47db8fcb001e068c784400f9d1a003c6d4840b04261f1473a400f806e02ac20381fd1d22059473a40018002004c0208003006e030c0b6808702a641c441d87f701521f8c46680e500ea00ac1f084451da2003c2eb81cb0432101c0358e99048e3aaa015c0370006021c4aa84831e12175c20380468027030c009400181860004009c29d1bed00060018375005602a404385d502da14fc00985050a2e009c04d85ab01a6013c00080610ef217e4174402b800600dc41d891d09de13e43f04013800600dc1ba80870baa05b429f8011004e02a402f883b123a0fa494440118a7e004c00880ca8027004c0ab80a1136a02da008c011016e00cc1c980ae804f069c0c1809f01960eac0a64025808200dc00180870622461c04e4021810e000a00fc009025e001a00dc12f009100660298edc801f00dc8108ed6801304bc01e400788c602140104003806e009401580650076000c19c804b0a7e001c029808b00323c54699806d05ee007c0028f1f0dbe0234853801b20ea020a003c037004a00ac0208003067201940078f15000a31a403d8523004e001c45f8008804f00ac190800f8a7600ac0328027065a0144002800f0e7e1cf43918721061e08440d785b4801f01440158065004e00ec007833d00a9003e028802b00ca009c196804b0a7e00ec231800f0e02078a02ac32d0a7601943a08745068201f4119847d00fe0ca4156405180560194013803b00960e8c23182a700a1012e01b802b00060ce4032812d1e2a014c0138fcf00f6)) (q (ReplayFast.packedGroup 3 0x117c0004003800e01940018016800f000c003812f0002002c00880450085002e0078003800e000c097800101a2011c0298e0680070194297854100c6009c0618015003a13840128d010006042c00087df118e0b4400980e3012a1c9405485d701da1d342a88294800f002c00380450112034402392e08017014c00f800d000e04b40d380191d523cc47498feb100a1f5c044800b05f23644018805900ed006600f8019000e04b40d380210306209c0238e06804304b493881d10015007e0068007025a16ac04c80451e650036003812d0032069c74984ed1a7e093c794859f007e007c317822702ca371c75d803b0056) (q (ReplayFast.packedGroup 2 0x540048b43000a0002004c001001204bc68080c908c6231c03a802e800f000c0078a14800b04bc042801a8007000c2a08065000a001c00587990942034401a4005800601940088cc70f3200143288041053a00347858039142500462a0801500ca2864007c041001b054c3ae80c4801700540668a72800f) (ReplayFast.packedGroup 1 0x10446c8003000e000404480f9000a018c061812d00ba03442478df6800b00040668b328003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29983 : (runProg 6 (evenMask 217) (s29983,get4 s29983 0) p29983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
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
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h16 h22 h31 h40 h63 h64 h78 h79 h84 h87 h90 h93 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1065 u22 22),(R (R Z4962 u12 12) u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1950,Z5786,Z1950,Z1950⟩,⟨Z2671,(R Z7158 u40 40),Z2671,Z2671⟩⟩,⟨⟨Z182,Z3712,Z182,Z182⟩,⟨(R u90 Z1340 90),(R Z5048 u12 12),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2155,Z6120,Z2155,Z2155⟩,⟨(R Z2834 u127 127),(R Z7455 u40 40),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z3884,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1471,(R Z5504 u22 22),Z1471,Z1471⟩,⟨(R u109 Z2314 109),Z6508,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2985 90),(R Z7790 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z4524 u93 93),(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1755,Z5696,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R Z6857 u31 31) u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,(R Z4993 u12 12),Z1134,Z1134⟩,⟨Z1984,Z5832,Z1984,Z1984⟩,⟨(R u113 Z2714 113),(R Z7303 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1356 90),(R (R Z5443 u22 22) u93 93),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2218 43),(R Z6212 u40 40),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2867,(R (R Z7540 u31 31) u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R Z4090 u12 12),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨(R u78 Z1559 78),(R Z5546 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2332 45),(R Z6602 u31 31),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3028 107),(R Z7815 u31 31),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4558,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u43 Z1789 43),(R Z5719 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R Z6920 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,(R (R Z5010 u12 12) u93 93),Z1155,Z1155⟩,⟨(R (R Z2021 u40 40) u47 47),Z5964,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨(R Z2760 u22 22),(R (R Z7354 u16 16) u31 31),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3820,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1397,(R (R Z5462 u22 22) u93 93),Z1397,Z1397⟩,⟨(R u107 Z2238 107),Z6350,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2885,(R Z7637 u40 40),Z2885,Z2885⟩⟩,⟨⟨Z612,(R Z4332 u22 22),Z612,Z612⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z5577 u87 87),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,Z3089⟩,⟨⟨Z982,Z4612,Z982,Z982⟩,⟨Z1864,(R Z5739 u93 93),Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R Z7022 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1245 84),(R Z5029 u12 12),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2081,Z6048,Z2081,Z2081⟩,⟨Z2780,(R (R Z7385 u16 16) u40 40),Z2780,Z2780⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3860,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u90 Z1443 90),(R Z5484 u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2274 107),(R Z6426 u40 40),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2947,(R Z7681 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u78 Z705 78),Z4474,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1671,Z5667,Z1671,Z1671⟩,⟨(R u49 Z2492 49),(R (R Z6771 u16 16) u31 31),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u84 Z1030 84),Z4698,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1886,Z5764,Z1886,Z1886⟩,⟨Z2645,(R Z7081 u64 64),Z2645,Z2645⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z4968 u12 12) u87 87) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1964 u40 40),Z5802,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2675,(R Z7166 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z194,Z3733,Z194,Z194⟩,⟨(R u90 Z1344 90),(R Z5054 u12 12),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2178,Z6144,Z2178,Z2178⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7465 u31 31),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4064 u12 12) u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1489 u31 31),(R Z5530 u87 87),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u109 Z2320 109),Z6552,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2989,(R (R Z7797 u31 31) u40 40),Z2989,Z2989⟩⟩,⟨⟨Z822,(R Z4529 u93 93),Z822,Z822⟩,⟨Z1770,Z5702,Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R Z6869 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,(R Z4997 u12 12),Z1138,Z1138⟩,⟨Z1988,Z5845,Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R (R Z7324 u16 16) u31 31),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z247,Z3793,Z247,Z247⟩,⟨Z1360,(R Z5448 u22 22),Z1360,Z1360⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6242 u16 16),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2872,(R (R Z7556 u40 40) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z547 107),(R Z4096 u12 12),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1563 90),(R Z5556 u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2356 109),(R Z6610 u31 31),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3045 107),(R (R Z7822 u40 40) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4572,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u107 Z1827 107),(R Z5723 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),(R Z6940 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1164,(R Z5015 u12 12),Z1164,Z1164⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨Z2768,(R Z7363 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z320 15),Z3827,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1408,(R Z5467 u22 22),Z1408,Z1408⟩,⟨Z2242,(R Z6372 u31 31),Z2242,Z2242⟩,⟨Z2891,(R Z7662 u31 31),Z2891,Z2891⟩⟩,⟨⟨Z616,(R Z4360 u22 22),Z616,Z616⟩,⟨Z1658,(R Z5584 u87 87),Z1658,Z1658⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z6696,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,Z3100⟩,⟨⟨(R u84 Z1018 84),Z4636,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1870,(R Z5744 u93 93),Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R Z7030 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1276 u26 26),(R Z5033 u12 12),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2089,(R Z6070 u31 31),Z2089,Z2089⟩,⟨Z2784,(R Z7393 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u84 Z1448 84),(R Z5489 u22 22),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2278 107),Z6434,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2963,(R Z7704 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u78 Z711 78),Z4487,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1677,Z5675,Z1677,Z1677⟩,⟨(R u49 Z2502 49),(R Z6777 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3158⟩,⟨⟨(R u84 Z1034 84),Z4712,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1890,Z5769,Z1890,Z1890⟩,⟨(R Z2653 u20 20),(R Z7112 u40 40),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1122,(R (R Z4972 u12 12) u87 87),Z1122,Z1122⟩,⟨(R Z1969 u40 40),Z5808,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u49 Z2687 49),(R (R Z7180 u16 16) u31 31),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3756,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1348 90),(R (R Z5422 u22 22) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,Z6156,Z2204,Z2204⟩,⟨Z2844,(R Z7475 u40 40),Z2844,Z2844⟩⟩,⟨⟨(R u90 Z499 90),(R Z4076 u12 12),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1523,(R (R Z5536 u87 87) u93 93),Z1523,Z1523⟩,⟨(R u109 Z2324 109),(R Z6578 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2993,(R (R Z7805 u31 31) u40 40),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4534 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,(R Z5710 u93 93),Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R (R Z6873 u40 40) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,(R (R Z5002 u12 12) u93 93),Z1144,Z1144⟩,⟨Z1992,Z5858,Z1992,Z1992⟩,⟨Z2737,(R Z7336 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u78 Z281 78),Z3799,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1383 u31 31),(R Z5452 u22 22),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2229 107),(R (R Z6270 u16 16) u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2876,(R (R Z7606 u31 31) u40 40),Z2876,Z2876⟩⟩,⟨⟨Z592,(R Z4112 u12 12),Z592,Z592⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),(R Z5564 u87 87),(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u109 Z2360 109),(R Z6620 u31 31),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3067,(R (R Z7839 u40 40) u64 64),Z3067,Z3067⟩⟩,⟨⟨Z936,Z4582,Z936,Z936⟩,⟨Z1840,(R Z5729 u93 93),Z1840,Z1840⟩,⟨(R u113 Z2557 113),(R Z6965 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1209 8),(R Z5019 u12 12),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2044,(R Z6008 u40 40),Z2044,Z2044⟩,⟨Z2772,(R (R Z7372 u16 16) u31 31),Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3831,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1413,(R Z5471 u22 22),Z1413,Z1413⟩,⟨(R u43 Z2247 43),Z6402,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2921 113),(R Z7667 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R Z4388 u87 87),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨Z1662,(R Z5656 u93 93),Z1662,Z1662⟩,⟨Z2481,(R Z6730 u64 64),Z2481,Z2481⟩,Z3104⟩,⟨⟨(R u84 Z1022 84),Z4652,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1877,(R Z5750 u93 93),Z1877,Z1877⟩,⟨(R u113 Z2613 113),(R Z7056 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1284 90),(R Z5038 u12 12),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2099 u72 72),Z6084,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u63 Z2795 63),(R (R Z7397 u16 16) u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1452 90),(R Z5494 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2306 45),Z6444,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2972 u26 26),(R Z7740 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 Z720 78),Z4500,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5682,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6800 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z1038 84),(R (R Z4954 u12 12) u22 22),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1918 109),Z5775,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2661 84),(R Z7139 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R (R Z4976 u12 12) u87 87),Z1128,Z1128⟩,⟨Z1979,Z5818,Z1979,Z1979⟩,⟨(R u49 Z2700 49),(R (R Z7271 u31 31) u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1352 90),(R (R Z5426 u22 22) u87 87),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2212 43),Z6182,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2863 u40 40),(R Z7506 u40 40),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4080 u12 12) u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5540 u87 87) u93 93),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2328 109),Z6592,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7809 u31 31),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4540 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,(R Z5714 u93 93),Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R Z6885 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1149,(R (R Z5006 u12 12) u93 93),Z1149,Z1149⟩,⟨Z1996,Z5866,Z1996,Z1996⟩,⟨Z2755,(R Z7340 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R u78 Z293 78),Z3813,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1388,(R (R Z5458 u22 22) u93 93),Z1388,Z1388⟩,⟨(R u107 Z2234 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2880,(R Z7618 u40 40),Z2880,Z2880⟩⟩,⟨⟨Z605,(R (R Z4314 u22 22) u87 87),Z605,Z605⟩,⟨(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R Z5570 u87 87),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6648,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3077 u64 64),(R Z7847 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4601,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1859 u40 40),(R Z5734 u93 93),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2576 49),(R Z7008 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1223 u20 20) u22 22),(R Z5024 u12 12),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z2076,(R Z6026 u64 64),Z2076,Z2076⟩,⟨Z2776,(R (R (R Z7376 u16 16) u31 31) u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z356 8),Z3848,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u26 26),(R Z5477 u22 22),(R (R (R Z1437 u12 12) u20 20) u26 26),(R (R (R Z1437 u12 12) u20 20) u26 26)⟩,⟨(R u107 Z2270 107),(R Z6418 u31 31),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2934 113),(R Z7675 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4408 u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1666,(R Z5660 u93 93),Z1666,Z1666⟩,⟨Z2485,(R Z6758 u40 40),Z2485,Z2485⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R u84 Z1026 84),Z4684,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1881,Z5758,Z1881,Z1881⟩,⟨Z2633,(R Z7064 u16 16),Z2633,Z2633⟩,Z3372⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3686,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1335 90),(R Z5043 u12 12),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6100 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u63 Z2807 63),(R Z7428 u40 40),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨(R u84 Z1456 84),(R Z5499 u22 22),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2310 45),(R Z6469 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2979 90),(R (R Z7775 u31 31) u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R Z4515 u93 93),(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1743,Z5688,Z1743,Z1743⟩,⟨(R u113 Z2512 113),(R Z6833 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3186⟩,⟨⟨Z1042,(R (R Z4958 u12 12) u22 22),Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z5780,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2666,(R Z7149 u31 31),Z2666,Z2666⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1067 u22 22),(R (R Z4963 u12 12) u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1960,Z5791,Z1960,Z1960⟩,⟨(R u84 Z2672 84),(R Z7159 u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u84 Z183 84),Z3713,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1341 90),(R Z5049 u12 12),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2175,Z6132,Z2175,Z2175⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7460 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z486 78),Z3885,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1473,(R Z5506 u22 22),Z1473,Z1473⟩,⟨(R u109 Z2315 109),Z6524,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,(R Z7793 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z815 78),(R Z4525 u93 93),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1756,Z5698,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R (R Z6862 u31 31) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R Z4994 u12 12),Z1135,Z1135⟩,⟨Z1985,Z5835,Z1985,Z1985⟩,⟨(R u113 Z2718 113),(R Z7305 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1357 90),(R Z5444 u22 22),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2222 43),Z6216,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2868,(R (R Z7545 u31 31) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z4092 u12 12),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1560,(R Z5547 u87 87),Z1560,Z1560⟩,⟨(R u45 Z2334 45),(R (R Z6605 u31 31) u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3033 107),(R (R Z7816 u31 31) u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4560,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u107 Z1815 107),(R Z5720 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),(R Z6923 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R Z5012 u12 12),Z1158,Z1158⟩,⟨(R Z2022 u47 47),Z5978,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2762,(R Z7358 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3823,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1398,(R Z5464 u22 22),Z1398,Z1398⟩,⟨(R u107 Z2239 107),Z6352,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2886,(R Z7652 u31 31),Z2886,Z2886⟩⟩,⟨⟨Z613,(R Z4336 u22 22),Z613,Z613⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5578 u87 87),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z6680,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,Z3091⟩,⟨⟨(R Z988 u87 87),Z4616,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1866,(R Z5740 u93 93),Z1866,Z1866⟩,⟨(R u49 Z2590 49),(R Z7023 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5030 u12 12),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨Z2781,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2781,Z2781⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3861,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1445,(R Z5485 u22 22),Z1445,Z1445⟩,⟨(R u107 Z2275 107),(R Z6428 u40 40),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2949,(R Z7684 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z708 78),Z4476,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1672,Z5668,Z1672,Z1672⟩,⟨(R u49 Z2495 49),(R (R Z6773 u16 16) u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1031 84),Z4700,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1887,Z5765,Z1887,Z1887⟩,⟨(R Z2650 u20 20),(R Z7089 u40 40),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1091 u87 87),(R (R Z4969 u12 12) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1965 u40 40),Z5804,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2681,(R Z7169 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),Z3735,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1345 90),(R (R Z5419 u22 22) u87 87),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2201,(R Z6146 u40 40),Z2201,Z2201⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7467 u31 31) u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4065 u12 12) u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1490 u31 31),(R (R Z5532 u87 87) u93 93),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u109 Z2321 109),(R Z6570 u31 31),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u90 Z2990 90),(R (R Z7802 u31 31) u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R Z4530 u93 93),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1771,Z5703,Z1771,Z1771⟩,⟨Z2522,(R Z6870 u40 40),Z2522,Z2522⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R Z4998 u12 12),Z1140,Z1140⟩,⟨Z1989,Z5850,Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3794,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1362,(R Z5449 u22 22),Z1362,Z1362⟩,⟨(R u107 Z2226 107),(R Z6248 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2873,(R Z7572 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z548 107),(R Z4100 u12 12),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5557 u87 87),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2357 109),(R Z6612 u31 31),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3047 u127 127),(R Z7826 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4574,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u107 Z1828 107),(R Z5725 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),(R Z6945 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z5016 u12 12),Z1167,Z1167⟩,⟨Z2032,(R Z6000 u31 31),Z2032,Z2032⟩,⟨Z2769,(R (R Z7369 u16 16) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3828,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1409,(R Z5468 u22 22),Z1409,Z1409⟩,⟨(R u43 Z2243 43),Z6376,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2892,(R Z7663 u31 31),Z2892,Z2892⟩⟩,⟨⟨Z617,(R (R Z4380 u87 87) u93 93),Z617,Z617⟩,⟨Z1659,(R Z5653 u93 93),Z1659,Z1659⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6700 u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,Z3101⟩,⟨⟨(R u84 Z1019 84),Z4640,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1874,(R Z5745 u93 93),Z1874,Z1874⟩,⟨(R u113 Z2604 113),(R Z7033 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1278 u26 26),(R Z5034 u12 12),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2092,(R Z6072 u31 31),Z2092,Z2092⟩,⟨Z2785,(R (R Z7394 u16 16) u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1449,(R Z5490 u22 22),Z1449,Z1449⟩,⟨(R u45 Z2299 45),Z6438,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2968 u26 26),(R (R Z7706 u31 31) u40 40),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z712 78),Z4488,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5676,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3163⟩,⟨⟨(R u84 Z1035 84),Z4716,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1892 45),Z5770,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2654 u20 20),Z7115,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R (R Z4973 u12 12) u87 87),Z1124,Z1124⟩,⟨Z1970,Z5809,Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R Z7232 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1349 90),(R (R Z5423 u22 22) u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2205,Z6160,Z2205,Z2205⟩,⟨Z2847,(R (R Z7478 u40 40) u64 64),Z2847,Z2847⟩⟩,⟨⟨Z500,(R (R Z4077 u12 12) u93 93),Z500,Z500⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5537 u87 87) u93 93),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2325 109),(R Z6580 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,(R (R Z7806 u31 31) u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4536 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1777,(R Z5711 u93 93),Z1777,Z1777⟩,⟨(R u49 Z2526 49),(R Z6877 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,(R (R Z5003 u12 12) u93 93),Z1145,Z1145⟩,⟨Z1993,Z5860,Z1993,Z1993⟩,⟨Z2746,(R (R Z7337 u16 16) u40 40),Z2746,Z2746⟩⟩,⟨⟨(R u78 Z282 78),Z3800,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1384,(R (R Z5454 u22 22) u93 93),Z1384,Z1384⟩,⟨(R u107 Z2230 107),(R Z6276 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2877,(R (R Z7611 u31 31) u64 64),Z2877,Z2877⟩⟩,⟨⟨Z596,(R Z4114 u12 12),Z596,Z596⟩,⟨(R (R (R Z1621 u79 79) u93 93) u127 127),(R Z5567 u87 87),(R (R (R Z1621 u79 79) u93 93) u127 127),(R (R (R Z1621 u79 79) u93 93) u127 127)⟩,⟨(R u109 Z2361 109),(R (R Z6626 u31 31) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3073 u64 64),(R (R Z7841 u40 40) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4584,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1851,(R Z5730 u93 93),Z1851,Z1851⟩,⟨(R u113 Z2558 113),(R Z6976 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨Z1210,(R Z5021 u12 12),Z1210,Z1210⟩,⟨Z2046,Z6016,Z2046,Z2046⟩,⟨Z2773,(R (R Z7373 u16 16) u31 31),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3842,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1420,(R Z5473 u22 22),Z1420,Z1420⟩,⟨(R u43 Z2248 43),Z6406,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2924 113),(R Z7672 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R Z4392 u87 87),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1663,(R Z5657 u93 93),Z1663,Z1663⟩,⟨Z2482,(R Z6732 u16 16),Z2482,Z2482⟩,Z3105⟩,⟨⟨(R u84 Z1023 84),Z4656,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1878,Z5755,Z1878,Z1878⟩,⟨(R u113 Z2614 113),(R Z7059 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3682,Z139,Z139⟩,⟨(R u90 Z1290 90),(R Z5039 u12 12),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R Z2100 u72 72),Z6092,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u63 Z2796 63),(R Z7415 u31 31),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5495 u22 22),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 Z2307 45),(R Z6446 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2973,(R (R Z7742 u31 31) u40 40),Z2973,Z2973⟩⟩,⟨⟨(R u78 Z721 78),Z4508,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5683,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6812 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z4955 u12 12) u22 22) u93 93),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1924 109),Z5776,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,(R Z7144 u64 64),Z2662,Z2662⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R (R Z4977 u12 12) u87 87),Z1131,Z1131⟩,⟨Z1980,Z5823,Z1980,Z1980⟩,⟨(R u113 Z2708 113),(R Z7272 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1353 90),(R (R Z5427 u22 22) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2213 43),Z6184,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7511 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4084 u12 12),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1556 90),(R Z5543 u87 87),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨Z2329,(R Z6597 u64 64),Z2329,Z2329⟩,⟨(R u43 Z3015 43),(R (R Z7811 u31 31) u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4544 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R Z5715 u93 93),Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R Z6895 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1151,(R (R Z5007 u12 12) u93 93),Z1151,Z1151⟩,⟨(R (R Z2017 u40 40) u47 47),Z5869,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R Z2756 u22 22),(R Z7341 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R Z296 u72 72),Z3816,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1389,(R (R Z5459 u22 22) u93 93),Z1389,Z1389⟩,⟨(R u107 Z2235 107),Z6298,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2881,(R (R Z7622 u40 40) u64 64),Z2881,Z2881⟩⟩,⟨⟨Z606,(R (R Z4316 u22 22) u87 87),Z606,Z606⟩,⟨Z1625,(R Z5572 u87 87),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6660 u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3078 u64 64),(R Z7848 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4603,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1860 u40 40),(R Z5735 u93 93),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u49 Z2577 49),(R (R Z7010 u31 31) u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1238 84),(R Z5025 u12 12),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2077,Z6032,Z2077,Z2077⟩,⟨Z2777,(R (R Z7377 u16 16) u40 40),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z359 8),Z3854,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1440 90),(R Z5478 u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2271 107),(R Z6420 u31 31),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2937 113),(R Z7676 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4412 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1667,(R Z5661 u93 93),Z1667,Z1667⟩,⟨Z2486,(R Z6764 u16 16),Z2486,Z2486⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R u84 Z1027 84),Z4688,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1882,Z5759,Z1882,Z1882⟩,⟨Z2639,(R Z7065 u16 16),Z2639,Z2639⟩,Z3375⟩⟩,⟨⟨⟨Z176,Z3707,Z176,Z176⟩,⟨(R u90 Z1336 90),(R Z5044 u12 12),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2810,(R Z7436 u31 31),Z2810,Z2810⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z3881,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R u84 Z1457 84),(R Z5500 u22 22),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2311 45),(R Z6470 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2982 90),(R Z7776 u40 40),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R Z4517 u93 93),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1744,Z5689,Z1744,Z1744⟩,⟨(R u113 Z2513 113),(R Z6842 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3188⟩,⟨⟨Z1057,(R (R Z4959 u12 12) u22 22),Z1057,Z1057⟩,⟨Z1939,Z5781,Z1939,Z1939⟩,⟨(R u84 Z2667 84),(R (R Z7151 u31 31) u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1078,(R (R Z4964 u12 12) u22 22),Z1078,Z1078⟩,⟨Z1961,Z5797,Z1961,Z1961⟩,⟨(R u84 Z2673 84),(R Z7160 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u84 Z187 84),Z3716,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1342 90),(R Z5051 u12 12),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2176,Z6136,Z2176,Z2176⟩,⟨(R Z2836 u87 87),(R (R Z7462 u31 31) u40 40),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u90 Z488 90),Z3886,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1474,(R (R Z5521 u87 87) u93 93),Z1474,Z1474⟩,⟨(R u109 Z2316 109),(R Z6540 u31 31),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2987 90),(R Z7795 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4526 u93 93),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1768,Z5699,Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R Z6863 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1136,(R Z4995 u12 12),Z1136,Z1136⟩,⟨Z1986,Z5840,Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1358 90),(R Z5446 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2223 43),Z6220,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2869,(R Z7546 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R Z4093 u12 12),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R u78 Z1561 78),(R Z5548 u87 87),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2335 45),(R (R Z6606 u31 31) u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3035 107),(R Z7818 u40 40),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4568,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1818 107),(R Z5721 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),(R (R Z6924 u16 16) u31 31),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,(R Z5013 u12 12),Z1160,Z1160⟩,⟨Z2025,Z5980,Z2025,Z2025⟩,⟨Z2763,(R (R Z7361 u16 16) u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3825,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1399,(R Z5465 u22 22),Z1399,Z1399⟩,⟨(R u107 Z2240 107),Z6364,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2888,(R Z7654 u40 40),Z2888,Z2888⟩⟩,⟨⟨Z614,(R Z4350 u22 22),Z614,Z614⟩,⟨Z1653,(R Z5579 u87 87),Z1653,Z1653⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6684,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3096⟩,⟨⟨(R u84 Z1016 84),Z4630,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1867,(R Z5741 u93 93),Z1867,Z1867⟩,⟨(R u49 Z2591 49),(R Z7024 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z5031 u12 12),Z1254,Z1254⟩,⟨Z2086,Z6064,Z2086,Z2086⟩,⟨Z2782,(R Z7390 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3862,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1446,(R Z5486 u22 22),Z1446,Z1446⟩,⟨(R u107 Z2276 107),Z6430,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2952,(R Z7686 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z709 78),Z4478,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1673,Z5670,Z1673,Z1673⟩,⟨(R u49 Z2496 49),(R Z6775 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1032 84),Z4702,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1888,Z5766,Z1888,Z1888⟩,⟨(R Z2651 u20 20),(R Z7101 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1093 u93 93),(R (R Z4970 u12 12) u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1966 u40 40),Z5805,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u49 Z2682 49),(R Z7171 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3737,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1346 90),(R (R (R Z5420 u22 22) u87 87) u93 93),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2202,(R Z6148 u40 40),Z2202,Z2202⟩,⟨Z2840,(R Z7468 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4068 u12 12) u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1492 u31 31),(R (R Z5533 u87 87) u93 93),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u109 Z2322 109),(R Z6572 u31 31),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2991 90),(R (R Z7803 u31 31) u40 40),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4531 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,(R Z5708 u93 93),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z6871 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨Z1142,(R Z4999 u12 12),Z1142,Z1142⟩,⟨Z1990,Z5853,Z1990,Z1990⟩,⟨Z2731,(R Z7334 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z260 8),Z3795,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1368,(R Z5450 u22 22),Z1368,Z1368⟩,⟨(R u107 Z2227 107),(R Z6257 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2874,(R Z7599 u40 40),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z554 107),(R Z4104 u12 12),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u78 Z1565 78),(R Z5561 u87 87),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2358 109),(R Z6614 u31 31),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3052,(R Z7832 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u90 Z926 90),Z4576,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1833,(R Z5726 u93 93),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6953 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1172 u31 31),(R Z5017 u12 12),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2041,(R Z6005 u40 40),Z2041,Z2041⟩,⟨Z2770,(R (R Z7370 u16 16) u31 31),Z2770,Z2770⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3829,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1410,(R Z5469 u22 22),Z1410,Z1410⟩,⟨(R u43 Z2244 43),(R Z6380 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2898 49),(R Z7664 u31 31),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z618,(R Z4382 u87 87),Z618,Z618⟩,⟨Z1660,(R Z5654 u93 93),Z1660,Z1660⟩,⟨Z2478,(R Z6715 u16 16),Z2478,Z2478⟩,Z3102⟩,⟨⟨(R u84 Z1020 84),Z4642,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1875,(R Z5747 u93 93),Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z7036 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1279 u26 26),(R Z5036 u12 12),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2097 u72 72),Z6076,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2786,(R Z7395 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z411 1),Z3873,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5491 u22 22),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2300 45),Z6440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2970 u26 26),(R (R Z7711 u31 31) u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 Z718 78),Z4496,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5677,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6787 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3176⟩,⟨⟨(R u84 Z1036 84),Z4724,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u45 Z1898 45),Z5772,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2659,(R Z7117 u64 64),Z2659,Z2659⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R (R Z4974 u12 12) u87 87),Z1125,Z1125⟩,⟨Z1973,Z5812,Z1973,Z1973⟩,⟨(R u49 Z2692 49),(R Z7264 u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1350 90),(R (R Z5424 u22 22) u87 87),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2206,(R Z6166 u64 64),Z2206,Z2206⟩,⟨Z2853,(R Z7482 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4078 u12 12) u93 93),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5538 u87 87) u93 93),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2326 109),Z6584,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R (R Z7807 u31 31) u40 40) u64 64),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4537 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,(R Z5712 u93 93),Z1778,Z1778⟩,⟨(R u49 Z2527 49),(R Z6880 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u63 (R (R Z3237 u31 31) u47 47) 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,(R (R Z5004 u12 12) u93 93),Z1146,Z1146⟩,⟨Z1994,Z5863,Z1994,Z1994⟩,⟨Z2748,(R Z7338 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z290 78),Z3810,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1385 u31 31),(R (R Z5455 u22 22) u93 93),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2232 107),(R Z6284 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2878,(R Z7612 u40 40),Z2878,Z2878⟩⟩,⟨⟨Z599,(R Z4116 u12 12),Z599,Z599⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R Z5568 u87 87),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6628 u31 31) u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3074 u64 64),(R (R Z7842 u40 40) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4592,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1853,(R Z5732 u93 93),Z1853,Z1853⟩,⟨Z2574,(R Z6981 u64 64),Z2574,Z2574⟩,Z3316⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R u8 Z1211 8),(R Z5022 u12 12),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2047,Z6020,Z2047,Z2047⟩,⟨Z2774,(R (R Z7374 u16 16) u31 31),Z2774,Z2774⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3843,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u26 26),(R Z5474 u22 22),(R (R (R Z1434 u12 12) u20 20) u26 26),(R (R (R Z1434 u12 12) u20 20) u26 26)⟩,⟨(R u43 Z2250 43),Z6410,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2928 113),(R Z7673 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4400 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1664,(R Z5658 u93 93),Z1664,Z1664⟩,⟨Z2483,(R Z6742 u40 40),Z2483,Z2483⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R u84 Z1024 84),Z4676,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1879,Z5756,Z1879,Z1879⟩,⟨Z2626,(R (R Z7060 u16 16) u31 31),Z2626,Z2626⟩,Z3341⟩⟩,⟨⟨⟨Z141,Z3683,Z141,Z141⟩,⟨(R Z1306 u93 93),(R Z5040 u12 12),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2101 u72 72),Z6096,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2797,(R Z7417 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5496 u22 22),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z2308 45),(R Z6448 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2976 90),(R (R Z7747 u31 31) u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4513 u93 93),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1731,Z5685,Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R Z6823 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1040 84),(R (R Z4956 u12 12) u22 22),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1925 109),Z5777,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2663 84),(R Z7145 u31 31),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1132,(R (R Z4991 u12 12) u93 93),Z1132,Z1132⟩,⟨Z1981,Z5828,Z1981,Z1981⟩,⟨(R u113 Z2712 113),(R Z7295 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1354 90),(R (R Z5428 u22 22) u87 87),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2214 43),(R Z6204 u31 31),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7533 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4085 u12 12),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5544 u87 87),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2330 45),(R Z6598 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7812 u31 31),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z883,(R Z4548 u93 93),Z883,Z883⟩,⟨Z1782,(R Z5717 u93 93),Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z6900 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1152,(R (R Z5008 u12 12) u93 93),Z1152,Z1152⟩,⟨(R (R Z2018 u40 40) u47 47),Z5956,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R Z2757 u22 22),(R (R Z7342 u16 16) u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨Z1390,(R (R Z5460 u22 22) u93 93),Z1390,Z1390⟩,⟨(R u107 Z2236 107),(R Z6320 u31 31),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2882,(R Z7626 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z608,(R (R Z4325 u22 22) u93 93),Z608,Z608⟩,⟨Z1636,(R Z5573 u87 87),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6664 u40 40),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3079,(R Z7850 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z971 84),Z4604,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1862 u40 40),(R Z5736 u93 93),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2578 49),(R (R Z7015 u31 31) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1240 84),(R Z5026 u12 12),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2078,Z6036,Z2078,Z2078⟩,⟨Z2778,(R (R Z7382 u16 16) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z365 8),Z3858,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5479 u22 22),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2272 107),Z6422,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2942,(R (R Z7677 u40 40) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z700 78),(R Z4416 u87 87),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1668,Z5664,Z1668,Z1668⟩,⟨(R u49 Z2490 49),(R Z6767 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u84 Z1028 84),Z4694,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1884,Z5761,Z1884,Z1884⟩,⟨Z2640,(R Z7066 u16 16),Z2640,Z2640⟩,Z3378⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3708,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1337 90),(R Z5045 u12 12),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6116,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2816,(R Z7443 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3882,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1458,(R Z5501 u22 22),Z1458,Z1458⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6492 u64 64),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z2983,(R Z7781 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z4519 u93 93),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1749,Z5693,Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R Z6850 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3189⟩,⟨⟨(R Z1063 u22 22),(R (R Z4960 u12 12) u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1943,Z5783,Z1943,Z1943⟩,⟨Z2668,(R Z7152 u40 40),Z2668,Z2668⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4967 u12 12) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1962,Z5799,Z1962,Z1962⟩,⟨(R u84 Z2674 84),(R (R Z7162 u40 40) u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z189 u72 72),Z3719,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1343 90),(R Z5052 u12 12),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2177,(R Z6140 u31 31),Z2177,Z2177⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7464 u31 31),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4062 u12 12) u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1475,(R Z5528 u87 87),Z1475,Z1475⟩,⟨(R u109 Z2317 109),(R Z6546 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2988 90),(R Z7796 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4528 u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1769,Z5700,Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R Z6868 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,(R Z4996 u12 12),Z1137,Z1137⟩,⟨Z1987,Z5841,Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z7308 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,Z3774,Z244,Z244⟩,⟨(R u90 Z1359 90),(R Z5447 u22 22),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2224 43),(R Z6236 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2871,(R Z7551 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z542 107),(R Z4095 u12 12),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5554 u87 87),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2337 45),(R (R Z6608 u31 31) u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3041 107),(R Z7819 u40 40),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4570,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u107 Z1819 107),(R Z5722 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,(R Z5014 u12 12),Z1161,Z1161⟩,⟨Z2026,Z5992,Z2026,Z2026⟩,⟨Z2764,(R (R Z7362 u16 16) u31 31),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z310 8),Z3826,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1407,(R Z5466 u22 22),Z1407,Z1407⟩,⟨(R u107 Z2241 107),Z6368,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2889,(R Z7659 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z615,(R Z4352 u22 22),Z615,Z615⟩,⟨Z1654,(R Z5582 u87 87),Z1654,Z1654⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6692,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3099⟩,⟨⟨(R u84 Z1017 84),Z4632,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1869,(R Z5743 u93 93),Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R (R Z7026 u40 40) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1275 u26 26),(R Z5032 u12 12),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2087,Z6068,Z2087,Z2087⟩,⟨Z2783,(R (R Z7391 u16 16) u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3863,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u84 Z1447 84),(R Z5488 u22 22),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2277 107),Z6432,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2958,(R Z7687 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z710 78),Z4485,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1675,Z5674,Z1675,Z1675⟩,⟨(R u49 Z2499 49),(R Z6776 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R (R Z3153 u93 93) u127 127)⟩,⟨⟨(R u84 Z1033 84),Z4704,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1889,Z5768,Z1889,Z1889⟩,⟨(R Z2652 u20 20),(R Z7106 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z4971 u12 12) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z1967 u40 40),Z5807,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u49 Z2686 49),(R Z7172 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1347 90),(R (R Z5421 u22 22) u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,Z6152,Z2203,Z2203⟩,⟨Z2841,(R Z7473 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z498 78),(R Z4074 u12 12),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1519,(R (R Z5534 u87 87) u93 93),Z1519,Z1519⟩,⟨(R u109 Z2323 109),Z6576,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2992 90),(R (R Z7804 u31 31) u40 40),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4532 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,(R Z5709 u93 93),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z6872 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1143,(R Z5000 u12 12),Z1143,Z1143⟩,⟨Z1991,Z5855,Z1991,Z1991⟩,⟨Z2734,(R (R Z7335 u16 16) u31 31),Z2734,Z2734⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3797,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1369,(R Z5451 u22 22),Z1369,Z1369⟩,⟨(R u107 Z2228 107),(R (R Z6264 u16 16) u31 31),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2875,(R Z7604 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z558 107),(R Z4108 u12 12),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z5563 u87 87),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6618 u31 31),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3054,(R (R Z7836 u40 40) u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u90 Z927 90),Z4580,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1837,(R Z5727 u93 93),Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z6958 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,(R Z5018 u12 12),Z1201,Z1201⟩,⟨Z2043,(R Z6006 u40 40),Z2043,Z2043⟩,⟨Z2771,(R (R (R Z7371 u16 16) u31 31) u40 40),Z2771,Z2771⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3830,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1411,(R Z5470 u22 22),Z1411,Z1411⟩,⟨(R u43 Z2245 43),Z6392,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u49 Z2902 49),(R (R Z7666 u31 31) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z4384 u87 87),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1661,(R Z5655 u93 93),Z1661,Z1661⟩,⟨Z2480,(R Z6725 u40 40),Z2480,Z2480⟩,Z3103⟩,⟨⟨(R u84 Z1021 84),Z4644,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1876,(R Z5748 u93 93),Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R Z7053 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1283 90),(R Z5037 u12 12),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2098 u72 72),(R Z6080 u40 40),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2787,(R (R Z7396 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1451 90),(R Z5492 u22 22),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2301 45),Z6442,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2971 u26 26),(R Z7717 u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z719 78),Z4498,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5681,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6792 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1037 84),(R (R (R Z4952 u12 12) u22 22) u87 87),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u45 Z1899 45),Z5774,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,(R Z7136 u64 64),Z2660,Z2660⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R (R Z4975 u12 12) u87 87),Z1127,Z1127⟩,⟨Z1975,Z5814,Z1975,Z1975⟩,⟨(R u49 Z2694 49),(R (R Z7266 u31 31) u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1351 90),(R (R Z5425 u22 22) u87 87),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2210 43),(R Z6168 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7488 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4079 u12 12) u93 93),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z5539 u87 87) u93 93),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2327 109),Z6588,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3009 43),(R Z7808 u31 31),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4539 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,(R Z5713 u93 93),Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R Z6883 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,(R (R Z5005 u12 12) u93 93),Z1147,Z1147⟩,⟨Z1995,Z5864,Z1995,Z1995⟩,⟨Z2751,(R Z7339 u16 16),Z2751,Z2751⟩⟩,⟨⟨(R u78 Z291 78),Z3811,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1387,(R (R Z5457 u22 22) u93 93),Z1387,Z1387⟩,⟨(R u107 Z2233 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2879,(R Z7617 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z602,(R (R Z4313 u22 22) u87 87),Z602,Z602⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z5569 u87 87),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2363 109),Z6640,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3075 u64 64),(R Z7845 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4600,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1858 u40 40),(R Z5733 u93 93),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2575,(R Z7003 u40 40),Z2575,Z2575⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1221 8),(R Z5023 u12 12),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2048,Z6024,Z2048,Z2048⟩,⟨Z2775,(R (R Z7375 u16 16) u31 31),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z354 8),Z3847,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5476 u22 22),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2269 107),Z6414,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2930 113),(R Z7674 u40 40),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4404 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1665,(R Z5659 u93 93),Z1665,Z1665⟩,⟨Z2484,(R Z6747 u64 64),Z2484,Z2484⟩,(R u45 Z3115 45)⟩,⟨⟨(R u84 Z1025 84),Z4680,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1880,Z5757,Z1880,Z1880⟩,⟨Z2628,(R Z7063 u16 16),Z2628,Z2628⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3684,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u90 Z1334 90),(R Z5042 u12 12),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6098 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u63 Z2802 63),(R Z7422 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨(R u90 Z1455 90),(R Z5497 u22 22),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2309 45),(R Z6464 u31 31),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2978,(R (R Z7770 u31 31) u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z723 78),(R Z4514 u93 93),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1742,Z5687,Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z6828 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u84 Z1041 84),(R (R Z4957 u12 12) u22 22),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1930 109),Z5779,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2665,(R (R Z7146 u31 31) u40 40),Z2665,Z2665⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,(R Z4992 u12 12),Z1133,Z1133⟩,⟨Z1982,Z5830,Z1982,Z1982⟩,⟨(R u113 Z2713 113),(R (R Z7299 u16 16) u31 31),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1355 90),(R (R Z5429 u22 22) u87 87),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2216 43),Z6208,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7538 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z512,(R Z4087 u12 12),Z512,Z512⟩,⟨(R u90 Z1558 90),(R Z5545 u87 87),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2331 45),(R Z6600 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7814 u31 31) u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4556,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1784,(R Z5718 u93 93),Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R Z6917 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3599,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,(R (R Z5009 u12 12) u93 93),Z1154,Z1154⟩,⟨(R (R Z2020 u40 40) u47 47),Z5960,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨(R Z2759 u22 22),(R (R Z7345 u16 16) u31 31),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3818,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1391,(R (R Z5461 u22 22) u93 93),Z1391,Z1391⟩,⟨(R u107 Z2237 107),(R Z6348 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2883,(R Z7632 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z609,(R Z4330 u22 22),Z609,Z609⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z5575 u87 87),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6669 u40 40) u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3083,(R Z7851 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u84 Z972 84),Z4610,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1863 u40 40),(R Z5738 u93 93),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2579 49),(R Z7016 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3652,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1242,(R Z5027 u12 12),Z1242,Z1242⟩,⟨Z2080,(R Z6040 u16 16),Z2080,Z2080⟩,⟨Z2779,(R (R Z7383 u16 16) u40 40),Z2779,Z2779⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3859,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 Z1442 90),(R Z5483 u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2273 107),Z6424,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2946,Z7678,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z702 78),(R Z4470 u93 93),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1669,Z5666,Z1669,Z1669⟩,⟨(R u49 Z2491 49),(R Z6770 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u84 Z1029 84),Z4696,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1885,Z5763,Z1885,Z1885⟩,⟨Z2642,(R (R Z7067 u16 16) u64 64),Z2642,Z2642⟩,Z3392⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3710,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1338 90),(R Z5047 u12 12),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6118,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2819,(R Z7453 u31 31),Z2819,Z2819⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3883,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u84 Z1459 84),(R Z5503 u22 22),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 Z2313 109),(R Z6502 u31 31),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,(R (R Z7786 u40 40) u64 64),Z2984,Z2984⟩⟩,⟨⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R Z4522 u93 93),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1754,Z5694,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z6855 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3195⟩,⟨⟨(R Z1064 u22 22),(R (R Z4961 u12 12) u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1949,Z5784,Z1949,Z1949⟩,⟨(R u84 Z2669 84),(R Z7157 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29983 ok29983)
