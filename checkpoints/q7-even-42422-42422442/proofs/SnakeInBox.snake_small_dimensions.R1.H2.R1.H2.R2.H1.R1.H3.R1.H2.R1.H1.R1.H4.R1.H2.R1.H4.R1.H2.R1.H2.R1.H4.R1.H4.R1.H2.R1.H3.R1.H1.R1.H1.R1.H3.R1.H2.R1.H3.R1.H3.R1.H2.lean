import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s40185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 90117) (lf 90117)) (node (lf 128654337392778) (lf 1117009263874179096) (lf 128654337392778) (lf 128654337392778)) (node (lf 15638012103) (lf 14161362986) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040712) (lf 9002812838871671652388) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 100617462112403) (lf 131954818023496) (lf 100617462112403) (lf 100617462112403)) (node (lf 13758963857) (lf 87970057420808) (lf 13758963857) (lf 13758963857)) (node (lf 8523735143) (lf 1044939574134423600) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956873) (lf 13423370312) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 8855364991469339918380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 9395634188) (lf 8120901717) (lf 8120901717)) (lf 9150688575524852891828)) (node (node (lf 8191075032088930599054) (lf 136349106503696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341879) (lf 1098994316951322636) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 6789203541226405904404) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544365527102))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 138549069316126) (lf 7315234829) (lf 7315234829)) (node (lf 15772278987) (lf 14966734898) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 801731996492890150) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 139651802185806) (lf 64324987412501) (lf 64324987412501)) (node (lf 679955) (lf 855758700152225800) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 9002839868166017318962) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46730922074117) (lf 16913031292) (lf 46730922074117) (lf 46730922074117)) (node (lf 136901614297269) (lf 9150666023434607001652) (lf 136901614297269) (lf 136901614297269)) (node (lf 761939) (lf 855771899660582926) (lf 761939) (lf 761939)) (lf 17114783927)) (node (node (lf 319523) (lf 9298275985030361579536) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 1062965520066510862) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 11007164452) (lf 1892547) (lf 1892547)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 3288653839) (lf 109963242962996) (lf 3288653839) (lf 3288653839)) (node (lf 13758931085) (lf 1071984269629177960) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930605) (lf 828755793683021866) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891447050372) (lf 1135014318145765392) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 6715389548831227346974) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 7010402336126691033100) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 127556100358206) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 1144008874291871788) (lf 12282159251) (lf 12282159251)) (node (lf 4228276267) (lf 9371900862525073948744) (lf 4228276267) (lf 4228276267)) (node (lf 1827019) (lf 104463134605326) (lf 1827019) (lf 1827019)) (lf 136904835801273)) (node (node (lf 15369412773) (lf 954849988058529816) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 122606687879206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1098976176351641650) (lf 7852564549) (lf 7852564549)) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567661961230) (lf 136351656640566) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 16040714383) (lf 630578717843881992) (lf 16040714383) (lf 16040714383)) (node (lf 139104127590605) (lf 9003074050948594499626) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927828394321764490) (lf 11544059948) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101717107957927) (lf 7600923336363444011038) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777875) (lf 7231862344203410636812) (lf 1777875) (lf 1777875)) (lf 136905641320629)) (node (node (lf 10671579275) (lf 1080980471888609364) (lf 10671579275) (lf 10671579275)) (node (lf 532543) (lf 14161084424) (lf 532543) (lf 532543)) (node (lf 15101305045) (lf 6789140490831622602772) (lf 15101305045) (lf 15101305045)) (lf 17114816747)) (node (node (lf 15637717129) (lf 1008905279020367896) (lf 15637717129) (lf 15637717129)) (node (lf 15503794375) (lf 828752496960143396) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 15973220462) (lf 7047274535) (lf 7047274535)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 3020251173) (lf 1135043453861691416) (lf 3020251173) (lf 3020251173)) (node (lf 128107668906181) (lf 122608297689136) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 104464611000356) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177462849698) (lf 113263388508236) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 16175079625) (lf 1044923083607834632) (lf 16175079625) (lf 16175079625)) (node (lf 140203907735783) (lf 12751192112) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715081) (lf 13826023502) (lf 10805715081) (lf 10805715081)) (node (lf 31339772813337) (lf 7084369478396991160372) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 104463000387596) (lf 6510288921) (lf 6510288921)) (lf 8523817079)) (node (node (lf 8191210140077751713934) (lf 7084261372214724771856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117047) (lf 116009215311886) (lf 140200686117047) (lf 140200686117047)) (node (lf 193520556818520) (lf 101165002326036) (lf 193520556818520) (lf 193520556818520)) (lf 140204578824383))) (node (node (node (lf 4630585349) (lf 3408207) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 105564659515436) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1071979319209607224) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 11140464678) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638464533) (lf 138552693194836) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 97865662087176) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171752) (lf 130853829984306) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117110136283269) (lf 878300893987373086) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 9371810780636921724982) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 8707610878401625505806) (lf 680011) (lf 680011)) (lf 66528440295481)) (node (node (lf 1400995) (lf 12214255640) (lf 1400995) (lf 1400995)) (node (lf 12953567416) (lf 14161133582) (lf 12953567416) (lf 12953567416)) (node (lf 1925283) (lf 93469226172458) (lf 1925283) (lf 1925283)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3440987) (lf 13221798021) (lf 13221798021)) (node (lf 7449485327) (lf 123157382692916) (lf 7449485327) (lf 7449485327)) (node (lf 130305886822541) (lf 15570108511) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 1098971775351783466) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080514063) (lf 107212987154456) (lf 2080514063) (lf 2080514063)) (node (lf 1098979476296319140) (lf 8855211861385427648542) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729171) (lf 6272559594774731063308) (lf 729171) (lf 729171)) (node (lf 9224480056519836713138) (lf 127556503011396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819742003734659206) (lf 878307492667850806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532525) (lf 9371954912317672259668) (lf 532525) (lf 532525)) (node (lf 1728667) (lf 127552879132686) (lf 1728667) (lf 1728667)) (lf 9187586568371679461560)) (node (node (lf 1368103) (lf 900814488306286616) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 116010826072120) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1071957877122252856) (lf 16443580645) (lf 16443580645)) (lf 3490073))) (node (node (node (lf 40133315338247) (lf 3195245) (lf 40133315338247) (lf 40133315338247)) (node (lf 7583703085) (lf 112163071557696) (lf 7583703085) (lf 7583703085)) (node (lf 13893214409) (lf 76974940848136) (lf 13893214409) (lf 13893214409)) (node (lf 9298240007368016167116) (lf 134151828045866) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9346855575561) (lf 12080930868) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091735) (lf 9150512888952648220702) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777815) (lf 8781397853597086302220) (lf 1777815) (lf 1777815)) (lf 139104933028053)) (node (node (lf 10551960982613777399830) (lf 810727101253746704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 116009215295500) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353237) (lf 7231871355800711905300) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675347548)) (node (node (lf 127554490237064) (lf 864791188308672536) (lf 127554490237064) (lf 127554490237064)) (node (lf 8486430125394151096454) (lf 14161313828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 765702099828031524) (lf 15638257863) (lf 15638257863)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 3288703013) (lf 105563719991326) (lf 3288703013) (lf 3288703013)) (node (lf 8560262138234951729288) (lf 129756532932656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 127554355527716) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 136353133035596) (lf 1482805) (lf 1482805)) (node (lf 1080987069697327304) (lf 6125057697579801018376) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 140203773452495) (lf 1071984262045827120) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 9298023803242437673012) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272277) (lf 127552744914956) (lf 15101272277) (lf 15101272277)) (lf 8523800631)) (node (node (lf 123708011454609) (lf 7600833256674315042832) (lf 123708011454609) (lf 123708011454609)) (node (lf 139650863194294) (lf 1004396184921784334) (lf 139650863194294) (lf 139650863194294)) (node (lf 106994141370981130044981282) (lf 130851816718356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1148555359906676926))) (node (node (node (lf 2483200005) (lf 3539279) (lf 2483200005) (lf 2483200005)) (node (lf 129753983303820) (lf 116559775957036) (lf 129753983303820) (lf 129753983303820)) (node (lf 12249124504285601153036) (lf 1071979319612260414) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 104464745218086) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 774708755769425936) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852171285) (lf 138553498501216) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632900) (lf 129751499767816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 107764488110136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087049461892) (lf 927828389891956766) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1116998273120780468) (lf 8265096208204882935862) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 614427) (lf 828740400520232974) (lf 614427) (lf 614427)) (lf 13872496543863466033208)) (node (node (lf 10773348927599370608674) (lf 13825064984) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 565315) (lf 950350790772703252) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 104464342564912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375377))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 4228210703) (lf 139650057355316) (lf 4228210703) (lf 4228210703)) (node (lf 61028197556239) (lf 1099008066416705644) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639725) (lf 8707691958588081111082) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87420906365067) (lf 112163272884248) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 7084369466302363254814) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 81373255860236) (lf 729111) (lf 729111)) (node (lf 68727597867093) (lf 130857453863016) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573011789929414664) (lf 954870336271843392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1024045) (lf 1004393985495842824) (lf 1024045) (lf 1024045)) (node (lf 9224371956932425629850) (lf 134149948997646) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523849851)) (node (node (lf 1035927981061849222) (lf 1008900880973791256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 129757338665068) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 12751994942) (lf 15906676933) (lf 15906676933)) (lf 3440927))) (node (node (node (lf 9740205138888510980100) (lf 3375473) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416605713) (lf 131954281152576) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101190345) (lf 639585917098639368) (lf 15101190345) (lf 15101190345)) (node (lf 9298226494919463764140) (lf 1071954575231434800) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1224988445433233416) (lf 12215148598) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105015642841239) (lf 9371900839435329765406) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023647) (lf 8707628891700623392780) (lf 2023647) (lf 2023647)) (lf 136905641074869)) (node (node (lf 88521357615247) (lf 100065222246416) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956063) (lf 1004396184787566604) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 765693303735009300) (lf 778319) (lf 778319)) (lf 139105000128748)) (node (node (lf 1400875) (lf 1135007169977434136) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 122606686961702) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 828752495148138532) (lf 16040911015) (lf 16040911015)) (lf 3522871)))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 116558836432926) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214667) (lf 679984) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803273) (lf 765703199339659302) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187621) (lf 123159127523406) (lf 3557187621) (lf 3557187621)) (node (lf 1080987069697294480) (lf 91268592222216) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1144046262788374734) (lf 15838576688) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013756563) (lf 16644333688) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 8265069185507607035956) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 134149814779916) (lf 16711950553) (lf 16711950553)) (lf 16712130743)) (node (node (lf 1008911880453079184) (lf 9297969740255699828752) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 139650796011678) (lf 950360685974847502) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876163) (lf 855774099891798052) (lf 1876163) (lf 1876163)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 4228259883) (lf 138550008840236) (lf 4228259883) (lf 4228259883)) (node (lf 13758980237) (lf 14161576004) (lf 13758980237) (lf 13758980237)) (node (lf 1941613) (lf 129753513033766) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 900827137522073616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 139654083887216) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 6051171644292049518604) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124990184) (lf 129754720993336) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2080579607) (lf 1135014319085289502) (lf 2080579607) (lf 2080579607)) (node (lf 417819) (lf 9150539929242110165056) (lf 417819) (lf 417819)) (node (lf 1810643) (lf 9529851918) (lf 1810643) (lf 1810643)) (lf 136905775554793)) (node (node (lf 12148121765) (lf 16643981336) (lf 12148121765) (lf 12148121765)) (node (lf 1663171) (lf 1062972117538930708) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1310768) (lf 7047258181) (lf 7047258181)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 7449403407) (lf 113261912113206) (lf 7449403407) (lf 7449403407)) (node (lf 12322920488879339913230) (lf 15973736558) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057823917) (lf 104465013653546) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955783) (lf 138551552344088) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407855638) (lf 9150404802561591132190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974919) (lf 10738565132) (lf 974919) (lf 974919)) (node (lf 112434676557187077582389300) (lf 134156391448686) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10330573028832560971784) (lf 918844288233209928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8389042221) (lf 1062965519663857672) (lf 8389042221) (lf 8389042221)) (node (lf 8389402717) (lf 1044923084413141012) (lf 8389402717) (lf 8389402717)) (lf 17114833147)) (node (node (lf 15637880999) (lf 864790088797028376) (lf 15637880999) (lf 15637880999)) (node (lf 1630279) (lf 950350791846445092) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1071984265401319528) (lf 15369543845) (lf 15369543845)) (lf 3178789))) (node (node (node (lf 9731907717) (lf 3482023) (lf 9731907717) (lf 9731907717)) (node (lf 11216124835161333661712) (lf 112163608428616) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101190289) (lf 720657313366704136) (lf 15101190289) (lf 15101190289)) (node (lf 69826572574799) (lf 1071957873766367280) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 79724190736521) (lf 12886237248) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 7600878308063751618604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 882782497342357516) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134705544077493)) (node (node (lf 105014166282383) (lf 113259361976336) (lf 105014166282383) (lf 105014166282383)) (node (lf 516127) (lf 950360685840629772) (lf 516127) (lf 516127)) (node (lf 1827023) (lf 855765297221992468) (lf 1827023) (lf 1827023)) (lf 139104597410012)) (node (node (lf 94569476931722) (lf 1008916274136809496) (lf 94569476931722) (lf 94569476931722)) (node (lf 12101532535098123534344) (lf 14161330214) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1908841) (lf 1071946878650023972) (lf 1908841) (lf 1908841)) (lf 3309885))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 1135023662652096536) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 116010422517808) (lf 14564270277) (lf 14564270277)) (node (lf 13282196222757368004680) (lf 97867541135396) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 133602945179827) (lf 136352864600136) (lf 133602945179827) (lf 133602945179827)) (node (lf 16175079629) (lf 801728703729385480) (lf 16175079629) (lf 16175079629)) (node (lf 8523735119) (lf 1062953972912341040) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 13691543628) (lf 10805715087) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 8560117989505461846028) (lf 5973385241) (lf 5973385241)) (lf 9298262528114529304756)) (node (node (lf 8191210140627843104918) (lf 138548129792016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 14161117196) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 7010564470111323176980) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884494345342271550))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 139648580960286) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 950367285863284792) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 828753594659766310) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825639461) (lf 123159530176596) (lf 3825639461) (lf 3825639461)) (node (lf 1745107) (lf 1071931485487235080) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 101167015591986) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801155093) (lf 17046986878) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526455) (lf 9298276004821570879540) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 10738581518) (lf 761931) (lf 761931)) (lf 16577781943)) (node (node (lf 352291) (lf 10603446296) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 1071979316391034894) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 855775199403425830) (lf 1892515) (lf 1892515)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 7449485351) (lf 112162266251316) (lf 7449485351) (lf 7449485351)) (node (lf 15906611405) (lf 1099005866588143720) (lf 15906611405) (lf 15906611405)) (node (lf 62129722466349) (lf 855777391849898026) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648401540) (lf 1144021517400522768) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025301) (lf 7379472335485979164702) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 8707502790911056789516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846348531) (lf 9003083069142965534782) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671546503) (lf 878301994975412276) (lf 10671546503) (lf 10671546503)) (node (lf 8254808107) (lf 9298276015816687157320) (lf 8254808107) (lf 8254808107)) (node (lf 2056415) (lf 8781532962685419290638) (lf 2056415) (lf 2056415)) (lf 1121531563521933528)) (node (node (lf 99517413499013) (lf 1008893184392282136) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 122606956314666) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 11946688562) (lf 7852564517) (lf 7852564517)) (lf 3408153))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567661928462) (lf 138550679928886) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131405532717199) (lf 7010393326728413020168) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 129753781469226) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394321764486) (lf 11543273516) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101717107957911) (lf 7822284265248361283614) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827033) (lf 8707601870102859120652) (lf 1827033) (lf 1827033)) (lf 139104664576213)) (node (node (lf 86871821664394) (lf 1144052856904466556) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592287) (lf 950337596096102412) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 9002749779680795328532) (lf 15101305037) (lf 15101305037)) (lf 1144052860663513322)) (node (node (lf 15637880969) (lf 1080962874132037656) (lf 15637880969) (lf 15637880969)) (node (lf 13490512007) (lf 950360687451242532) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 16375873652) (lf 6912794663) (lf 6912794663)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 3020251149) (lf 94568603549726) (lf 3020251149) (lf 3020251149)) (node (lf 128106595131529) (lf 116011630624816) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 8560172045895129923620) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 116561923440716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101141137) (lf 1062937482117349384) (lf 15101141137) (lf 15101141137)) (node (lf 132507192058063) (lf 1062957271447273520) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 720655664502898824) (lf 14228414548) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136309) (lf 9150404814656219037748) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 8707745985290935238668) (lf 8120901705) (lf 8120901705)) (lf 8121147447)) (node (node (lf 106113677910161) (lf 9150296708473952649232) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200686117023) (lf 950349690858405902) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101304993) (lf 104463537258516) (lf 15101304993) (lf 15101304993)) (lf 140204310388927))) (node (node (node (lf 1409392645) (lf 3440975) (lf 1409392645) (lf 1409392645)) (node (lf 95119165653132) (lf 109962706092076) (lf 95119165653132) (lf 95119165653132)) (node (lf 12249124504285601153092) (lf 1098994319904112696) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 7010564480006927826982) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 107212047581200) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 139652204838996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 104462731952136) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171696) (lf 134152364916786) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 98966046916740) (lf 878307491057238046) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184565) (lf 8265069186607118663734) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007699) (lf 8781397854696597929998) (lf 1007699) (lf 1007699)) (lf 66528306077753)) (node (node (lf 1466531) (lf 12885426200) (lf 1466531) (lf 1466531)) (node (lf 106115624272032) (lf 14966439950) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990851) (lf 11409817642) (lf 1990851) (lf 1990851)) (lf 3244301))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 4228210727) (lf 131953475846196) (lf 4228210727) (lf 4228210727)) (node (lf 130306960629901) (lf 1071986467847127148) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 11408900138) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789811215) (lf 107213926793240) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476296319124) (lf 9150359766565317345310) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778329) (lf 666609713886167052) (lf 778329) (lf 778329)) (node (lf 2007157) (lf 129755526299716) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 1008913531129298998) (lf 31337759301641) (lf 31337759301641)) (node (lf 1024065) (lf 9372062998708729348180) (lf 1024065) (lf 1024065)) (node (lf 2056395) (lf 8781713106670514438158) (lf 2056395) (lf 2056395)) (lf 1121531562716496056)) (node (node (lf 12282290311) (lf 918828887084204056) (lf 12282290311) (lf 12282290311)) (node (lf 125908377247941) (lf 116011631378500) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 12349341752) (lf 15638241477) (lf 15638241477)) (lf 3522841))) (node (node (node (lf 13745036271621) (lf 3244397) (lf 13745036271621) (lf 13745036271621)) (node (lf 4362477585) (lf 113262583201856) (lf 4362477585) (lf 4362477585)) (node (lf 15101190349) (lf 720654014831771656) (lf 15101190349) (lf 15101190349)) (node (lf 9298240007368016167084) (lf 828760191729549360) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 26939175854093) (lf 12080144436) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107859607) (lf 9371873817837565493278) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 91268860657676) (lf 1728711) (lf 1728711)) (lf 139104933028021)) (node (node (lf 10551960982613777399822) (lf 86871082516496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 122606285062156) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980353229) (lf 8707610881700160389140) (lf 16980353229) (lf 16980353229)) (lf 139105067245805)) (node (node (lf 1044936279761125512) (lf 954863182198259736) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 14966620196) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 7010528450110397169700) (lf 15638257831) (lf 15638257831)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 109961766567966) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 130856044576816) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 129753378816036) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 3825639475) (lf 138552156323916) (lf 3825639475) (lf 3825639475)) (node (lf 1008919579920498832) (lf 7231862342004387381256) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 9372026984762366017742) (lf 1099005860212703280) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 9150485879449511854132) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368585) (lf 9003074034455920082956) (lf 14564368585) (lf 14564368585)) (lf 16712130803)) (node (node (lf 105563922088080) (lf 9150359758868735950864) (lf 105563922088080) (lf 105563922088080)) (node (lf 1144019871287656606) (lf 116008006582286) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 134150351650836) (lf 1892581) (lf 1892581)) (lf 1148553160883421374))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 123156845821996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601103884) (lf 14161526846) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943787) (lf 107763280150566) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 810737552788455440) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 139653010145376) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 130851011411976) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 8707908139066776682552) (lf 16175194349) (lf 16175194349))) (node (node (lf 954862087049461892) (lf 954870333990141982) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516147) (lf 9150539923744552026166) (lf 516147) (lf 516147)) (node (lf 1007643) (lf 855761998687109134) (lf 1007643) (lf 1007643)) (lf 113643491687329514818043960)) (node (node (lf 10773348923200854310916) (lf 14227767320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 116008409235476) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 127554087092272) (lf 1876069) (lf 1876069)) (lf 3440913))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 7449600043) (lf 105565330604086) (lf 7449600043) (lf 7449600043)) (node (lf 12322920488879339946054) (lf 15839420524) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 130307900154029) (lf 101166478721066) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365063) (lf 116561319460888) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772796967) (lf 7600878300367170224158) (lf 31339772796967) (lf 31339772796967)) (node (lf 680007) (lf 738678309214519308) (lf 680007) (lf 680007)) (node (lf 68727597867061) (lf 134155988795496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028832560988180) (lf 1008913531800387648) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362510381) (lf 1004396184519131144) (lf 4362510381) (lf 4362510381)) (node (lf 1810525) (lf 87970862727188) (lf 1810525) (lf 1810525)) (lf 8389615723)) (node (node (lf 12416508069) (lf 1080958476085461016) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 1310803) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1071964474192019524) (lf 15906676901) (lf 15906676901)) (lf 3473695))) (node (node (node (lf 9740205143286557491204) (lf 3408241) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174932169) (lf 7010402333927667777544) (lf 16174932169) (lf 16174932169)) (node (lf 9298240007367613317292) (lf 11945787440) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1225005488064806924) (lf 12214362166) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 135802505322675) (lf 6715425585324827770924) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 93467883945996) (lf 2023623) (lf 2023623)) (lf 139104664461525)) (node (node (lf 105014166282395) (lf 105562780467216) (lf 105014166282395) (lf 105014166282395)) (node (lf 516151) (lf 116007872364556) (lf 516151) (lf 516151)) (node (lf 1040479) (lf 93468420816916) (lf 1040479) (lf 1040479)) (lf 139105000128732)) (node (node (lf 368683) (lf 1116998268757737496) (lf 368683) (lf 368683)) (node (lf 57729259970569) (lf 950360687585460262) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 855774093315014692) (lf 16577781927) (lf 16577781927)) (lf 3277113)))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 3020201997) (lf 123155906297886) (lf 3020201997) (lf 3020201997)) (node (lf 13893214411) (lf 1728560) (lf 13893214411) (lf 13893214411)) (node (lf 16712081641) (lf 6567806593440074252326) (lf 16712081641) (lf 16712081641))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 3557187605) (lf 131955220676686) (lf 3557187605) (lf 3557187605)) (node (lf 1080987069563076752) (lf 765686706665242632) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1144046262788341966) (lf 1099009158747635760) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242404404) (lf 9298086853637220974644) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16711885001) (lf 666610813397794830) (lf 16711885001) (lf 16711885001)) (lf 17114783987)) (node (node (lf 1008911880453079184) (lf 9150512881256066826256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 1004403881503293454) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1062939682751217700) (lf 1876131) (lf 1876131)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 3288686607) (lf 139649520484396) (lf 3288686607) (lf 3288686607)) (node (lf 130305886871749) (lf 1062977069569114216) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 9003083055948826001446) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918813498284261508) (lf 918841536031588368) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 138555109113976) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 6124958620587021942796) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 130854232637496) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 810742501865848876) (lf 3691192343) (lf 3691192343)) (node (lf 1007667) (lf 9298113881832055013440) (lf 1007667) (lf 1007667)) (node (lf 1810635) (lf 8781451897892126474254) (lf 1810635) (lf 1810635)) (lf 136905641238745)) (node (node (lf 11611185285) (lf 16912449560) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 1098994317488193556) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 828760198708920370) (lf 7047258149) (lf 7047258149)) (lf 3227925))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 7449600015) (lf 116560447045686) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644899552838074382) (lf 16376291444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 107763548586026) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 711647915559436422) (lf 139651063988248) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104703966975552176150) (lf 9371765731446508404766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 581655) (lf 6125057699778824273932) (lf 581655) (lf 581655)) (lf 112434676543674628493180980)) (node (node (lf 1269787) (lf 954873085252239432) (lf 1269787) (lf 1269787)) (node (lf 1423205656265392172) (lf 1062972116733624328) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 6241820749) (lf 1062937482922655764) (lf 6241820749) (lf 6241820749)) (lf 16980599027)) (node (node (lf 15637733513) (lf 900818886352863256) (lf 15637733513) (lf 15637733513)) (node (lf 5302198343) (lf 1004396186398179364) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 15570567272) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 13490004101) (lf 3506545) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 113263120072776) (lf 1466419) (lf 1466419)) (node (lf 16174932113) (lf 7010429355525432049672) (lf 16174932113) (lf 16174932113)) (node (lf 8523751535) (lf 1098979471933243440) (lf 8523751535) (lf 8523751535))) (node (node (lf 88520417992845) (lf 12885450816) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1044912086343614476) (lf 1777753) (lf 1777753)) (lf 9298276040563618513108)) (node (node (lf 105014032031895) (lf 116557896908816) (lf 105014032031895) (lf 105014032031895)) (node (lf 1040447) (lf 950367282910494732) (lf 1040447) (lf 1040447)) (node (lf 2089183) (lf 1062930883168043028) (lf 2089183) (lf 2089183)) (lf 2089087)) (node (node (lf 128654404575394) (lf 1008918473160097816) (lf 128654404575394) (lf 128654404575394)) (node (lf 12101532535098123517960) (lf 122606955397162) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500738633) (lf 1098968476816900132) (lf 66527500738633) (lf 66527500738633)) (lf 3350935))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288703019) (lf 1144030862041055256) (lf 3288703019) (lf 3288703019)) (node (lf 15638012101) (lf 122607492284464) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 9002839860469435924516) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 133602945163411) (lf 138551887888456) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101173905) (lf 855771899257929736) (lf 15101173905) (lf 15101173905)) (node (lf 140203907735787) (lf 1071961172301299760) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731940489) (lf 13691805772) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 9372026947921477763116) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 8707691942095406694412) (lf 6510288969) (lf 6510288969)) (lf 9298276040562678857908)) (node (node (lf 8191210140627843104910) (lf 139647641436176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 14966423564) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 97866467393556) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 115457101795695841518534718))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 98967589650476) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 1062965522885083192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 1071947978161651750) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270329483274) (lf 3473791) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825639445) (lf 131955623329876) (lf 3825639445) (lf 3825639445)) (node (lf 1728707) (lf 1098953083654111240) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 104465550524466) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981059645083369476) (lf 17047249022) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 9372080995515052818484) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007709) (lf 8781388847497343172622) (lf 1007709) (lf 1007709)) (lf 9372063017957968363702)) (node (node (lf 1351843) (lf 11543085080) (lf 1351843) (lf 1351843)) (node (lf 106115691389089) (lf 1098994317085540366) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990891) (lf 1071947981517602854) (lf 1990891) (lf 1990891)) (lf 3293449))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 4228259855) (lf 113261777895476) (lf 4228259855) (lf 4228259855)) (node (lf 14832738445) (lf 15570108499) (lf 14832738445) (lf 14832738445)) (node (lf 68726792233005) (lf 1044928579018031146) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 1335320) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 8781289767206029213708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 130854635290686) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 878307492533633076) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532353863706) (lf 9371900865823608832078) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1728715) (lf 107761669537806) (lf 1728715) (lf 1728715)) (lf 1121531563521933496)) (node (node (lf 125906229502117) (lf 1144001175226662936) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 14161281072) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 855785095008075832) (lf 6778560549) (lf 6778560549)) (lf 3424537))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 139650191573046) (lf 4362477613) (lf 4362477613)) (node (lf 131405532684431) (lf 7231754255613330292744) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 9003083058147849257002) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 927828394254614662) (lf 13087637548) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802102669491) (lf 8265006123018195828766) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777863) (lf 8781388846397831544844) (lf 1777863) (lf 1777863)) (lf 139104664576181)) (node (node (lf 1302559) (lf 9663873040) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1004380791624548364) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 90169885884436) (lf 16980386013) (lf 16980386013)) (lf 2072701)) (node (node (lf 101166211170440) (lf 1116991671687872536) (lf 101166211170440) (lf 101166211170440)) (node (lf 15503843527) (lf 1062965521542905892) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 6272640672762163413028) (lf 16040927463) (lf 16040927463)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 7315234859) (lf 98966650126366) (lf 7315234859) (lf 7315234859)) (node (lf 15638143177) (lf 127557509644336) (lf 15638143177) (lf 15638143177)) (node (lf 15638257865) (lf 8781532974780047196196) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 1089970077883973778) (lf 123158993305676) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16174882961) (lf 1071944681372106760) (lf 16174882961) (lf 16174882961)) (node (lf 140203907735759) (lf 1098986069003108400) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1812111379) (lf 14228676692) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 7822284277342989189172) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 8781532961585907662860) (lf 5973286937) (lf 5973286937)) (lf 8523800691)) (node (node (lf 123705863954577) (lf 6641602564839673528336) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551833759) (lf 950350790370050062) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101272225) (lf 107762072190996) (lf 15101272225) (lf 15101272225)) (lf 1148555360443678942))) (node (node (node (lf 2483134469) (lf 3457359) (lf 2483134469) (lf 2483134469)) (node (lf 129753983303844) (lf 112161729380396) (lf 129753983303844) (lf 129753983303844)) (node (lf 12249052438445024641036) (lf 12348710968) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726059) (lf 101166210285606) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 10939924496) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557072917) (lf 131956428636256) (lf 3557072917) (lf 3557072917)) (node (lf 51132995510293) (lf 107761266884616) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657386792662138928) (lf 104465953177656) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 116558232961156) (lf 900827138461597726) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711622837) (lf 9150512902146787754038) (lf 16711622837) (lf 16711622837)) (node (lf 679963) (lf 8781415869095107444750) (lf 679963) (lf 679963)) (lf 13872496543863466164312)) (node (node (lf 1351717) (lf 13422362648) (lf 1351717) (lf 1351717)) (node (lf 12953567392) (lf 116009215361044) (lf 12953567392) (lf 12953567392)) (node (lf 1990819) (lf 97867272699952) (lf 1990819) (lf 1990819)) (lf 3293453))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 2886000655) (lf 136351522422836) (lf 2886000655) (lf 2886000655)) (node (lf 8707854107422429315212) (lf 1071986468652433516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 7010564482205951082538) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301739535) (lf 107215269134360) (lf 5301739535) (lf 5301739535)) (node (lf 1098977826827436180) (lf 9371720695450234617886) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729159) (lf 7010429357724455305228) (lf 729159) (lf 729159)) (node (lf 68727597867123) (lf 130855037943876) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 31337759285257) (lf 900827140743299136) (lf 31337759285257) (lf 31337759285257)) (node (lf 434221) (lf 1004379691844468744) (lf 434221) (lf 434221)) (node (lf 1663131) (lf 129751902421006) (lf 1663131) (lf 1663131)) (lf 1121530463204868280)) (node (node (lf 15503646887) (lf 927836086473162776) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 127557510103144) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 1044939577892864062) (lf 15638241445) (lf 15638241445)) (lf 3359007))) (node (node (node (lf 40133852209157) (lf 3342701) (lf 40133852209157) (lf 40133852209157)) (node (lf 7583834161) (lf 116561118134336) (lf 7583834161) (lf 7583834161)) (node (lf 16174932173) (lf 6051171642093026263048) (lf 16174932173) (lf 16174932173)) (node (lf 8855504637150434525356) (lf 855781789896425520) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 26939175854089) (lf 13087703092) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669479) (lf 8265096195010743402526) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 765688905688498188) (lf 2023635) (lf 2023635)) (lf 136905641205973)) (node (node (lf 10551960982613777367054) (lf 94567664025616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592287) (lf 950350790235832332) (lf 4362592287) (lf 4362592287)) (node (lf 1135030266232471756) (lf 8781397857995132813332) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139104664527069)) (node (node (lf 127555698213000) (lf 1008906378532012056) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729259987013) (lf 1004396186532397094) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 8707628904894762926116) (lf 16577847527) (lf 16577847527)) (lf 3424567)))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1597575) (lf 1597575)) (node (lf 3288702989) (lf 112160789856286) (lf 3288702989) (lf 3288702989)) (node (lf 5302231115) (lf 130856849883184) (lf 5302231115) (lf 5302231115)) (node (lf 16712016101) (lf 130852890460196) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 139651667968076) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080977173958426768) (lf 8781388844198808289288) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1144046262788374758) (lf 15570108464) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 9298059832039456702516) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885013) (lf 129751768203276) (lf 16711885013) (lf 16711885013)) (lf 17114800375)) (node (node (lf 123156108132496) (lf 9371720687753653223440) (lf 123156108132496) (lf 123156108132496)) (node (lf 139650863194270) (lf 122605076348942) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925349) (lf 90170691289124) (lf 1925349) (lf 1925349)) (lf 9408965512754617893054))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 129753983254668) (lf 131952938975276) (lf 129753983254668) (lf 129753983254668)) (node (lf 13758980293) (lf 14966833214) (lf 13758980293) (lf 13758980293)) (node (lf 16846250155) (lf 127554489745446) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552868493) (lf 878300893047848976) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 136355548954736) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 134149546344456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194345) (lf 127555697705016) (lf 16175194345) (lf 16175194345))) (node (node (lf 116560313360516) (lf 1008913529518686238) (lf 116560313360516) (lf 116560313360516)) (node (lf 516139) (lf 9371900852629469298742) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 1044913185855242254) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872496543862660726840)) (node (node (lf 10773348927598900822020) (lf 15033171992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 950360686377500692) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 129753110380592) (lf 7315726437) (lf 7315726437)) (lf 3457297))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 7449436175) (lf 109963377180726) (lf 7449436175) (lf 7449436175)) (node (lf 12322848423038629232654) (lf 15972810835) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091621) (lf 8781505956480817807402) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113810124972175) (lf 123158389325848) (lf 113810124972175) (lf 113810124972175)) (node (lf 93694038668630720082395158) (lf 7822239229252087496734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974931) (lf 87970325856268) (lf 974931) (lf 974931)) (node (lf 66528305913909) (lf 130857722298476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252196339615170568) (lf 1080971125838446656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389140533) (lf 116007603929096) (lf 8389140533) (lf 8389140533)) (node (lf 6510321749) (lf 828750302298963988) (lf 6510321749) (lf 6510321749)) (lf 1024123)) (node (node (lf 11208532105) (lf 1144008871808172056) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 1728672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 13154648132) (lf 16443547845) (lf 16443547845)) (lf 3490079))) (node (node (node (lf 9731907719) (lf 3441009) (lf 9731907719) (lf 9731907719)) (node (lf 62125695672337) (lf 138551351017536) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893181585) (lf 8781289765007005958152) (lf 13893181585) (lf 13893181585)) (node (lf 1957999) (lf 855785088431358000) (lf 1957999) (lf 1957999))) (node (node (lf 1225005488064806920) (lf 13087719478) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 105015642742935) (lf 8264952087519248678956) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 828739301008605196) (lf 1630359) (lf 1630359)) (lf 139104664461493)) (node (node (lf 88521357582479) (lf 109960827043856) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228309023) (lf 122604942131212) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 801722100888240148) (lf 778271) (lf 778271)) (lf 139105000063196)) (node (node (lf 352267) (lf 1144019866924613656) (lf 352267) (lf 352267)) (node (lf 12101532535098123534404) (lf 1004407181648838694) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15503777959) (lf 1044925280483147812) (lf 15503777959) (lf 15503777959)) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 131951999451166) (lf 7315234853) (lf 7315234853)) (node (lf 15772262603) (lf 1826864) (lf 15772262603) (lf 15772262603)) (node (lf 16175145161) (lf 9002776811174164250662) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852171315) (lf 136353267253326) (lf 7852171315) (lf 7852171315)) (node (lf 696403) (lf 7010528434717234380808) (lf 696403) (lf 696403)) (node (lf 1144045712696983758) (lf 15972810800) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 9298113875234985246772) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117015867454554312) (lf 8781316789903305113614) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 16577880247)) (node (node (lf 123158188531856) (lf 9150539902853831098384) (lf 123158188531856) (lf 123158188531856)) (node (lf 4362592313) (lf 1004407180038225934) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 1071946882005975076) (lf 1925351) (lf 1925351)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 7449485355) (lf 100067638165556) (lf 7449485355) (lf 7449485355)) (node (lf 130305886871693) (lf 1062977070374420584) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930661) (lf 130853024677926) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7527046280383705464964) (lf 1008913528579162128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573461) (lf 139654620758136) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 6272532573176966791180) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 134152767569976) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 927836092177694764) (lf 3691241495) (lf 3691241495)) (node (lf 352283) (lf 9298276011418640646208) (lf 352283) (lf 352283)) (node (lf 2056413) (lf 101164599672846) (lf 2056413) (lf 2056413)) (lf 136905641238713)) (node (node (lf 15369347237) (lf 17046683672) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 14161182740) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 855781796473192498) (lf 7315693637) (lf 7315693637)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567661961254) (lf 123157516910646) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 16040714443) (lf 720652915320127496) (lf 16040714443) (lf 16040714443)) (node (lf 139104396091565) (lf 8707908131370195288106) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7600770206283894702214) (lf 13087522846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407757334) (lf 7379562407478526738462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974871) (lf 6272631652368769122316) (lf 974871) (lf 974871)) (lf 139104933028083)) (node (node (lf 253979) (lf 1008916280780783688) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1071979315988381704) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 1071944682177413140) (lf 8389369941) (lf 8389369941)) (lf 16980599019)) (node (node (lf 12416491657) (lf 918833285130780696) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 116009482977316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 1071986464424575084) (lf 7449944167) (lf 7449944167)) (lf 3227941))) (node (node (node (lf 13490069641) (lf 3195253) (lf 13490069641) (lf 13490069641)) (node (lf 3691421747) (lf 116561655005256) (lf 3691421747) (lf 3691421747)) (node (lf 15101173961) (lf 81372987424776) (lf 15101173961) (lf 15101173961)) (node (lf 7584211023) (lf 12348489776) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 13087801408) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 9150404810258172526636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 1062926485121531916) (lf 6510288981) (lf 6510288981)) (lf 9298276040563618513076)) (node (node (lf 105014032031887) (lf 123154966773776) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 1062965519932293132) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 1071938082557001748) (lf 1826975) (lf 1826975)) (lf 14093884496544902529118)) (node (node (lf 1053936882281627786) (lf 1008919572671741976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512069) (lf 1004407181917274154) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 11006246948) (lf 66528037642313) (lf 66528037642313)) (lf 3375425))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 1117015860944044056) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 116010825220144) (lf 13490495625) (lf 13490495625)) (node (lf 16175145191) (lf 101166076067876) (lf 16175145191) (lf 16175145191))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 819754100241744018) (lf 139651399532616) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16174915729) (lf 882793497022201864) (lf 16174915729) (lf 16174915729)) (node (lf 132507192090831) (lf 1098982770468175920) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715085) (lf 13825065027) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 9372062976718496792620) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967257) (lf 101164465455116) (lf 8120967257) (lf 8120967257)) (lf 2023543)) (node (node (lf 8191210140627843072142) (lf 6346391609265000529936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691372703) (lf 950340894765252622) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818524) (lf 9002839851673342902292) (lf 193520556818524) (lf 193520556818524)) (lf 140204578889919))) (node (node (node (lf 2483101701) (lf 3359055) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 100067101294636) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1071972722139840568) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1098969576328527910) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 3506559) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852204085) (lf 136353669906516) (lf 7852204085) (lf 7852204085)) (node (lf 1990867) (lf 9127198728) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 127555295051826) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283283) (lf 878296495940796446) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 761883) (lf 90169483231246) (lf 761883) (lf 761883)) (lf 2039929)) (node (node (lf 1368227) (lf 12080021528) (lf 1368227) (lf 1368227)) (node (lf 106115624272032) (lf 9530138638) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925315) (lf 11141382182) (lf 1925315) (lf 1925315)) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 7449600049) (lf 116560312827956) (lf 7449600049) (lf 7449600049)) (node (lf 15906480269) (lf 15570985064) (lf 15906480269) (lf 15906480269)) (node (lf 110016382146554406048989228) (lf 1062942977795948586) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140973575) (lf 1597464) (lf 1140973575) (lf 1140973575)) (node (lf 828761849185206420) (lf 7600833264370896437278) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002017000365523092) (lf 78074720927756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 134153170223166) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 1008913530995081268) (lf 12282159239) (lf 12282159239)) (node (lf 532533) (lf 9150593983432754987092) (lf 532533) (lf 532533)) (node (lf 2056403) (lf 8781695092272004923406) (lf 2056403) (lf 2056403)) (lf 1121531563521802424)) (node (node (lf 8412526040113556504708) (lf 819749693805658136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 14966587440) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 1062950677867495480) (lf 15906709733) (lf 15906709733)) (lf 3473689))) (node (node (node (lf 13745036271623) (lf 3342697) (lf 13745036271623) (lf 13745036271623)) (node (lf 3288702993) (lf 109964048269376) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 8781280757807751200776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127393965) (lf 130853293113386) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187857) (lf 12080021539) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 8855364983772758523934) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023641) (lf 90169349013516) (lf 2023641) (lf 2023641)) (lf 139104933028069)) (node (node (lf 10551960965571011592206) (lf 774698303697911824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 950340894631034892) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 747678905225494548) (lf 14832804045) (lf 14832804045)) (lf 8389566573)) (node (node (lf 127555698213028) (lf 1135006070465789976) (lf 127555698213028) (lf 127555698213028)) (node (lf 13893165191) (lf 1071972720797663268) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 747687701318516772) (lf 16577798375) (lf 16577798375)) (lf 3457327)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 100066161770526) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638012041) (lf 127558314950704) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803301) (lf 107763145932836) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403045515) (lf 3539321) (lf 10403045515) (lf 10403045515)) (node (lf 1089971177395601554) (lf 131955086458956) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16175079569) (lf 10738532360) (lf 16175079569) (lf 16175079569)) (node (lf 140203773485263) (lf 13153894448) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 15033720928) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 9150449850652492824628) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 107761535320076) (lf 8120901657) (lf 8120901657)) (lf 8523800679)) (node (node (lf 123708011454623) (lf 6715389541134645952528) (lf 123708011454623) (lf 123708011454623)) (node (lf 105565935550622) (lf 1004393985898496014) (lf 105565935550622) (lf 105565935550622)) (node (lf 1013431976714764448) (lf 127553281785876) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1148555360443547838))) (node (node (node (lf 4630618117) (lf 3490127) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 113261241024556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124496039062568972) (lf 14161477688) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846282987) (lf 8781505954281794551846) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835723) (lf 13087408144) (lf 112711552835723) (lf 112711552835723)) (node (lf 7852171301) (lf 136354475212896) (lf 7852171301) (lf 7852171301)) (node (lf 64327135043605) (lf 127552476479496) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921200) (lf 8560172056890246201400) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 116560313360530) (lf 918841536971112478) (lf 116560313360530) (lf 116560313360530)) (node (lf 16711688377) (lf 9371873831031705026614) (lf 16711688377) (lf 16711688377)) (node (lf 1007691) (lf 93468018163726) (lf 1007691) (lf 1007691)) (lf 13872496543863466164280)) (node (node (lf 10773132750418740527108) (lf 13690830872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953518240) (lf 950349691261059092) (lf 12953518240) (lf 12953518240)) (node (lf 1597603) (lf 101165807632432) (lf 1597603) (lf 1597603)) (lf 3326221))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 7449436199) (lf 138550545711156) (lf 7449436199) (lf 7449436199)) (node (lf 1695823) (lf 1099008065611399276) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 97867943788586) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5301854223) (lf 109964249595928) (lf 5301854223) (lf 5301854223)) (node (lf 1098979476296204436) (lf 9297969747952281223198) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974937) (lf 8707529812508821061644) (lf 974937) (lf 974937)) (node (lf 68727597867109) (lf 129757942218856) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330428896601853558792) (lf 918841539252813888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1024053) (lf 116009215262728) (lf 1024053) (lf 1024053)) (node (lf 2056347) (lf 130851414065166) (lf 2056347) (lf 2056347)) (lf 2056315)) (node (node (lf 15503515783) (lf 954857684640038936) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 129756533358700) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 1071961175657136190) (lf 16443613413) (lf 16443613413)) (lf 3408159))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 123158187999296) (lf 7583703057) (lf 7583703057)) (node (lf 13893214353) (lf 6272532570977943535624) (lf 13893214353) (lf 13893214353)) (node (lf 9298240007368015970476) (lf 1044932977064558640) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 26939175837705) (lf 12214255651) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642841255) (lf 9150539910550412492830) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 6789167508031340363788) (lf 1728663) (lf 1728663)) (lf 136905641205941)) (node (node (lf 86441664369572064459407374) (lf 98965710602256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523358271) (lf 1004393985764278284) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 91269397528596) (lf 794719) (lf 794719)) (lf 1139548161054703836)) (node (node (lf 127555698196616) (lf 1116992771199516696) (lf 127555698196616) (lf 127555698196616)) (node (lf 40136939708425) (lf 116009617195046) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 93469494558756) (lf 16040911047) (lf 16040911047)) (lf 3506487)))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 1204363) (lf 1204363)) (node (lf 7315267629) (lf 113260301500446) (lf 7315267629) (lf 7315267629)) (node (lf 7181279307) (lf 134154579509296) (lf 7181279307) (lf 7181279307)) (node (lf 15638241481) (lf 134151425392676) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 116562057658446) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069697327248) (lf 90169080578056) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1080995317913796814) (lf 1099008059235991600) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 16643981347) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 9150503893848021368884) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101272265) (lf 130851279847436) (lf 15101272265) (lf 15101272265)) (lf 16712130791)) (node (node (lf 123158188531870) (lf 9150395787665754980368) (lf 123158188531870) (lf 123158188531870)) (node (lf 1144019871287656606) (lf 950357387439915022) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990885) (lf 801730904363253796) (lf 1990885) (lf 1990885)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 3288686631) (lf 136350985551916) (lf 3288686631) (lf 3288686631)) (node (lf 15906480331) (lf 1062972120760156228) (lf 15906480331) (lf 15906480331)) (node (lf 15772246187) (lf 8781713119864653971494) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835717) (lf 878307490117713936) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025331) (lf 138554572243056) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974708232082422267924) (lf 720654015100207116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175177961) (lf 8781713129760258621496) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 1080971123556745246) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 9371954895824997842998) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1071934784022118414) (lf 1827037) (lf 1827037)) (lf 13872496542763149099064)) (node (node (lf 88255274414894044026257412) (lf 16107044888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 1062965520469164052) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 130852622024752) (lf 7852597349) (lf 7852597349)) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 7449600039) (lf 112162400469046) (lf 7449600039) (lf 7449600039)) (node (lf 12322920488879339945998) (lf 15973638254) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057823949) (lf 9002866885365735079978) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955787) (lf 131954482479128) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855654) (lf 8264961087021922041886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778263) (lf 1071944681640542220) (lf 778263) (lf 778263)) (node (lf 68727329169461) (lf 134156257230956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028832560988168) (lf 1135014321366990912) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389140525) (lf 122604673695752) (lf 8389140525) (lf 8389140525)) (node (lf 6510321741) (lf 882793497827508244) (lf 6510321741) (lf 6510321741)) (lf 1040507)) (node (node (lf 15637733541) (lf 819754091852234776) (lf 15637733541) (lf 15637733541)) (node (lf 8412670172895966150788) (lf 1826976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1062977066146562152) (lf 16443547813) (lf 16443547813)) (lf 3522847))) (node (node (node (lf 13490004103) (lf 3457393) (lf 13490004103) (lf 13490004103)) (node (lf 62126769446929) (lf 139650862661696) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079631) (lf 78074452492296) (lf 16175079631) (lf 16175079631)) (node (lf 7584211047) (lf 1062950674377408560) (lf 7584211047) (lf 7584211047))) (node (node (lf 1225005488064790536) (lf 12885426211) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 135802505322663) (lf 9297969755648862617644) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 855760899175481356) (lf 2023575) (lf 2023575)) (lf 139104664330421)) (node (node (lf 105014166282391) (lf 112159850332176) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341879) (lf 950357387305697292) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 828743699055116308) (lf 1843423) (lf 1843423)) (lf 1139548161054703836)) (node (node (lf 129204227498123) (lf 927851479636181016) (lf 129204227498123) (lf 129204227498123)) (node (lf 12101460469257547055112) (lf 1071979318001647654) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870068535266164902) (lf 1062939679261065252) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244349)))) (node (node (node (node (lf 1597587) (lf 3539273) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 136350046027806) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 14161428530) (lf 13758980235) (lf 13758980235)) (node (lf 16712016073) (lf 93469628776486) (lf 16712016073) (lf 16712016073))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 29140480991253) (lf 138552290541646) (lf 29140480991253) (lf 29140480991253)) (node (lf 942163) (lf 93467615510536) (lf 942163) (lf 942163)) (node (lf 1974385) (lf 16375513136) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074131) (lf 16912769148) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416639157) (lf 8855446060660679245876) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 87970460073998) (lf 778333) (lf 778333)) (lf 17114783975)) (node (node (lf 303139) (lf 9298239956233342550032) (lf 303139) (lf 303139)) (node (lf 4362592305) (lf 882783597860782094) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 1098968479770247204) (lf 1990887) (lf 1990887)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (node (lf 4228259879) (lf 105565196386356) (lf 4228259879) (lf 4228259879)) (node (lf 15906480325) (lf 1071984268823871592) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930637) (lf 801734195516145706) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401546) (lf 1080971122617221136) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973625493) (lf 139654889193596) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 639588116121894924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846332147) (lf 107764890763326) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546515) (lf 1080958479508570156) (lf 10671546515) (lf 10671546515)) (node (lf 1007659) (lf 8265096218100487585864) (lf 1007659) (lf 1007659)) (node (lf 1810587) (lf 8781505941087655018510) (lf 1810587) (lf 1810587)) (lf 136905641107641)) (node (node (lf 12148056197) (lf 774706000279355416) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 116009483894820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1071954578587369522) (lf 7315693605) (lf 7315693605)) (lf 3293461))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 11142328842870677880846) (lf 131953610063926) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 16040714439) (lf 6272523563778688778248) (lf 16040714439) (lf 16040714439)) (node (lf 132507057627309) (lf 127554758180906) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927820697673220230) (lf 11543085091) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091763) (lf 7527136360068471586846) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038938879508502) (lf 738667307924226060) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641320661)) (node (node (lf 10671579283) (lf 1080980469741125716) (lf 10671579283) (lf 10671579283)) (node (lf 4362592311) (lf 1098994316682887176) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 10738630676) (lf 8389369933) (lf 8389369933)) (lf 17114816755)) (node (node (lf 15637880997) (lf 954862082686615576) (lf 15637880997) (lf 15637880997)) (node (lf 13893181639) (lf 122606552743972) (lf 13893181639) (lf 13893181639)) (node (lf 7047274567) (lf 15839002732) (lf 7047274567) (lf 7047274567)) (lf 3260709))) (node (node (node (lf 900799099506311300) (lf 3309941) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7717937171) (lf 123158724870216) (lf 7717937171) (lf 7717937171)) (node (lf 16174915785) (lf 765699906710355976) (lf 16174915785) (lf 16174915785)) (node (lf 8523735147) (lf 882809985133166640) (lf 8523735147) (lf 8523735147))) (node (node (lf 88520417992841) (lf 13423108168) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076626847213796245654) (lf 9371765739143089799212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 1098955282677366796) (lf 5973385289) (lf 5973385289)) (lf 9298276040563618382004)) (node (node (lf 105014031999119) (lf 131951059927056) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 1071979316256817164) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 9932505108) (lf 1843297) (lf 1843297)) (lf 14093884496544902398014)) (node (node (lf 1053936882281627786) (lf 1008922871206674456) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147973) (lf 1071979318270083114) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 6789203550022498926628) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p40185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16163bf8fb30b0940ae1b98dd0a053142c813c5fd0e6940962b983851f49408e1558150a04313641fc501f8c1e405c2d8501d89b6054280dc06f02a140662b987112021405e324875d0edd3ffe3a88fff1dc1160e2828582898715a426150158cf61ab27abc4a31ead404e2c0813910b205a43ebc8070fad40461c0877ea01f153c3b9500d855e380a805c7d120130b643f6c8890fd9401e0a9900590a21f1644487c4a00718fc76b50018e2e1c4c2d84fff9de23e9a42ac7fd1006227c42b87cd10aa05a429385849ffb0a7444f87eb05b13de67bc889c9ff709ac6dc4ff984860b727fbc57b0716060c2a7878e9f7f15bc0ae8583109a227c09c83791f7d3f067e087cc9feb14242b7815d1dee05a27f9c4610d2d3fc63b0875f0b613fbe01f812b1fdb005c0604feb894e1d7c3644fe98ade160a3dfc4a30f7d3f9e25184c29fcb0f1425f4fe38b8e19aa6d8cdc5074236c27f0c4a3097d3f7e42b88549ebb15ac31386b11eb93f7608a82869fb71d643b94ef79dee054a7ecc2371b553f5e09c8fa09fab15943b94f8f8c1e3e3a7e9c30d07453f462ba80c902d93f3e37086ef0b613f3613683a29f8f1c542bd86dd0dce1d647e34fcb82ba3f262ba837902d13f1e3c68fc58d0a1a242d84fc386120b627cac5731f293f0644f884c9f7f1f340b44fbd8afa0e1c0a281829f771c1c3a54f958b0a213444f87cd113a3e527dcc16101a2060241ac31310693e66281849d1f311fc640387f09f6f215442b8802906b127428181390246054c3e087c3113e22643e6883502d2149c25a4fb58a3618643a54fb3909a3ec644f889c9f5f15ac32d87749f5b15cc388836b0efd3eae42689f29f53055c15281509f4f15cc38883830efd3e9633d87809f470dcc7524f938aee3e4a44bc899112d3e862ba836302ba05a27cfc3fb1f3b20d440bc899102d3e6e24e84fd096a3c1c4f94f99896a054c7cbc83511321f0a7cac16909ba1dfa7c9c5191f093e462f2878c9e033c0444b4f8f8e2a15ec30285b10ec21a143c64f8d89461bb47c5c62f0b613e2636e86e70b611f5642b87d49f0f1c643a34f858aca163a7c1c4f70e8d3e0603280f49eff1cc47bec85510ae22327bdc7cd1ef3227c3fe4f778af61c543c74f7584da36e27b9c7151ee31bc47b7c5150e8d06ce01a81b29edb159c1e284c09ed70c6428781569ed3022c33945f58bea17cc27c4f678c661a527b2c7210f1d3d8e2d285a902320a327b0c88d0f93215c3e44f5f811602e27aec5c70cd907fe316808b044e07fa7a0c5eb1e811fde21e822a818702542a840bf817e002406147dd8fee1f727adc62d03f50af60d582bc9eb3175437e42bd822a0af47924f578ac2130a7aac7191ea7146c30f8748901f02440fe444b9096203a21ec43d089615427a8c3b1095e0f027a7c1ab0b3a16940e88013051d3d360d58011002e07442cf828e9e97067c2e182af03613d2604180eb013d3d1e34f86689e8b144c27c4f09808e12f4099474d808e3c223a2c74509ce1d327a1c6270cd53d0602d81d08f53224c3d44f3f8ad61dca79ec89f11051e5e2d28694800b1e5c00247998f320012440c5d30cd51fde44087f690ff18d42a8487d90fa224c43143d7876a11241eb47bb8f7622043d547cb8a26130a3d0c1570f371e843e546db8db604943cd887e8ee31dc429e877880bb017427c4f3b876a0f5a791c06109f121b60d28f228f3b1e744364465876e017423285ef07d13ce63348f378c5218ac2a84f35828e0c02799c1a50bae1b040e3800b05153cc631681fc9e5f0ed402485d907a53cb61da80490bb20f523dfc51509891e6e3cd87be9e5718b433647ad90961eb2405c7ab1102202a435c86b1e5322043ee4f278c6e025c0ff4f258d820a32791c5d70d820a3400581c68ce718cc0fe466f8cde16543394f218f623c7e44f87cc9e3b172c3104f1b8ba21dba071c4df0fa2222441e40e181c2004407149a18d820aec380499d932e267436b89a0993b32747694b13932e27940378b12993b3b5c3508ed898e307b40f285cd0c4131be36085c90df509461288c6f193a08ec6394c6f848a08e46374251994231c41288c9a9e33024431682009e2f17c4313869c9e2b0e8c44388890ffd206e43c881a9bcb15dc251851109f1068e2bb85190b1d06860d0819f03463792204c40907fe13e2789c6330d2d3c4636281ab05e60a3a787c63503f91c9631786928d8713e42a886c30b621d843924f0d9dde0624785c16100413c261da84bd0baa0f5a317c6310c5e1542783c84f1e0b226441a4f0382c20262780c899109d10b620a842c9dff108c233482f8e2e1c4c3ae85b08f3f1e7c41744d789ba135c3bf4efd8d8e0a3234dc63304011a6634d859d0d313bee2ba850f02720c640b68ef982ae3bde3e6889f0f813bd62ba815d0eae05ac779c77f1de31f5442b88a69ddf04fc0af81889ddb17243104eeb8c9e19842d84ee9869228ca773c6510cc616c2772c30706be3b8e13e82d8964f04ec09181549617143c18887308a3f0da477044cb893a132c28f84b493e715bc27e85550b0927be4f78b0b164e0c2458749ef93e627bc18389e496170c4c1868b0a9dc304f40b44edf8ade14242c44edd8aae33862b785818a121602649c089011a1542632c19f0365008e011802d004e3192011cce10046324a76dc03f0175) (q (ReplayFast.packedGroup 6 0x4742624ef58d9618e43b44b278282008244fc63f113310ac22988271041224e302901e91231b7c7c648898ae243ca1e3c4a3078d21562b78854910f15f4786487982ba41c2437c15d214521a62848fbe90cf15547cd48358aea20d242fc5072059217600b8f1090b7140c593485786fa3bd20d9c5c5036516260d48f5a82d715d40b543bf8ade16221d8c3b1077d0f061d883c087870ec41e144b7893a12da0d8c19f036106de0cf81b688ab15c422a44b5893a12d2258c49d0961161e2b785868eff15cc3bf416f8aea05ba0b3c57502cd05b62ba816c8f0315cc3c0477d8ae61df23c2c5730f09116e2b8845a88b315c422c44538ae2114a22bc57108ad06d60cf81b4835f067c0d7481390ae204a40ec8571039211644988448f33224c3cc47db91261f6a425c89310d1209643c88248f6b21e43da483d911220f2424c889110d20fe44c883e904722644114843913e210a3f2c89f0fc91fee3fd886690231fec40843dd90960f723d2c84b0f491fce43787f28f7b21bc3de459191221642002c8910009164642d8590908f217c2c8484590ba164229ac8490a69210e4228534907f211c29a44df907e137a420c84309bd20f641e84de9027210426f43dd90260f72883c709220b1d5c837c15d20dd160e2b78582a20704f40b4c57502d1440600b828c9fcb144c2b38fe48f0715cc3c14b0b8e162c2a28fc5750a3d3e462bd8f909fbb06ac7ee4f858af63e127a0c1a71e81203e0d4880e9eab0c9c7aa4f6983523da278cc1a91e3126862eb89a09e4b06ac792486d857621b2799c2bb1e6543fe2f88f129e1f06a47874eff8af23bfa77ec1ab1df91a6e0d4869a838f06940e343cf876a0f3a1eac3b507a91b2625386c8823712a408d41d1834e07420fcc1a903f1163e2bb858e898f128c26344c189461302262c4a3098910961dc842487a30ed41e843d3876a0f4a1f4c3b707d108060d4820083f706a40fd41fd835207f2233c57908cd1e562bd87948f1b15ec3c647918af61e42146c1ab05190a3e0d5828e851706ac145428783560a1a144c1ab0511061e2be8186830315f40c041838afa060a0c2c57d03091e3e2bd878e8f2715ec3c950fd8eb23dda87dc38920b53fae38d8fea83ff06a40ff4f2783523c9a777c57d1ddd43e63a3874520f21c4c80f50f78ec21d7c3448f8f1f9e1d120c4c57d031143d61f084f8a1e7059c2988454a1e318fc6ef45818a1215bc0ab90050b0143be28489f30f431e8442c4ff582723fd2876c6190e8543ae8258730a1d304ec16e4f918e3e3e42873c6f30dc63f12872c7591ec9427e091909ea1c7192482347798caa1bd43bc50e18af20f7c27c50df870216127dcc57d1f71437609d8f98a1b712bc60b50918bf21d2a40cd0911031205e40b8822a1b31d1c3a586e11f1d435e7ce83f4a1ab03440698020a0e304e483850d386f61612868c8850e59433e2ba813902d143363758746a1973de41d150c9823a3f9a3e6c4d10f99431e3ae875b0b61431629f854f0eed430e4448818a10b42143a250bf8caa42fa860c7591f5d42fe32485b0a17b0d9c1d150bb8dca1bd47e250b98e6a220c44ec89f0ae622743bf50b78aee3e1285ac7c12167227c44e90a6a163213444f889d215f1d5c85450ad8cb61dc2855c7190dd60c843a350a986f63e962b98fa4a14f1d5c80c4f959f2a13442678ef2a14b42143a1506b8ae61d5c384873520d6220a851c5070eae0df47ca50a18e161cd27b2c57d071a3d92834c09b086112fe3ab857320d112ce24e84b2878f12fc7f283c70cd9427e36a8f98a13b15dc2c7909b891e064a829c57520a51f362ba83a30ffa1ffc44f88890f9a221c0b484dd0e6942663139046a12f0ef4764509587b60fe23d8c8270f61424e4439091911221d2261c51509853d767ae8770a11f0694164508d8e9617a427c508b8e2a1d1a844c3bd07e940ce3749032a02715d48094673835219ca843c13902a5421635887709dc315d41c18ee0a05f127408e84b4900f15d481747b7900e1eda3d9c7c50f65209e44f8826a10715cc38490829e634204356415983523cc20a7c15909a2053a841c67b0d5a1e0c840cfb110e141fe3f587fca0fb1f143ff44c38946130a7f2c4a31fc93db62518f6c90ef21e443b4f8389d23e0a83dc56b0cb61dba83cc7170c0a1d0a3e5c4a30ad21bdc3e544c38dd2130a83bc7eb109941d63fe83a2a0e715ac3ba47e790f21f9a838c7550e1241be1be8ef38ae63bca17dc50f05f5413e8278730a0db1b2c3b9506b913e2274834c37b0efd419e2b48776a0cb1b2c3b8506388361542830c54d0899417e16782e10599417639882b102a53dfe28389f30daa3dfa2c2c56f0ab21d442c242fb82a63d8439842f985f213dc17d5021a0421cb2779cef302d1416e39090398af640e282cc31d0755415e2fe86aca0ab106c24d505382d23dee7bd83a2a0a31184070504f9e0a22123fac8990fe9413624e83bd09611fae44f87ea9e7b3cf43f5504b9f62220a824c3db1077227c41d84dea08f1c6c38f85b0a08b09ec16c50439f6e0e8a820c5331f4d40fe3658730900b201c402503d84d60e8a81dc8a5105b21e441650398eb21e3a81bc06f02ad40d637b90338ad21dca818c27b02760b627ffc57507063ffa817c37f1dc13b8e385830b1dc540462b99010a05b15bc385875706ee) (ReplayFast.packedGroup 6 0x40b4945cef115f54a1644b9284a4134a2c90480e70aba28a44e78af30d3e27cc426884f10a23ec444b8849251a4a3c51b9291147615ec1c487210f261e3c2a38761032a051418090e10bea1a5a948c7510e121da439686a10ef94a3e38c9288a51b273c57986cb0da23e1c51b521f8196487c22b528b946628a44e78af313e621344288fb11092289c8998a37214e28ec38a92898c3e1d2a943c37502d94a1631f87550ed14a0e0b28194a503032c0b3527f90a21f1442687eb0276054c0ab811d00ca0b2c0f6827b03920b6a904c9a51452274451989f3237b213478f8fc982ba3f22581c3891fe21e3a57dc15d24112bde31f8a2c95eb0dfc51349d192da062c50549cf93a2273c2848b0293a3140c27e89d095e728c493e832915ee0c141918af315f62bd44e8870b027646f2579c9f310a22124398870b138e47345794af78da21b5457b527d934a28c451c8a33146e27cc195884f144a3c148fa527b90221f8a93cce8f095e35fa93bc6910d1e16c293ac5d107a549ce385830b0e6549a63c6878f0cea0d749348458a4e3058406b8180a4df0fa427c526d827a4582935c0cb108945f6258917d086549a641887d702d5499e409888ca4cb1c44931c83d1145489e9138166a4c3059c3e9867d105a116292fc59f0df949762ea83cea4b7107c22652598fae223a92bc88d24ab3f7c7f452538d7e1bf2928c30b0e61493e3ac8776a49b431c3b7524b9fbe161a871c65521c5492620a8842a48f010c1e85245808617541ea5243819605aa920c3db223145de2aa84fd077a45da91fc05b03a147861ed91e0a47b033422a523ba3d61dda91cc7150e95436638a90d8a46f1d6491ac7150f1948ce2be84f309d61e540b98550a4631c448b6522f8c2a16c28c7d0c31092463a382c3db0e0948b62ec8f3aa4571c2c7bf4c6f858e31bc1675229905a214a913c4db08a948967758776a44719f4354522186ea0574881521f8a62059a90ec3df092d486e313866c9f3714447cd521980aa079a90bc3bb0d963f8290ac511216d484e2b181a2a4230e340c1520f8c361d12906c82d114a1e0a905c5e50d2d3e7e1de855b1f3e12ca904c37d219d481e02183d2a37746ec452520588a640ec3be52039f1a07ba900c7c5234d47fe27b8182a3fb186c1968744a3f70f6c06591a721860fe289ec123227a47d280ec3fb07f212bc80e51f9886214bc3b451f7863e372a8fac55d02461b5c25a51f3877610ca8f8c3f72186469a8f7c1450e420e3417e51a38a1a1b2c26383bb07f6468c1fb51ed89b6055a8f5c54b089947a60e687230bed479e390838d0f29479681f8fe6a2c305748b051e38ea2472638491c8a3c3032c44451df80fe4776009812aa3b71bc41968746a3b3033469c51d78f1e1e341ae867502da115c8eac82d0fa5474e8638550a3a31dd43b985510b9e18ac33651cf888e02f2817c6cb205d473628491578246455a8e5c7510ef9443e8878410a39319e43be51c79f2e053a8e2c71d05061b228e1c52f0ef9470678f8fb12083410477051bf89be206c1fc51bd862e1b5409182faa37720b422b51b98ea246de384877ca36b03241c2816d1de21dfa7d3cfa720962c2a8d9d1931ec242828d8c03900fd46be00b812aa35b1e6c45451ab8b3e1bea8d4c3fb1f3b3e742584673812219ca8d3c7d1105622228d2d1931ec22c2a8d1c4db0e56055a8d0c4db07ed467e3ab919d8e121dfa8cdc6830f05432636590c888c718bc2318424a1430c448505199a0f2431c3b9519788521aaa8cac13b0612055a8c9c13b0622055a431c7090b0921161ed84548bff17fc4228862a32300f41e8518f8da240862fe9020a31b09bc07a4b27828e2c9a8c5c783114e1f540b651899e3e21347f451878ea21da28c2c5550da23c1e4f98f070961460e7d98fe8a30340ec229517f877a12cc215917d904a20da8abc5550daa455a8bdc1c903d145e622c903b0f0145de2598f05109e3fa286bc55b077a435c25951758cfa45ce22986a90f3f1e7c43d481787ea205c2155171827e00828b7c70922db1d443bf516b8c7e1aaa8b4c67508b1355e1de8d56a22b146c30f91150821459e2fc8748a2cb17541e9516387b61162382c67d08b11bfe38285970dfd45863ab83751de5457e20a8454a2bb14c422a515b8b7631928acc5550da2455e7f48f070969046e09f811aa2ab3e741fb51538be207428a8c62f0d2d453e2638f2f059d453631c8770a2971d643c851498cf61e0a8a3c7210f1d45161f8883aa287172c1e951418d42114a89fc5131fcd44f67cb8150a27703fc03c88869e6b072c79a513981160302895d12b0e5944de31f86a8a26b1b2c58551219092448489483bb0d96131a899c6d1161544c68938156a25f01242ec81c6a24f1f14893512d9efa0efa895c4d907e944a62fe8736a24f21441df51259e3e448e42683bea243430c42485fd07ea136439a511f8d1a44763ac878ca237439c3c65119882a114a88bc2b903ae0bfa88ac4f30e91444e28a87451fc23f9c30a910ca2233f847f3812907a5443e279874aa21b011c1e9510b8dd21d12884c67b07021e0a879cf9709653f2609c8fc8a14710dc2a850718cf2114a816c7512049407e0e081bf1e753efe38c87488f33009408f80710f321e8a7cdc5610b1d3e3601c803d09813d6e1e58fe09e2319f43554f0d8d96))) (q (ReplayFast.packedGroup 6 0x42c44f952ab808202e2951c5f9202b09bc80a5285812200828f8c6eb0e8944ce2e38770939f0e2c87e48818c5a220208fca29023e273c0c8818f12da282c4d28a35146204e42818489145601bc2448a2b090611dc5168a2f077a032c1ed91f0a10b475422c49d186123e624e7c11f145244cc51a8a311466274487d8a3b139e28dc38489f3109a3ec487d84bf1475273e4e88325139e282c837c3870751273e4e890fb147626945188a33139e4a1457d49d1946628c42aa88e511c226944e78a270276421451b83110e164a8c4e88a0b10be28ec3ac838b20721e4427384f30e363f141b9906f0b022134032806f0fd618445158ee3082228942ea832924fd4a8e51389cf14624a8c5195085944e04ec47288e1210a28ec388837725664aac51252b38dd60cac90750858eb23f1c38a90fd0f1a0e9484252b18d96212458552af811607f2956d1c110994aae091830904fa054c16c87eb0f814a9e1dc8550a267047c5148a35146244cc9508a3b146627cc4268f1f254e282c954c38723c14a9e57d89a4a5430e248f05133947228cc51889a5139e289c8998a372542289c38a92a313a2282c1c587930cea1a3451780cd065e41bc7da884d1456209c8b152a3a4424a1678f884d20dd49262eb86faa3c30c8c1d443ed87da1cca8e8c63d1fd144ce899918b9efa27ca8b0c37b195544f642c87b701e93f461c28fd0a0df15547f450199f8227ca08fca29023e06440c7896d1416269451881390a0640642b2913d146e4584515806f0bfa462c51390fb14761c2483786cb0e5a220c78f8afaa0df1dcc3a7906ea317464c89487c0a2c344f451b8565031e282c0c8896d0aee11f42388a2f0196458487d8a3b0e12215a8b0c139144e1c2c8b08a3b070619e48c551a99de21e0a8b0ca2d082a04e434f875923ae13b48e8815b02ce1f4c416867d08ad44f62b28503031e282c09c88e511c206444b68519203a28ec89e8a27064a1c64855874b144a17e4091861f145601bc7cf8151145a1f042358f1f104e4784517513d82721c448b0501d8eb21c5487e878d074a422c3a587750dce1b742f2928ea03328a408f89a5146212740c78a0b032225b451c855d2032289c89e8a370da246a451585fd203946a62ba847d145a1d540ae863f0ed211c444a9249145d44f651c855d0a320c9438c87470e961b2c2fc901d0c3e28aa80ec503027201bc8d483bd145a11ac8fd8a2ea03328e42ae89a50a0625b45149019146e1b448548b0b00de2214515847d250a28b280cca390aba26942818a0b027225b480c8a2b00de44f4512832b203a28ec3a887112369407628c871521161d2c36585f9244246a43e883bd218628b41fc83db08d628ba80cca39141625b434f847d0cde28b431f8471145e032c0708d4c823f28cc5149019023e40744e78a310aaa3fa44268fb121f64a468578a3aa03b273c4d2901d146228ac5138a370aaa17f47f48f7d214140765188a2b144e27cc09d884d10a24a4486187c500de0cbc0a89195023a28943758745059e17e40f0901d196949f630a8744a033406451950a98da2469280cc11f2032147439389cf145228c451c927d13e621347d892a30eaa4a948548a3aa54b0e241d452a393e62134513929101ce065494b92a19476437e38890dea52f0e2c1d451299e3e488280cc11f139e26945188a39145627cc428884920321b448ac918f029a44a280cca391462273c4d289f3109e3c148fa8a25109a3ec447288e1145249f451b9019252e28ec3a890a8a52f1c648458389252d4a7e2f28ff0a03326944f9884f1e0a47d4512884d1f6223944708a29144e4a440738195253e28ec3a89018a53f1c54845838b252f1d2c3c786ef0c163fc2948ca271e3e48844e851b380de17f48d95185864a39ee3c7879321161d2c3b0875f194b17942e485b095fb0dfc7e84af39fe21e323d7c9f30c7b0dd40fac15d109a3c7c881411f939e28a457e84e70a36047c4d28a31146628dc2aa8fe9109a3ec40fa9297147507d681c838b10d2282a090c26f1cf9047e5198a29139e2bcc57e851b09d2139c1f589a5146228e446f88e3146e15544f986d1230a2134427885110b23c7c7d88f05112e21243db91f5096a4a448998a250242047c51d8a2707120c0417e875505061da431f863d0762202422588110fc21ebc0d78fc913a209bc65289a10df616540fd8def03ea001405380c701e5329608e82cf03aa39ec0a68ca4a4130574820c37902d52bf657e8a329dc304e4091830902a63e643e085271e3e3b8280fc7ef0fda1f54451904095fb28a4904901f15fa273c4d28a31147615544f9884d109e3ec4782929f254212d40918a25097e1c248558a36a5431b2c25f87070e121d1c51b529f93e621347d88a3b214e289a94ec15d06fa1d5c7ca529b8082071a94cc7090e614a5e38484be8c2f183430b85b0a1df2c2c51b501f95fa273c51989a521f6407c5188a270aaa27cc42788511e0a212425a8b0b024628dc51286eb2115407e2b7875921f61b2c8458a31146e289c24e89f30daa04ec188870b109a214451290ef107621243e2806507b242840a987730bf204742b58411203e0b3a57ec9cf15fa28ca94ac5cf0e012bf651889a506460c141978329144a27cc42887c5024647340a9813b15f94a4e2e7928f8c4e16c2904ca31147226949048a32a51b) (q (ReplayFast.packedGroup 6 0x291c287849d1dc23fe45258ffd14a2274437f8a4f0da242a474f8b0b01da220c78f92869ffb0e0c1378e889ff319d4287870b1ff229441c191a915f93fe62ba868d148a2bf43e8883d07b612245204ee1948e12742ba8ee114963fe452887910e9e1d642418477244205745278a43148a1f3c2ae93449ff30e0c385901f1d123fe47624ee18a1e3b8452883831d8a46cc33c8a4108e22912770ca470f221d641ba86ff149e35463688ec693a3159442d4841949a063c26f88410aca216c5538a6113722af450f934b0a061c441c181531dc23ff43e0485ba0721d6438d8773252a1dd2420c4df154e26e44e88aba89bf2a9c09189b8896b050c8b843ed86460ca419783ed13720c145538a4d14c21274281813b096a1b2c36b8abb0aca4b6c5418fdb04fa2af42b9871106ee0b643f787c91026216c1ed806f153a11e44c044b5954e29340918503096a2604242848b15222a0c2ad93011066209c420848f08f2435c55a84df153921062458a8307b6132e23c8a9c896b04ec5538a4d0246140c24e904f150601bc0aa87c10f861e6c4138f05099612d49808523152211ac54e83db1082115438880cb1aa1413e5538a4d02464d226a8cabd24ce287a40ac41507b641c226fc415228245fa1f6c3ed09be0c8c18289b31352140436a870b102a122424189ad135e156c827481589be0fb44d986d50a020c8c4d48305102a04f44d18cb724ce26f240ac3ed064626a438584df13661b54280832f06520c1440a89bd0e62220c3f592de902b26dc4d986d50a02499c4d188150bfa26b428b90b70dfe122c23889651362032c0708d50902b499c4d1870b0e66220c3f5932e87db137c19183050a1e0fb49988a5b154a04ec40a86cb0da62aa42b292db14fa17f49958fdb15554cae38592df1e7a1cd240ac3232662296c09d870b07da2a94194832f09be143c182934d0b1e4b6c2738a7d0bfa1ccc44187eb2656205481c835d1dc54d362b2932aa6634cc426f81231abd4d2e09d8139141d4d2696d85531f314d1e385870914c9499e8df858f1fef139c2748ff6a3ff499c39a51bf8a7e14f41c591ff20cb0e2c3c743ed86460fb48328a5aa2ab19d43c650dd88ee2a5a832c48914fa120c545850f091e11dc4bd8a9700de0f6c20a80cd08aa20ac3e29192902b4b7c55543ed8906122426f8323060a1b5409183ed14aa437453c43ed89be048c36a84830a1e0c8c182848f08ee2054832806f02aa1f0c782930107da1c2c52b50658a1e25c44bc870b0ae220e240ac4db0276295c4b883bd260201bc8aa44df86520c8c9a0849d0a02137c2448483148628f44d38a41077a1c2c09d84891482123c23b896f148a01bc2b883db107620541fb50498cba419240fc5712091137e9a0832f0652137c37f8a4f0da2378a26fd3410a02127419483230aca4b6c51e8a4b134e2904385813b0bfa137c4b7806f237e29142358a43077a0fec40f879b232546fe2b883db237d137e24e848508f2290c52283bd0ae20f6c1fa881b09bd4d1620a883ea68719743b853418652291a99fc50f00de464a99ec3bd1ba9413e1de904f09614cee09e932ea5d3048c97453398b4a19b299bc4250aa14cd63ea87eea66742140b7517d8ab60ef48be5331865204ba997c3751dc54cb62ae8f98a6571bfc6f14ef7827a3bdc881532986e607cc72c53278ec21e52992c1f919bd4c8e79487aaa64308ac78c8234a63f209c22b531d89d2163a98dc65d0469337e66f82110412086c6764cdfa636337c1058de8a637081410a8cdca63304440a453178b3e1c0298ac0452627175c0e353118bfa420a987c55510bd4c0e2839302907312741f6883310723c1441d879b110a05541f88732a61b1974116530b82723bdc86744b780de16021f6c49d099612dc98581550f821e6c41d888f07d94c2e1f783f31076220c39953099146429a983c5251fd14c168c18782a5cb1d5c97253038a02143c4ff53018ab612d2200c40d080213e297fc5e90bce13e28d6d1ad02a944ce2aa84b4940328042848b46a01b208c2184eab8e622c2c28089fe9c2f172489947dd83621f741ad4d9f9b3e0a748064d9f9d56385a6cbcd971b3d4b269648fe89b2f0a746cb52fd8ba608a40e350dd8ab6437297dc57d0af60e6297cc13b1dc54bde8038edc9b8304ec0a94d9f9b3e370297ac153200a3fa2259c3bd09654bce36a89989f4f1d443698fa6a1d71b4c3a890eb0efd4bc6384870b16694bbe92b8730a5db1c243858b36a5d7143c42487c50e6a13740a94ad9801207f24e8c55d0dae27447cc813915b14ba62ae89d09b3f0a646cf4d97855e365a610cbeb05323082973c5270a4a3bca755c2991d554b96804877e8fe31fc445452e3a14e228c3e28152a5c304ec17d52df86ee3b8a96ec7ef0f92054a96dc5170b1d280e36a86d314054b6658592d7a096429a96ac3f31ba9402680488a2996f1c2c87590a698d732dc63580ef1a3d4b4e37a8770a5a304f457e52cf8cea1ae2966c0c91a814b2e19287191f694b2644e884c826b18143a2412f826a002c09752c7a4521162962c84d1f6212fa4e8c13b0dae274287bc7150f1e43dc3c952c38bd6074289ad2210fa2212489a8772a583002403f52bf8e124af60648856a5770dec75652b98a323e1e1928f86a56f13fc8bf501d8aca4072836c75920d9407628c901ca56b) (ReplayFast.packedGroup 6 0x4d727edc83924561424182870b0e621b2c19483a50f5e0fb47ed92ad10a21f148c59192a55b14247f48559149d47ce0d381a503d1462e365850912de293c03783730ab229047448fe90a263f940778767109e1314521882323e51ebe3cd83290f5e062c50647af8f360ca43d78a0ca16b011402484c0a02316842d3869693c7166c00685ad02561bf47f347afa3161eba4eec5950d2d1fee0e8871f0be21e523d7c329064628f41978329149a20e4915850907da0ca418287af13ba1fec85a919293bb04ec85a935c8ff71c2c0738509060a4c2442487350e16142418287fb0a423fa44268fb113b91fee47388eb004a1c2c09d85090ade12ac424883d0e62177c02783f10b6e290403885131eda1e9c8648a430ff6154c2b486011fd2293c426884f0d9a04324eec52b20211ebe1948a508f3720e4915879b0ab2278a3cdc329149e2774194883924561ebc3cd8a5123a304f43858507070641b49738fe8a0db42cc426503fa55a3fa24eec9dd107248ac2ab89e38f361ebc28391d093bb0fb43cd87af107248ac194830520da277486089e30e16141c91090270fa2276c424903f1fc941b63cd87af107248ac28383ed20da1f444288fe90a4e201a836c569109241b458549df8eea277c3b94fcb909a3c7c7e552e1820e3402864c8490f8a4322813c507225a409a7b6c5131fca3db4365811d25c14d7e43b86aaa01b403442745298a52114a894c5591fd11ebe19487ae90730cbc1948a4d26b6063c1948a0d07da20e41948323134e1584288811d1fce28f43658b0b147a2bf6894888292d31f4c41687d10aea4d7a41cd35b06520c8c51e818f141a05740c8830515fa25a4287883895fb04f457e87d10f8a4d744d3535f81960f6c41e852908a94d762878152a6b73e6c1f651b38a1e46ca864c50f21922c2a9abc55f26ad4d662978452a19343240a953578ea218fc2888561082a478c4508823112e10ac90b8768a5c31c2c97053558b9e1bf29a9c5110ac24d367f0934d1fcd4d467738774a69f0a2436386c50f1d4d36023812aa3cb1c2c287922102ba1f4477b8849023a47929a4c73120961df29a2d0c724a54d0600380baa66b17d40e853318eb2154297ec5131ed948ae1948a489fb715a47ed518b87160eb28c0c381223545ee01f80430981446e34183db082a46043c250d58bfa3b42423d287108d3c2e25a818093cb17e48bd49df8eb2438c88d4847a1aa20369438187030a050c7854809a08e1e4a3a9c07900ea008226fc04125f90fb626f83ed06521d4c52447bd810e037a3a9c4df06521d4c3d7c32f14991d4e3d789e513be137c19483230da248ac51e410d804a208c2ac856f0c7e105c21583c1101220342c887bd0ea60494250810d107d105e2948415082e20ec423804f07b9279626f93408f5f1ebc26f8329149d278630087fb0fc5277e194832f0f5e137c1f68323060a27944f089df13ae279c981870b0da2462c39847af89be0ca43d789a6a65f1d5c96447af89be0fb419487af149136b66d683371b514cb6048869aa657042c220848d248d4c3e27484f508211ebe26f832f06521ebc5265157a032440a3d7c3290f5e137c52347af89be0ca41918a3d22ae1b2c26f83290f5e4a569878a508f5f155494a838b0f5e283294ac8ed11d21d643858509060a40e43c884e709e61c7c38d86750ee218e487186271dce292c8238a251c2e17447f4885110a6212443b90270d56290413a8411075a04244b75157a2ae48ae8c58b0aa2f701948bd515789be1e6e19483231479137e26f879b07da4c0c94a91570f364a5426f8323060a48ac4d452f58b4a1c0294ac4df06464a5452d89b302760d747fc8ee314321fb41c588a3214e2aaa94ac32309be296c4d9813b252a2aac96ed0a70fe24b7a94ad29506460ca419783ed0f36137c52d89b302764b74981830510b6154c82e52f1a14e2bc296ec70720724bc294ac3ed09be4c0c3cd8323060a2aa436985591fd2214442487310e16296a82ecfe910a221243e2905c89bf0cbc26f8aa6a3531c442c244df8f360cbc26f91a8a50f057c09f8182a3530cbc4dc832314c2155427e830502764bd23cdc3ed065e1e6c5574f99a4f60ec208dc15f0235223e14486c70d821dca3cdc3ed136a0fb4197832906461e6c551812326060c144478f9902a61f043f58a5d25be2aca7ccc13b14b9223e36a8eab02460c14447835d07162b5c09d92dd1dc53aae1a78ab0911f048c1828a5d02763e642a9885a8f370fb41918aa3060a297409181390daa4c0c0a9879b111e1c2c755517f8ad645c633387749b070dcc6c151418c0201c43d28864a153118424b5071806e02ea827c41508ad407e1168ffd846a3b86045820093a31b2c17d48418cba1dd241cc37f1ded0fb6770830506460ca419783ed074a21040c789d11ffa268c50c8a0f1446143c9a586d502461c2c2b98f991072156c509847d14293ff62ba8ff914b626a453285010daa048c9a587091f3220e42ad8a5508fa295a7fcd33b1d8f4cd491049d19dc20c141918329065e0fb41d28841031e274437f8ec7144226ec5548a630aea143c9a586d502461c2c7cc88390ab62a1423e8a929d8f1b4c7fe8ec713463fe450c4ffd94b626a47fcd34b02464cb2763c6d306fe3b1a770c30506460ca419783ed074a21040c8818f147a269c506934b12de)))) (q (q (ReplayFast.packedGroup 6 0x8d4194822b169a2e8c5d5800504923162051c04b00e100160418beb1d0e1f843d287ad0fb200b42bc8577182a09645f8800503de2d5c074804b00e2028c1f5842704ad001660a8083005a067c2bc857b0afa076c60785bb0bba027c06480cd018e4bec575893105de19fc0028c0504fe16425d1ce5701223d2c0f242578d6e124207fcb6f0816026c0dc8235065208ac1d38b4d04ae024407f4b9d865643325cac71124d903fe2bc857d1cae079407f8ec297230fac248425784ae2e425a6d3a7273e079a12bcb4d048e095a5a6cb4d18112e465d18c31048a30525b2c57716c92e3e2ac929c96ff0d8461a4b6f8aee2f5c5b2c57d032d2d76991809e872f15ec2be839696b7155494e4b53819e05aa5a8c3630eae15647ca4b4d8492090c5ce8e5717e92b9e1f583d30b2a08023edc69d0d71102e60e8b95081606e43ed806515ce4e7c9ce81e895cf2e5462c47db845a08ac2bc857d15ce021c07280e100b603ec5e082371785102e5ca8c1d037215e42be840b045a08ac57380870fb603945a9805b046e2d42573c5790af62b9c78b8b4d172208dc5c74b4d84762fb2573cbff04762e8a3edc5790afa2d6a207c0e701c1102e5ca8c1d0816089c5bf8b4d0af215ec2be8f1716de09045b2809118a1102e5ca8c1d274a06e410182910af215dc11a808b08161f6c3f48ee116ba31347a58ba3048209145fb8c3118522b9c34f86a71882103c082849895cf09045fb85790afa09e406480cd03b61ae45734c298af615f41cd83a1072e0b9c6144f4b8af215f4628c05101c930f62bc857b0d312e5660e8c3d1729102e0cf81b3035e06c47a580310b7616fc2054c3d8af215f41248bab01fa038261bc5bb0d4a17744f081b09773039c05d440b881630f25cacc1d037208ac121824916de395c5b24b5b81f2038212bc25717e2395c12d8b9488172d6c5dc8c51186e12f420553a78af215ec3588698a74b06e45f553a38d3e4e229d0c6530b614e7e2bc857b272318cc9c8539d8af215ec31985e50d394e662c383bf0a464e629cdc55725394e662668454a72317c434e4bed84822fb2761c05101b93a1e01681ae9caf15e42be809100b6039216bc37902ba4e42129c2d71d0e39241298e9a85af0b5c761823d1cad0b5e11c82471cc90b5616b84dd05a9028601783b1101602829cbc5bf272e21ae43586469fe7189c2f886b31fe54e5e0168c64a72b3cbc1e9803d03dd4e4e2038f2ea723032c892816aa71f1a0c3c0538d806e03e431d538b8b9217943198eed0dbe16c29c4c6270cd14e1e28a85690dd23f828e9c56b23a5102e20585cb007a0f528bec4ff22f94e162e385cf0e854e0e2829128a70314141df537f80b61fea9bec4cd09b63fa47e08168a6f705141c3818b030d4de633c93490efa133c26c8fe926ef48a42295349914a229c4168fdf08a613347f4520d8cf22054388920c9ffb14149644f1b9ffa07ea6eec6150e91376631685d3044a19b26dbcddd1b6e1a9c6ec4f0d8446010406049df922a17f4480485b8e124d22125cf0d21fa092c91f885a8f730804115424b8496277c81c87590b4e40d43dc4e3f8a0e38fc1df4e4d90ee214a71fd35f10a5386e2b4856b1e75092e78d81a9034e06ac1258e4d1c3608fc71f537587d618829b9c00d003202e29b8c5d10baa1dc2673cce71bfa086c6804ce78422085467349df8752277c1f6536f801602ea4efc7590ad240d44ef536d84160824673536b859e04541474ce399c6082c10d8dec99c733c41048ce2a6d3002400b812ca6cf001c009812ca5df141c97753658036003c0605363a6be1f4a721c1630aa137ce72182091be54d8603383a89e373c6c91fc329075148ae19b8e589dc318cc7704f1b9e1a3c6a84cc7b710b13c6e81c87590f221dd431390fd10b61ee447490fb04fa23c2786c56907da0ea24efd03909ce1d643c890fd10b61dd44ef90988f73139c3ac85690f72277e2b486f31e363f823dcc9df00361ee2736cdfd19ce08647094341868236aa715d2570e69388631981fa93bf15a43ac90470de63c343b748e7949a09f4530424b91ce08e41258e2091cf39b411b8e2a8f73139c47389df208e00543dc5127992645ec05c4f0d89ce4d347f085d113bf007400f904691d7035434b48e7801a003c82348398be248fa3dcc12b00420ed426047af8a0e3fa2033c32900ce269a3cdd06d1fd118063ac856913bd0b6e22b810d8a463fa2035c7910f261c7c7f840679e1a0eec1da8601107248ac284879b07da12ac197832906460c143d78a0d11d223ac473896f149a28f4896870b02763b7c520884d109e21442898f6d07921fac42487c52192290c58590a12326054c29f85530ad201ac0338a4f0d9a043416d82dd021e0d740929287030a060c3dc8059000a02040104f0d907248ac28483ed065e0ca41918305224e293451e912d02763b7c52088510a2621243e28b0b1e1a054a984c38b108d4ab62ab8fe89fb7010c31d486181da348a31dc0870175180619483231fb628f220bc08b01750436411856f0b6e178408684170c0210ac430863b0b2144b6284806f077e40148c9512786521ebc4b745df8766177c1ee886590ca18027edc32f0652293441c922b06523f6c76f884d1f62429c5284fdb827620e49158509224e04748968fdaa3173f7c1df5127907248ac2848305224e) (q (ReplayFast.packedGroup 6 0x1ecc07a546180fa07b2a2fc045281d51760dc82cea6d74dac164545b810e036aa2cc115051901de72e807703dd510e2fe9442a8af4c547978f16a36b04e48da54558a223d5c8b28beaa8a7101c7c683d2a8a3190c13a809d19f9513e7d89108a89b025c10053398b2e4ce2a25c07503960792219c1a5035208aa217c42f0a4610ca57ecafd1615512614d8ea2a29f1bdc8a74e6b853639aaa23c4e709d20bfaa22c1ef03ca17ac776544384de420a825d04b205151060dc8234a28710148a1543f822a0ad4145462b8ba218ac334444b806a17141e0844b0fc2067c1ac81b4a87b18b4334543b8b3a19a2a1cc62d0401218664788611b7150de3b38ecea86b0f8c03b8410a86716542d286fca6ab032c22a5253a8324d528a3c6bf0ec616549294dc78712451a645cc8b1b8d50c6114866ea85f16542d286fa9917356c0a68c8aa85b0bbc147542b85f20c040a0828ca853079c9f481eea84f17540218f3aa8175064a05542582724a02a11cde11b721a946ed54218e421e4aa0fce7d1d761a9475a541d89c61542a0dc6c127d950662cb85a50cd1505e20a91d6a82b14042858b3ea827105434193490f054c7e20a80cd263d504618590eaa81f174c0e3540d811602f29f2c709070a4f92875c70921d5502e2e786faa8130c4438588490fda2c2c16c86cb04f60b2aa03ce4b042237baa02c3e708cd500e3ac8774a80308b43ae8f1aa7ff1c249f0486587b64f4a1d9c3b310c94ff60f98e4a9cbb39740f753fb8a0e155c36a8f06a7f30dec96453f7838608d29fac64d0b61486660281b91cbb486403f4e519ca239729f9c37d233d4fc619483a6a7df191404e8430a5ef04ec97b521da43a1042928c70b24a13c1e1de8f06a7db175c37e53eb88ce0f7c24d514f9fce144c8a753e980aa074297ac59525e93cf60d282c69dc73cf477153e780ce07b21e3c513078d4f965d5877ea7c714cc0b549db862a0c644ed53e1827244129efc36f219645ba9eec67d27ae1e7c35553db84da1c2433d836f16994f6633e93d70f3e45aa9ebc67d209d4f56064836d1ef605b28aac7ff1002212443b87310d561c1c8aa47cd82ba0d8c3e693cea7a71054065816727a3475422a507fa0fe0b629e6c1390e124f349e5cf1f1f624f2a8f2c1b902761c2c42487ed23ca2c2c16c811d0d9609ec16653cf82ba0d8c829509f8ab6427a9e6c3190a1e220c3e0873105622fda9e5c3712793467429990cea7570d9486593789897143c18c8734967710541ed93aa8c23181c3088ff0962337dc1048e46961b2c4436986d116192c4658886d5167530ee6088c3b0d4a312a730c31f03720792728ce510e5639829e3c3b7094a13e29e2c6430d554f0e05580b1004133fe67f84af19954f060d581a705fd4efe27684a7051a0bfa9decebd1b1212bc7584adb86c62b6a5cdcb9b173213e29ddc49d0ab620fa9dcc90b121a00829dbc8f511e200827cecf9d07e91cbe39784cf0e6d4ed67d89378a7671c2433c93b18f064ebe81d904ea75b0b3c16386c1051d4c760c281870a7e4c729d5c7090eae19e490253a98c7e17f420a83db22e54e5e1b2835f14c912ce2ad84b2a3cb04ec385850f0e4e21243e287ed2142055416e85f900ca07240f481ed03720cc256dc35f06ca2b6a10fc21f272d3e7e27f8f9ea34b143c8d240938a76024a86bc4ff21ad476e28791e498a30cbc6284c0586523012884c711221128069818a00a143143c85051938a1e464a1eec51523b50ece1d983dc97bf17545ef53a78ea23eb29d2c05326313c360458f0ca73f02440fc52118a32422a8fac145242106ce28191f4833f067c0d9539d8d8a16942cf86970d8e1e525f5c51117d5499e0c79266a62b0b1498a53798eae0d948ce501da03a3e4a991c67926b21e0296bc58310a621dc357526d8e3e1c6c7f88fc50f213d162518f44a4870f6c22944638aa2024e04984629133105444c489f882a157c44f522f859e0b1c36086faa3cb1c2c1888732a31b01bc8c650cd882a211284ac71509f140663ab93789b630d841b98948873b36c41ce839f1b5d403623384909f2b1bac3b84f4b9142225c3b44f178a2215847f04ee18ec61542761c69508cd39ee2a787749caf155c9774d8186fa1dfc62cc4dd02d1314630d81ec989b003c00d80b9090e03020d6c1ad043a338a620c37d248530d62ab8415201a27ca618c515098130a6091890c983b40640b44c1582463602607c145060130160dc81ee97ff0e241474bf786324d725f8c1b90591206684a88190d5d2fb69c486690c521e325f5c56109812f7e25e83d497b7182c9174bd18a321c5473d4bc78c821aaa4c8c0cf019226425e1c375062247925e0c7d71152466a5d5c5250a66404a5d1c50f25ae42825b5cb6b040a08445ed4b6b97be08245fd43d7808617441eb4b6596ca00145948a29178e2dac1028217178607fc5e84b6b978e08545b54b7f80ca03da5abc37916ad2dbe1bc837b15992d5e2bd857d06e60dec56d4b4d87463de43c14b29873615ec2be839516fd2bae0d481fd0b4e0082571c00d01812b7604581f89263057486747f980e217763d287e08a6f1674336440b85821dca1adca5b06ee2aaa0dbc02d01062d740db427f95c60ef456e425786e60dec1b08b2883b70d6c04f87ad0ff103fe2a185371081001607f8b6f0816026c10182910372) (ReplayFast.packedGroup 6 0x1c2c92c513586c644d42fe94e92142220c78f8930a9d30fac52e8f9b090a51946ea94e594b60ef452b51358eb22ab452f856522690e7e1cf836329ca26dca8289a8a9cb142ca62439f863e36bc1cf826d136d0e7e18f8daf0a160e7ca62d12512613f667ec9463874236e26e6c8831b9a22329dad3b51099445e0f6911703c94cae8e889a89fb33f640b294ea9fb33f640b294e49fb3147c6dc8dcb0eb215ec24789db0e4e1c8423d878d0f1e1a2417382e91b4e518c6ed8fd917aa0fac28e84f907d2119403a932b25aa323a7ecc569290638847ec54638eb21ad43c65259a4b240a28b2c4c122ca3f9a92ad2551005495e38490b90e6a149492b50b98e1242e2912d4631379453e8e292249dd3141c3fe88031b9b3ec47ef94c49b8b06ac0d383029b47393435649db93b6368c24589ac9b47276c245951906da0594a74851f13b60c640b28d211b960c7c1c74d998dee3d5a690cf8509ce40e2642c11d2615276e8a789b5229e276c09c83191a424f3c774820305220c641bc80e702ca01f40dc8d99071e32126ccc31923ed34861a38a48990b37146cc8c85004e06bc3f087a500e201340258da31a42076441c8dcd186e373a8a7d14f13b654841a389a6aa43147ca90884d1e3e05741b1816b019e11d44d855218a0e27cc7f489b30aae1bdca8fcfe5135d547652881231555453e8a789daaa37214476e5513a6e23cea8a7c139229e0d1c7d08f1f0902213476e8a42a29f0c6409c851f06c63e847fa8f1f023a21343e58edd13e61204545513f8ad244fa833c6f720cd27de2b4914e93b729fc4d689f72a26276c09c8a812a3633842939052aa372a0442c88052a2d54661a38a40aa27544c4d6551786da3f32a89c51f0272544c4f9884d1e3e3e82a89d3cb02720d247d08a2b1e3e29f4543884d0dee15a43ac8edd0eee199c53c49f7aa2629fc4f9884d1e3e54540ae836302d611ec06789f6aa2b27cc4268f1f1fad544e53f951314f941ee3ac907aaa27147c2b489ad27960d2454394831455544632f8234aa1f0e140b5550d87b60fdaa84c5d10b9e3f828bac6d324a1147e8ba851f1355541e1a78a3ea4c300fc0965175a2ea147c53a416790621f5c0b351bd87b6033c9305175a37a121428f91bd2a1229c4245847914d218fc533917514d547fe28783110e1647fa8ded1bd2a0d542e3e78fc8aa1346f424795078a3e29ba1a0c3411b8546f628f8a750a1e46f489455058e16409aa81c37529f954062ce866aa9ff16a43354ef982723be40b354fd8ab2404aa7dc14d1abd53e618e83aea9ef156443454f580a20082a79c6d1225553c62fe89aca9df2e5453154ed84861e0aa62d307233927c628394628a3f53b41b1834b298e0e6ca62851f0fa20d244f854eda9da0c641a589baa9db47dca6351e59b4e0904691451f86c6057428f49f19376298c8f28a388a3f433c28f89f0a9d70d8ca74c3951ba1539e79080f4a91321343f58f1f291153961b1838f1ba1538e08e92ea9883057462054e183722692a6fc67d299d53766498424a93745ec05d442b8856526c3b453cb8a0e0dc4384813927962eaca6dc84d29ae3bcaa6cc50722510f2e1e58f16a9af149c7f454d58a5e4dde1ed9376a9a7156497754d18ffe212439754cf8d5a1e7c22c505386da09b482954cd88be13e2a65c34b149d3d662608f591fcd5226385830f291145d620a83db0bfa45d2a64c36d02d51cde2fe850b10921cdc26c9028a98f0d2c1a38a4e93af0c3c18a831913ad5316187831913e152261b4813d291144ae2ad83bd0bfa44aaa61cd01194e03a469c54c18e4643d2a06c223281952fe2e883cea257142c89554bd8eb252ee1c7878e9c133a946c5829f1c1152e637a86e50b611f362fe87cca96f3e4431054b58e120df43ab9463233a228c42482a70e5952ce13993c49ef705741b18f7b02d541a6116822b0c7241a2895c4b1106e3c1440d888522553c5678a8730a96318dc21253d584d60c3c09e93d4a7bf09ac9ef526b882a49aa8aad155074552be2fe90a0a95b0b8c27c4f578a223d5aa55c4d92231521e18c8139290d47e6411889723f12c2618b8311161152a613793dca94f14448bd9454a94b0e14805547da18e51f290bc7a90f451cde42490c30e6e485c1fa54a38ffe0e8aa50c5f903d5527e93b878c89a715d4269549d9f8a1e329e9c7210f19134e20a80cb27a6059c269883f0f9d526e1dd94998d963c5a7b0c50f00de17f40ab8f610e5d525e0e682fea92b1c2c1878730a927171c310544b863e06e4a255491882a4eeaa47c11d17ed523616785cf245d522e1c2916ea91305b416e82410745521e13593d4a7931bcc3318776a0173c7c7d893c89def04e477b91030536402aa42c70b0a1e1ff43ff87eb10921f1416c8b0b0542054aa41c7591081520606793d6a8ff033c0b791d527ad51f63ba87730dc63b9aa3dc72f21261aa292fc59324bd51e61568e04a8ef16642d586fca8eb07441f285f108cd51ce2f881eca877164ca1d4ee18b56169c1dc8ee09e8316642d086209d874bfc3104eb383ca3d040f74eaf8b420edc2d383b91d85340e7598d0308523abaa38c05101b551be18082f90e3a0a32a36c3ed075d48b6024922ca8d70f441e78f2f007a172c0f754698d661e32a33c06f191d14d641e8534a8cb4dc41e754638e121d5c1be90b88f67))) (q (ReplayFast.packedGroup 6 0x1d5c9fc55c98d820a22ae3c26b217957160488200ab67014403f800901bd39b6ad98e6cab87134426d83f88297143426d814b07f1381637b90ac9c03381470082a31d41381614982991c094ed69da95beab83137444e55bf8a0e0efaadec8271f62115aaddc50f06321cc282cc38720b146161c487210a2a4612aaac7170e2616c47c49554ab731a3491b55b79f62209c34194aba9561df2adac70318621bf204fc02b013d56ce108821d043633f2937c5f524dd56c63ac8fd4ab5f0e6c4eb89eeab5b1c4416e55ab8c6a07eaad4c5570b0d569e438887b104e3f7c2c383bf0a461334229524f8ad2493aad2c1130255568e25184a70e0556861b79148ab3f0e6c1cf4fcd86ce3f32acec067066155fe390879488af116422b84d9238554f639082010c6a1e32071c5330a56038c0b74b4d8d060dbc1358b4ca89b54f4426957f28991e160b6816b09b61374298853308b640ec3c2559b87e60ec2accc225281d565e14382890026167c0e85595a4964422ac9c32f075d35866c382af1ac15646316880eab1f0d8c0ae8507224a433a924d249059556062838709259153260ae94c88c27184c3048ff0aaa705b40b584d129ad54f64138f1f2a7954b63e9952d105a133422c544d8b0e0efc2919580a82b15642c34527aaa621342934f5b8dda14547ad513387da0cc2049c54d01253d3e27e9132896313f4258462b8a0e505221dc43b0c5512ce27f84b28c6f18dca264f4d85de3d347a78200a0bb142482e50c986224322893c4a3224d278e00e89e2a31f13fc8c7538b83524e2a7b6c3111ed94606388918096071c84581558d8c121d0aac5c6750f09562626c8784ab0f1ba47f255798a2a55e2ac2c61f0821560e15d86c10e0555f642684d7870a135aabcc6e91f0d36060ae8fb11e3e1d5c6c053e3870a19ecabc5355860a0e8a973c58725ce0efa26bcf1f27c6135a293c0cb2afa0efc2938523099a05ac8ea9354ab0313440b353e381924f8aabfc5270b0d059e065816708ad487e065957d0b0e0d7442687951e3e209c33a921ea5cf134426792e6aafb161caa9884caa67033ca9948898246219a086c84d021a209c4445007a00e0efaabdc61b0e95227644e87fcaaf3213462ccf1f1f621e043c1853318b155de2eb8702aaeb0c9c3a4557380fe07b226bcfb11e3e0e1426b8fd0aae31c5c3a5556f909a161aab6cbdb03dd55ae304874aaad3173c381556787720ed422655658c3607ba811d02302ad4c8e3c184d92645558e3a88780aab31f043e28f1f10a25562ab0d22908a9557e317869485b71a0c16d540588365012aaec3850cf62eac3c0955b914e1f567ef87d52ab3338429390cea07f142409c83830e2240fc5d585271de5492e92588a6aaaf0e149c755558c1e1d12aa9c8271e3e032c8aec16d02d6136c8ae5551827205b2584c509225127a619583a893b32c244ec830b13d1536e78f90409b9b141c6e6500b975604e428387092016536aaa7ceb107e63ad2aa6c5d3037219b2a06c0412819552e18f81eea313155c8c49040a0a704e4829441f8632448204cc41f01314a9e25292a6aa9304e418c93cea317462c4535249a4920b1a5bfc09b16fd551e2fe86a8aa8b113420d84989e7b06ac79e54898cce1dda42ac6d524a10da62838369027a2154a4483be8963155425855438952129c1475541862e1c24283855920b9418e2bc9062879b0f34260513180de44c2a71d2fd057a3f924e8d2fd1fca04744e851218a0e17f41df885129c64482a9fc26f22d554f6065921ea04301bc810521fa43e136c22c553b81924632a9cc2750d5d54de1bc94fca0830574820553580de03d2086c7d31e3e20b4426810d08a954ce3c6878f0cea0d74a96816b0a4e14c47f4922908ad54be2ab8fe9109a3c7c413952eaa631c841c48792aa5f1054913c0cb244d54b63e98f1f105a213416d50418192410284fc317213d54ae2fe92d6aa531a0c920552787ca13e2a09c557282542ee33c8a6aa0f71d6483d90bb0f1953ae33393e5816a51027e5c00d003a04aa28fcc9301810e7e28f8485073e29bc4d5850f02723f2c1df451f873e26ac28781390aea29a428f8a770e1253ac9f2848b14ce549423c8a6aaa4b205433c841507b620ac902852b10794f969f289aaa27f1b2c89f54eb873e147c53b8a69135653ac9f248179fce131c2898f2e8a3f0e7c53489ab0a1e147c3ac95250aca53ac2458a671f3617f453684790ab60ef48958a6b0d9610541ed876f0c72205aa92c39f14d226aca908a6ea4db49b43c755238ba23ceaa90c55710d14f965378edd109a3ec49f255059b5608346ef54eb873e123c53854e9822a524e0228132a897518c6e552258b7e06c27eccf9117bf524c776876e93b74f0c0854857808e2f7a3e6c1cb00c50e7e1cf94eb0f990e7e1cf8fd913b6142c3e68305061e0c644d489b7118e23144de85fd220e4de438484db1146215c42490c3018a1cb43658349134a5384a2582c905024f0c085806507f11f361cf8fd913b6142c3e689b70bfa48923e6c13929d2441c55c439f9fb2276c1cf87cd29d70c5418c89a68f9b1f3492c54e982ba414a3e6c26d0f9949661a38a4a906b1b5441a513590063f7c9c04f75861e0c644d447cd9eea1f344db4f7582724f3a1cfc51f1fb2276c1cf83191eea26da1cfc39f23ee44d44db89a92442) (q (ReplayFast.packedGroup 6 0x3b52071c13901c520f64b485f91f7514b64b4883d0a5a4a021a0c3130681421e1898123210d5aee7c984c32d73064ca10c39b023d406e286901aa4030e34a104f2181960f6c09c9201206d05be09c80c91e4205ba57ccaf906222732b5bd0b526255ad6ad280092bb52f7e3ac8f910aca42dc96d84e7223a1ad45ef51fb8a1a01bc8fd4efb95922b2c2fe8ac28f6711dc5178489145625b44d2831900de3bec8728a2702761eca77dc9a512da0e6c0c98a0b1a42032c1ae8efaad67069c0d281e6a4df3c8c9374f9d89fe0ef41ed8f9cad63007c007812b28a95a4638b86050e9513c62b484a3270e1ba426187451ede0ed42e580471f9613c438b87132b4a16c486396909e7f1d6c79f9338a3bf00e48ef4f219e42463287cc5690a2a1ba487c56af89565a72b56d47f09b649a2acdc0292b355aae00a801f02924f1ab54c38906015a9e28a874a8f6301bc1ed80cd01ea1ec422c56a58e2a146c309874aa53f1c54af7929f0f1d11962328188ad4700e409856a1887e49d21a0c12306815a7e25193870dd2130c1e487712b4a3cdc1e34ef787061c4477b569dad2628928ccd3870dd215a49b891989d8f04f476382d8ad37061c0c284f70a9e4192a3cc01b003e058c95347cb8dee15a43e584c7102e49d4a3c82ccad330e941255697831e282a0aacf9702a93be60ae8ef8ad2b062c8fa56358a0658d277bc15d1ded426e84d8f9a906b28a4512835d106a28ec1c68a0a8f6701bc81b826b019a1ecab49c12314615a4679b876ead1f0fb41d28f9aad1b11048a14da983e636a27a8c0331ea136a610b8da8ad1701fcb44c011017101ce40887a700e55a1e01e9274ad0b13cc3a156839302027454856819bb61cac6e5567f99b236e41038daaacfb080c05f567b87d601fab3cc10f0d760a8436d567786320e8ab3ac06f063217f41d187ff21861f14ae1d5c3206d521609d9484a19304ec864563586c60574b1a4c5986e2316222bc7d711521f4c41680cb0cf2115a812d63b1de240928aec8290f9e4572887c51b221d59ce28d8719064e4a221e0c5c5078259c693d819eacdf0f6c8bc566d80b6037ab35c31927555946b2884b2acd347d42a791e6accf12d427c51798d0645e2b32c6832cc71d5c3c053ef882a4fba8e1c70923855986135830f2cbf3ba41d1565d84d6596e1879135a26a0e8a61fc6a30d4e30fab2cc767182d47163ad91c4a387160c341884d104e3ec48e19242acaf065c1cf5655a58a1ebab29c7592069594641988272481593e0c881a2ac9b158428886f11e2e58bc888564b83223e6ab24c18b075d591e0c583a6ac8b1454378908b8656422ab21c011017559069b391b0a347063c85b414ba34604740a781510e56052ab1fc5690aa158f67738f94a0ab4154233563b8192543ab0ec6e92c3958e61de950ca8270dbca09563780de03dab1ac3132c67048c98546318c621092a51c7c5294558c637f8ebca9fb0574a7e549f8656146c38a908b0e961bbc3708613293d58be2e58742a1d70dec875519b86f6466a91dc56b0cce48ea7edc4411fb558b62308698ac570ae47ee42f98356069c17c559b8b72566a6a3cd471a860fcc63a562999663b441f98eccac4f1c243c140238052008ab12c5c70cd1366637b85691b323c5c3b887730252174421f875d07a6122433656238dd647f2b10c08901755406253828ca9bf0334a6f54dd8e1604f41ba850b019605744b4816e917f09c445f4e8399aa03a4640480b9d023a143508e82814f202c05340a187e60282979d4dd0aa12ce62c99500933b2674979897a961b2c3459e8b390dae2c3ab0fc62f08ba1092979c6d125e52c0633d86831601587628a85692bfd586e06a937aac3305840c05437a86e3b4aa3cc00b051d35866b082b128f137fe1578dfe853b0a7470052d38caa4b4a999c3db01964cca8ddc683019a46ec3be56038aca580a3bcc7590aca56c43ba87790dca438ca4e56178cf21d448b588712957209c7d894aaac2b0c9438c82fcac2714242c25611870a402ab07c311205157d628c832b0aca3e5437595f52bfd434e283870921a53e963a88fa4ac1b513c426560b8cba3e52431c50710c5038e2ba83db019e038c88d56098d9656c2b03c30f1f9958161369310a7b70c649ed56038eb21c54a348fc70edd08be7c7875f246907c60f8822ea307141c8c19378ac0319ec62c55ff8ee61d143a385e7218d57f609d831102a557ee7bc90a6abf34b9c6c0884c8caf195c2d855f78ac23e34a2a55f58dde57ce2e38744abe302bc05b8020abdf1c543c955ed880a0f3aaf5c20303f1338e6dc8d2301d6336266ecce30442083466e55e98b860acc01881b48bbb00a42ee8070abcf0514abf95e58a9e06226e0c30d1b8140de2869036a41b0e0c90653d18716092a9bec63f04da4f728e3c15f03010d068e384b28553033c1b6816b26fa4f4214fc3411ba10a5614a82a9053e3a8a14acd89052a361214cc2991aca0a6c7014299855a0a646c255e387c21042af0c51b0a32126a37ec5c90e721bf2210c42108cd577e009801701bd577635286a71da9576e0898162abb315542ab8a8aabaf0d3c5234947869e251aaeac8f506ea23722eec5dd033d38ae2838e2aa9a71b4c38594d2aba71b4ca6955d1813a56a484cd09901e5573e25484a30265573603383aeab973a543958e9ea7f3) (ReplayFast.packedGroup 6 0x39ee29f8e7aa02f15a480b8fe1076a16c28ccc5691fc145b609c91faa227041c05f507d8cb24fd283ac5190e85227e1ed83bd113d41ae2eb958282ab13fc0aa84b299073b6c1154c5d81d631723dec08726821ef263fcc7f066e320a831cfdf2829401609d831126ba40143d7505b8eae5602825c35d10c53bee77d83b5270d403e89484cf22d93f6630d86b89df714548cc4ed58a1246a25efc6cb25dd2c1e19583ae960b079496181ee960307446384aff8ad6418a57cc58307b64b1a4e5ca3b13961ecc5198adba15e229c7ef8acd9dbe2692565c34714492b061868fcc9397272c2438a3493ab0ddc3f849cb8f6628cc51a8a3b145a269428489cb08f628ba4e9c53f201d1fc638887f1214d27361a38a2893974ab442689c98eae56da4c9c557131f492c853498d8a0e1c244b3c55727f120d61bb92c88f6728e441a8967131e1ecc2478a35090a264c0c68f9321e211e42b2858f09f628dc4c68a3a932706347c990f108f2123c9338485145228b451b8a350f3e28ba4c6c5fd20d62be41888b3b13952506452882d248122c627490b6905f17f485c47b39472259c4c7882f02ca1ecc51492672d2e468c45890f11f3613ec4a08477134a28c45178a3b027612742b883db24c6429a4a0c96d21e228dc4d291b314691ece4b687b321e20d9c135893f934a24f609d89c891631c443858b068f6720bc51b89a5061e04ec4588a3509121ecc5158a3b06d609ac4e648b1905e28dc4d28277236628ac2388a2f06ce033474481791a7120be7c9818f145220bc2448471134a0c344b68a35145e09dc4ca8a3b21fa05e48ec482f934a3e4c0c78a29061a26349c383b50dd228a428c856513260cb47b99113241e11ac4178941127e22c44ca893c93274e1c2618047076a1ba428c85651f9620bc93a8770931b3e4c0c78a29061a04ec4b68a2b1462143403790370f8e206c4c68277146a120c23b8a2d2c7228ba4c6c96d145601bc518898d1cfa0cb4b57498f906a289a4c6cd7f2c82329a417d3870dd23d6c417843f0c164932417d3870dd23d6c21f8743105e1dba4b3c8351472259c505898f144e0644b4e89d5131a3fe44c98acb13a527560c8969d13aa2b02565c39b023e120c24481912d3a5aec3748fdd28ae367a560c9a5146a2894184848908ee28ac7908a2e93ab0644b4e869f13a628947fc8a3693a70644b4e85650736047c2bb96bb270e1ba4023969f2d421dc24c7c9a512ce282c4c781931452040c23c8a2f04da033c69c498f946a28e42b2909d0a3228dc4c7904b1475263e51c8565106a263a4e6c3a320fa40da4e4c06f0a1a0c344dfd4a302ad265613b836b264641d24c7c9c92139259e41a8a3921e23e4c1f58967091e263c5658ac115923bec285870b090a2b144ca8acd0ae643c44df84790276549456349959f2615945618dda931f5b442ba848f1f2643c4285839f08f23e6c2428a27027a1c2c4c789d3139a272c2fe95251bb62f7c4ea498f86220fb46e54967947220d456d90b709ce15947cd90f107d63e4c57f8967132a282c4c789c71daa0ca41d7498f94723e4c87891c10f82269451b933f12d9259e561911d1bb6414477d8d2307da03246e5899312ce0c444c74affa16e139c23b8a2715fe28ec88e80e11c425b3a57fcb9514152b6e5148b0115b526565838aff132a27548d98b0495b70e4c56d8dd096033e144e4c4e7297920d651c8b01147643ecb6b89c90eb23d942b2909b0aee51e482d88e1134a28c43bc8834939328d487d87591eca28a4393856504da27241f585fd1d2a2b0e3ac8fd8939328a4878819309162b0caa489c8adaf5b3451d8a370eb24f4c39090fb0aca3e4cad887750dce51a490d848503255b368728a3aad7f1464855535987b619e49ac91b6ad7301bc2fe90291116223440d87c92b855a766cc96b8868301bc1a051c58dca4712b37cef12c754c768208a0a96032c044d251f7877a3a3a580ca39263a2c04825d3ff14152c0651c966f0ef6412c8fb8479091e2c049e6c6991d3947de1368a372daa28d2825d31d2d7e5b44878836f07364c748fb839f091e2b2433d904aa3ef0c6498e8ffb130e4f348fb898cacdf28e498e966f1b32047c7c9969d141559be51c8a292cde047cb4b95792d3b04e48838a36acdf3e6c76ad69d1da94c7698e8a29031e0e1c7cd90592d3a04bc1bd8d8aa63b4c7451a96cd031a25b43ab848906de28ac23b8a2f019a59bab6ac5192da71c6430d83270e955b3698e96ccad9f36ac691823b1b715b367c98a37146a0c649d5848f04d625b298ed6cd263a5b3c514531d831e0e1c98e56cf8cf61a7c13693db2d9d5b467c98a36ad9f05143bd8577146e146438c8e9d183613e422f8698a0971c2418c904b2c4d58161b79604ad9b19ec34f877b2d9a28a41b7826d1b7205e4b168ec4ad9b063cb168de0ad9700240e356c987121c8419296a50f1d5b1e0c78f9a8fe31fc47e1514582761c2c850914523253f0e09d827d1f855b164f996c3a9b621327d5cc591f551e7e1ed826d0cfa415c3cf9118ad8304ec28483bf109a21443f587c505b20a6c6e0557b8a3255ea991cfb1104e19e499156bf8736064ab5ec3710cf2115c0658784a1e328ac96d90f12d793fb601f8fed025943c634f847d0aca19bc51c90f114595af62448a349f771c245a64ed5825e357a4b4c6790c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x314424c48ab800a1c542bd851b278e22ac00f80152a621e4c1c581489157001438a88ab2021234628d832f251122ae1978fb48fb7001438a857b01ca059c3f8890921fa48dc1ae86750fb6254c46a90fb139e252c49a96ab0276057428d933312b91f6e00292370e2a15ec07280e70fe2242400785a1002a1f6c45590fb139e40440e896ab0a36232e03f8c50915748dc33a88cd1dba4c7c42647db91fa24243ac87150af643ec4e796ab09f61f6ca99892e8fb71d642bd856b28f100163ed88ab12a20cac00280e512520ed449388d911a24e1c7ca86eb2566199c46986390e8a235c46589f30bf2214c43b9538924f1f6c4558951065600140728929124a14241df884d10a6360443b892d1272249c7ca86eb256618e43a289370bf254e2496c92106560ed49c3906f2585249e49c892f124e23263338f948fb724a44928559253a237446389290ab22494007801f003600544c793b701ca24944a880e7001e00548fd83870a3601fc480806f22c1001649489090aae1fc400288cd19c221344e48924800b24a448489250aae105480c891501ca039c2138167000a124a264c4fd1e0d0016455890902ce03944928929256600142d385a10c321f6a002c32b084e1d5c2d385990ce200141d783a906ba132490786cb0de224cc4648939125a584c3839638926712940b9856d1dc124b62ab88c9126624b42848f0692871bc47f2492982ce2442455c7f102ce249445588cf128e007c2d5828d253a263c1a7894512524d044a148ab82ce24444928921118e24240728167119e0ed49c388ab11da33844268fb1185222244b084dd233525863658ce110a21f1428483b52036408c0a9890100ca0c1488a495b82ba5092072c0e5124a25440b3800f003e006c00a88af12c2256c4638911121a23b41958d2b276e04ec4b188c311ba575460e4d2b92a22584476832b02ce231c4578911119e498c66ec86911b9256e007801f12b6591409549698b4200540e849638716591a4b0c8c712a20a4400f85ab051a003c095895b12c630a44b049638e2a16ac2cc8325071243ec99f82fc92c3007c2d58291051a003c00d8015276e09f46c2495b8e2a15ec1da8515098214f43c7906507125aaa4a8c7f111f903963f880e511f9236e42692ac81cb22bc3bd85a10b4e1a7400d820112121a0c1bd801511b603944a8895b1a7e34b469b8337046e34ec1778d2a92b7169c00d82011cce093411d8e851c4a0bbc19b8e7092a3169c00d82010b4200540e883991a7e38bc1268e5491b71a0c1bd818b11b60e1c6e748db83161a0c2d5801f0b42005414781d1065e236c6e48dbf05a636920d6c1ad19b9253e7008dff054e380246dc00f003e006c00a93b68993155c20a857102ba032c8ae952f099220fa467c9110ab25992461c15d11b922ae007801f003600549dc416782ce1fc447e845902ce237448487f111fa146485b88ab001e007c00d801524ce47ec4b193b7124a230c24491811201230e4928921084e24242d385a10b321a4c3348969122922ae0b387f111fa24142b181a308b3063c46e41678fe2242422c816711fa3e4c2b283b5270e1d940b28577032251e43a7875911565abc20a815d0ae2156c9dd84d30f9e2bec46148ab882a05742b888d31156236c9dd87cf1881059e4a788c7119e10542bb8951027205740b285190aee1c54b5595310cea059c45749518036007c0b2816302ba12944b18ee10aa6134c45748cfab020594b27848f091614f44ad88cf12c6254446c48cf8eaa254446988d7119e236c33c889e92a32544492495b8a3215dc38a8dc72d55254620a815d0ae22bec3e787d3277620b44b0881512b5253e4ab857102ba1054466950b0eaa4eecac0895089a704e4269445982ca1fc4484800f0036005422c894f01ce032c06e8905210a233423e807f2501421624185630a3215dc252801f0036058c77087152d564044a98494f920a253c24288b6929f158c0d18191115d11663f88f9308b2253c24288ae929f253c0c888ba88b324244828483210a24542b2857708b14a064a6806f18ed11660ae81392502032c0b294790e9e1d6449287d711521f4c416867906fa562422c508588fa120c065856502ca15dc46b88cf07b651e43ac88db0cf2421462049638eae1d544b156bb86ca56da3f8c7f1118d59962aa96aeac730cb47da47c7801e007c00d8015276e4ee44578905120204ec1868503206e01bc1de87c7103654323f8d6390fe2242296ad2d51bb5499609d9265214d56de3ab86790f011fc63f88347001e007c00d8015124a23b49f08b950e0e4edc190834b068e23b449096af0dd6590428c87468fe3003c00f801b002a0d2c46e89212d5e24941b29665114e5a7428c8f9323f606349db88af061a1fc44ca834911da56dc48a56af876a003c00f801b002a4ee49c38920ac833f5c78f884d2c815a860ae9156ad3f0e3487e569d9fbe59064f98910ac730d2c490923720220d1c1a488ed2b6f582c472558386962482ac0c3b5001e007c5f58f172a4b1bc409554bd8a2a1c649e354a3a0da27ca8acc50722b1515e93393f98eb251e29fac7092ca94d061c381452c294cfe3818f82a6470e2c1d552c3803e16ac147832b001e1bac09682caa4c7062c926c387074d492e0c58b06a3f71c648ecc57d028a4f1a8e0c5470a8613e284cd0991fd1) (q (ReplayFast.packedGroup 6 0x12b61da800f003e14542b38fe12a4a11662b38c3085530e0476a4005800a24741548005121211642568507122a234c49085591fd221344288fb1109221941a8834f124a2394476857b12561c8449085070ab23fa41a788ed10a221241a888e512560c7400785ab003e166449786fb025a5172497c507124215647f4885110920d44472834f11da24ac463831d124215642bf81b929f224bc0c58cdc925f003c1db8195028a3d147a08e5c9257003c2d5801f003600549db832903724dac3658b0b118d234e4698929909a56fa469c00f003e006c00a8f1f1f62219449293d121f6237491093b6918715ec46948658eae4722256c91108b2245422c82a9000a2424007801f0036005425688c70a1e4ee446c89210eaa24a49338f9b118623744328191120a22bc2af84d2925324841da8f170d96249438491e3114621249ab872d120a11f44ef44ad895616ac0028599095a1d9437d86d108b21d942d3859910ca24143349002895b11641548005095a242246ac5650aee515a256c00f0956007c09684ad0aee231c490856510ca241446a85170916468c45788c311ba51e43a784d291ab0ed47a0890113be425a432c8c7001e005423e8f411202277c24288d5115d12b61da855b120a11f47a089df1b1e12b4764445988b2219448848d7863a0ea2469d3d127f12336289834290cb003c2d5801f0036005446388650aae15542ac88cd120a4ee449088af08fe240403f8e0500de0a3409588ed19520a6c63e486592120aa443288af118e33844268f1f12b623742d3801b002a033410080df11a64fd449248d3871634bc6a082391a7121964638865091a2402432c865124a21a446e93d10716591c490834f00cd21961ed8864919b155c46948658e121d5cb2a86830a46481222cc48f118e1224007801500fe120c43282a9119a1164007801500fe0ed400f801b1f3624049dc88af077a01bc64348cd925e256445d818f28cd21961548909119a06442448483118e241409c815d1202219445748cd9f3651b4154462b863a4a92228c27707450aa649582a911fa11443158929119a003c2d5801f0b5e006c2d08599002a4edc385830f11ae2434463834b1eda24844829017125b155c5ef48d78afe12ac46b49298a2e144c46bc00f003e006c00a88c727724edc1a5969d0e16248444695bb0d960d249a188e48c57233431585130afe003c00f801b002a231c9dc85552c82460c46e892521ca560a315c8c70c561c848ec958f11b9233624489108c574ed44924451918e003c00f88fd125618ac00d8015119a4edc28383bf276a21344928f1f1fae23741a589210eb21142466c5070e160c3c1af88c702760efcb60884d10a223b43f588490f8a0b748509193069207242fc806511ca210e0dc81e88c570aa4315848b122118ae49588fd0c56210c280800f003e006c00a8911122a22bc13b834b1242159446383192a924eac46e89250eb256c47b287750d964edc31c835f22a9210e31588fd076a24344888f17068e0d2c47686f7124118ae15488fd0c562434289958306870ed4007801f0ad20d0c260462b925623f4007801f003600542aa8915115e09dc8c18587124a2164402834b12421d6431593b70f8f0c3c85e462b8e4224242aa921f11ba114680891e68687235c7f042a9800a247447e82a90f8e24a41a18911122a231c2b48319224224021a1c7c7055212444868901093a1f1c47e82a9125224ac31580051e8224b42aa8fe9109a214c43b8933093224542be8fb126f224242b58571076a0ee42d385ab003e006c2fe8935089a02d407e892511ca041c0fe875904e6233495390571c8a34d4147815b08a239bc1a18842926b18e413692d6926723f43e38929125624b43158fe9109a3ec49bc856b0772129400f801b124a058c5949330925b1f1c488492b800a2472494c921069623f23e3c005055223f448487c72b0624742bb8f410ae2003c00f801b002a15943ac94791eca24044ef88c7276e0f6c6228927827647fa46cc3b5001e007c5f58f1711af1bdc09547c785522454002891d0b4e0aa42d08693000a3d0448487c71249235603f806f195d1f1e33c90d5120111561869036855323f4002890905522404247891d090624143e3845512491f1e24185772b0615943ac94791eca231c3e383b51e2e1bdcb5844558eae0d943f842a98552240216bc36316a50aa648882d7121223f4002891d0aae105422a88c30552237222ac505255a21347d89379124a209c9208675219a03142d3801b0b4200540b3820108a90b5e484800511fa2444469850507b6003c00f801b002a037c457891d06c20b5c13580cd077e4ed4b2d88dd109a24949db882722d2059a469c487120922ae20a83db247911560e8841507b649044558454919b169c2d086972cd122ae12c824904aa38623f8c70922351f6e5f593151e2d09460ae91bc82cf0e34af340e5912e4342002c909001e169c00d80150fe2039407380050e2a1f6c4948167119a255c2ac820101be0334434892b1156234cb39838d00fe0942469c8cd19c221643db88ab01ea09bc4aa85a1002a25240e888d2915701bc455851b1299234e30d88cd0276338442887c50a12039c0078015232a16044a283052c7255ca455c3b5076e019403795851299059e0b380e5000a22ac073800f002a01fc2d092a103a2) (ReplayFast.packedGroup 6 0x213c2c14b8b864a2e2c7c34c2389d22e2c7c14be3868a1d644dd8b9914ea2ec43af828914c609f45f18c23025e2aa40918d82984757bc38a8759123e24842bd832f17d130560668a9e97c71d645d8875f0512298c13e8c1513762aec6118ab11ff228841a28b9914ea309c4c18be30a2644b45424be38eb21d7c1448a63176209f44dd8abb182a1c2c09d853d1eb204745f187c10fd60dcc7e14c159376298c184812f226630545544c37a1922142613c18b06e636f2611c75914c62e6453a8bb124ce1fd67fc8a20868b1d643a78bb113760d743c4875f173229d41c4828914c60e2c510815d04fa0c2486787cf0fa21fd43f6834505aa093c11b8e70983f0c2c75145cb8b9617247f04bf9828a0c8c17e4be98a9e14f428a8f6f0e9617944484be7822247025f1c31726b92ec63ac8a4e975f0de40b74b998eb2531a5c5c5c90e9526462888f58901f17bc1f447e39f960a623d6c48b03251eae1158cdf14711e7601296788c8f12a4a8043d1a4de0c0210fc32d1bb9084e25384a905be0a3a0d7c291101e2ebc1098991035e1f8c3ce87ab043e0a444078baf042626448f18c01035e1f843d68f491e322ea210fcc530c8e30fc2df82910946311c62b8c370c4a2f8c1f5821f1872109c1e783d1232251ac2c98007229e07a2323c4a318ae314c2df86a30c4a2f8c3238c39084e271e2e595ec9323203c5f44987880e4642109c213101e478c600908504061eac5f395911715203e10a81b90a92026c40787ab23c630042a284a309d613b42778b99171a17dc8f481cf2b2207540e99475138e0e8408f8181237a042c4c889869733203c3d58b99187e30ea5ccc1b9101e1eac35c8a34970f0d2c51c4991821626445c449c7984e09245cc480f901e2f644e38c390852314a4e3c215013614e4407854517b211344e345bd8b7a2f8a4e3c1b91459203e8f18c01171a17ac0f0822509da13bc10a880f05760b045fc8b61185e2ef460f82ff029a0b4c4e3480fa3c630045c685eb03c2089431681a9094e1294251821503be2f6c30b8f2d18462ec44078b869847128c5188a3729c2308c0a6831923912f8e35186250852191a5c5c24917152f6625184051e592e360d484a7094a18b42e985b08f57478c600932d2502085490f8baf23fe478c6008291171a3d243d58f291d0e2f8c9478bd8971b2e645c6928f8be21a6c008914ea50309045d45279840638828ffd1ff243f478c60081b91c412e1e1208b86a3ff0c148f18c0103520b3c8ff809b046a47642f88203175e0a44996921f1d0e1f843d68f491751495e008869aa47b09045fc521f971609045ec51ffa3c638846004ca5894e129465251e3a3fe08dc11c8c3323c62fe25d7c02d00562eba8ffc337183d308e61584af1845478e25384a92859476625384a52525472608f8b4ea37b03ac5c4519583ba1d2c38051698d3e50c28b0c4a309d6138420884412459457625184a9292544c62f29130a2ab129c25185c90e7a1c028a7c31f03a144c625384a50b8e4a3a88bc6270d2d435602580ed00e1434601f95cea17b128c25480390259425e01b84a50952021ca7a4e47894612a49304cfd89c25072676ccfd044208346764cfd99fa082c7235085842608645f2507b84064c540d650758b26165434a505d802a006c06d504d89fe41327cfc06f0bfa048c7cf503baafa27ca811c06f1df140861d18f790f0140661c793d30729405e55d86d7154d253e009801701b50a7614e894e9ac7358415282a3054e358a808c5630aca4e22801c2ef2b2d3f6e08a812c99ff33fc67c4fd3879e4974b174fb3a4ee48da7d2cfb323713e7604380fd08c259b27ccc18b26113d6e1b195f89ea3141c92b4f458a1a44c27a0cdd720f534ee1378d3a833f00d40cf4f238a1e57f2783c55f27dd3b862ad8f9c9d5f0e2cb4d43c1806a0f02697c5112bed13262ab84c88b8b12a469743c38b8a0f0a440c225110139be38a9074804701940114e5581fa3f6a722c5c11ea11bf635e86fc9c6f3abc0024e2f88f20012049c5450125386604b94b09c03159c7ad4dff88f600126ebc46d0009373e1358267145137262b5914e9b7f142c8104db7827650226d9c31720b90b6e06682da9b4b0c7c88b4d4b8616521269fc50925ed01de00380769a7703349ec4d37819a52a2697c4ef277d34b62ad92b69a5702d4a8848558a022152694c565108133a62b094a6878700d41e1477d8efa337681d916299531ab472689f280bf4bec0e8805f1e4527862c9859f0e2e182cb538702806316ec01889e1035d067e2e28f99033d321e9748a5e879b159c1e64c6fa4f23a7a618d39f186131666db8c590d461a946eb4c599b6a1a846d94c31830a05840fc4c1d848609046a74b5396a638dc1248d2896a7090c1208d4a939f273c12182411989273e6748249197527261b78fa4932b06e4637498f8ac615424b0c4e7223925765f582c31e2d20ae41588a326b120ee385813b107525667f082c50981255e2578cd092a70ed4007801f025651dc26249518d060dbc3c1494d861a26524a5c563031a068a4a4c7c51b81251e2848ac11f6e4ab24a2d5bd2add24e62ab84cf09b23fa49149118926f4e0462c884c91b71414920882711b524d61b685269267155c20a934929561df442684cf1fd124be2dc85fe9257146c208490986ce3f4a469c0cf2a1d))) (q (ReplayFast.packedGroup 6 0x11ec797800523c21ae40eb86070c36171486385510ad204bc97a89a1040202040ed82790fd21ea442589cf013e16f412182411a3916f66b58d690b7a35b20edcd0103b634c471182591cf1076e09781db1a370a941498d7483b704bc0ed8d671a3609646be41db8056076a8f0c63319e31ad4a39869c96eb0694940818b07360c8c8de8cf109be503c004800b001e00ec0b18b7497f7082c6804b758c92195432d928123c20c8c1cd847b0d6e10940f682f705de073485f90c7094e1b243b686e30aa2047c5b8cb7116ea082c5fd4b71840a08545b84cf1834a1dc48bc931310da175c0078ced023e15a48e4877509ce13a4a4b90c699db33b41028217042a33c2947c017001603026f3cde9049e379a940c323075d487e251963e850b16b438e8021050a1b228ffc37b06e62cda8f6d0010e8d478e1de842ea3bb00ec0f093130e8947262b4912f2d6e4662263c569098d46f60fd81f90b2a5b2a7f0d6b71fc146be80589a69acb027452142978cb602fa14ac295052e359260fc27d183d46ae00b800b0171464601c812aa31b086460346058c0a3e228c2c27d1d4945e62eb929aa2e30de45114d2d882a34b28a7c06703dd44f62c991aaa22b158428884a30aee3e3403f847d08e2101c5f58fc19846569499b4f7d9efa56fa6aec3791f8125864b090b69ab744f476f4d599ab635743508d58a21b03349eb50ed9ce2228a867c01726dd3f160ae8fc4a10b153c29f91708f2f167c3cb50178ad652227f3c50724a13f163ab90249f8303240ae816b1f8256fa7d1c2d31b8d3e3e38a82d30f1d3e0e38887d10fda3f0a7a7c70b18953ca6333856b2a893c0615892509dfb03348bc4ea3865a01f488a4ea1831a3e4a6eecfc71bb93a1e8e590810d5139c63e28db7023a3c8a703c3471499380e0978fdb05912b461b0837306f22b426eec51b0e2a43b26dec32f17b61d126c3cf17221a3d5a6c1c50d21861f148f683f69ac719f44d845378b2614da6b0c6dd0d9135463a1874b065a568a681c51509f1321637c8fe69403280498184fd0a06281a14ecd6328b20a7262bc75f0ec23f1440441f1813607c261fc00723b90a5e70382971c05309e0e68300984700248d74be98a2a2fa25fcc3b7000a37fc82e868d08cd2fa62e586ed0e852e66b6194d896070d3c50644b7869e269a169c2d31606269a1a2c27d1f450b4e1a2834f17f229241a284b703062e6451f88e911da309c18296a50e2a1d7c2a7838b2bde0b4c5258fc50d1a321462b8c23031220e4ad98c5085a715ec4748183173228fc38a88ed184e0c141c595ef17d204bcb528a41068a2fe452485590ebe1d843ac854f0b0621643db82d32d2a05144b78189018a4632169c30511da23a41448a3d06e6362c7528bdb029a0b4c3a28cab1c6227849f44c27973228fc6138a0d071630fc0338eac990b0e2c0c583ac987f060c5cc8a3f184e28341c595ef0a9e0dcc51e8145187e11840c44c2797f22924a7b834497f32e6451f8067173228fc9338a0d02ba14f40c1964f12de146447688e90e2a1d7c5e896a50e960d745208f8f02de292a0c1c34517321d640c18b03147e29345249267141a2fe41c4953106f2309c506964b12de41449664c278dfe35445234bf996062e6451f81831492499c506815d149a143c1a287592b3a28f4188837517f2291c368963097f31d7c3ac853d190a26425f1c12314d9060e1a28b992a0e0d145818183096f53dc506418383060e241a28b03149a2f8c28485590ebe1d843ac854f0e9e14f4b4a814512de0624a6c80c5109e214442c889721861f143db84b728b23d642898a4100de54d40a580f10ed2026c10a95c50c7208c451244b787121c845fc4183868a2c0c5268be30ab214f451e813b06220bec5068183031653644b78851096e43242898a4085f70574a8141839606293451e83110e1604ec5f1875f0eb2153c29e838b184e060c36584e91eb2047417d4c57aa621a3461fc3890e42153cb4a814517f20624aef8efc984f153c29e8183250e13a49a64be3868a1d7c3ac812f0dfe2f8c1449133184e30fc53088e7202e0c247504c3f8da60c5c61d8ea104fa296a613d1330eb21bfc1a28a4d148e28f418886d11d792f8e3ac86ff068a2c0c5268a4717c61b440338ebc97c70d1436888ed11d20e2439085590ebe1d843a78305285607347f88351144a06f480f863929b22ec6780876896070d3c1a2cb990eb229d45f1832317c61c841a2875f28562ec43ac89bb184e2aec18b891f12422e6453a853d2a6217c45818c3f0dfe4fb42e48c571dfa51640058f591322144c5588a851a06448455b84871cb9340e3ac8c27187e1bfc29e875f173229d41a28be30e422ec44dd8abb062e4fb448f8921285654c42f88b030baa17242e78c5728b23d642898a8513222ac477e800b002e2a4c6b08d030176041c1d54d618cea17f455b868d11b62a7a62bc2fd09d205047ac9203025530fe3ac8c2715762f8c390834513762ec429e8c3f05fa13a40a0934d025e30ec5544c3f8eb2247c5f18921173229d439083450ebe50aca9885f116062ec44dd8c2715760c5c29e945918762aa426385d91ac130ee18b81230daa361a613cbe30e420d143ac89bb123e24845cc8a7517621d7caf78325230a5b245e8942b15522a1455885f11606309c365927c984f15540918f4f1e0a) (q (ReplayFast.packedGroup 6 0x25a6ace828905311f2e6b387ca8b8b025c02f8cdf0736130c2e24239812e017c66f80e3013e0e6c3b886b908f6001411c86e90b8b047cac942398472131e1cd811f28d908e63b885691ace1bcc37b87750fc60a249a282992b3a35a202fc0e3012e027c1cd81a500be175c26381c7001e171467686b912d2062c08f85691df6439c3ba9345073217c45b782391d1125a62e2809719da1d9402f85d7098e071c00781a5075e0fb430089ca8b8b017c2eb84c7038e003c0d280e30c9217141d783ed03a61acc6b391c90b62139427385f68b8b121c02f85d7098e071c004864912d21db43b5800b012e062c0b185c493db332c630814d19e925a623d84248b8b175c0e3800f034a0e6c67e96b707da047c2e284a716e215422e2c7012d2216c2263c05f0bae027c0d280e3012e0e6c194923f0dee1b941d7811f031633b432485c512d216c42f985f113d9017e243877100be0124246927480bf1dc4071805f28be0afc1d784c70b8927eeae58e7c898f1dc402f945f057e0ebc0c5923f034a027c4b489fd039e4d9c6b390be80bf12343b881a501c6027c26383ed075e0ea43a28191031614744fd896913fa001c0e7940f217e0b2c25386c500bd27f604f915303a217cc4f649fb875e038c2e249f99ce60cdc725488991122fec72549eda23a0e62444c205042a33ca11fc32b0fc63bea11cc23f1c6208e470f423f846e08fc72c427984f2222410282171bd922266fb820d1bd109e6108821d1621038e0718107075e1adc23d8005090e385c1f686070ad21dd42de90c681c71adc23d8005012e33b407183af03be0ebc1f687711c2e15a437b82790ee9038e35b809719da1dc423d80051c2e0e6c08f85690dee1dd407182798fc609e2071c1a504f1025e44480e313da038c56b839b140e047c44487710d9606446ff8097090e06a404f85f913fa27ecb4c8fc715b22abc246847b13f20c4452e49fd95ae038c243911293f72b5c2fc8a0711121dc4365818b0322025c243848d08f6212c4fcc9ff13f627f477089f895b32b6467a82171a092b6611082151ced2b5e1d78a0707d92b4e50d80cf1531271604581ff1e1e1dd234ec6330d39025e04b8487135e27143ae86490c661ae4246847b0bf226b44d887710eea1b2c2b48ee1136524ee2729684812f025c444c0e30c9207ea339c32b23e1025e04b850901c606a404f87710d96121c246847b020e24ec0028e6d1c421ae42fc867315a61d743ba85530ad23fa442788511e0a212456b91db15c622242588b2b077a2b6453d4b2b94863e545484ae38c362a9a56cc8891dc22a0c7ca8a4095af295c52a8a591dc2296a569c7710bae06a469846738b4a1b9456c9312812f038c04f8097075e19cc04581fd0eba1dd42b483ec8ce7123424387710d960ebc0d4893b1cda077c0ee86b90ce6042a49dc509144e28ac51692ad0992214451888491df643ba04bc3af01c6196c32481fd012e12341f683290ad224ec3b58ad2940f038c5034ad3801202546118cfd22c9281e2b48b7493db388435c49c581c607ea32ac55b2099038e32a865d1cf603fc071818b0c6e51b425185690aa21d7480f95c50446077408540e38caa06a443780e3013e270e1bd837314c921be6ff860107d9038e32a83ed0caa0c1432e87710d96027c2b4964b0dd2359c37b959d0512270c2fc84870d72123423d86750d360e640048c2322ca13ec8c28a5714aa2984071855711b621ba071cad713da2cdc59592ed01c5270e59689c3138a142409d8ae30a122b4a4e2c9b90a0e27124e1cb2f1386281a597caaf0276143c5714b2d94ba29947a88a608cab027c32a49c39ff2270a569cabd1dee287a4e2c70b0e5a220c6e68f1f24422712437cad316562cbc4378b2c95c73b8c9394655875e062c1d4865d0ee206a41cc8dff1f8e180468d85d70caa08048238011223a454c08486b503d9195632e877103724bd204fc09f15c615a432a8b750cba50044204b758b1256ac3ba4655813e4c345ba865b0caa16f466f88e0989b07cca03465596ea192432a9281013e4c341918c4d15c6359c6988d6b821207ba5bad281013e4c341918c4d15c6359c2b487710eea1bdc379875d16ea16c46b486070d7135a62f285f103cd2dd65ba87e2989b313466f88e49acf15a43ad86e30ee534c630385b09a3b38b411b8e529277308c00b80090ad24d34263851324e91f8e0d587e312752b8e04f928107362b8c08f8d1b820e4c6a571c09f25022b8c5bac1071cd92b8e9408203013e16240838cde939f003400e812d1e7916f600c8ae2813f4a042de847b013e062c0c890fb090e273a04fd2810b7a027c68d8f95063a0ea41ae818b21f6121c5ba4d1b8b7a4a0404f831d07520d748e292d3034a062c0c890fb0cb619246ff85b1026a11ec4e78b7596ea57644dc8869143d2dd6aec905b144621a44de49cf936a212e5518a9914362acc0ae8afb0eae1f3c54687e98ae252422e2c10903d904d637581348b7b4a0404f831d07520d748e281a50316064487d95790dee1dc42de81cd217e231c488891d11ba402c49245bd9c0a15a437b881705724b4c3b8831d0d6e5184a23911084f3181c863409fa502041c9408109013d076e0ed8d1b1aed076e68d8e6a813f4a045ba865d04620c8c31b84870ee2175c73d80ff0406069487d839b0d3e039c3b28103091a) (ReplayFast.packedGroup 6 0x3e3a500c5fd13ff0f6c13794de87872aac1378e58830726cca3681831c7e11f493383c3032225ec41eca1914b629f40ae837502dd0f0e0c183c308a30c747d143c3a54a060e21380f308a22bb441e8183140a2cd45a48b4b07da143c188870b0406109c23e846b16822d14b0785fd0ae20f6c4458927103606e41fa83c317c127ae1ba89c1a44239c43e84893954e296c53e85fd1745060e21380f308a22bb441e889328da063c4e083ed030527064e08b9513d5060e0c18b950272441c599418395aa060c577837721d9224e4ff8b4714022cc41888ba3214e32dc1bb85f90bfa228c3658b3f07da06e46028db700f6380a41ec42701e620f49098aa2907b109c079883d1c0a25ea41ec45106562bb421380f31126281459a8b490276146423e846b031e2d045a28af10a1a256c41e916c91272bb421380f31546063c4494aed95da2aaa72ccaa714fa0dec9884aed95da3964228831d074e0e1c73d4aed95562bb40c78e591cf726cc73bca1927fe2a9a576ce5908a2109c07989ff168e2d2438493e115da39ae1c3923e9cb3109c0798e59090a2a8a72cc4510e320c744bd8e3f0ac6146423e846b03461d2c0c785f91366286453e916d152d38fe21380f31545114621380f308a251b4702c19115451146a368a47084e03cc6188165032a158c4bd84510cce1dd43a78aab1bd305748124c319546063c50c4451869e2aa20c1d2f115a903ce0798a8a82d3141c22840f39366060c0798a5b027628641ba815d02d23c7c4268ede830703cc52d8183154a30c4536835f06960c345548edf10b220141a483a3146209dc1a3897b29d6291a618c0f314b637a49e88aa903e22a9c1a78a470e160c442ac813b1c5616042fc8065180a30c20f8c38b1c5903ce0798a6d136614240f88a19224a3f5a0f8c0f314da26cc0c18aa51bd207c4553831906c209b41d1880304bf3f7cadf41f1871a43f470240f381e628640ae8de921f62aa4a9b89b281e7060c5528de921f62aa4079937b2c3612040628a9714fa19f41ed92c7270503ce4bd89b303062a940a28de921f62aa42ac87211dbe213442888590fca212486187b706a228c47298aa7069e291c18e96a9039206e413780f3152e11a453e8dbf0ece54aa079c26f0cfa033471f80f304be18e40f84e53871238b691f8f8e9bd326cc555818318422a92268cd81109a0efc26884cf2209224e50c8b9514b5060e4498de9030629b4390890b06962aa47a08e2c9127060c5368aab11264ed45534893830629b41a58aa91bd2224c716c347148d37a652d8de9136538161a58aa886a70d4c5234de9830629b41a58aa91ca61d5c5fd4c3186a228c246bc15d1ffd060e7168aa9121624344d98c3129ee28641c38e0515563d946f488d7030538167168aa913663814553870906f6584a702ce2d155230c43aa92cb14fa4e044268fb106f64e3c2368a969bd30e241928e04986326cc7168aa914b639ac73b8aa7069e291c73d8c3112f644b472c4c318716062c6f48c31265228c273dca5b1c5a2aa473b8aa70e162aac1ad96129cef242c4868e7707163e3c19590f69cef296c2848aab06b646a2735c9b31c5a2aa417d8a189c5b26cc71692a90a1238b49e88aab14b60d6c3888e6b154e0c446e687310d9642b2735c13b00be25ec32d8f95148e0c247e187ef0f9240dc72cc47f14f938b602f8e2c9ca743045554e2d8afe0654a364d699ad247d2711c56b2805387e1c68c571ec9224e19087190ad6375c85591c50dd613a49e088929c0b43dc7c74df78ad6199ca014ded8cb63e526f4c65f27c9367e89292d09b0b0b4c91a4657819e1c12325c64b0cad35f605b93f69aef339c6bac1ff189935b623380049127224c3a24d698a9e3d92698c7150f29346e22082349a0b062c9f84b3786d60c342848b3699eb0d9c16c4ccbac1a0efa610d0b11dbd2fee284918b1f592f8e1c2960096e3099c6804b6fa5461d2a59bcad707462cbe292925488a30efc7db8450965b3e3c19090f696573a3c1f98ca6962309bc6dc4ae384d624f256bcfad061a432a565c23504565424a1e42f795ba39b217ac2f505ee49ba503c59f2851225685a9202885719e43a8855f0c7e1054a558821112a10aa4fec37d2b6d25a633e93a8878759c41e1486f923e0d2c47c47e3a99628fa3e5cacb145117860d281a904f208b447045c597c626aa263cf890ee10aceaec8fe8813f1c2c715409784064abc13c405f80be025c32e8231020e027a145c293054a361204fc05f012e4c3432e81a5046202c40558e7b013e0ebc1d6886f01fa37fc785839881c7378c1598d5e80bf017c0718041047e0ca408383ae847f503c989877084730ca426f417b809a17848a040e3813e038c2e283ed1ace0ca4033805f090e3fbc14c928f0515017e0718097013e017c66f8239098e359c11f85c5287e0ca403387e31846367c37984bb068605ec3b593450f961ae408885f10c931d4c0f4417b80be025c66f8239013e038c2638d670b8a50fc0338c211b3e12ec1a1832918461f8c2b484a3090e1dd4324847b217e10947e08551000e002c03c81e90bea05240c5817b07591f2e3b593450d7217bc2f691c08b8b35ac1d7423f847e442a11cc5c50472025c02f8cdf01c6121c04f84c71ace1f2c4fe89691ad527f602f809719be027c2438239098e1f2c6b385c5075e)))) (q (q (ReplayFast.packedGroup 6 0x49be20d919b23a549b68ef8d2e98bb151462e421f8dde087a5c5c7191715456e013915a9ac31c4c6b0526b8576506a536c0f314d949a6021968c8127150404952558d121a1434680050b61486691b86850d1256e40028f88a28b143c8a2414b8a16052a771cee32ad93cfe19492189d070dbcb304c6b8a0658ca62ec53b2c3d20ee287883a92a33cfc3b8481384ee59d2295cc6b1d0603b462e43f18ac2144411a822d0116526a1d9cc932935013e7d6852b0e120dac3c18319074604ec2b9850f12a21a0412195ad0fde1fac3e488131106464c0278c4b2b760fc42db83b2a49f008406b8886a40720b486651e181d631da7ddc3191f75476e89787daa19708d4115864d04012ba606480cd15d11be686595a087971be41e549418d0625044a845cb8b9618828e4c129079927f677889fca37309ec5f8414f8626053a8d4d1d50cad21163418844a33715e43919526928b1a0c4a251858d0641326b6c3b7077235b28b3c3610745459677390668c1f1c5430786f10dbe1c54169949ca283431c6944891ad6a2242808cf571e2e011c28c9010a24b051c0e582fea0233e6c3a18193090a450a405c80b2bba3b027eec7150a324e1480846eda70e0ed426186e90ad2145438a92370eb2493c5f487430c4e3e447ee8d611f9616c2307c5150dda183c3a1511b800a15e4a5e51119f9e47f2885d3711b0d2b5e1b58ad6a20f432c88450ef86de32aa7dbcfb7158143b63469234a09b413482750e78de244442e590aca1bb0dbc86b4f79861a44247bc8fcc87a31c6428a84a3064e3d541e850d78d0625049c750b38d0624e4a0950ad8e320c843a44f398946542479c504da452161a819c75920653dc638c83211ee140be32987b8a04b3cdc3354fff8cba50046944f0b9e160b227f7c6cb09913f1e38b871320f93ef685f87708a9315240c44fa98cf63a727b4c439017d3d065ca8a5e9e6301e45824f0ba05e0b1a77bd1670d5d3b8e0d381a503c939ee0e681e69cef0b4c7b24be18f1e0d745f04e738cea4d7a72cc6652741394e1ed90d69c7f06346b44c0f8e420e346074e05a23a19448234db78f261e4427b95e4888b10e422285509b173da47364bf987722fe266ec56528051dbe9c285650dce1dba2b6c59f0ad9315e7f8923481eb033413180f50d5a072403294a0988335fc7ee8e728adb169434b44638ada118a618c67d24852f8606796ac975f1bac1969210974709b43564b4ba4e20364010490d8d06243259dc36b127924369d791b8912719f4422c0cd22c520f60698062902b0e1444947f18f5a4b6a205c1e9081607b2294c5710e160c442fe902907b6220c49388270a5113567d889c888cb35a41c681450e4211f42c68f652402153c23291c086b7229443b835a89a71c7417e44578c3606e4a144417837251041e1c41704590ace93591d518810946abe95a881e70acc128818f0786122453e9267155603cc545875706f6134c5548f9308ee115a269c0f315160acc1e1855f21ba03cc54582b304a2063c1e1848914fa499c555875706f6123c4bd8573082a03348c0911b108a296c26a88291f7a056c41f4457954e1fc454b43c3856609449338aab031e03cc5458aa508ae2aa42b28f9325b62a9c53e8b3b152e11e41e1897a88af0acc128926715562a940798a8b0cf642bc452882d10ee115ca9f897a88af0acc1289267155603cc5458479152e20542458a7c84a32864269825100be25ec0798a8b0566122453e90410fa620b493590dc84a32a94128897b0566134c4d98a19027203cc545815d08ae2aac87d824b06ba20f4a3f8471152d115e50c825112f60acc26989b30272242c4868afb0fa2115c3e28a9708e229f4286806f1f52291cafa8e7a84a30acc4d98a190272122c12844d394320574554875501e62a2c2af89b305662d2c4bd84d3152e2e8c23b8aa4974728644bd815d0eaa03cc545855f1366134c54b82b3174611c453e4ba3943226cc0ae8bae96970acc24782b31432122c55282b3136604e4128ca7d04a22d2623c8a96968f001cb2145a38b4616a434b4b4583220eba59fc715270a2fb2599cd15041a33ca42fd3eb092d0d6e33d953e85672a8c4d9850901e62a2c2ab885f16662aa415993d115561d5c59f8a5b06b61c449644b3fa7a22aac19283871cd604bc523837b1b160a9475642b396662aa455189b30a1203cc545855714320acc94e884d15563c7c59f4b33954626cc284885f01e62a2c5a28b3314b64ab40f8884d21662aaa599c9b32bae2ccc5514b45954626cc0798a8b0aae217c50c929d05f62aac7298a5a90bf03cc5458aa30aae217c5548aa72b52213478f8b3f27ea2aaa5a0c5950cb2071480f4b3fa7a243ec50c922114b52cd60c594f890bf2a8c4d98aa72bae03cc545855f05222ccc52d82fb1432217c555838b26c12cce18e94f720de2862598c0cb07b649a2578d19b0d06033466e4aefa02a42048dc4aedac763bc4a45495b8bca1d2a449d66f229103ce0798e3f09062a92432cc5724d9060e2fe86791e622192079ce3f136603cc909847d154e29f40c18a5b11261c2cb078aab1106499c78f92211431060e71f80f31366060c518921306a20d345548a4721f6416473b8aaa81e7060c51889b31c7e109c0798191186225ec13a847d08d629f454b806f12b6032ca734ad59c4256ac91a4a058656) (q (ReplayFast.packedGroup 6 0x3f02027d607009d44ee03a913aa30b155c8c24d5189c23542846c717211941362ab904ca1cf1454873490d819a24323b7c5190edd0a162d58284932315844c849e193c2497aa9fc1c3059e00fc11555399cb208d2a00c667280245fa86fc26f0cad3e0686f8a5e84b7096c6504b7f818a3e0475946578d5a1aac2fc863903de2dfc11a40958ad63c9c2c4809483f7033c32b409583f607e456e8095089a1654004921f07a954de27e8509136554ce55e8aa729462982a98d0af157954be3cd8a5ea0331d6480c535d8d061ec23ced35d232627cc3ce550fa7fe286aa5dd0a7233e2982830c53f20c149f694e8a1ca3fb065c6e84e97865a1bbc93e47298e2a0cb474b91fd0c3652ec377923910ca1e243944e978c36543a745d4fd141d35ee6bd8e8b095e3a5aa93c1a9250a221aa92c28f053d547637885150e8532a633e8ca8aa1f0c7c8fe96b324721b843778bf924aa543aa88c6f10a2a42b2a87c7292469542e17d8a0aaa130e347564e1f8492457a6e2c38d1b8a387aa83c1652cad540e1338db89b6f03146db550180de212486187c5029636fa6dbc6751b6d406680c914a9c4348dc3b287b32c06069471053178b264c5aa7ac34f157553c6509922114a949ce9398a1c9e4334047908e9891330ef42ad8898a5db299cacf8a82a4cb24c44db4e218d6638840d651e182ba4a028eacdab1b4e08dc6dc51a782ba05ba643cab7136e321c52543079636269c18389a89b1b048c6c6516d823a130ca8e50f3823a130c2e250bb9b0220cc32a4af38a1a2bca843d1e118d13e3604e92ec9e4310a47474b1b861a0c4c51e45eba88a17aa44cc3db11312bce2ad8123077a43cc8434809962a032c58d46578cae4754904472990122bca296c26f0cfa1ec2065c3db0ae2143c09c80cb1e4245b48d387290a593796532934727c2283a578c70915e1015e85d8a7080a714447c6807f00a6015c6f24aed82ba2bb261dc5fd14a927be52889bd025e30ea2b9c57324c927664ec89ee991b1a646464c81829a3202a6fca1d27fe26daa5ec34f12dd4b3655e837d143d3c763ab92cc95f7142c41745cb83ca07342e545eb9e2e07bc0f284050bd63c724fec9fd15f543a638590e8a96319e44d84b4b828a4f045a58180a823033c9be438387065042a55c37b1df90bb655e8683153904d6190813485d70bac17654a99f6a0292a53d48918ad5286253875f292e1e3aa4ed1ab02c5525e2bd878928d9524e08b8286a3db3e248f646c9a18e1b2477351c7827e471a308c5c70c214b0600892c0a923234403f51cf8452021c8e74611a08e18424a8c6dd12a1522e871911ca913173caf94e058cc6381235ec6bd27d91cfe39f8770a90b001cb445477840607f2a39c08b04464aaa308c6110f1951b62a880950d3551ae1f5849aa8bf1b9492a5457a3d61dd2a23c5150a363cb28f5c53d23d5029e24c94050935021604280a6a8630c843a24131822204c2a16d5ab0f19340e2518d02a41718cc90553a1801e4e82a15c8d108e6001480040a1810603a40505425937a01bc54353a18036375c05d47bba7421eea36fc6df1edd4c7e70c931ea83b4bdc53a541b840607eaa09c9e10e8950262be9666a5e312d40c442ff83ce17c4a1440dd87e64352054c6c7051d029697881ee80bb2c9c17f4001814a0004054405981ba016402e495589da151c3c648098ec23fc440481cd071d22fe45f895495e7139427385f715e5501e5348a6714d63b84536405980b203725a1c06f16854fe61f583d281b7039c06d47bb92fe09ac53841258f76049205fc229020a02fa97ad2f512fd4fde0138b5d22b54fbe72692aca7d71acc90d42ed85da13e22dac00300e10ec635990a8814f00bc05383b0814316d421480a0a40f174490353e59512033c50a53d984de2ab29e3c975077a25ea9dfc97f150201bc4db53bb87d6124a789c4611e25495e92b9152a17742ec53b53b7819a29aa9d8c36106e6294a988c36126214ebe8578abea74309bc1368972a68719ec9a1539f8c6a5712984c39f137126269848989019a2b829bdc0c9019e25e29b7ca1514260ef450c535fa9e226e29acca1d143e17f450953578ca23e229a4c1232603140c9805343957219f45505341952a0ef4543533f972a2982999d28b215d4cc69ff89b4a65318b431b931f818608027b1cf630aa14c461bd8a76a61325cc0658a6aa5ef29cc3688a6c8aeb10542ba52f58cf6261257bc67b1379190e3218a35151e191455b464395ee1ecc3218a9295ef190457b487f8c6e21fa913c5970b4a19aa56fc6350ec509fe13f8adea34301bc28690c30f8a46822bac575107e1f3c4149226806f00dcb454f2b8406476c28885611f36121424781071e554bc601b8e5c9adf08dc6b74f2b84063caa5e0c3851782234a504c1831635280e36b8a0314113cae7368cdf2a123caa976c6451a290a8615082ab05b10ece25183b2a0231c6437490109ec35ae426e8f609e63001c0dd8f30a343468480d52d782224d32966c37b21ad4b1e34180cd2761309e3918c2699eb1c2c09d8cf4a5871a6c11852a783724a9a5f8c70b061e1cd216acbf103ce09ec0e482d4a56f07240f35127817e159c89352b384d63a22957c30f02d14a9e701945ca5471b2c949c70b061e3c5207ac67d01e94a0616b80cf2407480c3e952739ff2297a938c26d1d29) (ReplayFast.packedGroup 6 0x395c50a48e7937226bc4d489a30a0e4ab483b933a8f23019c1948323129e0cbc1918067068a0fb4b258329075a0b4c1c592870f223fdc83291bf1d5e1c7c9a6943311d50eb6a7a95b71d550e0e1a2848707da159c1a283831bee12041d68345016a199c11a81dd031602d4333823102164e7c8bf43ad865e0d141f6964b00ce0ca41918305075a239c52e8de51435239e4f888e714c127c62698a5f22422952269cff913aa288a1d6c9b5137226dc9af89bd13e2268a1c1c34507da592c033832906460cbc1d683a503160e0c05a84330ace128c2bd82d30f1e1e44a3c871f0e363d642698c232bb606f47c543ad8646019c194894f065e0c8c0338329075a0e2c1a795ed0fea2aea763c34f14953796524827d15660ddc38883051bc9239e4738a1f157a4b3409e8711201252ea6f2c13d25c936ce385957c986f21a45064a058012070c05890ca929f0d3cb0f485b87162812420d65514b91506528929d14190d161a2832f07da0c8cb478511108229844d485410496468c6f24541864626a41978a610a1e0fb4b47806706520c14531854121d62992420c34507da1444b47806706520c8c19783051082092c8d1885b129e287c9668abd1f0648824a7c9d52c75216e76389bc90830d141f6968f00ce0ca419788410a822754ae545418a2215844f18953094615dc93382d30f1e1e447ac8c232bb615443178541086e411c21c81bd046921061a789ba868b0d14420832314b921061a28db3186e0c14284832f07da0c8c194806714c223d4478834f14c619742b486010ee2210453286cb0de6216a1a2cdb3027630dc1a28911121e0cbc1f6832900ce2abc385922b2bca19742b493d10ee2210455986f30e9e4d141bb92df0c0e3df21a2cdb3186e0cbc1f68067068a19742b487712906253a7bec6b90fda56124a7c6cb13aa2af47be8b0a868b019c1948db3129e2754ae582d107164d3c1a2494f832a09f41688dc31b720a1cacb894f23c936ce61b96432c6626d432e87710d960c1419783ed065226e42b486f3118e141ca418841137a216e3a7934510b6181c9674c379b66593c1978323186e297c5308a5d2cae283c9e88c2114c9595e6ae8970986f019c197964f1b6630dc557922b27a259564ea8ab2a4573fe450d4c37ac9e0cbcb078db307da019c191922b186e27546cf8abd27a2287a61bcff90ad22754896965527a230dc5435655a25a284c61bcedf0a2630da915c98124563fe44c293d112d5593e6d9896506460c1419783ed137226d44db89a90a0e1c2c6cf89a327a226f41bb8cb70eae4b2441786cb0aae547c4d64db38646019c6d98eab869e298a6d9c32f00ce53d4b21830500ce0fb4b278eab02761c2c896834f150a274454985571b6556deaf28ff92b6d593e1a78982ac870ca425b89baac1f14242878aae9d8f58844d389a913461c4413e8ec68687128c28a85690dd24e1c2618d670686583ab20c76501e65abc25185150ad21ba49c384c31ace583e3b98771269a3f2c0238ee70a86199c93a811121e948aeb0789709d4b48ac752563f92ca4ffc4b5563b94a23fe4511533fa67e2af2b1cd2190ee147260e180090a2215848e4949aac67006400681a5035210cc05d865f045958c635b83f0ac5f25944b892e912dd58861be8377141d587e55f8a63149e27544dd561b8a121e6ab07c9d512c93a261bd8e88ac1b1564b01c34f149a4fd452855edabda298ab00c98312d60bec4b255fda97a260aafcca6314ca434c53055f786e63a22af9c37314b957b61a78a3cabcf06546dc55e595620d3c52455df857e205a1f2c3e107ca125265ac67b155931f665a8cad095e31f268dc43f1a35575e54a8ab90c7e2afaaeac34f14a1573e55d8abf144258444dd544d9302287ca268a9caa832a6c50e944d12fd347e13780c920a2347a7d3c55f0ed10e0e1c18abd143e26e4530903f155d0e0e1c195b714350e0e7d38507070604e4ae78a632a822992ae7d03f2b970d3c55f4fa7956629744da8fa715610e0e4de89a9070626eaadbc305141e534c510549ba9362b2aad9d05d1c6d56beb108f38ab5b189c118556d8b2a1674ab6559fa26e3934a0a559d9ee21bc419586df03724daaac8c867054e36226d1cda31fd13bd61678ef50459562e375908ea7db5a7c3764945819a2512204c4a30dd24e1c2048748a11f06ac84743c3878608d289ec59f227a4daa87ac71721e94dfe6478db901de33627acc4e70e363d628eeceef0519271662689c519cd44ce907861b2852175c0e391dd000e07446284dc78a2a5b4a37ec68b0d0e131a324c38b1f1e062c94393d105a637fc4b191bf1b8e41947578ff722661c6c068937f269a278c9f686fd0c91562623a8698ab0b228cac5557d8bfa38aa6e2c1450e422d046e2553983720b327aec32d059d1eae196945c89a702d4a9c44578eb248dc3b98f5d0e8901de0dc83292c92186c22b8c0500ee167438b94912952002410087aa85070a0c26946598cb2407aab9cd111a0e1cac68c556f8b6255b67f8957f0c66189c11655458d960474167527f90a2212418890a10bf249faa4ec0892939504e3059412940712ac5014d5189da3542a29d453130d43a618890e893b356bc4ec51cf81fa473a05fc447017d31762028f2e8f9b051c3e645418a82317236fc7130dbd481e22492069ac31d6c6b04fc1ab9e))) (q (ReplayFast.packedGroup 6 0xd1416983830ac2044c7ac899117d61e342cb859f0b4a109424484830d6a4e52212c69708d611c4200cf2f1595044e2b084a305a60d141d7818f0aee308c61f93192bb61544089864908ee12242418d8728661092089c4a30aee044c92f943303a244540f28b0103da1af420041138ac2144425185771eae3c5c9a981130aa218dc21d84351c590e0e07a8345075e03cc0c7834f141a269c51e838314993a2650689a71496469c5204e6b8ac21444251857713223d5c2d286bf28324c7c716c3b304612b2e2b0851115960024a4d47f7894615dc97e8fe5184650cc8a395db04021fdc80f4e298c1655c26bec28b2892362265acd3d04923aea5dec26f15712b2e2b0857707e256bc5654b9998b630e42578bbc963f0a946c94b0381da26724f7c9ef15791ee6525896f14a22934a218a40874f08ac72c9070855309bc58f40f5868a03d468f8b0303720aa430d920f2b263a5c60281e70de2015407983a722a612c67358194874f0d1490786cb0c3658cc35c86390cbe1934a1583a712223f1ca5492c10f710e9e2ae89f3109e3c1444b84b1230e4d02154cd1f068a0aa41d38ab3155e26d443c906f14350e9e1548d1f068a2e6483781951d5e412c1d34b99868a261455e8b9920de288a154cd1f160606e41a282a915662abc52e89b5268e0ddc853813b06224b6445186cb0fda411416442a99a3e2c0c1a28cb50ab257e41549064996b299455e92cf13792c0e07a8345160632d430d920f1afa05141c392cb1b8e58546f4cf2520d6002c72e4d7dabca347c8d1835d2baa57b49189063114d32d6af28d1f2c192c0e65a95e51a3e3abc7c58b991605347e1a283af252e065265ac1952b25195e4b889852c3625922a6c2cf022a0b2217cc70b10a24ac493f425b85f628f207ac0f50a9a32d41c38d1f04b62ab4559826f1d11096e68f80f50a9a32d46f4825b069e39ac525425b84b642c4a0a425b84de05141a283870e320c0479a96150ab2309c17c8925137a3b7c3aa884f10b2214c44b87b710ee57540dc82810cae096c36582bd1f9e1da477a862d2bae35f4a93425b937a09bc38c8f351ea6417ca1291b104b6356a6f4c5591cd6580a68fc54d12fa26144bf90af114e3f7c5848964996b3e0c65a8a1b155a37a45594cb58ab232d493e8ab8996b50544268fb129b63fda5bfd2bf1565153607a854d16fe24447148fa296ff03d41c48e2d0a9a2dfc1a28559196a06e4a0a885910a61edc43b8e29123a141c68f89149c530e241a28145050606e46138c0f05f21c8479a956d2ade407c33285cf0b8e417caa58039110e4e349904d1fa1be09bc33a8167018a4c8404d9098996b3e8c07a4b7f81ea0e241a2854d028a309c8f78c0f05f21c8479a88af297a06e414182812ada55bc80f85cf0b8e417caa580390042221c04393208a9b03d41c4854d032a53e458182d32afe347c763454d9efa259207ac3450a9a3b5407a8a5d155a2acc65a826f0e2244241c088a3114a1fb443b89b51f8629240dc90150d5617e431c94290b3a407a07aced50a9a3bfc07a8a6514be30844d440f586e603d455c87112c2626da07ac3730ab209bc8ac80f50ea21c44918867b1ffa584c96488a5135a54dc43b86f122d6547a07ac1b904de0dcc1a289bd1dbe213442c88530fca1edc43b80f50cae2dfc55086751a72096412a8e291c9618dc42f940528e945662ac95952ba93bfe2ac8ed50a9a3bfc53293f514c13bfe1b98eff1572218c55a4eff8ab20d141378e7d1dfe565455e4eff86224fd44de4ed58a9a25f44c2897107023b544b2454da37e0d141c58e2d25be153452e8aad155e09bcaf98e75062226d22a6d1bf071638b41a2854d14be2ad41a783731496505491589b68a9b156496f91bf071638b41a292e511e223d4530826f0a0e3fa442c88530f6e21dc1a78a3d0372437c5bf86750cfa3bbc52c93ad023a456407981290a9a13d41f388868a9b3bfc233854d25e14b9696f91bf071609bcafb52dfa37e0e2c716898112fa25c41a289652bfa4b3e1b994d9245739c44284f839f0625928dfd1bf143a25ac13795e6a37f06546dc91bf20823c7c426941527b146fe4be960112e12c0e5818a20a3470d141d450f58a3643d2875c7170a3655aa85dc96b130a25dc85d8974a1972614b1f89809bd31d446f44aed937626f44d18aed137141969fa89b8a05b308455b50099eda03ca7fbd0af14453e2e4b5898312fa2e3c4c24f8392d6260c4be898512fe0e14aad902c9efb25ac4c194f712f93abe5578abb1d57287c5c78abc95df550455649f1868a0eba4a7c67b15dd21062a390c70bde50223c8c6511dce4004ac646598aae416a324c595037a19621c1c6d115f90d161a2832f06460ca4033838300be0eb4324894e8c7b27c453043ada9ea3aac1a787f487070d141f6964b0c7a062c1c1806706520c8c19783ac8c7b1e441c1c383068a0fb4b25806706460cbc31e93d112ce21044da496792ce379653089b913e3275455e49678a0e4d1c4f88de514ae259c5324de58a0e275454a92ad138621343f592f893e34d1c28389af12ce26f231ec3ed068a592c0338323065e18f452e922b155d18f61f6856907060d14b25806706460cbc18288e72c1e134c5308a1f152218f495644d391d6134c52b8a652736283a475c7590ee61b2c4758a572a42283a475cff90e16) (q (ReplayFast.packedGroup 6 0x159469488c32806297c4b88639208223c43e98e0504de39ca1e5c709079513460b2834509a2105c01c87590bd6159469488c3280626040b28ab5123203241378e0520a234e2268c165068a134420b45eb82ca172e0ca89f089a327c401c834525061594ad888c328061b2c7fc8afd0ca21d6410189a7118a52e4a708e051f220bfa258d38d1d6510961a2841787320ea2200d0e90bf24ada1fbd2bf15710fc60648d22879746d429988148707539caa8435b86b642ba177c34525490b262d3956c858f0e0496341f787f224bc1fb41f1940e4daa0edc6552a8a45da0a9c13b061251240a94113a986421c07680ef198d03d60dc81f080ef06e495b405d8c7e2ec4956403980ba00e41a2898301ea01dc1d7818f247e26ec510835d12621f4c3da8113023a105cb6a9673156e54ec5424113868a03d403b83af007226ec0c78a2100ba48fc1ae89310fa21f143e78f050272260c0dc901b150a122423e861f15262b2c3a280f30d964c0203bc05d068a044c01c8ab101ea01741a289bb075e48fc0ca838b157e01dc81640f5807201741a28abb01ea07dc2e58a21137648fc1c481da83ef03d401c8abb00ba06e41a28a630e1626ec287831102760ebc91f818f06ba28840ae893126161f4408e87ed03e3411416340f580ba0d1407a811389620eba07ac03915622aec4c1805d068a298c4dd850f225a0be45428edd13e64024549405d81ea00e41a28983149e26ec02e83af031e0ea4510835d02ba04e449887d10f8a1fb40898a632daa59cc55b816f1509044e1848fc3206e1c1c4688a8480bb00e407a89831376293c1a28abb0a1e0c5c02e85cb1442044c0648ef900de122454241dba7fe2afa089c039156e0d1407a898300ba172c510815d149e26ec55d83170a1e0de41378c6b261639d4079811d055a0bbc6f8405d868a0ebc0c7805c81eb00e4558811301ea00e41a28abf1376076c38c84d1144205141c382fd18422adc6e3861b241e4b2c6f441db807226ec5278113157e03d41a28abb03b60e1c18b92ba83b72afc55d870913064af451041139f4603d601c961f007203d438a81f111a2260c5318ab1149e26ec5108a850a120c24064902281eb00e407a805d07164d3c1a28a63183e2aea07ac039149d01765318abb0fea293a01cc34501ea044c01c85110ac201740dc81db09061b141f886b71129076e7b881b90a22128c2bb91c9159611f41e58e5d0bd6076c76181472361076e25182cf25fa511472e807f028e3b0a02ec34501ea044c2e580390ac2144425185770752076c95c96d52826560436f87192ce62e2c3a581f71f96308c15e84bd0b62576c79b82c9159606ec0eb805c85931c642bb846b083a0bd4226803f00b907de1a281db01ea00e428881130e321d2c5c596730dbe5604a0996d507522fac93484330b6210042198beb0e32158428884a30aee0d1423583cd1cb210d417a823103ee18d47b1805c83b703d401c83450752044c7d185cb0ac2128c2bb81db0906122432484770706361c6119433228e576c99b41db8a22254c2b089e3094615dc0ed81bd03760bbc61195a5164e10942bb847d08d60b22177c1bb0a22128c4c88f570b3e169438e86bf24d6449488a82ef0aee11f423582f518e1076e56581db1a362faa2e5c18f2499109676d8f3904620e9e43f82008593477c76182c885df39ac238945485930bd40f641db8ac2144456587f723be172c0f74039822603d41a281db03720b248d196d5007250bc5a08483245e4da41008c82859303d408981db084a06e41a283a9071200e44e795b3059214647148fcf0dc20bbc16393692bb60e9c3168e5919050e9e0dc8577288208b47238edb15be18dc4c742ef868a03d408981db03720ea401c82c90dc2273c21283892b6614647148fcf2ce615dc17782811cc24b040b19471074e5104116907115be18dc2b18551175248f460d43a78c5a0e9a164c345037250bc80f948d28164d9c23e82c8884b063c82c42f383720d14167854d26d2380c930953f28725102164d1b1288900e616782c91c060bcc17882ef007236920edc0f3022603d41a28425075e4a84b6a818f03b5109608980f5068a3e8c83783a906ba04bc21292b90a3259cc5c587030d8235f421d442581e6076e37f812f13de432c57681db0dae048c6c941db941a21e4526411381ea044c0ed86bd02521b14ace84248d8b06e4241848907e21adc79f442582520d141d7818f0a22128c0dc8577159611f41e58d1b084a3c5a35ec5610a2206e41a293ad17d632140058d1b2286514c602442583720d1479f8ec3274a51120edc113037203d41a283af0752063c0ed841726ce0e641a28715160a23448d84417868a0ebc0c783a903724eb41cc800b00260d1438a94911609076e07a811303720d1489e9429132a4d9c58291b10072187423e81b9068a105ca0c940b26d5044e07a8345075e0ea40c7811303b60e641a283af2b021584a098519031e15dc1698715242248d4abd88d10e964e2c2128beb1f962242212d2692b5a10920edc345022603d428c8289075e063c09781db1afa283451e88d714a10a2614495c90d8a1d1a0edc0f3068a044c07a83a906ba0ebc0c78715242255ec46895c903b610ee744896e83b704bc0ed962f04de321a1c1c99117d6165c79796312729044e07a8345075e063c1d4839901ea) (ReplayFast.packedGroup 6 0xbd601c834516890aa61a283a907120aa4557841713710aa61a283a907120d7415482f5143626d44e08a5c85eb0d141d4838906ba0aa417a89bb14c60dfc51042f585ea0b6a20bcabb143e0bec530437f868a0dfc1fbc5071ce21f4442894d722050f2e50e837924c90bd6a6c884d1e3e141c17c82f1a442268a16dce8b13510aa601c834507520d741d7819105b60aa45268a0d149246bc52842a985b600e41a283af03223e8c15495e485b700e41a283af03220bc416d8eae85e30b6c01c834507520d741d7819105e22afc5108ab1201626ea178c039068a0ea41ae83af03220bc417a933115650bd643195d485e3288c4318a1a85b73e8c1d642a9949e283451e82fb134d094638b895a824303240668a16818f2d1c8678148814f15a4a3e4039818e029c28c803902422e2c1a282512c665a4423b80052281094601c80c7068a0ea41ae80a702424ae436e95792d7e04bc28c8b8b21f627c40c785650aee56cc1288d7d11d21344875843a84a306ac1788647211a1342090c9f1014e063c0638519007215941a283a9073237dc91b95b12806230c91c82db0bca4d5a053c0a713e20d14837819481e3151c2a192ff218d029e68f803913e20d141d4839902f2029c32e80f100364e849618d6c81e300e40638d1f068a029cb1981212c160d0c079812f0cba1dc4ae48d7d14a2094407884930dfa3f62078d60b0cba0d141d4835d1f6a11cc30c87072aaa1ae43198675261a08c43c1922d01362294453910f0f6a3f7c03280f084a319743b886e72c160d141d4835d1f5e375c236874f0eba431c302901f2d221ae4a2386750be247ac04d8c5100ca1e0445288a70f6a3f7c078c0f113e6033458c40a793e2347c01c80c7068a0ea41cc81791c6e029c16d82510dd63e54331961d05e5094601c80a705b627c468f80c7068a0ea41cc81791c6e0bd412886630ca21db480095e10e8d094617a853b0a720d1401c80c70242347c1d4839913e20d0c12880f3025e029c0bc817725f60d743b895c91afa578424d849710be423487086751ece135c3838739046248b43c1921d01362294453806505510bd61a28039018e347c1d4839913e2029c16d81791c6e0bd433186512bc2126c87591ec85eb38dc3b887750dce431c875849a814f27c468f8039018e0d141d4839902f238dc0bb92fb06ba048433388c922fe1dc41a1812f0a8e1d3c3ae875b0dce57240798d7d203e046c0d285b121d6423479684e51e52026caf881cf014e018c33a806504a21e0445288a705531ed47ef80f713e60aa216dc019001a02ec2194251937a2ef45328a51061239f2090c039018e27c4090818f04a255e487d92b912f61b2c16d8489090642ea16dc9f10242063c01c825121f625944b58985266625fa128c9f10242063c01c80c7068a105c28c85650e2a56c44618b9d0dd2572480e812f1afa22ca090c039018e0484954957912f643ec4be855505b5048601c80c70b964f44128960b06860482128c9f10b9600e49e880c7068a0ea40bc8e3704a21ba49c385690a2a0d0c84793712bfd094601c85cb27a204864bd897d0aaa195a063c9f104a2063c0908a1f007209441a283a9018e04842ef89b907960bd409c8fd10fae22a48578ab4879700e487d8abc824300e41a280c704a227c40c790fb07520d7417a85df07962874511826f288619ec0908a12879700e4128834507520d744f880c721f6063c17a85df0ae60fdc1e58bbd0192057469c816f01c211c454342f58aee197469484892c663ffc32487710a8e1d6c0dc87010a22236423b848305ea4504936860703d9177e01c89f1018e43ec128818f219515ce4d192bf1379135e7b386950ca208b2268d0c726a109460638251068a41ba16dc96b253a2612128c039018e43ec16d84d1259a287c5578abd1302149c1288a9d08da2a4216dc2db14362dfc4be42db80720d1428382db0cba0ea43b8835d0d96135c3848dcd0e5a17e435c867504be1e0a26bc9851446149c8c48aa108da2a5216dc50709ae1c2416d92bd143a462c85744d7930a357451144d1943e2abc55e8981156a094433d84d715225134426938108d22a0a212d0b522f608d216dc96b12fe2f8c49440c789a2031c16d89f1031e283a16dc0c714c2031c2e58971135200e49e88a6514ba143c38484bf27ea308445288a70aae297c4168fdf14ae0b6c2368a5885ab06e485388a30fda1d5c1bb8cb721721b2c2fc82d4818f17ac06389f1031e1092090c4712799031e35e85eb0072031c5578509157a332c55a865d0ee254cc31e86f71499031e4f881950d7a00e41a283110d7e031c2b98aad06220d1409045738cba0ea473e877102f21b2c69e80ed2349031e35e8311068a30b44f881950d7e44b428786c50e3a0e047a88dcd1d5a2c2c0bc85b71a7a033406385df0ae51b1635e85eb068a1b1238ec50f19951b1628783bf10a20be442487c514a23c0479146bf8d7a17ac4be8039130a0e046e68b0b0d961dc433386570aae25da12fc25f114d1af64dc85eb00720d1435e89b70cba0ea43b8835d136a1b2c4de90651b9a15547f380f30dee269a35ec9b50a0e0efc426944f137917ae2688039068a4f446fb8d1f2b621b2c4d1896b143e0c448d28e7d01de03b46838d3d168e516a268c4d10bd626a4530813914ca4d1c88245eb89a227c401c87592506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f444f58a1a8513054c17a81b300720d1414483af07525904278818b155a29244da835d024604bc50d8d8912620c243eb8a5d115243ec8578ab285130bd40d98039068a292455789b505122acc4ea8a5d24c6543a144c15305ea06cc9e890fb14363fe452e41b380720d14177926303660a241548a1e85130a2401c8153068a0bbc93190fb2af22324aec857285530aa40d98ab52aba26e2144c039068a0bbc9318289141a054c1548039068a0bbc93190fb05f60d0eabc84b701e50bee14481b3134e557459042f3868a1bdc84785691f2a4e1c28a8663076a57fa177c2a905de054c01c82f305f623249258a151346283c2ab961a85f70aa417781b302a600e44dc8a610a12429c4538fdf255a53ac54842f385520bbc3bd81b302a64cfc464929d172a155c52b42ef80720d14b2482a905120d0a154c1b30512054c01c82a905de0bcc511924b15790bce0d9815327a21d6481a8a1f0dd60bca177ca5127a22832154c1b302a60aa417789bd23460d744988f1f109a3b7455e88c915290bbe0b2815304961d641ae903501e627cc4268f1f12620bba154c28902a60aa41ae89a712623c7c4268edd14a237dc52142a9849629420d9c4d305520bec01c8153068a06cc931850709ae467c4538fdf255a53ac50a44d789a60aa417d803902a6141c8058d81109a4ab4a7589ae89a70dec15444b78aaa15ca154c1b3096e00e40a9834524c643ec4de8a2312623c7c4268edd27020aa225bc03902a60d140d9926321f645c217dc03902a60d140d9926305120bec4d393ff14190bee87d8a508367135c2698039068a4d1c0d9964706ba12dc17d89b714be429c188813b25b2228c36587ed23720b6217dc4b700720d140a984d309ae06ccb23835d268e141c8a488a71fbe4ab42e594eb05f5172ea7585cb14ad12de01c834509a6135c0d9964706ba141c4de8a6515720c4425b8a95255a213442887eb109243a42ab809f295e07242fc9461150d12de01c94eb02a506ce0d985df06fa402c25b45df8366141c50789a30b970c4416a41b3937a288c53281b307ed135e2698153068a1d6481a80f304960d749e889f3109a214478f82ef1ce224c450744d38512134c01c850714a228f452589a70eae429c1bb8311105e229c52084811fbe4ab452144d382a6134c2b4828927a21d643b986cb147a283457e89a689a7134c14480f3252a28f2269c28902a64f446fb95d9186e269a1a1ca3d141a40fc4d3430b82722eac77942898522054c1449641068604bc01c8345075e062c2aa84fd1fd2564442681231e3e135c177d0fb05e226a2144c039068a0a24185926305de0f2e4dc8ab52aba287a177c039068a0c2c931828929be141c144870900720d14185926305de0f2c18b902727fe284a1e5c9a326be52d2177c28900720d1418592630ef60f2cb08848105de28521e5c50700720d1493189a31b0221349568481135d0c2e144877b1bca0a243bd815300720d141e5964706ba134c333846f09021a6418589b70a43275452f430b8a0e1c2433d91491146212418583170e6a39e43538eb689a70a243bd896687970a242e583cb2c4214821e5c2890e12054c1e584b701e64d2c18b89d10ad2134a2e5ca5f23a22872290c30b062e402c9ac8f50861726a49af830b1ea112de99589a287973dfc8e6830b13510bee28387090ef626bc57b855726090a260a98039068a0a2487d9263157226f455e91cd062e03cc2b49121150e120454a82ef8aae15ca144c15305122ad455c93d124e50a260a98039068a0a249e89647137a299455e835d0a124be43f787eb1fbe220c95694af05532a542408a868513054c1448df711ce0aa418b91cd01e615a447542a9943e5484548428982a600e44de8abd14ca0a248e6934b06124d1c07989d10ad2144c54a90c92a350a2655c8a6514462af4543813d268e141c185957d205214842ab8883152a207c2378aa08367588453283751445054e01c83452c920bbc01c89f103220aa40a98aad136a2ac450d85df136a04e45568a8d121e24441bc8fc902ba1f3ca3f834f1e0a2a64524949f2c8a29fc07986550d960bca0a9c41705de054c51089bb2a422a4a0a9c34505520ea41c4835d0e2a0bbc0a9964501e615641a282db13e621344278f1f1e0a0bc40dc88d129e2076c4348a1482a70aa416992350cea00e41a283a907120d7438a82ef13e2064416d84b70a1244a442688511e3e1f141e581b30a2a0a243a581530bf2567c52142ef85de00e44f881910552172c55689b51562286c17d85dfa51a2aca17dc9b52c8a03cc7e485030aba0bec3e745cb882e0bbc154964501e61554a9b89f3109e0bee782964501e600e41a283a9016a06e4179843b1e161b8400b8bfe85df00e44f881912bca105c01c80b513e2064415483451f1e1c5417782d306ba1e34a0988d105f606ce07981b3149226d455892e914b90bee2198515095a1b7c7b7874b1cb24e2c11841b381e604bc4f9884f1e0a06cc52789bb024656420d9c2db096e0bec0d944178ae6156420b457389ae14247f4884d1e3e3ec41e588691fed135e4d1929d137906ce50681b31345105e20b89ba887740bc11a441794422afcaae8ab685530aa420b82f51d5d105e01c8345168a105c1548ab314362ac443c89b4882f0aa41a283a906ba573c431837f937a53f451142a98552) (q (ReplayFast.packedGroup 6 0x21347d8910908e628d220bc3d1159a28ca1d6c3d114660eb4513807714522e1c1e88a33075a289c03b84d30332105cb6643ad87a228cc283896d075a367c50543ad89a60f441d6942107a228cc26b8a3b12da3a0c51444d787a228cc26983ad146227cc42c880512da0df418795c689a7105c51d84d71416134c513896d20560e2c6e78db889af25b41e88a3309a6289c2838d9e89a7105c51d83d1146625b46b48d5d1415105e1e88a33082e289c03b93b51451105e1e88a330a0e429c4538fdf082e2b6c51a441787a228cc9569381145a11fc51543d18f661d940a9896d08ee28d4235866f0c8609bc74c4153945e25b420b8a3b134a054c51984d3073606741e8893514150f464b680cd07a20c141868a27071a0e72269c96d1466269428483bf109a3c7c5148077144e4b44505838b20560df6514838b023e0eb451b96451f1d054e20b8a3b145e25b406687b309a6038426b8a291a46047c1be8a372c8a054a26bc39b0326348a269d2670795105e517896d082e269225bd5571de21e1220bc0cd0d0612dc519841709a61df48dd8a2b082a11f451644d3882e1364a5544b78a1256f489144178a4a1d443d98945146510061b789450a4a148c77e84d923750fde1b787511df90f461cd896d1b9e0d0c8b343ad94660f444b6819d0522141c03b83ad134a289c5168edd00ce0be21e8ca330a0e25b451283d1145a56a442888490f8a1f2c03b89a5144e3c8c1a7912d24a2047451c913f14550f46512896d146627341d6c077134a289c8968f6d14550d16518837d068a28a4b25896c86fb0f2c1d690f106fa5a5a1d6c37d075a0f2c9338a0a87970d1451443ad94760df41d683cb15920df43d98483158a11dc4868ac6879726943d996c714520c649ef43ad947617f44a787b286ff1584a80437d868a28a41be92a10f6628ec3a88709236a26921bec5110ac2289c5e189a4868b0d2c3d943438ffa200c4138fdf273104361ed8505027204349c04325840a085c73143238ad24f2218ed25914e10c2e880820080ef0c8c192906f00ee43ec18e8a2306862614185837904ce032442685272ba24e045508a9508d22a1a1a1c07721f60c7483789bd00be288c2b98fc90aae3c7c54a884d09024e04543431d863a097e1bd825f233d0c76837857f063a06541d7431da0de01dc02f831d07950c9601c906f141601dc87d8a3b253a15540799579146e4ffc4d2431d80be43ec1a1430ba9b6288a17dc21b041637ba03bd2a9254a01dc51089bb0a122afc6c0912285ef0bdc108821d1b690bde6ca82171b350bc61108e98825333541088cd280ef4a8403b835105e20c7409442f5870e34147d1407786a201dc01c82f50736047c1a7905914490bd603b80f300720d444b696c5141504a69318039025101de1a882f100ee156401c862b146e4fd451d42f38ea224ca178c03906a2054a16dce6d1ebe09e216ac2f704f10aa68978fe084b7362c13c412994762e3c50540779b8e01da07ac5090a0a26b203bc03900ee04a401c807701ea054e1a78a2481eb190407a87550ab21b2c3b49063113504a651a8359149503d628a8f8680ef145438c832509461bc4a88908f00ee15f41c3814523f6585418084f9050201840eb83d1059e04a492740778eca591420b403985ea00e40a9805f00ee2ac403b825b05ea054c01c80f525422cd41548f71136a121c23d884a855301dc17a80f525422acc01c825b166a286c9988aae81eb01dc12d82f500720d1452e80f512c6492c55995f3155e48c445188490fda26d40dc828881eb03d41a2815304b60aa401c40f580ee0bd416a8aaf05ea01dc50d8a5d06ea0574385813d04b60d144da9221062203d2144c401214101de12d803902a6017c1a282890316258c82c924b138601dc55d8abf0a0e467c4538fdf090e4ab45494077851200e41a289630316096c82c89c32496156416d82f100ee1d4417d92310e2204ec45188a710921fb47ef82f306222c2c16c86cb237101de1448039068a258c12d924b031641642ac82db05e2270c5328abd150e0c449c1884d013e1fac2fc807721d10bc683289bc85b7054c246803885130d140a9825b00720a24154c3af0372186c6b540f58fa24c2c3f6811d01e90a26144803902a6017c510815d15760aa49508abf0e120df418589ba85530a2401c815300be2aec510825b068a298c1ba83f713750a2614492a11d56434c950917106fd0a2612d834507520d7416d82a9051226e2154d4d9109a214478f8e7105e1096e12d82f50551096e01c815300be0eb45278559075a096c5288751096e28f49548540896f0eb44d385090e2220d212dc3ad134e00e41a289632542096c50643ad8072054c02f834f075a2afc3ab847b153e121c341893315250eb601c815300be0d3c490891f13760d144b192a11442298c1d6837902ba0c249078c6b0c1e03ca17dca610a0e4d1c96442f3a7062a0a177c75723010b56557850f13690aa601c815300be5792144d4fd143d06ce1bd917082a7054c17a81b300720d1414482a90dd623247ca924b05e60ea48478a8d0cc6194450d80f3136a24441ae893120021f3c5ce8f050a3629fc259811d28b90aa60a982f503662abc01c83450552297487d926315664cc450d42a985ea06cc5578289068a26d4b07831105520b5455942a98366054c17a8289068a) (ReplayFast.packedGroup 6 0x141da81630eca23f448a89052d5e09b474783bd08ea24020b1c599029e169c33488fd122a2414490826d0c7e3a620a7cdff01ef053c48880f702a311dc002414f82c623f41a580f7000a11b40a784ab2d5d053e2bf80f7029e231c0a888c112f60a840919623116905460a8890482ab582c02f4151801e005400f801b2772231c007801501ee053c03f83b502a201bc1de8cac82a303dc480814f88e6001207bc0f7118d04d6091814e81ef22bc09a811d02a230a447680f70f56058c457813511fa04740a88c2911da1bacac1415182c623f41da84ab0a2a1314b5786f106aa23b209ac0050af2003c25283b7002a04d4032807f0a3611c448888cf0a123fa442887c502a204dc09d84f90e3223d209ac163000a003c00f801b002a23f409a819d0326560428c847123f64ee448088f500de0c3409d815508d6241209ac005076a003c00f801b002a04d4ac0846b08e204b49dc89051aae240209ac16311fa00141da8911119e14242c388510f8a370447a8135001e007c037901b18f204dc88d812c81ef231c457816303f2233c48a89110b0e214c43b88590f6e017c1a2800507720edc1978d5b01ee0314233867504421aaa197c8c7115e07e400283b500ca01bc09ac9010a3611a409a41f9801e006c05c805f0b4e16641b9866d070d058e1da800f0b4e006c2cc8039017207e40fe8163095a4e1c334838082c7058c0fc95b31c6e00e40078599065e071c1958b0702f20ea2197c00f003e04b40b181f92b6616ac197906f275a0a3c1d54387915e2454a28890483f300e4007801b017200141dc85a7076e07f40fc905d0716119a0fcc1f90072003c2d0859913d2071c197861b226659cc72e41f98b4200541c381d103f10e2e359838083f3003c002801508e6232a0b1c5ab0b5e16640b1925517f20e2caf74163800a1c542bc84a5003e006c0fc93d10eb243ec0b18aff2bc25aaa0fcc01b007207e400780b90b4e1664335838088a30b4c8764419aace11b433544178b4e006c0fe81ac875b07f41c043ab852a23b21c0cced0462017a1b9c46b00090d1645f827504e622da192c3251c96083474c42f5851e0b2a150c8bb12f622f48bb88b88467089c89c41ad846606b402f422f861234fa0a9c4fd0aaa3fa442c8805109a3ec43f5836b0701017627e855500b904d630f921c823f1bac22b405f80be047c514405f80be04d41bd8a3a826b04d40a98a0b0316269402f835d0496499c51c8a3300ee289c9f88a251f1e0c24a698a3682a7017c57a805f06ba04d403b8a330322054c51d84510755054e1c2805e823f047c51d836500bd047e08f8a0b06f2017a08fc05f026a0dcc1b08a2705ea28a202fc2a102a60d1402f8a33023e26941d68a3929fa08bc50543ad8542054c1a2805f146601dc51393d1141605748ab8a312c8a1bb21a2c1351396054c02f8a3300ee289c51d85592462229c7ef8ce11349017e150811f00be28d40a981352c9643c47c992131462122c516866f0c8611e41de8ecb145e49744e383ad1cde28ea150c11f00be28d409a8a37054228cc3d990f1068a53cc2428a2c854328dc4d2815300ee289c3858507026a0c441508a0b082e4f441c58a391a0a574c5124417826a28ec2c289ca854304ec188870b0faa55647fa9193111a1fbc150411f82a604d40c8818b1466269403b8a0b26961f54aac8a27111a1fbc08f8a370e163c8c8c982a1a1422c2c87480650bf20a840e493e6823f04d40a989a5032228cc03b8a270316282c81f8a3b0736047cb2286ed29fa28e202fc153026a017c51c8417146601dc51384190316542c4d2441982a60ebc0a9813500be28e41a7806702a5105e09a83d183220f2e9ad83ae875b1ecc2158679113e28c20a9c153079628ca1c0c13b0e220c3448494ed05b9054e2bf8a29026a054c51d89a50a120efc426884f10a221243e28381146e541c18c8a0b069628e41d690e5144d0eb63f5856f026a039c47188df02763c8c38590a1161643a48c982d90b6e0134012833b067259e424e8555228a20fc515879908ea106451743819452269428483bf10a21f144268f1f02a628ec1c08a271fae13c4505438194520b446e08381144a0d2c51c86eb065a115a1c0c2912d260d543768a3886fb1b2c3b38ef682a7269409a8509077e21347d896630d0619ec517847b146904d60a98a3b07a228cc20b8a2b026a289c388850507020df409a8a2702a628ec1c0871107a228cc20b8a2b0a0a4cbc2698a3507a228cc1d68a3711c2156477d8a3889a704d4513815314760f44519841714561414665437d94621554997415387a228cc20b8a2b0a0a25b409a8a2702a628d46cf8a0b06e609bc49f83ad146e0f44514837d045f216c991415389a60eb451b815311ca2384adc868d1b0a28e4117951d0696047cac98a28826b135c1e88a3300ee28a41d68a3711ca23841a583471472289409a86eb238a3ef226bc41714560f445199381109a3ec451a929109ae282c1e88a3300ee28a41d68a3709e35a7c5c344d7882e28ac4b683d114665b0c9c0441792da105c4268f1f263a0eb451b851b07a2135c514841710b220144b68dcf02a60f7c2698579134a06744848a27028a2f5427c44d7875a28dc46884d3875a28dc38a8a3b0e32289c1e88a3309a628ac836938089a70eb451b871514761c645138153082e))) (q (ReplayFast.packedGroup 6 0x49d43c883c690ff0514a6044d189a2017a43cd3710de63c5a432c6e922164e1a00ac015155a219455c897f0a063a8450e834714965afc7a04865801e29c2281c34b156d005600a897e816b02d402f4015801e2ab455a848b14e22ae4540870908f22a6c2428941151d003e556801507a22ae400789b70aca244c01c839b1b3219745368ab50a061c249f08a1d031e416496d8a5f277e429c09d801f062246b2406c03900be1314406485f8f760e8a42dd2c709b23bf2425d6190041211e4f995a927022a945479587150121065528aa70bfa29f241fcc01040a08245ee48358aca1dda417c2bf0582131240ac82f102a08541028c5e905f20d410a820b105d20d64f6820519de0534664482f9c8205346b8481598c2082c64d480d81e61fe63fc8215042e342c68984af199d1fe66bd822119fd0e1e01c8386836b009c3fc81b481e318cc2564005800a03c2053c005014d134600284d08f2300143c847f7800a2102394c0050e511fd600295268fdf00146e247d5800a38823e5c00516951b2600286c88c23001430847b3800a529a3d5c005291501ae002806a8f3b0014a044799800a315a3c7c00522211e1600291648f0700144ed477d800a49ba307c0050c1d1de60028fc68ea7001470244c7800a131a325c0050c951d1e002913a8e730014596471d800a400237ec0051b791bb60028ddc8dbf001443246c7800a3eca362c00520f91b0e00290be8d7f00143a946bd800a43e234ac005253d180600286008ce70014a5c44b5800a12d2336c0052c79197600295f48caf00143bc4643800a3e62309c0050c2518f60028ee28c5700146e44621800a4f0a30cc005164d185e0028bda8c0b001480e45eb800a2f422efc00523a5172e00288468b63001440645af800a185a2d5c00521ed169e00290e28b43001493b459b800a431a2ccc00521b1161e0028fce8ae700147c44567800a411a2a0c0051fe1149600286c289e3001444344d7800a3baa269c0051dcd12b600285b08043001401044a58b3653fa22bc03905aa017a219c00509f250240ba8f02883f302c86d8bb2882f31bc20b8207083334644ab8d0e882f39a46b984af1cb50ee660083b79836081c5c143b58c8e3d8a1d6c005167219ac2d4862718ad0eae6d082091b550e2e01c91bc870f541402f43778ee20dce32e805e858f0b1c1a388e8868b4c3402f43038e42069c0d5838d028a0c0a197d08500bd0bd605d81ac858f0b1c47c4279835206942198cdf00bd08b6116827900bd0b1e01c805f069a23a215ec94911450a8638882c68497164c4ee4231800a06a494241fd807216220b1c2bd28b21b1c3bb4153800a01dc01c86eb065619cc7ca908f12a2171cb0e8dbd0c9e18b40a8928f1fda0bd20a7c00512261bac3b894892c3a2a9405c8aad0aaa2ae44db8503029e2ab403b952e829f001448986eb0ee25224b0e8aa5136e02e45568745157229c40a98a5f238a0d2402f865117b502f600289130dd61dc4a44961d154a140c05c8aad0aaa3fa44268fb12156429c52f40b9800a1dc4a4485650a3257fa00fc37702761c2c18890a711461fb416c827b25ba292c96c86cb023a007c53895390692017a00fd2d90d960ddc09d870b0622429c45187ed05b209ec96e8a4b06520b2a00dc13b06221e7200ac039002a017a007c00f149500561a88ab6801f00e41a6805e800b005405c8569000a02f44618911124a01dc47a90a7114e3f7c76f88c6800b001448a88fd002a02e42b4801f119a23644638901083e2442002c00508f6003c2d3801b0401003e007801b0172375c05d814f0cba08c20a7c00f0036375c05d814e82a300e40a7c88900bd02e6490834b11fa02e40a880390b4e16643389365122200541da87db082d02e60a88039002a003c00d814f0172592c4884151924201dc00f85070072017c2d3859911ea05440a78671120a4ab4428884922ea23b419488c706222b620a7c015000a169c2cc814e82a30014007801b26ca11bc05c414f8ace106205ec8d9002b005405e88fc81ef4fbc8b540bd829e560a00fc0f71239005601c85a70b32053c00a866b0072017c2d3801b03fa0c9200ac0390b32053c002800f0b4e007c00d80151bfe11b405e867115d60e020a7c15102c6053c07b800f003e006c00a8925123a4ee446e8911049601dc8e888f4849740ec45780f7123a23f41cf8fab0cea040c6b64151829e054471795b302c7053c0b180f3049624944888077294623d2125c1630072017c002800f0b4e007c00d8599002a063c23b8aeb08d619b4a824163829e03dc0028163122211e4457824b124a247447e89010e120d949bc88a310920d2402f88c701ee247440995bb20922452125c4710009058e0a7800f003e006c00a89252772155407b891d230623f20a7c0f7000a003c00f801b002a053c0b1891d2772244447e824b13e6216440282a108f611cc87288af120223d46d8965c854323f448a80f7123a0d8413683a30632231a125c1631222053c00f8015001e006c9dc89f3109a3c7c46e88fd1fae231a0fcc35d0f1e1c8456841638b321684002847701ee11c4310814f122a247447e89df24e1053e46a824b06ba4f4487d800f003e006c00a93b911ea2374b50891081ef058c01c80f726ca053c2d385990cda006c1d640f781ee11bc002416381ee0014237814f01ee) (q (ReplayFast.packedGroup 6 0x8141068c1093bb04b416649db8702237411649d58696260a4e8c063004127361a58a8493971b4458949c7938e2f7410b8be4938f084410e8c10938b0d2c55d49c1a612268a4d2c6cb148e290432a8a42843749ec722412984360854094421b8252086c6ca499599b2377c10c8db893232de48c68c2481e31794078498f862a0c4c4dc496d9e3e21343e9882d255a13348af462f8af618bc91a4911864e39ea43fce1d04863992436ce491d36093c71348478afa21fa179ca7714ea29a453782f314d518463588610907b2d74632454b8a821542221c57929990c2622190a281c7038c6d0430781de3332103c6751131046e28494c4821f39dc52840998d62482a015c10f0002121c0d282070c4e00ac2b5875908de1a5c93c85ef0be21dcc04c88af10da046c10786bf034a06fc25a883d0041083e1a68349147d081e0008e23094a043a04cc0d10131043e0dc810f03171f8ca63834f14e90496535826d1535043e482800081670c1c4d58a3f0612294a02bc05715610006243801f000211bc9a1402b8ba6080a000c4870316000453b846f003e09b49e64001800212140c580b314de00ac282848114cd00ae2ac875100563fa2059c34b0001015e1a58a6e805721347d893110f01000600084870316007c0158abf14ea19ec1368e9c805711bc34c4001890a043c1a4818b14de062c53b8757005600040c58487021e232c02b80b3047d015e51f801f08de015c0928a73270e43cc0978cd11ae6083c2408207108e1aaa087c001016a199c1c0402b831629dc3ab810f0cce02d4471802b0ee1043e0c5810f14e6121c23781258a0e29dc02b8a6b236e2294453882d1fbe3fa429184812486299a087c56b090e069437589110ee61d7419686170e8900ae2a5856b0ed61bdc22684811e59000624380e7084e25b433380b508de1dc400f869911c61d6c8f5875d0902215c1008f2d002e12ac37b828d2686345c7548d910002043c015829b024925b62b588e08317121c23786990316259e00f93431bc1217e543867914f5211e4388fb1108e29bc55996bb1531211e43d8fdf10e2209c4f98aab152e29f433c87138b06148c92145df8d5e39341df40f581ea0efa290c59d083a177a281c71d1a0502660568161013112961a4835114e9102626f8888857b1c4c38b81538b36053e2698776803f02f400789b7003e292c55c80770a41007e00f80bd001e2adc55c89b70a1201dc7c0401f817a003c4db850900ee297c09d8ab902a62ad4188801f25c502f65388ab9122602f44bf801524b2053c4db8509094a0af43cd8fe914be213c78284090a0612ac19086eb1eaa2a041a488e7038622ec0ed8a8e8813142415e879b14be1c64190814516522a941a58515156e18ac2b4840921cd0af62848b290aaa15642ab8aa5156e2a3c261811d0c56297c15e90a68c573804378851509460514a88800525fe18aa252cf5b1439053e55c80bd002a0dbc55a89b726f2229c7ef88a310921c24b0995bb156e0d243d786cb0aae1dc43338a8e817b02f40a78a4b062626da0a7c0bd029e2ad418c89b6829f02f4182834b029e2ada05ec0bd1572039c1b78847156a129442f484781ce3ba442f44a58ffa200c7d88fdf108e403c55b40bd955a2ae41a58ab7068e292c05e89b68407080c7a143ad84060eb2191c20309490b5610182d480bf0c8c02f496384064c92212c42500bd256e798805e814f029c02f443b8876017a08fc203023d0aa610182a885b7080c16d425b8406096a324c64900bd255eb19805e92a7281402f4951a642017a164c2c900bd0f0e1e1805e929f346c02f40398072017a4a4d53900bd2516a9f805e927f2d0402f4935a882017a498c20315a924be10189c49253500402f47ef8fde017a04ac203012900de10180368fab080c3ea492584062ce2364c6c900bd24861019372923b080ca42429784060a5a48ac203285924461018950921b080ca4e49059bee017a480c2031ed123f6101922691eb080c9f548ed84063fb2475c203224d23a610191da91cf4a9c02f48439086017a3c2c78500bd1e0e3c1805e8ef31de402f48e5840640923a9c75300bd238e8bf805e8a3f080c28f423f840608fa2dec2030b7923861018b748a6f080c29b47db84061f6a46fc20322f1237610192aa91b3080c8de48d7840646aa46ac2031fc523461018adc82b3080c0ac46c58d8a017a467c20322252336101921a9197080c89748c9a0d2017a336c66d00bd231e91d805e9187080c94d48c1840656aa45fcd2b00bd22f61019312917753ac02f48b99a52017a45bc203281d16261018588916b080c99c48b39cc2017a310c62100bd03fe07f805e915f080c98a489ba636017a44ac2031e4d21b6101886c9123080c799488784063c3a269c4d300bd194e329805e8ca3194402f42298452017a0ddc1bb00bd070e0e1805e838f080c0e342238446017a113c22700bd02de05b805e844b089402f40af815e017a0dcc1b900bd1936326805e8cbf197c02f466f840619ba338c2030ce1030610180c0846b08d402f46658cca017a331c66300bd06f60de805e838b071402f422b8456017a335c2030cd502ae055805e816302c402f4791a02e017a333c66700bd02f605e8ab50632039c3dd93aa817b146419680bc878f158428884c30dd24e1c6b388791faa1dc4023875d087e) (ReplayFast.packedGroup 6 0x290437694ca89ff0acc525810d934e02f4506810d13d629242418a428567098c16980bd141a0b1c34f82b30cea13fc524834b149e1594ad8848b0eea1b2c4d38a410c72189c2968a4d0ae60f1c2428691148e290c44c8a448a5b0c642fe94d12a2d13fe05e84ff109a3c7c5068fd7134d13fe9c095a91482120452142b384da02f413182d3141a48d45269549134d098e05e82b304c6292c5288a0d27c60dc497342b384c6292c528867b134e29440878a4f0ea202f4506837125161e02087ca4904c6292c52880bd141a0b1c1598a452d7a19e44b789a7021e29341e384850916291c27f8a4314820ef434c8ecc821f098c0878a4a8567098c52580bd141a29441598fc512dd148e16383c7017211c423589a4856711e4524426394a202f450682c702ba098c524929d16a215545278a471df629349e589a684c702f4506848310ca12245218a4108ee0acc52240bd8a46292435e8a4d0a0e532c1318a4b017a28f41cd87e314a2429c4518849292a1b2c29647e3817a1af452689d7147a1c2ca6585231492098c52582c721821804aec87b9a5de1b2c3b8834906e51af6a6585231492098c52580bd147a0b1c1cd8efb148e27cc4268fb1214e1af452845238a46098c2478a4a8d7b4864296c20f06ed148e4b7852d0d7a292413580bd147a0d9c1318a4b058e148c52894c706e618043b88a470d96486427e92931499148e35e852314911af605e8a3d06ce09ac35e452d92de09ac05e8a3d06ce14b452486bd84c6292c05e8a3d0912290449e89a68a5b14b4521896f04d602f451e95a910b2201448489a68a5b098c525848314920d5c52790c114a2148e05e8a3d0eae2fec4d34263817a28f44d3826314920bf62848fb7077d098e1318a4508f225bc05e8277134e28f42388a41167624f48d98a5106ba3e3c5264263934e02f451e82fd1486148c33e894b04c5148e4d3896f05fa290c296847d14810bf64d380bd147a0bf44b7894d14a2148c69d8a4e8a470b4c2b287750c7234da17ec67d134e02f451e94cb1d42098e2458a4d0a5229020c1c87110f6209c7ef85231861043e9ed8a50817b39dc131839b05fa06745288365021e292c13182fd12de09dc0c181450afa269c05e867b14821ee42c687b10e323b1461994cd1489098e1318a5121ca531a131c361028a060c0c380c5250e043c52582fd12de09dc857867b114a22a43f3880504c607249aa946e85fb043c5258183028a39dc528836505fa061c06a826d0cf61a6474242fd9cee29440878a4b030605140c68a49134e14243ab8365215e09b433d93db114e40845268fdf060a1c649c092ad13e60bf45208a4329c6291a087c6bd021d1c4e0dd80208d7b060c35e8a490912120c4328a4101ce269c1fb926d00de43ba35ec75706ca1af452289a70a1228ea35ec7130d7a2942389c2d30d1a479a35ec36f08f625bc95981838306290435e871308e62912389c38d14a21d5c1ae8183148202f452486831266290c23f86bd86ba0e340c18a41017a29245288757003e42bc33d88a71fbe1af452284692b52290a35ec93314861204200896e817b29441cd875708e229149c788a5105a122405e848b08fa25bc8868a4283070e34528839b0eae0d741f586bd0306291423c896f04d611dc05e87b9215e19ec28c8719114a408443b830516dd060e528875707363c749c78a43114a120c41680bd108a09b44b781831296293235ec38d14a21d5c1ae8a490d7a2914341938f114a229c4168fdf0e25148e29185828d7b0e6c52882c7270221347d89379215e293400f847b12de09ac1a491350fc60dcc18286bd0ee211b452386cb0992290a51dd18b271d28e67dc91c70d7d1d1e03c87470b9527c64f88a7a80a71584029462f8ec218ba51bc505211114862ca8520853b0a4414e4a359e3608b2488c60b122128ceb2993ec872f00e41cb40f1835203c2518c041239d273e4e782c6945f506c01c4a2da8ee00e2515d08f058d28a679e82c6944f06ac36084ac944b1d6490c92350e2a42923bec5790ef90a5e14b83728d93198c3644a078e3652824f6d579202120ce9a1801e89ff52fc916924704690fde2448865090620cc23b89ed136626bc46289ad136213fc1ed83f7137527be1b78efc93db11dc4198519091221944f689ef140e29ec1b792c70e225b4c52a4a0796764d7450349ef84d621924f6c86508ee12242418a8904d64d7453c483388ee20ca41bc889045520ce419848910ca20dc4d68af1137120de2448483106e2a4478e8a82906f3eec4324833891221942418a7b152e2a244d88a9d077a01bc18c8d8311464de2412c711061a2d32361c4830dd60554361967d04f113fe27f83bd0d8611dc3658655106e206c412950d136120964d88837104a20cc41383bd0ab610b407490cc90cb123c2448975115a120c4bb89ef12ca27b44c1886528ca1b0c4bd86eb077a25bc0978d8c93db123c4f64a0b95162a5c9208a7c940f5b4c52c44b7819e1a0c25b4a05952626ec54f8a85019e27aa4f7c48f13dd27c61de8a9693df120c4bb89810e1212244ba8477128225e24f6c48312ee1d44244847712ea43744bc49eba4065542361c5191faa1dc483c875b0d85266e361859b0ee908d6736823493172ba44cd80cf131527a62b08beb19d251547978e6d08490f061e08da093c70e6c25249df9802)))) (q (q (ReplayFast.packedGroup 6 0x6be0d78c00849b028c042803305760934601824f054b089419b8c00849f00cc051824d0bae01cc27584ed03c207545f788f5182617dc5c6824f18010936051823b1822277c110821916e508ee0dc8084835f0cdc60140a3810a00cc15d82a5049a300405181a5212e0cdc11d8b968147021401982bb049a30040d780a2849b0a9404281af0066175c03984eb09da08641268b7d171a08940f081d5055723d42fb424d849a0212152c085035e01cc27584e108220a9410c81bd16fa093610b81b8837b1adc6ec40a3866e2dda019c033037a0864600824d182d00ce0de807307d60aac20f8bb31816391401988110f4e16e4b3e80e700fa03f45aa80a3172516e62a384a30a7208a43bb85b918210aae0de8219054b3004126c085040a06e210cc0731e1906f60428219083e06f40d78b808433128c5368349037106f620f81af16ce12bc5bd408589c202148ae824d00760a9445e88b703ba06f440686ec837b264410c81bd16ce0aac5c042a5849a078425384a309da138415285d723290d4e0ee874a854b457401c824d03ba0a92126c353007209321a9c4e109d610442e6915d010a01cc25384a3076e187430f8c010e0237643fc835314d9093627084eb082217340d284a7094614e412695a30e021824268424da2ba0934152c6ed0f5a2eec1528c2a8f5b0a9c1588bb48c771eb40cb424d89c213ac208915d0a8e14e48aa877322aa531c2518b9914d908664c88bb70556313a0dec639043226445d982ab182d0216868807309d61384042803911861734208807d2cf9021626f804100e6069427584e1037a10442e681d70c3e230c04280fd01561672042c63b0946129c38080850a8e14e43bb824d0946313c5d08b0316b109362518c5b173216e20dec4df00e606942a3853903c2425c082940d180259f40de81dd03aa09342a2c7752b4509362a384a309d613b4277853909c21ddc04287490a8a2c3405e898f173609345f940858a8e14e43bb84a317663044b2c841f0109151611d8ba4810b305c1588b1c80e7021423e848107d61514275853909c2200c226880908220edc600862d145e01ca404c3b7180218345c64803810a1204223947313bd1f9e629821718351f8e5b98b6d04822d8a3e7c47d033916e63b38aa8810b00e423e8481033a2f52039c19d179606940f08bcd0b7201cc0429473212e30045e2823b171102165e584270a8a14e42268b69044a0214600407380e608223a0cbc9175a0ebe15286ec84132da410a8bc480e701cca398c01040a2f12039c07304120eba039c07328e636a45e743af83fe300211cc21513f507f66b2896e82a308e40fe815086531dac90f41c780720ca40e3423984720eba35ed4b113790ebe01c88cf075d08e601c82391ae90b8e3a084f905c6524a345c25921d110f68f28db8843b243421e4073979e08745df402987e6566c01480728b3b13bc27584a913a108261048bbe8b0b173c46645238aee128c2b0807680ff01fc01c41f38aca07ca061c0c30a460eba105cb330442082c728452381864d6a17dc039065223a2178c039058223a41f640c38e4e030c0c88483007259f414bc5891111030e0c88483007259f41c080c324f21ae2061c39b0322120c01c967d046a31743ed8a6d0b9a0e0413c858b145e148ca1787f926d257aa03fc07f26da33ca03fc2fb007101de44a88c1018657aa033c6ed007201dc03384830dda00e434580e72cfa0a5c11a883700fe1cd48a7407f8b0a0024008848900fd0a5e37682f10d16019c14b8039116e00242c2803b11d204bc07384832cfa0e9440a89a68b0b18b45164297807223a409780f31196039c241967d058e0e043fc85d7117a0024516858b0b4a148cada41958d7a3132033c585032a019c34580e70b3a0a5c41b459d8dda167401c458580ce1bb435e803885e34d843764211840a08446f5419580ce1bb401c86bd045904a60ac80092b31019e033868b01ce0654094426785e234020f9c8c10ee904a63768039025207fc04594770b2a230c37682f7007104a637680390d16099c0f98159001222dc09441f3807233541108db480ef540c34540678dda019c94b8a5114921bb4033807700721a2c4d38a3d0a121c441d4835d0b0a099c52781f30f36392c2a988e080ef1bb49548a0d00ee1bb47d184890d160324376803904ce269c5288a41070a1f3a03bc0770dd91f3e037838280ef01dc52447358d6e08d2345c68b0ddb02f451f468b92de573401c868b11b21af620483248d1700e46bb8107046916761a88a4e8a4716742914687989a230c444401b82760e8c94987fd0ffe200c3f588490f8a3f7c16c8735225216dc00d452da60e3eb2291c5a5133513fe34586870ae511464f38999159e202459142b3861a410a131c3731fb1098620a836d019e25b40b6955309b65582086c639113102f6086896f017a2834064826b06c2098c1a583491ef6293c1828261149a521c4d34261a0823c7c42687d30fce1f3c782815d01920b4c91b9033120a19d45238a4304c212744f9855b067e29242ba88b90a462912086c2b314960d8427f8a410a5a11440868a4488a302f4506839b08a229341cf82b3149611dc0cb452d817a28341598a4b019e11ec52244ff817a28341cd8451149a0acc52584892a0d114605e83610566292c1318a0d058e114452280cf09fe) (q (ReplayFast.packedGroup 6 0xa940e080c70346084c81990b5167e11f421f843708b2064c0d181c70e2a14642bd843305a630fc40792328427146410c82c102921c549c281c1038e031c1098b3f2ad2194c2cf86970f31084e0ee873d120a48dc36e84d3245a12542f784108413052428c8715270a070410c81c7018e128c253895523b216841288213058255dc10489050929084e4aa85190432071c8ec82510a8e3ddc38a93850be244c425184a902920a94063821305562cfc37581e92d460962155c6671aa1052628c8715270a08640e380c70af60eb43ac8f9321fa48dc37586dd119a135c22382510bde162441b8327047e001c00583b9061213e40b98148854b071c06387150a3200e430282a5270a0eb2152c039038e146449892670382086438a857b08ae0e044ef89db0bae0bc4b3e890d011a1d2c30585630a95070615283d103810a9628c80c7090a0a9459f82190af61584378848b055611e41698f2b13d20e0491a84250c663f020e0c519018e12141528b3f04321c540e0818d08f2068c29e92350ada092c38182bb05821d2c905832503710aee1268a348557041c0d141c188f20aec1ae82a5090a031c0e082aa857714640638485054a2cfc10c81c71eee17ac7c78761058228d2155c9b7135626bc4d189bb282226c20e0c2a50a321214063871509163f4c15581a30a7a48d433a82bb027237540e082cb2aa22a3c53c91a915110b2ea0b89f08577285c50a8a13143a288444f8a188557122c28c80c7090a0a9459f82190d961c542c58107046a0e0470c82ab05821d2c2fc94070576285c50a8a131dc2286215dc34b14090aae15282192aee0b4c5039234854b14642428219038e031c38a87590aca18143b790fd246e1b747509403119a13441288327071d096614c86ec849f105406791d6844320b422d4219a42239bcad881c7018e1c5428c857b04420cb40ef860b0c2a0c9c3cc824d0c2e129c7f5828705c6004c00b83e90d3611ac10c424d8c66189c116423b8af605dc51a92ff0b9a1e62110c61f1cdd086659f822c838f0b1c0d481a5018e14645d78279045a111c59f41c1a7ca4dbc06789f0818f031c0e081c7091e22b20e3c0c70a32289424789828383031c247814d86960d4401c8972818f031c1cd80e70a320704437814d298d07062418759117259f43ea40c7838e031c1a78066818f071c3b280c724ce21bc28c814d865a1662063c1c70eca039c2418519018e053401c81510656422c498967d20f628a42cc414d8a32053491a853d213905363448685029a1ad424185191cde070491c414d8d0a1a2424187150a321ac49c286711cde255c37086c4818f361435980e708ee08644c480e10e2a122428c8483029a3f4c063822128e635146638d4d085229a2110cd850d0a28d2063c21901ce064c6c286890912039c24184770e2a14642bd81a30a720e045a383e92daa031c27c421981ce120c10c41c781ce120c28c81c7058e289453a821980720544498967d0701071e244814d01ce14643618a750656273c2cc41c18582161c00c800d03520bd20a6c4830e2a15845f4964d1b0e0b1c30741338cba0cacac540858c661ae2039c5470a72175c2a24033829a00cc0ee81df22c204cc0394033837200cc02485d9029a071c0428765094648b4253870303be0774240916108fe10fc60d81c10dda1b5c6278b8116be310c07786a712fd07064bd8aa504ee29b20a6c14d0066101c20281ec826704cc019414d894600cc91681d703aa458421f814d00e600e20a6c4a3006648b40eb81d508fa12040ce84a3006648b423f843f009212a40968bc517922d3c5e68bad179e053435389b6810b00cc20280850382128c01985d9094e13b427082190e961bea10cc4a3006648b421f854720e5082601981c109523c2401988cb0072128c916847d090206743a041c18066128c91685d90a8e0b04ad1843f20e5021604281df006601242ec8085038e128c91681c103ba12048b087cf041107060198085094648b42a3879103ba00cc251922d08fe00cc251922d090210fc8b08c4718a6306c5b08b830d4e03bc4cf4085838213b42708749010a151c29c8777043230bc6238c5b0e560a9c0dc8b22843300cc251922d0902277ca398072810b00cc04281338b1204ca042c0850372191a0e0cbd9006506be4ef81b88267128c60089df07ae0eda042cc2f094600cc916854702661e4401c8085074229d2099c03311960b2c02480a3894612a409640858066021405188cb05220fac2518c17180e300c60886bb07ae0edc6008b8d0bb61834606872b0b6e180c43e86d88147300c1528c10810b30bc04280330c72128c916821908822dca042c5470a7218e43bb808501460b2ca6340a3894600cc02484a9037204ca042c0390a8e14e43bb803317b2305c27684e10e9230343958b3c8067021401981b880e708645be821716e500ce27684e1010a00cc0d784eb0822028c1db8c01008a01cc25481c1286a075411887e304320aac5c64219842a088460841af81460edc6008073037a1f9a051c033008a01cc0d284eb09c2028c4ef940d011603f4082859d03ae1042051c03309d6138405190bd0821028e03981a5226218740eb8dd9146230041028c1317de09645c94033810a00cc15d80a3047608640d7423b84761384275824d0822028c0398b73076e088460081bd1821) (ReplayFast.packedGroup 6 0xbc61ac8aba854b07ac2eb85970b2a0b1c37e41eb85e2054416385930b2e0a94330803903d6339a178c595012f00e404b8e6d00710b8e28885650aee1d6481a8f2b055223ac41b425194de094453842cb869229ca133c21d04cd0ae675e82b11b110aae61d8a5e854b192c0a8428d9d961a9c764425b98f60c1c6bc42138dc61bcc256417b857253a2012c02502f50796100869b264d047e1b0821281f7142480340f98e321454aba40d39ade35ca04cc0f9023e093406995c50131034e01c822b013203ec069411f865a047c126828d04b623f449288d5064618f488b81e700ea01e406a81be813303e4196824d0576026414681e520661bacb4f895b11cd0a36196861b0d125acc3c741e5865a52249c4409981f20aec19680b504f220dc21d8011001206fc0f3846f013106fe8a9838d028a13c207cc1b9065a047c0d281bf0c861292069c32d051a1c5402c857d01a60344996883901f206940df81b9005600842e5811f0952057c3c483dd08c503e619681e501f220da146c303064e0e348f781450b961ce49438747030e03549ce828d037e093431e429d82ba2842147c87f047a08dc71d4259931e29cc18b89aa84a3294c5398db314cd08ee1368ab68453019c525421d842a085c68a421990ca2612109c37b13e90836471866723d508262b285191c5202e436e84d0840718a43b141f384564ca411a4003800617720f5c4470cdd071e313856683830e1425b41af8d960dda0c8d1c509a502764b9809d14d1038638c85190e95031e2b3878c80ff01fc06382fb07d9031e22b807f02a2120c07080c70ba6052601c8151088e339a070c151090600e407095b10ac6163c27084e7088e05242e980390af601dc41b40e182a2120c03f85cf018e4d6c03f40c780725a641d28323040601aa03fc03900b2031c38d871f0e4203840a88447087e16240c8807f0b9e158c0d28891115e1f6c26b92492b6906460708039018e054423584830b12158c21f805908fa111c5a287210e3613b4933857b2b623c5c07981910ba6239420b93692bb5064601c936b053a0d4422840e183222d1406384e70e421c7c27984ed09ee499c01c80590af60384490967d123a2434241856308fa074401b8eed087214942eb81ea81c3016401c80c70e3606441c081f311a2148c070419188ae031c0c88563168a13b401c857b00ee0ea43c383811926276a0c8c0c700722d14b3e95b10e3601641d483812bd62364291885d03810386a1786fb2836175c0d640c7818e03840c8848502a21654517838681c303840638595145e165c01c80590af60ea4116838113be0e242eb88dd0bb2235c147967d2b623c5c0e0856305a6324a070c0390b12031c0a8847d0b8e174c0528836818f2d140d78483007259f4933847701c20164061898b0906054401c96830072330c10680c7197906be0d7856500b2500c0a8847d1586121488e80390b1243ec3ac92670af6071c10488dd111108264b1883f0439071e00892c122a607b20d7c0390af605245a283a90712115c0d792790f120e044ef89db2cfa158c64941af80b21e3448a853d0ebe0b4c1c089db2cfa235c14781af03834da492441af8a2211044ac41498cd6080c3b0878c818f00e493c891481770cb49444059838208640e380c70e2a1464152814919ba016429e8563246a02ec37086ef0b420aec16081a30e96482c1c087bd0f7634e460a834b276d068e4ea897281e307841a940bb82923374152818a80b3052402c82bb029201641168235011648d43b0820080b3146410c871500b21d2c1608d850432146438a80590e960b0407881a3054a070405d81af088502ee28c871500b21d2c10c82c10292031c0e08cdd01e202ec10483810bae15ec2b6870305a60eca104c7150e960b0470c94971f1d02ee10c85190e2a01643a582c10bae03c40d1814919ba0a940e081c7018e15ec05d83810c6615b434b87030bde140c0d7c2cb1f1d02ee10c82c1034607042bd84391f1e0b4c0d7855080b308642eb80f1034614640a48cdd054a07040e380c70e2a15ec34a82090c16187c3cc854104260e040208c930176125421c855102b605cc02c8229017a0d545428a9f14422cc44c1422993121eec69c40bb88d602ea109d20b08ba525a104c219038e175c370851903820a940a481a301e2082425686950bca08ec0c942098d2a18bc0d7c173032503c60a48cdd0432071c25389550412172465280f12b4606bc12642098292086438a85190e960824039c2c100e508264aa82bb0293084c1048519018e09440e08447092a2cfc3ac8149038e086436e8715270a13447c883e5078e509c20881a30af60aac85e84a90dd608a4152819321ca0a1c12c42ab992641c2109c5190e2a4e1410c81c7018e11ac59f86dd0d8d082628c8251018e08641048149042608ac171843708fa0aac39e832d0382031c17895ef21fe1a6c96081e885e3525c6c242e38c5a15ec59f8759263d0aae0a482130456082428c825103461c5415281c1038e031c2bd874b0bd60aac24a8437292e0b8c3d942ab838e146438a874b0af611f43098e1928da48d2109c2090a3209440d18715270a0a940e081c70af6084c3a585eb05561504171d2ff059705dc0c942ab84a2084c28c87150e96031c91a8f91222d0946063853d1fba48d2109c2190582052411282090a32))) (q (ReplayFast.packedGroup 6 0x7f600a8541150e016453f903314fa27cc4268f1f1fae26b2087c541021e284c13695491359043e2c38541021e29fc28389ad06320efc42c880503f9115e04a802b043107f62a0826d22cd043e2a08015150e56c42b29403031a11e487286cb216e18e453d8a551eea13ec26b870b21261cc200ac0390a821dec0fe858708ae29fc7c984f101ce123c00a8a8325da1d5c1b293791426228423c8a7b021e16e453e8349117629e49d987e9018a056c458818089e316642a084f112ea09dcb3589ac89e3161c22b8a7f0aca07f42a08a8108ee120c27845b98b0e07f422b921514fd16761a38228821f15041a3858708ae1dec08785408b33161c0fe845714fe3e4c541445788ae42c407a44578a8215fc22b8a831502150421985868b2b0d2c2a0459380720e422c3c9cd0a8116161d18b2f2041097637580b9945602e20fec54106ca1d5c0fe858715022194241847704ba29e20fec039135a065c0ce854114fe1614284834b06922a140fe8a550f36155c45d8a7883fb150422b8a8302aa2a0453f81fd08de29e485895a88b0f1504a8c8541135a161c5098fd70fae22a485745878b0e2a0c2a08757031a25d413b8ad714aa5afc4e645878a8259ac9ff8277142606344ba4585aa321502042c6eb010915b6375832d0171152e3a986670a8b168424a45418072299a29ec5950cc6071451a4457a76a29fa19fc61b065a0cf60dc81ee86030dbc135965e854b23fc5428a8715060d2422b425d90b629ea0feca7b15020a94426853d150e213c3f2834b150a480433a8759071a1c8454088ff028a29ec1a49519238a0c7c0dc824b0602309c1368361039207f43c2825d043229f419f833d0fd229e2152ca7f139a2a0415289f314fa23fc2be8a7b2d3e2a1c42f8757126629e431595188a7b3ec4b5d453980720672292c981279625920ccc03902ca06641b8877b072a3742291d623058e3bea281c34902a913c696d8f9b07ee125226bc26d1e21115609d8454896f00e453a44a7807229c2231c5870e89117601c80e7033a4dfa15cce3507e638ca153c2b9054e2c7a1f6c3ed1a820904718434d80ce0b1c22d834d08ad116e01c818a88af0dccb1c44518c9a01fa21cc77900fe1c7221bc1b91eb910ce1a4834702aa019a212c03914d1107e01c8306882f1dec20b803914de0c644da4417807229bc559872706de4de44548805074600e45578a6f082e00e4559870914de121c23d848d151a2a644a08a7e882f09b4556439580720e521f6ce8119420fcc73f43e99112162413343e5834a06a410c43d18af625543c68f370acd00763ac81ab001a00740d282c712321bac81a89dc871f00e41c743cb89920ac48bb43b99aee0b5210ec7450e961c5c2c34151843a340201cc15100720ede19288d104cd054601c8589007222242238150876715ac2cd83ad0dca1dca1d6c59b09ae41ca1d4ca730bfa299a1d2c837088e08b210ccc4d04310c8e191896086d7260455e8a8314c22cec4dc432b90ce29b210cc6670459081e39e8770840b0c341b5910682673a541028e5e81873a3c1028e5a801f120c061821908ee003c2448cdd12ea18e44bb88ad12f218043d5820712f5030e0618133001f120c1d283a90072003c0a889771302260c244832b241e1bc43778645079e4f1c76543a9843201644c04219843225ca1d2c9d5018625ca099c00f026626021cdc235045a0aec045953c871718942df886b24490e2613587b0870f17c47ce8f1303590e161f5885686b317245134353820a4e4c11a42e3a80616241714323890a15947ea848f0b0a500a0a6c1070b1d00c60a689830eb225f44b28347017a40d44bd80312a2a25aa018c759073606741a380bd206a25ec24e897d0692238c4bb855712ca35a44b8835f006205544a3897e806325941cd819d1ad225c418680bd12fa14242b789810e163fa400d884d10a206e43f5883b10921f143dd8da121d2178c7a78f23228a1a7c018431792fe2754432898500b2120c4bb8965061a0b44456839b0cae1224300946506624f1c7584309827609b4484836720fd0c1e1a386ec855315a490f8cfd16ca0aa45b542fb8cb60dcc246967c842308446f942f59aa632046d7428f851e21b2178c3f31cbd034e0698c4085b748a49c042a5ab7e2a0a13ac6b9003e082e0f58ed11d9e1a8c74a402d805a20f20fed2550b4243fa0f5d5dd1d321a843538e9c831f26fcae083a282930c9c0708e170411038619380e081e70c9c04b4085801e083a03fc0850701003e1e5800f007201fc1c58686812f38a42b9407f829200e41e882352cfa158c16d800b001208b44e3818f0aee240404b86351c85003e01c81eb11d204bc03f857f05ea003c15281eb0bae174c2e6803911d2164c1e8820b01e659f41f681fc8417082c03f857f05ea003c15281eb0bae174c3b885cd007223a42ca859307a211ac23e8693193a267401c827501e60bc452686d1162a282459242f19406048c6ac420b80fe15fc17a800f054a07ac2eb85d30ee2173401c88cb11d216542c983d1031e03cc178967d08d611f4349803704150bc601c81eb11d203cc2eb85d311961fe2105cc9d133a31f41058a030dae1b545a1420b939611420fec771041607f459189971f1a2c5a0fec1fd2ae5082e3b882f10daa082c7b38c9c85eb0a940f585d70ba61dc406180670072) (q (ReplayFast.packedGroup 6 0x540e18705104e21349c1805680c7129c91181c2806f1c2c2c3401d807202743ac80151eca00745198569206a018c376888f068e00e452984a714e609f42fe8ea6803b00e404e80370eb21d942bd810d021e0074253897304de04cc2128905012a4ff2099c4270935043601c87591eca027401b80150e4e043409985fd10822ab40af8a8f270213248bb884d0d960d2418e811d0fd6252413d854082bf1d6483983490ccd04ce3938063002a142c1a4890528ca3b24a728bf1111a3f7c0998a8d2bb2160a099c3bd27022a8a086c09d0e4e018c3ac857b002a129c2fe810d20e6199c04a8132821b0054a3284251d92034e1de8a6c80c71d6470b94b6803b00e43ac8f65013a00dc3b2810f14e600742538715246a3ddc03184910d1e1a442b984c7021a1b2413d815f044a05ec04c86ed200643cc069415f80721d643b2810f006e29cc91a809d00c61244347801d0d22131c253810d0e2a15cc36489d31eca057c34d801701320a1a0afc0d5070e08ac05884b5020e0602086c93104d24ff2031c0390eb215ec22b8904806f00e402c810d14e6337404e85650eb215ec01b818d08f20c8c2428d211f0a258432884e109ca13a42d186971f7217c4318855102be05f451c80630f0500de0868059055656c466e85cf013a159456187590af600541e582e3092a241432780950ace0c5c88e8701075a17c4444803708150f2e01c88f885c700e44b995b119ba173c2b2875905c6162418b85a112c2452c0b983d0862f1b9445a840904310b8e53695b119ba173c48287530b421b9401c89ab14d229c47cf8a3e855756c466e85cf0aca02743ac90351f36359c163818d05c6152a086d5b119ba173c3658565013a1d6400a82a5021a0aac1718f9b1ace24143a9818d0a890aae01c90e5013a016415293b10aca2b0c1e58307093a56c466e8759013a01641528565158643942bd80150a163dd436585270bfa0aac4db870b292a04ec441888d103e1f2454d845508f20c5a293cc471d6a4ca415b83379cbe0cdc75343cb802a2a9452d884113663124622892710260f6c5a4897a821b0b1c48983e5120640d4895890a813b1d6400a810d091e22e41a4803919ba18e4ad886cb0eb222e40d790c1013a29b48be8a68821b00e43b2810d021e29ccb11834c821b04340d7c759206a0b1c300410d8b2a439486080152bb206bc0868a6d14b60d24385830f125a0dda0d7c59521ca43042128a5706921c2c1878526821b04341a481af0991043601c810d07961bb2086c03911f2166433a86890d0a1a3433981c3021a1dc22ccc03911f21eac7f787708b2b00e400a90e514ba29bc385890f0c024304546850b061e2a8c1a380bd25a60d241b983770d961b9432a92551e0a221439985f90d71161e18790268ab70c6467a45419eea26dc67a8a5e838700e4535414b80de17f413786ad10f621d43e4881d1092463c6df8a6d0ac2052a07bc1c3046900ae01c85590b06214c43b86750a0a03dc5e386ab084a18e405a802b046913ee1c088370ba619a21c3c0d50156108c78143639fe60e1a152c34b021f005408782a515762abc8728cdd14c218e44dc836313020634242847912c23e6c5488a9d0cea22645534363ab621b2c22a87c30692381c78289050dee2a4432a8aa6854b005402c8ab12d3e0d8452e82a512fa09ac49e89b4854b48dc04c841e821f043c55d801521ca0d841528759123243043008a91154e132436587710b4e51a2152ca61002a2ad4136913505030c344dc410f8072005438a82a5021e247c4dd8a6306c205141c684fb04764e0489a8859060a0c4c3db91ef181e1bb41a481cb03720a041b18837013658dc310898286c71fd400481e4821f00e400a850514665a7c91b810f14b626a452f93b10cea15541368da3226a17e418291f116350a9601c835f05a2005428282a506c6140c182830d016626dc3758f9504da1d1431c85f90bbd140e01c92370eb20d7c1a386ed0dd61dcc2a98fe910b220141d180990f750d8e11d89bb061a44d2152c35f021e26ec186813b13760d3438a80150a0a15fc7a2803101ea44d442882650f8a24fc243861b065a0f740ab83cf2a9d043e281834c802b150400a8595021e1c9c1a582a4821f2a0c2a089cd0a82165447f85990c0229f41b18a1321ca2954187870b218229e42ad810f068e08a432b87b914fd149e5ef837689f70d341c683210b550d8e0878a810b32150427d8a7f0b0e0d8c4ba89ad0a4e53f4ac78a7b150a56e454145878b0e150427d8a7f0b32430423d8a7b04c229e227dc03902ca1664087854111fe426c4d68a7d069658d427d4599802a2a1a2cac10f150113ee114865715090ace1598ede89e31b2c41a41fd86c6046a087c10f12ea13c453f854109f629541b392af150607f44e644fb89f6284c2788a7f021e25d400a8541150e0e342c390fd150626b418c816986c205a227dc10f12ea13c453f854109f62a0c0fe8a85282a213478f80c906da55444d644fb89e2043c4ba8d5d14fd13c62788541002a2a1c02c8a83021e25d413b93d5019229542ca8a850eb21594a0193d30c7219d49b194c889e3284c2a08015150e0164541810f12ea09dc1b08595150a56c487286cb14aa4a4c28789ac821f161c0878a8303fb150400a8a8703fa284cb4f8a5500b229fc8198a7d13e621644028ac11359) (ReplayFast.packedGroup 6 0x4ce0be816d154e04cc0d789c482672abc0be8abd03324a740528a9d0aae04ca0b6caaf13e6213478f920901922604052847b153904ce2378a90814b05f42278133014a2abc0b68ab5033a07c20b6c36d019e19f4a96816d05ae554c26d85312ac106760be80a5155e04cc1308a9121822712052c17d0266029455a8489090600548f08a90814b04cc0528a9108fa0672052c21f130204cc0529480843f04cc245819c83e30bb455e81c1838214cc0f84133889e287c09982ed0cfa006c55a8489155e05f4099867d156a287c22782ed003619d42468981019a0d0c4e2817d04d6452c872835d14c20a041d14133943e087c09982a5156904ce1108aaf050e1204548817d06c209b4ad481332b4e216435688050bf20e8c703830500fa0cf2143c17d0d3e0944557844f1302125c2b584012b4e0a1c55e42a584422abc246847f13022a44066904c850f135c31c9402850719cc1bb427d86c205f2128cabb069605f2110caaf02fa005401b8505157a0dbc110422b8a0a088651d94d5077d087e10f8221130203348b1904f002a11f4548421f943e08ac24480950906087c00a422b905a2294413887102fa287c55a8221130208ac23e8015006e0f6c55e89ef09ae27243a7863920e62aea115c981156a2a440be80cd26fa2aec41688a5104e21c426b863919ba54c2110c17d143e122c2428015006e087e5488f1d157907c606781c111a62f0429787d309b208820f3c0cf12da48220cec1fb0029062e244801a82fb00e4539417ba5c236e2099d3c51c9a56a2096c6390701043e01c839e814b20c43eb9040803b06e40c5401b8072005400e801b00b200dc04a8a7114ea29cc4d580a514d619f49d4852914d2119452940a5807200dc00d8479014a11ac53440a5807200dc04a8a71002a25cc3dd89ab003a29d400d805914e617f431f94f30d5e29b41bf8874812b00e400d8477090600dc02c801514e629a4535809514a6123c4b989ab00de464c3e08827276e433201bc34b006e0a9400d801d002a298c4dd80a51c7e260a052c0a5156e0d8440940a588ee480454f8675071226ea01bc01d06960294152835f002a006c01b8ab7021e260c40989ba821f00542fe8aa9093a11e454f857107b6249c4dd4037803a0d2c1af801b002a00dc086c48f001d02961a5801d003600547cd835f031a260c01bcae31375006e01c801d00361bb401b806d869e12da01bc039060e006e01c809d0056007400a84a500ae06e42b78505014a22fc036835d0c92254c1e9810d02f200dc152834b1eea298c4dd8a9327021c2c09d801b0aae21344288e2b0b021fac42487c507e643a48a28241173d00de01c802b013a007425280a500da0d740dc88bf00ae005425b8a53135610942ac8ce1109a213c42887eb1e0a21243e2810f006e1c5419683dd03b629b2087d0e9214227948c9410d8072007404e802b094a02940dc88bf00ae005423d810d065a00dc08784b7084a070c0969383082a19d49bb410f8a0a15bc1a5810f14c626ec5498a9f06760ce4385813b082a155c1ed8bd30a6904b601c856f002a12dc52989ab084a070c9c183db109a20ec4138c191c3e3152087c34b14c626ec549855b20ee4ab2086c039003a027401584a5014a254c0dc88bf021e04342588950821f0aec35882fe821b02748e393ad025a3dcc01b8063196a39f2036c039003a12940dc802b014a22fc437809d002a043423d8037007201b402b8505021e0d2c53189bb15260be4956406d8072015c282856f05220c14087834b14c626ec5498a9f0e1604ec95685571cae0f6c2c0884d10a2027c41d806d0f8a17ec24e849f09421b6c6e0410f896e10940e1938307b62134413915f1b6e4462052c039003a015c437809d00560054052810d006e043c01c805706962754531912d1375043e529810f12e5043619685aa814b00e40868973003a12940dc802b026600dc30d832d033a02944a88ce2826700e400e8057002a0274529810fa25a26aa086c03906ba005400e8057013a0a941a58a632cba260a031c0391eea018a04ec02b012b007401c838d06060514252818b063e309c0dc893f05060b24256403780720a94539402b8072007400a802b054a0d2c02b8ab70bfa00dc53192010cea4e04429887704761ab2031ca53062226aa015c039012a007425b84a7002a0d4402b818b0a0a1564894885310ee00ac3dd810d013a059c0318305065a094204ec0390cea0264aa38a7280c700e400a84a7003a015c25b85052252213c44b85590eaa0d440c5809500561eec08687690d9606e4429887702ce4dac2cf85a5285228d42fc962508de018a015c039003a062c25b8351002a025402b81b9094e1414894885310ee213c44b85590eaa02744b9802b02ce043435787690bf20ea4365832d03e1043631c863f126a02d4212409d8072005400e84b7012a015c25385052252214c43b884d104e21bc0c5835101ce224c0e1810d20aa027424d410d807219d4347869120ae1ab453985f9065a118a04ec039002a007425b85052252213441388930386214486184e509e60f641f3809d07f217e41d4832d043e1d2437085a1065a106c0dc816728ea079a04ec03900de26aa04ac039094e025406a897304de007402b8039003a12dc06a8973018a00549c188590f6e54d44d540958072031400e84b7094e))))) (q (q (q (ReplayFast.packedGroup 6 0x17f4029443389d600cc806441b92560052208cc771a8a0fcc6a442b98572326210dc21b2bd100e633785370b3600e2205c411002902e61dc8f0d0649021604280b8881315ac4438776880311fc00a43ff8582577a1fccca119ee03a46994135a6923e5c09a43ed846a173c1cf43dd846a3c6441b410b821614ac0074217842e322a1e9c48d00290f468e3884a875f151c1d343a983720ac21cfc235287a20da1c9c47100290b5e254879c850f0b1c19093c081eb0cb4ab240bda0863b7a018c3df0029003e14382d7130a0d94018800f07060d2c1a38983017a0e4cb5f80530e12259418c80f4872700c416b8965130a25c4186871106ca003c07a838285af22b4018800f07060164029834b06920d1c4c18905017a071cad88cdd0eb225dc81a86f50dca0d7436586390ea625ec2d0850105ae25e49ee937b12d64a4c87289708723016402941a38e5a18e427840318062068a07ac69f050e261416b86f880630a1c20f8391006225f407a897b130a0e4c6f692b507050e4e018828712fa03d44bd8555130a460c029439180620a1c4bb897d01ea25ec27e8555130a1d5c1b289f30f36416c426885112e2014c7d890c30dd61e043bf84d90722005451b85f928610e46190871900623ed497a40f581ea0b240188287130a0d944be856912ca14241c889770aae1e6c82d897100a6051438c951121ce4e1c1ff8d02872300c4143896501ea0b244c2875706ca22b41c8884d1f62467485380530c5625c21c8cedf12f903d60188287130a25f44b5929d1b022d6c2ab884d12f625dc292894301e900c601882868713145c00a438799ba18e4ad886cb1e2a0e8c38388011ce644721c1c02512fd057e0af801a86ff1b2c08e827b12910dde196805282bf1234012c4a705522ab41b5801f06ee43f455a850702be2a3c2ab875912263fa44268f1f104e0094abf867506fe28747d0834709b608a488c91c5153616841a4853c86ff007c1b590e5004b0aa40af8a8f155a155c1b5801f06ee43f455a85071fd221443e28849109a1fac25380e714be0da41af949517e228742db801b07d626dc8029193004a43a21bbc4a706ba057c54782a9155a155c1b5801f01ce0ddc50e801b071a0fac52f89b702760c342848fe90a0621344288ab50fd621243e290e921422fdc7b594950b6e00921bbc35d02be2a3c1548aad0aae057480989b686db18e483342a9894e007c2458015055228740af8a8f02ba4a0423c8a9a838f3374ad885cf2072071c8a5436b956e0d2c253415f894e007c1a5815f156d0aa6245801a807300e4154411f8072047a14ec0390539096601c8258868700e431d433b80724eda19cc0390dd90bce01c82f2866300e44e0420f8072083a092c03902490c8e01c941c80af00e402b40b3807202ca0fcc03903f10c7601c8728862f00e480c4307807247f2181c03921e50bfe01c950685f300e44ec42ed80724bda171c03927610b5e01c87ba84ff00e413f42cf80721fc2165c0390b890b2601c8b64832f00e40cb41938072064a0cdc03903350ac601c8330855700e457042a5807229ba149c03914a50a1e01c8972850300e447d427d807223da131c039161d096e01c8a1084af00e4572425180720e4a03bc4a900ee088a11cc0392621007601c801c844300e44d5421f8b120dca10ec7090da215743a88f4b2395068e01c81a283e300e42524155847255ca03fc4a300663cb2039c03903e20dcc3b886e902aa04bc373834d00ce0b1c07f861b04c610e403f84ff046a131c2f7821f0e7e0c9c0ee807309f2088410e8f930aca003c84e81770866171412b825a844311fc91695e2843f0dcc11a8155058e1dc413184ff0c361b9c21c86e904123ed410ec4931e5a08320f8c37302aa08d40f881dd021201120f8c373070212343b886e9090e51940aa847b069a186c131807f272233c4193803907020054996825707220fb2069c42501a600520d7c03914ed066669696510d42394a022c0391b9601146d082a30dd9011601c83af00720b1c6af8c3f1846011401081151b860a4c376417d83720c7c1674173a8be0dda08dc88904ce220467340a5865a0872029c0a5153a046c23b805281931c840a290e080a7046c0528a9d04fa11ac0528a9d023611c40be80a5153a046c4dc8ab504da06644c080c9143e15e400a801b00de2af41b5867b028a06bc0298cab16c232cc2c6858b02e6466caaf405382fa029454e811b13722ad4136819913022a440648a1f00362af40f8867b002a09b46978053023a1c1cad088a3114a46843da8877232e58da0f8c17d156a2a4400a826d154e261c8fb41af952226e408d8f9b28ce2a9c4c3933c81930db4064838308e201bc00a419982360294265413389660ac432a411b955e09440998a1f02fa0d8408d89b8826704cc55a8aaf014a2a740cc8abd215e229c7ef95a927022a440cec4690029066601c817d155e04cc55a8e070596029454e801b0eb20664429887708d22a440ce920114c2251c4dc419d82662ad40528a9d02fa09b448c86750d221a3c355867322990666ad488e3152104ce5578199154e04cc50f80a5153a05b455e89f310a2430c4268fb102fa0dbc34f80a5153a246c48b9663097e19fc34084d90e1a11cc23680151522132451b85b70bfd066601c817d0596381c1a58abb0dee0dda0b6c4730035) (q (ReplayFast.packedGroup 6 0x21401c86f703da07342f985f105f244740438373283e007a043d11d04e9021600086e9057a1d2203bc3810462042a01ec57b0e3e13e201cc001007200f49c983c300720d4a020c2e5295900e6203968680674b5c40b4001800202144974001800200cca3983e8806722240008325088e59f2000c001020e0a5c1338325010a02e40568094800300cca828033021e000478682f6800300cc08780ad041e0b5401c84850902121c000804108121bac16088af0662085c17a40418066541201cc033041e043c05685e10d7e541416a82c9010a01da019c10f020a043c01c80d3006500e61f285bc8067043c2238033021e030402083aa8067313408780ad006614dc0448087011a021426f85d30592553447a859b1e6e33f40a684328067043c0199207013a0052019c10f006611241eb80430ba216f40608233011a022424680388067043c06980bf00661d743ad8c4d034a16ba019c0bf0b8e043c04283ab034a137c019860d076502fe042810f23e64c3c07e8447091a14dc0ff80bf00660eaa05fc54f0eb2166c0c085d3042100ce01980be821f043c4ca415180e6014a087c5892cfd03d621f952281a7022c0ac40c39d9e00ae65883f31d9500060158000817f010426f82c90a3d02662778548812b221c3ba4085810a025404d8266812b021404d856b0eda026404a8ce703c222240ee8dd9241e05540294099810a026c2b4856b245a339a04ac0850136339c0428215013615ac7478095037a222204ac085042a026c2b2856b1112329c74a8dd907e60054246845d001d021604a8099010a15acb3e85690a7e041c08280fd030202fc3b681ff07ae0514149822111da59f40618c4d032a034c751930f00a629b40ef8311277902fe2b582f71e1a5412042c56b013259f404a80bf020e04142b580851e1a0ee2042c56b0ad2491cb3e80c3032a09fc0878053065a23b40428dcb29f6323a05fc099017e15a42b580432a2502fe04c856b2cfa02542b2856907720104786823f064a11d431c876d020e3a8c029810f04ae286450a8c35055502660a880990aca15a42b5876d1112339c0de922d1bb234446878073091a014c00a957307e60774634409996e2003a04ac56b012a003cb3e82711a01025604a80990ad60ee405f8f0d0eda0c9205fc5690ad60ee43b8922d05f6005408380bf013b1adc2274095813209e404a80f50eda099a04ac5650aa615a404c807300a64c0c04e8fe9109a209c2b2807300a615a42b58553091a11ec00a815f012a2aac5058683152d057e54a91c3151102568bb84c9023a1b2c04a409d813215940398053013a286c0878265020611ec5698cbe81eb1dc435987aa813b159403980530d3e105c0af8ab281330094139817a812b15a42b58ce7245a1062042c221010a01cc4db856b135e130c4d989b513e6214c43b94b30cea48dc57b404f82ca06ca01bc4b70392080c5318099144200dc55f809509122ac44dd804f15261874ad4813b061a155c2c0806510a214241af834706920ce40dc809d01ea1c2c029404f839200dc55f8099144211fc04a4037839200dc25b804f15623e6c1fb404f8ef6080c0274099840602641018a63039200dc1038ab100b211dc2448053153e0054a6e810f001d081e0b2820314c6072425b891f06d2014c102c31d0699080e22d8037096e0c7ca2541c9806e12dc11d8db8813353bc55f4037896e26ec04c8a6306ce00dc55881970a72013c0af826d0565013e4dd8509096e298c1b38abf166e1c44132823b009e014c30d809d11462144296409d82760c343e287ed02ae370416c82dd00ca0a6c0e488430671013e28483671dd2462c02740378132298c4dd84b7006e2afc101826b10ca08ea01bc4b7006e09ac086823a806f0264531805900a61c2c4dd850f013a12dc1b3813b061a00dc55b83092c0e352c78a827b0ffe0ce436587c5291e252201bc037091e064a01bc4b7091200da101c4b7157e081455b84770906219454f82a1152502761a484b68133081c0cb8539013226ec558809d096e2afc1018487152642cc23d8a9e84072afc55b823b1f51027625b8abf06ca15f428486752cc6229c7ef89f31fd20d2455485530aae128c5498001016a093445f8a3503e61e5c1014099840e065c29c8ab1137612dc04e838d08ea2a7c04c8ab706921fbca63409986c209b433e80bd2b4e0c6418984d70d5a014c19c86390bf202644054207896e087c02c805313760c641b082071442542418f94c6843f087c55b89bb096e2afc3ab83650476081c9ed867b215e28840299021114a063438c830510ee003c28c8b6e843f12dc23b8483153e2a4c10f8abf09121d5c1b290d70029087e0c58a21040f05940c98197137612dc7eb87d71152081c10f848f0551087e0ae9052840f0c6402980592daa4ebc00f40cb82720bfc0078f4501960c640e141299972090466d407380e6087c37580670dd2003c29c812f1abe36e4135830280e704a4238820708ae01cc10f86e9091a041c0828015248a113a238c45700e6087c3748471091a0054922861b020e04142274471843e1bac29c804488af04a410f86eb0772237c1334129843e1bac1b98457077204a4444445786e6115c6bb421f8ee20dcc1dc84571112087c3b84457ac46137a108c1b3072a084222ac1a503520d1215dc2bb0d71113e96a8c8e8873) (ReplayFast.packedGroup 6 0x1d74323856b111e005c200819d0d82081c16380ef02321c64263811f2381046610b85430082081c10f856b0e024c5c2e48725041503be10f82070ad6085c2a186470082005c200801f033a003c1848119021e05340c993171bb61c940f54017843e005c18481190ad6081c00082c7042e151c3ae81632b923c9408b833906be09ec26080b501de01cc4d0830a81df007c0f6919b01de15cc1ac85d700a617f46c782ad1c210d7e103821706123c9408b95c9002e1b0416385d504fe001439191c10bde082a00bc3090232005a138ca991dbe26c20fccc31003d005e1af84e309c21b0410f81f91e4a004c00b800b06ce175c13843678672081c0008701097209ec05a80e703260d4c647435f840e000439d86e90dce3c94009800b037a09ec05a80e7069b064c22742718402086208cc2070ee2120c00f8039055615dc2b58207058e0d3428882710de6058c79283cd17d6004c08c8117086a487c19c8053000a17f40738caf06a701bc1a38220869b15ac1a689a1011e223a1a6c5770ad60c2c20e875d07690c2e360830b04310d167c89374835b42d48bd81ac81ef02c407b43438cf2024a198c477003d006637b8232801b00640068bb904f1062e0c5801e865f10fc9fc420b84161ae400f432986ae0a92192c34b08490a7e2e385c9053d05460a8801e856b022c5dc429f9bbe1d9c6f14115822a0ad48c841e5853e007a096c1450e420e340b38187031219d40c9810702c21aac0f2812c810f589cab18086863b1f2440e95c2862321e404a430d8906007a184c2070ee10c0e0af938685ff0af400f40d181a20f42086c10d003d063e0c783a3099e227217cc10f014e42b2012c14702be130200fc01f094e0e0c17c8aad004a26dc0c98d6914be0bee186835f04d602f217cc9b7003e0164029850f094e0e0c012826b06c20dac87295b12546297a17bc06508150096253802505eb0d2c01b40e781ce59ea174c0e727750b96073946a83db039c0f642cf81ce125a06fc0e701bd066e073819a8327039c29c415981ce064a007c159001d05560aa800e857b0f4c007407d80fa003a05ac0b5001d0ace243800e8557121400742a988de003a14fc47b001d0a5e23c800e81fb03f400741038206003a083c107001d0406080800e821304240074105820a003a03cc079001d06360c6800e80eb01d400740d581aa003a068c0d1001d02ae055800e816302c4007422b8abe47e20dfc6830455069e0d381be84130004104428380020a0a0b9c00102e5046e000811a850f0004336428580021b220c8c001032109fe1f283ac84f715aca2b41f98b5214820d9c1f9036509d6000875284e7000422a406d868e01b2047c001011d0836000820c84e33bec1e342678002226a132c001118d095e0008344847f0004269423b8e320a1a119c2030ee1087e000832e842f081c83941f1800207c210ac0010cdd017e000805e81ff000407f421180021942103c0010ccd080e000837283ff000433141ed87d612620e4c3eb0a3907061f583ce837b0fac1ea4015879200520d1c47300290656202801482f7101c00a415f878a00520acc4810029055623a801482a70ff400a41518c3a005203ec07d002901ee03d8014829f183400a414d881a00520a4c4030029051e289801482830f8c00a411f87c20052087c51b002903e600088e681df0f943be40ed800224a2075cc3d22a1034e00084d08193258c21d40c19612142409d830d0f4100962538a1d000203043b88667122600941c1801f2b621d4c0cd83b107e1030600f86cb068e08a437286f50dd603045568025122615940008905017e1684167849481831d6481a8001120a014caec85071fd2213c4288f051092525452f93d30cea03042d081ab034a257c18f8f0a818315fc1c180e715dd02fe00087532805006e064801a81771c841c687930d221a3c00d84750002471433984d3218a14e48fa40b9803635a423a8538815b1c640a2801b071a0f7c28d90e108d211d48e080992152479a053c61f0029027600a848b001d024e38483db0bfa142c415920522e621243a781a2811f0524b5f82c6811b122400a408782a200da042c74f0ea200dc00088b880ff006c38a834d0a3602ea03bc68303810126a79912b2c1200da020c001120900e623e8014806700e400081a50092176403f922d1e5e386c2898085060a077c0e980410a461ba481984c3078e0af407c811d2c56358404383e10bee00cc9968223044a042c3bb91c1026e5624007819b02ee02341fc807701da03bc660408d823e03ec8ff407798c603ac639403383a60ffc0ef86e901f2144c03b803321e9021e000815280ef00045ab839717ea302411b8bfc8083021c020857d032e2f5a020c08500020ea491685d9034a029c91680490bb2386c0468817010a077c797851300fe069401c83e123d2211ca6080410686186417481470282027408580770126023c194409d8002088c14f40958002029a046d22d0092176470d808507fe3cbc289807f034a00043a68c23187e00cca60859b050a053a043c08500020ea49168f2f0a2601242ec8e1b00fe0694053858f108e0d0a042c0850bb23cbc91681a5000218340534085a45a01242ec8e1b034a00e400080a7010a1dcc2a181b9245a3cbc289807f03da00cc2fa40859e5e176491681a50002029c0248e1b0a26))) (q (ReplayFast.packedGroup 6 0xdc06f80e32706214c43b86a90cfa0492071c26d0549037e01b86af10f63f7c9c18056815302a405a823503720acc15480a9016a0e04905823501be004c8f5800f000a038c22c823506720e0490581df246a0a9c419906b05163aea071c0370672173402993750da63e440ef80f481bf037c071845a81eb27844198ed881c702a40dc80a9016a08d206fc0a9002602d41328005058a08d2054c5f90566007c00782ab000200dc13486410d5e21ec7ef93830651028e12d81fb038502462f29116811b00044f14089884a070cb0b81ae80cf26bc4d889bd019a0dbc9d940438cfa070a009c1f9000e023400f809d04de0e4c01c819502f6052401981e90346010c00984ed0946002c87f911d03d5010e2e88577073e010c1eb8bb90112158479c4013800e15dc01981f902f606540f4814903de054c175808d003e027413783930eca004cad888330d323a446fc8e9b0b760abc3ee93970b263a12009c1f9000e02740d182110aca0e4c01c857700661dac0f98043177202249794007800e004c0d1405b867e019a009c01307ae07e40bd845d000d011e3138420802707e400a84a3002610fc003819502a605ec0a48033008e15e40f481ef1caa2ee41758011084651d2023c1f9000e05ec01989510225004e0fc817b000e06540198013008e20dc04880df00b607a2023c00703f205ec72a801383262182005c22d07ae20da003c1f902aa0af40ca817b006607a4003822d21fe082a003c0070baa07e4007803302f60af40ca81e900163cec8f980132712189c2f88212802707e40988195057a508c00f400b8012010c10c8836800f07e40bd8033032a07a409882bd02aa038caa58047059a004c003800b008603dc41b810b1fe602a47a687fb12cd004e01981f902f606540f491f302620af400f81550146042c055814d0066038c02382cd03f205ec0ca954b059207a40a480130952045c99a40a39caa0f72023c0e303f205ec0ca803303d2011c0518e5500b620dc11a8231024e03d2051c1f902f604c402380a300660654071954b059207a48f98155057a052408580ab039e004c0889334839f011c00f814d8042073ca11824d0d2d038e0fc817b006606540f781e902620af400f8155001e0ce410f80e30446053411642238672365c1eb82e1287e359ca0c421f906e08d478c810a83d720cc60941318066041c0fc82bd001e04c40818155032a05ec11a8279106e07a487f827510663b446598e151a9e07ac68b421786960cea0fcc03303f2085c0f6822c842f07e40198043106d07e610b804303f200cc10cd4390469085e0fc8033129e2b9a0fcc00903da00cc0fc80ab046907e60f681a38066253c0d141ed8ba20cba0f5c08327ed07565c18b6101d22ea20dec0950d2202fa0d6cd111a9203a465741ab8cf606ba0d1c235045a010c15a415f904e0d2c0af419d8122058e02880de82bf224c0e1414fa86e118c21c414da1fe3162098c107046a17441cf412b884a34ec0e14119835e109421581c2806706e422d8005006503fe0d1801e81a3004406840f38712065a077c75900b20d12057c2c701a5025e046801e808b57648c14041835606a402083350666393a020c1ab03523a92012c2d70041005e22d8005804a081c0008017046a02bc2b58005043e085c07f83ae802f009419c8309000a005c2b582070002087c10b85470a860a64020838523d602bc1d34041802e009419c80410532085c3ad85470612081c00082c7033a04640af86f3097602548f5814f023e02dc105812b0bda2f9a020c309002e1ba40208025067204bc14a83271386164c70440258612001400082230bae06ec012800f008a009415982ab0552003c18480050002088c19c86cb003e014c2fe850b0ad6081c12c872f1106222c446882710363f7c13883db07ea0eec226841303f1011637481bd0419009600080050446083400081bb000a088c18485d706721b2c00b83bb004a01140de84c300a6142c04b848308d6007c2fe82590e5e222c40d83fb07ea01bc1ed89b0812f0004111845d03ba35f2022c03902f61172012c00103760c242eb84bd070a052404b4005840e1dc410c85d7000a0b1c07780450432175c0028025000206ec0de8131002e358402080010376175c10382c7042e09fc13d875d0c161c5c05780f30416270c3fb815904a23e4c18340458262081c0a685190e7e064c022414d843200142eb82c701dd001610c8017000a144428a830909760ce412c814d0262077c0c98162829b00141848339004a005c28a84bb04b2144410c81310326058c0ee814c82c736ec14d8d54829b144425c834d026100161038771040e15ac0988005098211041c04131840e000405a8380800b005c103856b035a5694095811106721ba40128131094605341c0833904b2009400b82c700090536241819306a631fa002c0530432175c365801f0bfa05342bb8445000a0cda0a6c1931b5a3d8413b82208263081c0008381016a30fc07340258432005c0128303028e057c8cc85d70dc609fc098833903ba07544fc82591a3904c608f814f081500961038771004a043c16382190bae03be98b859b042d025e10b82c70eb6166c380811f0e2e04c48e040258072003c10c8207058e085c3b8875d0eb6175c380809703a6064c8ea40178ad6081c00b8163004a0c247928117042e) (q (ReplayFast.packedGroup 6 0xa4c21281e505fe4ab40e1884d082a013c1ed87eb104e114c02a81af00fe014c171868a80ab00144c98424809f0b6c866403d807a014c02781af00aa04341524055800a2634212404f809e001c6b4404f821a0794008403d821a00f412d8073006e0a941e5822129fa0654027403d80fe06bc01e805503ca070a02ac0051e3a109201ec00500fe06bc086807301fe00f40e140519f4a536201cc0051446098454a4025a16626f200fc57f00e600dc5848851218621347d885090e4e00949d3835711de23cc1b7961306aa021c26c870f0e1a19fc00f806503ed00962bf8073006e29941ab80c106aa019400f400783e2001a008c005084a0a9412d829d03860de4067896d02d5001e0868006801300141924007800a00440038013001210940528025020e040c0718c1d1e4100260038009007206940d481a305e900e605a814d068e02441144009800e165c2cf85ad001203440a881b900a608a400e8005084a0a949fd834f14da025401b40259c7238cc214810719d500762d285ad0b3e0d2c1a38037042e08a2004c0070b4a16b451a81ad006e03440c0800900a5004600380a5000e075c02a400984720d2c00840078212002417f810d020e040c0038837046a078406f845b082258a402880b68013042401c859f001207940838103003a0e0434e820a802300140124009821a00cc08482ff020e040c103801d0822082c061838104020284008800901b6090415c40db834e065a01cc005034a079408482ff021a041c081801d070200e4114820b0cea0d1c21281c311b60a92064c1c30d0606ba00ec2ff0066037c1129629003a0954208403980720bfc02880911e3204340039629082202de1248e948123041c49a40518372014402ac1070469014617f8f19021a001cb14841104922caa01ec68305e500e60c186330d364cb425680ab0be20bfc086800701be104406182b904820282012c425035e196415240178bde00f2007c02501b500160078005002e11ac01c830d00a2014c01b80c904de415c0af887080a3005c186803908d6001401b800f00b209bc119834b04421ec40e140298282102a00bc00f0326005c588800e802f005c014844703e2088c048800f084e0a440dc819300a2113c0718ddf1b420e2c6f04051805207c40078193016e088c073805500a210f2002c1f1000a06e4076409183e2004a02dc69f0121007e02d801e810b021400f4087810e007a00cc019003d01fe03f801e84a31a7c172424d8d3e2e42056c69f0159092e34f82ce84671a7c41942318d3e4dd2111c401003d01ce039801e843f1a7c1f642198576007a10bc283003d085634f839e842709cc00f420d8d3e13ea0b9c173003d081e228801e82db05b400f42058d3e0d8a101c69f049507ee432801e83df1cd400f41eb87ee007a0f0c267003d075634f9116839f1a7c10a41c58466007a0d6c203003d068e12b801e833b192400f4195840a007a0c1c93f003d0606308801e82f71a7c7894179a4aa007a0b8c69f1e71058e34f907482a71b7c00f414d8d8a007a0a4d6d5003d050e34f962c82631a7cb124127a5a6007a092d11f003d046e34f943a822f1a7ca0c41138d3e494a088c69f281503be34f8bec81d71a7c6ec40e98d3e43fa071c6b5003d037e359801e81a3186c00f40b58c0e007a054c69f0d2d029635b801e80d73a643b38e9e807715ec84a402983e200a4332823503e200a40e28016805300ec0358029001e01a601b805706965054b61825a8077003c01d846d003e09bc0348db8807701a4007803b1622007a01dc06903e2004c00784010cbe418411a838126fe067401d81810286039a035c1f100260832034c00f032600a60f88013001e120c01c846b003e0294014858d00d2016402985fd00d607540d693750bce17a42f2803d0f2605dc0ac406b8906007c01c800f03e2004c23580a5005201a402c80530bfa158c207846502e205e4171804100d630cc76085e501d501a600f826f10661a6468b962919663b3407485f900de0fbca6789b0805302a401c800f00d201bc241801f08d607c40098427016a20cc34c80d10052374a068c22104de03440298f93006e1ab44ff887109aa2a82068c2210bfa27fcb028aa0816b120c00f800f00b2014c50089b081530294241801f08d600e400780b50bf202a407782f513fe070a064c34b008502a6241846b015102d60528483003e11ac01c8c890bfa014c02c80a990663232052c0a50c720194241801f08d600e4007826f0152014c28585fd10321abc0e189b110f60c6418e40a583e2004c1068039001e02d42b181f10026496c241846b014902d60f08234814b00dc0b18217014902a602c88332799029600f8d49014a17f41c88698814b35346a486a11a9d007672d82f1193d003e0078001040e15ac05a801328ad003e01b834b01be0aac00782a90566007c01b83a50352007405481c3054a010c2ac818315f20314067825b03e2116c05a82350216032431c865300f20344aa384e9014a014a06fc45b03e206e200ec0df01c6007407180df0372001206fc2ab001e0acc00f80a90212040c0718013074a07bc15481e921fe041c11a8207022218e400f80df08220924b1441118bfa014c07ac32d08b5038e08382b30235028674a8e8f1a02028465340a985520acc0548639003e17e4155800f040e) (ReplayFast.packedGroup 6 0x85c0438219074640843fe8fb1214e05f404383a30ffa3ec43bf84dd0ffe1f14810807f042e40dc05380e10726296210cc30504320c4c19c825d05e90866462834b006e15b404780b281430d9404380a100a5085e0c98ffa840b08140098031083508561bf8338830700c410240198306006417d80688307067400c8087042a01640c1803700a6071c187835d00d2143c0f24215826e00640e78068803300640344213909a016e7d880a48033006402d820d03d61c640878327014e1d2a051c6eb05f1016e00c81eb006e5afc20f400780b6001a044c0a3000d001600380050111019e003800500cd04ae00380050255010e0218006835706ac003414f829e001a08cc0050232001a049c093000d08360028251000d081e0038005049901260248006825b04b400340ad815a001a102c007000a092a101c005177108061a1800683f725a400341f985fa001a0e0c005038107de119800683df08c400341eb800a295a0f2c387000d07860038005043d075e003800504290756002820d000d073e7bc80068397135c003414b8296001a0ccc199000d07161028006837f0a3400341b38d7a001a0d6c203000d06a60028a14834f075400341a5800a073c003405d80ba001a0d1c37d000d06760028a8c83370d6c003419593fa001a0c5cca9000d060e002890282f705ec003418195f6001a0becaf7000d05c6003800502e105e65f0800682e7510c003416f9746001a0b6d607000d05ae906800682d3358c0034163a26e001a0afc163000d054e743800682a32724003414d9056001a0a4d3a9000d050ea798006828352bc0034137800a2a52098c79f000d049eb028006824b05bc00341218286001a08dc0050262001a08bd5a1000d044e7e680068223551c003410daa56001a085c737000d03fea8b800681df001c002811a81db44ac00340eb9a6e001a074d47b000d039e0028117000d038e00380050225037e0028111000d036e003800522d103469d98006819f34ec00340cda7ae001a065d16b000d0306003800501dd02de002938c816b001c00293a28157001c00280ea815340a400340a5a15e001a050d083000d025e0748006812319dc003408b8d4a001a043c277000d021633d800680ff19e400340798d4e001a03ac63f000d01ce0028f47000d01a600289ae80ab02a400340518d52001a022c6ab000d00fe2fe8006807b19f40034039800a1092010c26d000d007e1378006803b1abc003401980a6001400c803714ae007487280111529007600280070a1e0c6413b966b152a1d640d983868033001c0028053063205a45464011a7b6001a006c6cb02f9001e0028011084a00340d780070032070c00e82a1052500760028011084a00640e18415001a06bc003833b230a0a9404291bb0e1205240294019801a00440d78331003201cc029870901fe0a94962938080330cc40038193002203fc1529381109a3ec400681af006e0064029805122de091c6dc4019801a00440d7875101fe001c110806f06620a949c08851218621347d88505050209f43938239097e1e0426c870d0e1e19fc0fb4011803200e400c8011001a2acc9bc88a9100a0044006801915660dbc003826b2cee26d200cc005000e0cc400680191542033454a826b012e22ac41887b72a6a26f200cc2f503d600642ce40118afe00e40068011063226f40028011062a08a4182800706de218c01b8001035a06e411a822d01162ee401f89f7008900460038301000a001c0068a952b522164402826b22cd00360028011001a001c00e80530042007c0b682e8804300340088007032635a200ec0110042007200fc011000e064c3938063003e00dc00081ad1b960ea40a882188023004401b801f86960076006818b000a003403f8053084a0a9400e82930e16007c0e286cb00c6395a00fc005001a01fc029801d05261c2c2128007054a141c956884f1046155c01b801f00c608849778d3f01fe1b2c191811d0386051c78380130989007e00e8293001a01fc02982a5000e44b4110401d800a1094003800d00fe014c1528507255a213441380b90676070c8278675032659a2006c005000e00341988121081e2e9c00880370eaa0d2c212825b053a070c2af8574802306b466e400d800a001c0cd800d2a060674008838f02a5004600280070336540c0ce800d0e42007c18b812502f20074008401f80d2001e02a801f007a001c1a58347006e08a40d68213024e05cca25820b03ba04140f7405585fe00f41a481f900aa001c6ea40558776001c02a844f01c6378202ac0070776113c003803d1b72512c0ec82431b4d007e00f8055021a2aca02ac01f000a00f40fd81e515320dec5468055006e1d4486b82fe80ab00f40fd807300a61c24002803d03f62a3417f894103ca2a6200fc005003e07945448a95007a0dbc0df82fe803f079400f8aa1007a155c2bf93f50073014c010c07305e9007e01e800700aa0314010827902160bfc032938110a21f1401c802500f201d41e88137028a3dac00f8052807300e401e4021807a008401cd0b30071008620a85570136015406282ff2702213c41184310c7217840828007007a471c1a480b1015616c40108593039622cc2ce4055809e0bfa01ec1e500aa0f2c08682a5007a0a4c110825b207e06bc0ca805301960bfa02ac005021a0a941108509007a)))) (q (q (ReplayFast.packedGroup 6 0xe441b809b0052069431c8015085e0cb4048c03700a60bb43688f1703260f0201ec0370072157c41b809b004600a40d28639002a00f40388091104610bc46483bb082610540e1803108ce0e4c05b80350816051c176409190e6007c022407180e2208c439809080e300e48f1842f14da0eec78b820c807b00e441b809b0052069431c8037002a02c401e81ed00e2208c8f18a6d1e2e08841528b0910a621dc048c32d0222014a038c0390abe0196427804d865a018201ec0370072157c0aa8039034a18e418281c3082a232441088230fd6209c43980cd2232011412284db09b2090418f82dd0525008e01480ef0c7200dc2fc811b0b8e16a43168627004601c402981ef0da6055419c831f007a010c149822100a2424c850403d8236189c03280db034a008c01b80ef0b8e16a4316807103de00a402986d30d9e078c0ec81550d9a188c01e80910042328c0268e24812300846fc403d834200f40d880211bcd00f63ec803d0122241c2c8404d809a06d2038c79900e20d54196833880e306ac74e8e67046e076471e40238236019404d86270b52171c2fc802901de18e401b8015004e003400f855f003a21cc43d88231fbe10bc1dd80230f32018602982ed0f5e3c5c1524023803e008c74e402980520184032c5c703be075a030c061002a007c74f406180520054030800303aa20dc31381d3051d018600a8ed280af0034ad482a4805300a4030884f006e0d2c02b805596120882014c05500c221cc00a8029013618e48be81a500263c5c536800d052e072c54b402980ca0e240d2822701de00540148393034d00a6147825305ce4fa40e88013005101960308885060a17e439780a700a5018644b807f006d015601b803906aa0ce41bb80ef002a1c9c02a803f00c2171c0f74061807200847494055802a0694025803901b600846fd819f1d19012e0d28012805f1b2c03f40158d960c1400a85f9006e03d40438052802b005407a802f00c2038c19c820f020a004c02580550415012e01b804b02a9015607a943324be0152030c02f01ea0054160831f03e201942e780df01de01cc05a810501fa004c0f4809703a201842108207028e00a2032c02f002a041c038402f80ca00dc19c835501ea038c0f081d32866075492f8037007201d41058e991c7205ec0174015802a019401b802700ea03d4071801f1d31019616081e0802b0054161845a802b026c07a86cb060a00dc0298027001a01d42af822b110a213c397803f0f5e0a942bb80ab0e624a6438581af05260c7c37f82d309462fac00a856100c902ae029850f0441025e009895c810f1cbc4428083912e01fe3aa834b007201d47d340719bbe36e403c8dda8097030c1aa8075007100d61068204805f09046a6402780ce00e2011c00d0355000e01381a5004616ec0018083044e02ac0f0876b0eda2e0c5c281f2804f069401185bb0096000c0418227015617e4013830507420a8c3ee81b10eca1f7cab9874501ce1fcc18d826305a24daa013c02f034a008c2dd804b0006020c11382af004e341c120824519d634241739256805f069401185bb0006020c1138d18804f06942dd81b10fc21e940db808b0026343401a80270212037463340278116335a001c003021204046914003834a004c2fc802f08220694113804b0116008c009802f0006055404b8c770b76456c01387e10f4a01fc038804d1975000e2fc8c751a86351c662800327ed00be025808b015617e401781031bc1008e011810901563682011c1a50156008c0098c9707e6383a017cff303d1008e025808b034a089c05585f900260554043802f012e008c63682411921008e0118d2721aa1e8c3d48f49025100be0458e0d192a3494672802f21aa485c7a440878156040c0f481c51b39012e0558dfd034a089c043804b18c2042466a404b834a021c113801319f20fcc2ee804b197e040c66a4087834a021c046c0812871021e2dd802c8107020c016407f8b6a00b2033c34b003101966498202801b021c01b806500fe26f44628217001a014c047856d135202ccafd8112801b01fc032800d042e00fc1c98066810f019403f89bd00d2021c0be80cb2102054203fc065042e0164029800d007e0bd40348cdd072618e4070406585ea085c03f8059011a021c009938700ca02bc097916d1afd02be10b8059124615b2050c56d0671019603f808d042e004c9c387650032021c0328b3b011e23c452d856d06820ce2032c08d00fe085c00985650a3200342fc80870142102c03280af04ba0d943ab8305031d02be10b807f0a3200342fc82c7015e3f543b887430eba07fc38e40af80fe023410b8013270e04bc19c82c7001a17e428c85650142102c03283931f2605643b2801900b21b2c37386dd026a034c54b8717104a1d2c0788a5b05320b7c17091dd024217da050c93b023e1bac37386dd015d01fe10b800d0bf2014c01f82f507261d9400c80870632143c0208389011a59ac11c903d0ffa01fc1ec84db137e004c17b407f9542209c0fb9118801b085c046808700fe0284029841f04320c64287834b006e010411c83a30ffe21249758c4b0e5e04740069346808307941ae8041038d086620f821700fe231403489bd069600dc2b295b119ba02fc37286f50c721684070c0eb1361028602c8923069600dc2b6841e80ff02841b287570ef6) (q (ReplayFast.packedGroup 6 0xda007c461006a03541068005035e00d401e803b001e13dc0bf8794801f00241528557000a06bc01a803d01aa007c01d805d246e014c3d788510f8a212442687eb05261c2c00082e3001e051c536822100c6215409d8b0b1e46085416c400f85260a9400281af006a00f406a801f0076017491b80530002036406b83cb001e002438d871f047e48dc02985570e161dc4365806325dd003e0048293054a141c2ab87af10a221244278f05007a00140d7857b079613e400784a32a8601ec0dd8a6d002221542fc8339013e0c14785405d80120a9400281af0af600dc00180150e2a34c4087817f0eaa340c53689f300ba214c43b81a28077002406a85470eb21d7c9cf8037041a0054087803b02ea05fc09f9524809b00241528827109a4ab42848220807b00241ec82a52b522134413803d0386010c88c403d801200f415295a909d613d42728035000a06bc2bd803107ce035499a803908be00244298877109e225c27984e5246e00dc001807500fe0d4436581a308b62d4c0dc80e726d500f61068182806b013401a803d006e04ac01b8009038600140d7805900a6015e0fd809c809b002412d8035007a00dc03a8003000a06bc02c8053052615ec02685110ac2088403190c90fa2201c0ad81711d7101360048035007a00dc00281af00b2014c5368143072500f60048221079600140d78cdd03fe08442b38759018e56c42b2805900a60a4c12d813d049e070c34881bd0ce629b484f833880730024152855700a61ebc4288849052605041104035854a096c149800906ea07d4ad44005800a0882011c39303850046009840a800b002400880090ef6008c064803500a6001401b8075023208745364005801200143bd80230192070c01a80530b161c2420a8093013a46ec004874f0eea18e407540358012008c0e1800500ee096c0c680cf054200dc04782928047008c3bd81ab052e007c74e4023801215dc1e580050ef619d40af858d052e0e4c22f8159003e1434037802300a600d41498719028a340c2218a6d03820ef461c4035801204ec85388a3114a1f1443b815701960c14104803680470dec0b94019852e070a002c009000a0046152850904264ab2002c005052e00241bd819b0021001600487570ef6070c11c800521ae0272008c04b02e60e4a002c009003e1dec00281c3067603440254009807201a400881370012014c18c8019033a00841b080bc801300640ce8009006e00f4b4f802280230044029804d003206742848009006e073c01a81eb0626028c19c404d8032067410993808033002400c804d00ce00dc0348319013a00fc02381370e1202a44418fb1022d013600c8009009700dc7c98052803300f40048019031900f601e81a8808f3374ad889610c721b2c33a80e8807b01a401e819d1fae3c7c3eb87fd1152011c0f5816d00a601648538136808f00f40ce804700a60084aa440478012023c01b403d80d207f40d44035804202141b78584806705741bc81248053011ca448072804f01f419e401586960a941a580530eaa009c00a855f00ea1ebc426884f1e3e3ec444b93f30ed205943b281af24420a4c0cb87211bbe5a0414f80c0804f014c3b280150abe1ebc4288849109a1fac0f893f5069e0d2c0d7833904b606e4110802701721c84900839b035a0302013c29305c60a2200ac765000703d401385f9000600dc00a830500a600a4035802100720a9403a855f013e3b5c14986d300570c7c19c40298052000c01b8015004201aa014c029002a00ac0098f16805700dc02980270bf20c1417680868053009c00181df05a9009e013800300520b540094029876e00ca013c003006e005417a803900ea009c0ee802914da00d402994371dae00ac3698147105e0ce201ac0151e2e0a9418283270f7e0884149811d027603ea013c2f5007200540148a6d1e2e0a940138327065a1efc1108293067204741174027802a00a400180268053000c01b82f5007201d400a84ab007a3b5a013c03700a650dc035803f00f206fc2258e12804707e40f54003806e0d2c0148037007a000c0d280330ba6008c00a8027057e116a013c0b5098a1efc273814700a6030401f81ab1da1000e0258023005200d40d28057004e01340018e95047a397c1138d11011a00b202bc023006a3842026c5c30b82382a013c037001a00a400a803d1e2e0834013403d85da29b419686d70671009e01a80230052069401b8015007a0cb40138338807b00dc02986d11d92112c7084035800600a401b808b01ea014c368803f009600dc6fe844b1d1d009e36b80348007005401b80ef0052008c01e81a5044e075c2d985d100ca0ce431c8003001a009c196805305da00fc78b809103263752013c0270abe0034028887b1fbe01841908057052601640d7871102a5000e0328339034a089c31c800300a221ec7ef806d004200e42af804c80db33ec7488df502f606dc69a4065834a18e436b86d300a600d4001805110e221ec4138fdf06aa00e45368f17054a4e0c8948155099a44640e14035801a29b478b8515098a019401a403d80da00f2032c1150326365a01ec33905ea00a40d28639006e005401e80b50ba2019401c855f065a014c030884f10a6208c43b88c9022210540aa81c280cb00f405a85d1006e00e42af8837013600a431c801500e2025c4118064812f) (ReplayFast.packedGroup 6 0xe2012c0190671007e012801f136a01cc4d84025806e07c40028155003e26d4462801d0b06213c42c88531e0a201443b80250eb200a40208053000e00f4086830504b218e419c906729c201bc4d94041806e48dc38a86750d1e1a440284029803e26d400e800502aa160c42c880502ca065c01489a9008a0122014c037004a1d6400f89b5000a0554462800700320ce48e28029246e1a441434029806e007402981c906da0432012c01f136a00140aa89bd02fa015200fc005052e00dc012800f02ca26f40d989b1003e01840148093135220a402996bf13da3c1419c8079136500e64d8801f040100960078393137a01dc4d8400f800a027401b8565118a3374108875903fe031c33a863900b2014cad886cb007204444d988750a221bdc0078338801b0034025400180820002004c001004a002203ec0bd000101ee0e78000806f003401b40798266002203ac199001101ce0f3800880e31f1c000406f83b60022036c00115e60022035cf1d001101a6949800080cf2fc4000406585de0022031c16f000101860b5800880bf24e4004405783f2000202ac9370001013e00481310001013609380008093044c0004045a8c60002021c39d000100f607f800080774464004403981da002201ac4c9001100ce06680088063312c000402fa79e0002014d5290011008e8bb800880430ef4004401f882a002200ec5570011006e18c800080330d1c00040179dca000200ac365000100461b88000801f000418a810a801b0d2c000400780420002002c00d0001000ead4800880030024000825b00060a942ab88690441000600480030002001c00281af071a59a40a28187009a19d4062904f08c2070a001c009001e19d40008007000a06bc0018a6d002200dc66e90e51f0a088431c825b071200cc44c80188023002400281af00b2014c0018a6d00ea050c011800901d60272001c009001e19d400281af00b2014c00085111f0a00dc00181c30256052404e400f801200140d7805900a600044b08037001e070c0958056801f00140d7800112c200dc02c80530006002400281af00b2014c53680490725000e004807503e20e4c14b8013007e007c78b801d0d96020c4394001801200140d780070e42000400182a500b2014c007911d006e050c53684a30a2207ec0e1801b02b20a5a007c009000a06bc00182a500b2014c00080070cea003c0e18149006e4394044400f8cea00140d78003054a016402982210002001c007815921ca052c01b400f80060a5c1524003801200040038005035e0f2c2bf819703260e340a2800302ce02640c48eef0cea058446d81c300361a6c272810702121f341f48713106d000e00480c501aa013c0e140018002000c1c48005035e001c390800f02b205148e08f64801f027400140018006000401b8031001d000e0048001006e000c15295a9109e214c44b8877032e002400a8005035e001c056810f000e00440178fbe800300240038005035e0f2c0008017054a155cad4884f104600a4274810f01e6051c029920104420e345368675239a0ce405d81c3082a4134062818902c206e434d88c88053005c1528005035e1d6400387210af600a41c691e7028a19d401a81c30036118404c4035801256a44268827209a446406283d9013213e2014c197002f002400281af0eb2001c39090e5053a096c0bc8022800f00241498005035e001c02c80530e1600d41e580290a1600fc0248a6d002e00dc0f880390026526201cc0e500fd005e2b085110946071c7c28311017e05dc00b40298012001c01a8005035e0e24014803719ba3e1431c818d072603ac0e14029800e0e4c003800f82560272003c2a5001e001c01b8003007200a402a40398012003c0e182a50086236a014c009109e214c43b8897000a06bc00a8715021e00440178748802300242fc804302c5001e0048293054a001c00880530aae1ebc42888490f8a213c4118005035e1d64000800f038608845858f230d961ddc2b48a6d059612bc19c842d0372026c11a4011800a06bc8198f950ee20ce436582cb0655001e0048001001e070c01e82a5000a06bc31c802900a648dc021800701d6236c087807d002100a60048639001e070c152855705261ebc42688530fd6209c43b802906ba010c0668045048243a41104029879600140d7821103fe159c81c400f80120a942ab803b0cea00a402987af10a621dc0078639008a044400f8154801f00241e58293000a06bc01d868f0d2200a402982a50a0e005401b85570f5e2144424806100be003c01a90c5030a064c01c815480c31b2c33992510671017e00482a50aae00a402987af10a2212442687eb000a06bc00a80370eb20a4c385803b0d221a3c1e5835d0f16017c5368855067219cc3b882850442018c818405f80be0252014c03b001e00f4152800904421424956885310ee00140d787150d221a3c33a83cb0052043c0288037000642440b140518ae6131c3a186390bf20142014c00904421424956884f1e0a00140d783cb005200042b9903314da12cc08e82cb00bb10dc19c402980124ab44298877109e225c01b800302c601fc01485f908b61b2c0a7403b8012003c00281af007a0a942ab842108ce18dc209803b246e00dc11080751612213c41184310136075201dc009007a003c2338005035e14ec1e58015017e))) (q (ReplayFast.packedGroup 4 0x3e01b81f103720c7c002800b1566243c00e87190dd6244417c854d032201ac86280f7001e2a6408387ca803b002c00c819706720c7c1ca8042802f07c401b91c5001e22cc0e6823e8017001400580370012005c029801b0eb23d940cb8dcb003200aa005c2e30012005c029801b00160ac40038e7c801700dc0f880090372005c029801b2c1e1d640038dfd00160074365807d00d2297200ec03703e21dc474f82272872170c68080810059002e00481f1006e006c73e8dfd206a20dc005822d016218e44fc8e8f1fb60adc6bf8c6f0ee63a7c10d8aa30aa6043200bc03703e248dc81980250dd60cb421b80f926d21a6c4a2400f83e224d2004c037003e00144d1800f136a007401181551362002400380172d3e014c3d7884d10a6209c43b8033018a04b200bc00f136a26a400b802900a5005e01b800f136a00140118155136205a402f80070012043c81987152a6e26cc1df818b109a17e43f588270e8600ec37584db002e0ce2014c007003a1ebc42c880500e1008e00789b527022134011805b1379008e01b81f10052014c00789b52702213c78290331366008c01a8079023a1b2c02e4029801e26d49c0885310ee21444248505003e268c01f8067135201344de92010cea018a007c037003e268c002800f031a02744de800d052e) (q (ReplayFast.packedGroup 3 0xc004800b03e2000402980590026248c5119387155601b405040018012000c01b801b0a1a003c0038000801f002c0048a230272001c017400d800a0a5c001400b800600dc0028009013a06340068297003600fc023800b009e2a82005c00500060634006804d0139000e00a8003109a3ec40528009001e002c02b8a64802b0024007800b156601ec52e400f8012002c0078005002a014c00d825f1246006419c831f1b9604240838016802b07c401b801d028a08ec0099387004a07c401b8327000a1bac0dc80f91222064407b400f804a00240f8800b15661d5c00a8005063e003cb0780530036060485c85f9004d) (ReplayFast.packedGroup 2 0x4001800501390006006800b00120004003803f0e1200c44418849029a529450b400783e20034004800b006e000c000805300264e1c0038a19142e01d4091806506725afc507400783e2003400480370006002c0298013270e00043bd8011000e2a5c036802106723afcb5f8398800f00240ca8001806e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40185 : (runProg 6 (evenMask 217) (s40185,get4 s40185 0) p40185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 33] [40] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h76 h78 h84 h87 h88 h93 h104 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5044 u76 76),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u104 Z1869 104),(R (R Z6446 u64 64) u128 128),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R Z2651 u20 20),Z7442,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1283,(R (R Z5161 u14 14) u78 78),Z1283,Z1283⟩,⟨(R u104 Z2088 104),(R (R Z6767 u16 16) u88 88),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u23 Z2805 23),(R Z7662 u88 88),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4156 u14 14) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1411,Z5490,Z1411,Z1411⟩,⟨(R u43 Z2245 43),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2996⟩,⟨⟨Z772,(R (R Z4765 u14 14) u78 78),Z772,Z772⟩,⟨(R u23 Z1590 23),Z6094,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7238,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1115 30),(R (R Z5071 u14 14) u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 Z1930 109),(R (R Z6532 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,(R Z7501 u88 88),Z2675,Z2675⟩⟩,⟨⟨(R Z269 u14 14),Z3882,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1317,(R (R Z5177 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6821 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2841,Z7695,Z2841,Z2841⟩⟩,⟨⟨Z474,(R (R Z4184 u14 14) u78 78),Z474,Z474⟩,⟨Z1443,Z5647,Z1443,Z1443⟩,⟨(R u45 Z2298 45),(R Z7060 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4901,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1636 30),Z6154,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2513 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1154 23),(R (R Z5118 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u104 Z1982 104),Z6680,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2749,(R Z7568 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z298 u78 78),Z4044,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1348,Z5210,Z1348,Z1348⟩,⟨Z2203,Z6893,Z2203,Z2203⟩,⟨(R u113 Z2928 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4366,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1477 29),Z5806,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3098⟩,⟨⟨(R u84 Z924 84),(R Z4931 u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1755,(R Z6240 u16 16),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z7351 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1172 23),(R (R Z5135 u14 14) u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u104 Z2032 104),(R Z6719 u88 88),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2777,Z7628,Z2777,Z2777⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4130 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1388,Z5270,Z1388,Z1388⟩,⟨(R u107 Z2226 107),Z6939,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2976⟩,⟨⟨(R u109 Z659 109),Z4680,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R Z6026 u64 64) u128 128),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2356 109),Z7192,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u84 Z1031 84),(R Z4986 u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1818 107),Z6309,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1100 30),(R Z5054 u76 76),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1877,(R Z6464 u88 88),Z1877,Z1877⟩,⟨Z2662,(R (R Z7467 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1302 u93 93),(R (R Z5165 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u104 Z2092 104),(R Z6774 u16 16),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2818,(R (R (R Z7666 u64 64) u88 88) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4164 u14 14) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1416,Z5588,Z1416,Z1416⟩,⟨(R u43 Z2249 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z776,Z4774,Z776,Z776⟩,⟨Z1605,(R Z6106 u16 16),Z1605,Z1605⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7256 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R (R Z5092 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1962,Z6560,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3886,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1321,(R (R Z5181 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6838 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7731 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z505,Z4204,Z505,Z505⟩,⟨(R u84 Z1450 84),Z5671,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2306 45),Z7091,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3061⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4909 u14 14) u76 76) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R Z6166 u64 64) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1158 23),(R (R Z5122 u14 14) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1988,(R (R Z6687 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2762,(R Z7576 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u23 Z308 23),(R Z4056 u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1355 u94 94),Z5218,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2210 43),Z6904,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2942,(R (R Z7826 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z559 u76 76),Z4476,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u30 (R u29 Z1521 29) 30),Z5856,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R u109 Z2324 109),(R (R Z7166 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3102⟩,⟨⟨Z936,(R Z4957 u76 76),Z936,Z936⟩,⟨Z1772,(R Z6254 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R Z7359 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3437⟩⟩,⟨⟨⟨Z148,Z3811,Z148,Z148⟩,⟨(R u23 Z1205 23),(R (R Z5149 u14 14) u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u104 Z2076 104),(R (R Z6730 u64 64) u128 128),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2781,(R (R Z7632 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z354,(R (R Z4138 u14 14) u78 78),Z354,Z354⟩,⟨Z1392,Z5295,Z1392,Z1392⟩,⟨(R u107 Z2230 107),Z6956,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2984⟩,⟨⟨(R Z747 u16 16),(R Z4738 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,(R Z6038 u16 16),Z1578,Z1578⟩,⟨(R u109 Z2361 109),Z7208,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z4992 u76 76),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1833,(R (R Z6346 u64 64) u128 128),Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R Z7411 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1106 30),(R (R Z5063 u14 14) u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1887,(R Z6478 u88 88),Z1887,Z1887⟩,⟨(R u84 Z2667 84),(R (R Z7482 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R (R Z5169 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u104 Z2096 104),Z6779,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2830,(R Z7679 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4172 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1423,Z5615,Z1423,Z1423⟩,⟨(R u107 Z2269 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z823,Z4806,Z823,Z823⟩,⟨(R (R Z1620 u87 87) u93 93),Z6120,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2505 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5096 u14 14) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1967 u40 40),Z6620,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2719 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z3990,Z285,Z285⟩,⟨(R u30 Z1326 30),(R (R Z5185 u14 14) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2176,(R (R Z6880 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2867,(R (R Z7753 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z509 u76 76),Z4227,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1462 u76 76),Z5693,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2310 45),(R Z7108 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4914 u14 14) u76 76) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6178,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1162 23),(R (R Z5126 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2012,Z6696,Z2012,Z2012⟩,⟨Z2769,Z7593,Z2769,Z2769⟩⟩,⟨⟨Z328,(R Z4092 u76 76),Z328,Z328⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨(R u43 Z2214 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2958,(R (R Z7847 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z587 u16 16),Z4568,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 (R u29 Z1528 29) 30),Z5976,(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R u109 Z2328 109),(R (R Z7172 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z988 u87 87),(R Z4961 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1779,(R Z6280 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2554 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3463⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3826,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1215,(R (R Z5153 u14 14) u78 78),Z1215,Z1215⟩,⟨(R u104 Z2080 104),(R Z6736 u88 88),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2785,(R Z7640 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4142 u14 14) u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1398,Z5302,Z1398,Z1398⟩,⟨(R u107 Z2236 107),Z6967,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2988⟩,⟨⟨Z752,(R (R Z4756 u14 14) u78 78),Z752,Z752⟩,⟨Z1582,Z6052,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7215 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z1042,(R Z5000 u76 76),Z1042,Z1042⟩,⟨Z1847,(R Z6356 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z7424 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,(R (R Z5067 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u45 Z1905 45),(R (R (R Z6489 u64 64) u88 88) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2671,(R Z7489 u88 88),Z2671,Z2671⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨(R u30 Z1312 30),(R (R Z5173 u14 14) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u104 Z2100 104),(R (R Z6805 u64 64) u128 128),(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R Z2837 u87 87),(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4178 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1432,Z5633,Z1432,Z1432⟩,⟨(R u107 Z2274 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z827 u78 78),Z4836,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6130,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2509 113),(R Z7299 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1150 23),(R (R Z5100 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u104 Z1973 104),(R (R Z6650 u64 64) u128 128),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2734,(R (R Z7563 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R Z294 u78 78),Z4016,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R (R Z5189 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2195,Z6886,Z2195,Z2195⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7765 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4248,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 (R u29 Z1472 29) 30),Z5776,(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u109 Z2314 109),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3080⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4918 u14 14) u76 76) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6220,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1167 23),(R (R Z5131 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2021 u40 40),(R (R Z6708 u64 64) u128 128),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2773,(R (R Z7611 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z344,(R Z4116 u76 76),Z344,Z344⟩,⟨Z1383,Z5255,Z1383,Z1383⟩,⟨(R u43 Z2222 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2968,(R (R Z7852 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R Z591 u16 16),Z4592,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1537 30),Z6014,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2332 45),(R Z7183 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u84 Z1024 84),(R Z4981 u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1784,Z6294,Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z7389 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3830,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1227 u20 20),(R (R Z5157 u14 14) u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 Z2084 104),(R Z6748 u16 16),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2795,(R Z7649 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z380,(R (R Z4150 u14 14) u78 78),Z380,Z380⟩,⟨Z1407,Z5447,Z1407,Z1407⟩,⟨(R u107 Z2241 107),(R Z6975 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2992⟩,⟨⟨Z758,(R (R Z4761 u14 14) u78 78),Z758,Z758⟩,⟨(R u29 (R u23 Z1586 23) 29),Z6062,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7230 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5024 u76 76),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1862 u40 40),(R (R Z6398 u64 64) u128 128),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2628,(R Z7431 u88 88),Z2628,Z2628⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R Z5045 u76 76),Z1095,Z1095⟩,⟨(R u104 Z1874 104),(R Z6450 u88 88),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R Z2652 u20 20),(R (R Z7443 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1284,(R (R Z5162 u14 14) u78 78),Z1284,Z1284⟩,⟨(R u104 Z2089 104),(R Z6768 u16 16),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R u23 Z2807 23),(R Z7663 u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4158 u14 14) u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1412,Z5494,Z1412,Z1412⟩,⟨(R u43 Z2246 43),Z6996,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2997⟩,⟨⟨Z773,(R (R Z4766 u14 14) u78 78),Z773,Z773⟩,⟨Z1591,(R (R Z6098 u64 64) u128 128),Z1591,Z1591⟩,⟨(R (R Z2457 u16 16) u40 40),Z7240,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R Z5072 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u109 Z1931 109),Z6542,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z7502 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R u30 Z1318 30),(R (R Z5178 u14 14) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6826 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,(R (R Z7696 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z475,(R (R Z4186 u14 14) u78 78),Z475,Z475⟩,⟨(R u84 Z1444 84),Z5650,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4904 u14 14) u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6160,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7312 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1155 23),(R (R Z5119 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u104 Z1983 104),Z6682,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2750,(R Z7570 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z299 u78 78),Z4048,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1349,Z5213,Z1349,Z1349⟩,⟨Z2204,Z6897,Z2204,Z2204⟩,⟨(R u113 Z2930 113),Z7815,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4424,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1484 29),Z5814,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u109 Z2320 109),Z7155,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z926,(R Z4932 u76 76),Z926,Z926⟩,⟨Z1756,(R Z6244 u16 16),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3433⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨(R u23 Z1173 23),(R (R Z5136 u14 14) u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2038,Z6723,Z2038,Z2038⟩,⟨Z2778,(R (R Z7629 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4131 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1389,Z5271,Z1389,Z1389⟩,⟨(R u107 Z2227 107),Z6942,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2978⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4732,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1575 29),Z6030,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2357 109),Z7200,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u84 Z1035 84),(R Z4987 u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u107 Z1819 107),Z6310,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1103 30),(R (R Z5058 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1879,(R Z6466 u88 88),Z1879,Z1879⟩,⟨(R u84 Z2663 84),Z7469,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3862,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R (R Z5166 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u104 Z2093 104),(R Z6775 u16 16),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2819,(R Z7669 u88 88),Z2819,Z2819⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4166 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1417,Z5595,Z1417,Z1417⟩,⟨(R u43 Z2250 43),Z7018,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z811,Z4781,Z811,Z811⟩,⟨Z1608,Z6110,Z1608,Z1608⟩,⟨(R u104 Z2476 104),(R (R Z7271 u64 64) u128 128),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5093 u14 14) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z1964 u40 40),Z6562,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2713 113),Z7514,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,(R Z3976 u76 76),Z276,Z276⟩,⟨Z1323,(R (R Z5182 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2155,(R (R Z6862 u64 64) u128 128),Z2155,Z2155⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7732 u64 64) u128 128),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4216,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1452,Z5688,Z1452,Z1452⟩,⟨(R u45 Z2307 45),Z7092,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3067⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4911 u14 14) u76 76) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R Z6168 u64 64) u128 128),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2518 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1159 23),(R (R Z5123 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1989,Z6690,Z1989,Z1989⟩,⟨Z2763,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z309,(R Z4064 u76 76),Z309,Z309⟩,⟨(R Z1356 u94 94),Z5219,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2211 43),(R Z6905 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2946,(R (R Z7829 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z573,Z4496,Z573,Z573⟩,⟨(R u30 (R u29 Z1523 29) 30),Z5861,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u109 Z2325 109),Z7167,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u84 Z970 84),(R Z4958 u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1774,(R Z6266 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3439⟩⟩,⟨⟨⟨Z152,Z3813,Z152,Z152⟩,⟨(R u23 Z1209 23),(R (R Z5150 u14 14) u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u104 Z2077 104),(R Z6732 u16 16),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2782,(R Z7633 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z356,(R (R Z4139 u14 14) u78 78),Z356,Z356⟩,⟨Z1394,Z5297,Z1394,Z1394⟩,⟨(R u107 Z2232 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2985⟩,⟨⟨(R Z748 u16 16),(R (R Z4751 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,(R Z6040 u16 16),Z1579,Z1579⟩,⟨(R u109 Z2363 109),Z7211,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3189⟩,⟨⟨(R u84 Z1039 84),(R Z4996 u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,(R (R Z6348 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7415,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R (R Z5064 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1890,(R Z6482 u88 88),Z1890,Z1890⟩,⟨Z2668,(R (R Z7485 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1308 30),(R (R Z5170 u14 14) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u104 Z2097 104),Z6786,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2834,(R Z7680 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4174 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1425,Z5622,Z1425,Z1425⟩,⟨(R u107 Z2270 107),Z7032,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4810,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R Z1621 u93 93),(R Z6122 u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2506 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1146 u94 94),(R (R Z5097 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1969 u40 40),(R (R Z6626 u64 64) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,Z3998,Z286,Z286⟩,⟨Z1327,(R (R Z5186 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2177,(R (R Z6882 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u104 Z2869 104),Z7759,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z510 u78 78),Z4232,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 (R u29 Z1467 29) 30),Z5695,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u45 Z2311 45),(R Z7110 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3076⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4915 u14 14) u76 76) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6186 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,(R (R Z7338 u16 16) u88 88),Z2522,Z2522⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1163 23),(R (R Z5128 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2017 u40 40),(R (R Z6698 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2770,(R (R Z7596 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z331,(R Z4100 u76 76),Z331,Z331⟩,⟨Z1362,Z5251,Z1362,Z1362⟩,⟨(R u43 Z2216 43),(R Z6917 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2959,(R (R Z7848 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z588 u16 16),Z4572,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1530 30),Z5980,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨Z2329,(R (R Z7176 u16 16) u88 88),Z2329,Z2329⟩,(R u45 Z3113 45)⟩,⟨⟨(R u84 Z1017 84),(R Z4962 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1780,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z7380 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3464⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3827,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1216,(R (R Z5154 u14 14) u78 78),Z1216,Z1216⟩,⟨(R u104 Z2081 104),Z6740,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2786,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4143 u14 14) u78 78),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1399,Z5431,Z1399,Z1399⟩,⟨(R u107 Z2238 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2989⟩,⟨⟨Z753,(R (R Z4758 u14 14) u78 78),Z753,Z753⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z6054 u88 88),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7226 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R Z5018 u76 76),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1853,Z6362,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z7426 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1112 30),(R (R Z5068 u14 14) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u109 Z1918 109),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2672 84),Z7490,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u30 Z1313 30),(R (R Z5174 u14 14) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u104 Z2101 104),(R Z6806 u88 88),(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R Z2838 u87 87),(R Z7685 u88 88),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z455,(R (R Z4179 u14 14) u78 78),Z455,Z455⟩,⟨(R Z1435 u20 20),Z5636,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2276 107),(R Z7041 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z828 u76 76),Z4886,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1625,Z6132,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R Z7303 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1151 23),(R (R Z5101 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1975,Z6674,Z1975,Z1975⟩,⟨Z2742,Z7564,Z2742,Z2742⟩⟩,⟨⟨(R Z295 u78 78),Z4020,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1342,(R (R Z5190 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2197,Z6887,Z2197,Z2197⟩,⟨(R u49 Z2902 49),(R (R Z7767 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4318,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z5777,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u109 Z2315 109),Z7125,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3092⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4919 u14 14) u76 76) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1731,Z6226,Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z7343 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1168 23),(R (R Z5132 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2022,(R (R Z6710 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2774,(R (R Z7617 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R Z347 u87 87),(R Z4120 u76 76),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1384,Z5257,Z1384,Z1384⟩,⟨(R u43 Z2223 43),Z6932,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2971⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨(R u30 (R Z1545 u14 14) 30),Z6016,(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u45 Z2334 45),(R Z7184 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1025 84),(R Z4982 u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z1789 43),Z6300,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2575,Z2575⟩,Z3489⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3831,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1254,(R (R Z5158 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u104 Z2085 104),Z6756,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R u23 Z2796 23),(R Z7650 u88 88),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z381,(R (R Z4151 u14 14) u78 78),Z381,Z381⟩,⟨Z1408,Z5449,Z1408,Z1408⟩,⟨Z2242,(R Z6977 u88 88),Z2242,Z2242⟩,Z2993⟩,⟨⟨Z762,(R (R Z4762 u14 14) u78 78),Z762,Z762⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6074,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7234 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3211⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z5031 u76 76),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1863 u40 40),(R Z6404 u88 88),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2642,(R Z7432 u88 88),Z2642,Z2642⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1097 30),(R Z5046 u76 76),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u104 Z1875 104),(R Z6452 u88 88),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2659,Z7451,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z200 1),Z3859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1296,(R (R Z5163 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u104 Z2090 104),(R Z6771 u16 16),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2815,(R Z7664 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4160 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1413,Z5505,Z1413,Z1413⟩,⟨(R u43 Z2247 43),Z6997,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2998⟩,⟨⟨Z774,(R (R Z4767 u14 14) u78 78),Z774,Z774⟩,⟨(R u23 Z1592 23),(R (R Z6100 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7247 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R (R Z5089 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1939,Z6554,Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z7509 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3884,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u30 Z1319 30),(R (R Z5179 u14 14) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6827 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,(R (R Z7711 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4188 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1446,Z5652,Z1446,Z1446⟩,⟨(R u45 Z2300 45),Z7079,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3047⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4906 u14 14) u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1657,Z6162,Z1657,Z1657⟩,⟨(R u113 Z2515 113),(R Z7317 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1156 23),(R (R Z5120 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u104 Z1984 104),(R (R Z6685 u64 64) u128 128),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2754,(R Z7573 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z300,(R (R (R Z4050 u14 14) u76 76) u78 78),Z300,Z300⟩,⟨Z1353,Z5214,Z1353,Z1353⟩,⟨Z2205,Z6898,Z2205,Z2205⟩,⟨(R u113 Z2934 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4432,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1492 29),Z5842,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2322 109),(R (R Z7157 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z927,(R Z4936 u76 76),Z927,Z927⟩,⟨Z1768,(R (R Z6246 u16 16) u88 88),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z7354 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3434⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨(R u23 Z1203 23),(R (R Z5137 u14 14) u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2041,Z6724,Z2041,Z2041⟩,⟨Z2779,Z7630,Z2779,Z2779⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4132 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1390,Z5272,Z1390,Z1390⟩,⟨(R u107 Z2228 107),Z6943,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2979⟩,⟨⟨Z724,(R (R (R Z4733 u14 14) u76 76) u78 78),Z724,Z724⟩,⟨(R u29 Z1576 29),Z6032,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2358 109),(R (R Z7201 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3158⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z4988 u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u107 Z1827 107),Z6334,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z7398,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z1104 30),(R (R Z5060 u14 14) u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u104 Z1880 104),(R Z6474 u88 88),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u84 Z2664 84),Z7471,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1305 u93 93),(R (R Z5167 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u104 Z2094 104),(R Z6776 u16 16),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2821,(R Z7671 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4168 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1419,Z5611,Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z7019,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z812,Z4800,Z812,Z812⟩,⟨Z1617,Z6114,Z1617,Z1617⟩,⟨(R u104 Z2479 104),(R (R Z7277 u64 64) u128 128),(R u104 Z2479 104),(R u104 Z2479 104)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5094 u14 14) u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z1965 u40 40),(R (R Z6565 u64 64) u128 128),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,(R (R Z3978 u14 14) u78 78),Z277,Z277⟩,⟨(R u30 Z1324 30),(R (R Z5183 u14 14) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2173,(R (R Z6868 u64 64) u128 128),Z2173,Z2173⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7747 u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4220,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u84 Z1454 84),Z5690,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2308 45),Z7104,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z883,(R (R (R Z4912 u14 14) u76 76) u78 78),Z883,Z883⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R Z6170 u16 16),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1160 23),(R (R Z5124 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1994,Z6692,Z1994,Z1994⟩,⟨Z2764,Z7580,Z2764,Z2764⟩⟩,⟨⟨(R u23 Z310 23),(R Z4084 u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1358 u94 94),Z5221,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2212 43),Z6909,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2947,(R (R Z7831 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z579,Z4556,Z579,Z579⟩,⟨(R u30 (R u29 Z1524 29) 30),Z5956,(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R u109 Z2326 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u84 Z971 84),(R Z4959 u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1775,(R Z6274 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R Z7372 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3460⟩⟩,⟨⟨⟨Z156,Z3817,Z156,Z156⟩,⟨(R u23 Z1210 23),(R (R Z5151 u14 14) u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u104 Z2078 104),Z6733,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2783,(R Z7635 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z359,(R (R Z4140 u14 14) u78 78),Z359,Z359⟩,⟨Z1395,Z5298,Z1395,Z1395⟩,⟨(R u107 Z2233 107),(R Z6959 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2986⟩,⟨⟨(R Z749 u16 16),(R (R Z4753 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1580 23),Z6046,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2381 u78 78),Z7212,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3201⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z4997 u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1840,Z6352,Z1840,Z1840⟩,⟨(R u113 Z2612 113),Z7419,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1109 30),(R (R Z5065 u14 14) u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u45 Z1892 45),(R Z6484 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2669 84),(R (R Z7487 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1309,(R (R Z5171 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u104 Z2098 104),Z6790,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R Z2835 u87 87),(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4176 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,Z5623,Z1426,Z1426⟩,⟨(R u107 Z2271 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4812,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6124 u88 88),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2507 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5098 u14 14) u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 Z1970 104),(R (R Z6628 u64 64) u128 128),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u113 Z2725 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z289,Z4000,Z289,Z289⟩,⟨Z1336,(R (R Z5187 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2178,(R (R Z6883 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u104 Z2872 104),(R (R Z7762 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4236,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u30 (R u29 Z1468 29) 30),Z5697,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u45 Z2312 45),(R Z7113 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4916 u14 14) u76 76) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6194,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1164 23),(R (R Z5129 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2018 u40 40),(R (R Z6705 u64 64) u128 128),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2771,Z7609,Z2771,Z2771⟩⟩,⟨⟨Z335,(R Z4104 u76 76),Z335,Z335⟩,⟨Z1381,Z5252,Z1381,Z1381⟩,⟨(R u43 Z2217 43),(R (R Z6920 u16 16) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2962,(R (R Z7850 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z589,Z4576,Z589,Z589⟩,⟨(R u30 Z1532 30),(R Z5982 u88 88),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2330 45),(R Z7178 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z1018 84),(R Z4965 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1781,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3828,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1217,(R (R Z5155 u14 14) u78 78),Z1217,Z1217⟩,⟨(R u104 Z2082 104),Z6745,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2787,(R Z7644 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4144 u14 14) u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1403,Z5438,Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R Z6972 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2990⟩,⟨⟨Z755,(R (R Z4759 u14 14) u78 78),Z755,Z755⟩,⟨(R u29 Z1584 29),(R Z6056 u88 88),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7227 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R Z5020 u76 76),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R Z1858 u40 40),Z6372,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2617 113),(R Z7429 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1113 30),(R (R Z5069 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u109 Z1924 109),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2673 84),Z7499,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z263,Z3880,Z263,Z263⟩,⟨(R u30 Z1314 30),(R (R Z5175 u14 14) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6810,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2839 u87 87),(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z459,(R (R Z4180 u14 14) u78 78),Z459,Z459⟩,⟨Z1440,Z5641,Z1440,Z1440⟩,⟨(R Z2294 u76 76),Z7050,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4891,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u30 Z1626 30),Z6140,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2511 113),(R Z7304 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1152 23),(R (R Z5115 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1979,Z6676,Z1979,Z1979⟩,⟨Z2745,(R (R Z7565 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z296,Z4032,Z296,Z296⟩,⟨Z1343,(R (R Z5191 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2201,Z6888,Z2201,Z2201⟩,⟨(R u113 Z2921 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4342,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R u29 Z1474 29) 30),Z5786,(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨(R u109 Z2316 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3093⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4920 u14 14) u76 76) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1742,(R (R Z6230 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z7345 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1170 23),(R (R Z5133 u14 14) u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u104 Z2025 104),(R Z6715 u16 16),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2775,Z7623,Z2775,Z2775⟩⟩,⟨⟨Z348,(R (R Z4124 u14 14) u78 78),Z348,Z348⟩,⟨Z1385,Z5268,Z1385,Z1385⟩,⟨(R u43 Z2224 43),Z6933,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2973⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4604,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1572,Z6020,Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R Z7185 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1029 84),(R Z4983 u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1807,(R Z6302 u88 88),Z1807,Z1807⟩,⟨(R u49 Z2576 49),(R Z7392 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3843,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1255 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2086 104),(R (R Z6763 u64 64) u128 128),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u23 Z2797 23),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4152 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1409,Z5451,Z1409,Z1409⟩,⟨(R u43 Z2243 43),(R Z6978 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2994⟩,⟨⟨Z764,(R (R Z4763 u14 14) u78 78),Z764,Z764⟩,⟨(R u29 Z1588 29),Z6086,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7235 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z1091 u87 87),(R Z5037 u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z1864 104),Z6420,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2645,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2645,Z2645⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1098,(R Z5048 u76 76),Z1098,Z1098⟩,⟨(R u104 Z1876 104),(R Z6454 u88 88),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u84 Z2661 84),(R (R Z7452 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1301 u93 93),(R (R Z5164 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u104 Z2091 104),(R Z6772 u16 16),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2816,(R Z7665 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4163 u14 14) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1414,Z5507,Z1414,Z1414⟩,⟨(R u43 Z2248 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2999⟩,⟨⟨Z775,Z4769,Z775,Z775⟩,⟨Z1604,Z6102,Z1604,Z1604⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7255,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,(R (R Z5090 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1943,Z6558,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z7510 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3885,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u30 Z1320 30),(R (R Z5180 u14 14) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R (R Z7726 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z495,Z4196,Z495,Z495⟩,⟨(R u84 Z1448 84),Z5669,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2301 45),(R (R Z7081 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3052⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4908 u14 14) u76 76) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z6165 u64 64) u128 128),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2516 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1157 23),(R (R Z5121 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u104 Z1985 104),(R (R Z6686 u64 64) u128 128),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2757,(R Z7574 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u23 Z306 23),(R (R (R Z4052 u14 14) u76 76) u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1354 u94 94),Z5215,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2206,(R (R Z6900 u64 64) u128 128),Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4452,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 (R u29 Z1520 29) 30),Z5854,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u109 Z2323 109),Z7164,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z934,(R Z4954 u76 76),Z934,Z934⟩,⟨Z1771,(R (R Z6248 u16 16) u88 88),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z7358 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3436⟩⟩,⟨⟨⟨Z146,Z3800,Z146,Z146⟩,⟨(R u23 Z1204 23),(R (R Z5148 u14 14) u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2048,Z6728,Z2048,Z2048⟩,⟨Z2780,(R (R Z7631 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z353,(R (R Z4137 u14 14) u78 78),Z353,Z353⟩,⟨Z1391,Z5294,Z1391,Z1391⟩,⟨(R u107 Z2229 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2983⟩,⟨⟨(R Z746 u16 16),(R Z4736 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1577 23),Z6034,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2360 109),(R Z7203 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u30 Z3176 30)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z4989 u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u107 Z1828 107),Z6338,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z7399 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z5061 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u104 Z1882 104),(R Z6476 u88 88),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2665,(R (R Z7473 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z231 65),Z3864,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1306 u93 93),(R (R Z5168 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u104 Z2095 104),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2827,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4170 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,Z5614,Z1420,Z1420⟩,⟨(R u43 Z2252 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z813,Z4801,Z813,Z813⟩,⟨(R (R Z1619 u87 87) u93 93),Z6116,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2484 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R (R Z5095 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1966 u40 40),(R (R Z6566 u64 64) u128 128),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2718 113),Z7543,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z283,(R (R Z3980 u14 14) u78 78),Z283,Z283⟩,⟨(R u30 Z1325 30),(R (R Z5184 u14 14) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2175,(R (R Z6877 u64 64) u128 128),Z2175,Z2175⟩,⟨(R (R Z2866 u40 40) u64 64),Z7749,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4224,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u84 Z1457 84),Z5692,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2309 45),(R (R Z7106 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4913 u14 14) u76 76) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),Z6174,(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2520 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1161 23),(R (R Z5125 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1996,Z6694,Z1996,Z1996⟩,⟨Z2768,(R (R Z7587 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u23 Z320 23),(R Z4088 u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1359 u94 94),Z5245,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2213 43),Z6913,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2957,(R (R Z7845 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R Z586 u16 16),Z4560,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 (R u29 Z1526 29) 30),(R Z5966 u16 16),(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u109 Z2327 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3105⟩,⟨⟨(R u84 Z972 84),(R Z4960 u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1778,(R Z6278 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2553 113),(R Z7374 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3462⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨(R u23 Z1211 23),(R (R Z5152 u14 14) u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u104 Z2079 104),Z6735,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2784,(R Z7638 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z365,(R (R Z4141 u14 14) u78 78),Z365,Z365⟩,⟨Z1397,Z5300,Z1397,Z1397⟩,⟨(R u107 Z2234 107),Z6961,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2987⟩,⟨⟨Z750,(R (R Z4755 u14 14) u78 78),Z750,Z750⟩,⟨(R u23 Z1581 23),Z6048,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7214 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R Z4999 u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1841,(R Z6354 u88 88),Z1841,Z1841⟩,⟨(R u113 Z2613 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1110 30),(R (R Z5066 u14 14) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u45 Z1898 45),(R Z6486 u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u84 Z2670 84),(R (R Z7488 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1310,(R (R Z5172 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u104 Z2099 104),(R (R Z6792 u64 64) u128 128),(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R Z2836 u87 87),(R Z7683 u88 88),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4177 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1429,Z5629,Z1429,Z1429⟩,⟨(R u107 Z2273 107),(R (R Z7035 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4835,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R Z1623 u87 87),Z6126,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2508 113),(R Z7296 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1149 23),(R (R Z5099 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u104 Z1972 104),Z6640,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u113 Z2726 113),Z7561,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z292,Z4012,Z292,Z292⟩,⟨Z1337,(R (R Z5188 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2179,(R Z6885 u16 16),Z2179,Z2179⟩,⟨(R u104 Z2878 104),Z7763,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z512,Z4240,Z512,Z512⟩,⟨(R u30 (R u29 Z1471 29) 30),Z5701,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u109 Z2313 109),(R Z7115 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z908,(R (R (R Z4917 u14 14) u76 76) u78 78),Z908,Z908⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6218,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1166 23),(R (R Z5130 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2020 u40 40),(R (R Z6706 u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2772,Z7610,Z2772,Z2772⟩⟩,⟨⟨Z341,(R Z4108 u76 76),Z341,Z341⟩,⟨Z1382,Z5253,Z1382,Z1382⟩,⟨(R u43 Z2221 43),(R Z6929 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2965,(R (R Z7851 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z590 u16 16),Z4584,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1534 30),(R Z5984 u88 88),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2331 45),(R Z7181 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u84 Z1019 84),(R Z4979 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1782,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R Z7388 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3829,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1221,(R (R Z5156 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u104 Z2083 104),(R (R Z6747 u64 64) u128 128),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R u23 Z2794 23),(R Z7648 u88 88),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4149 u14 14) u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1404,Z5441,Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R Z6974 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2991⟩,⟨⟨Z756,(R (R Z4760 u14 14) u78 78),Z756,Z756⟩,⟨(R u29 Z1585 29),Z6058,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7228 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z1078,(R Z5022 u76 76),Z1078,Z1078⟩,⟨(R Z1859 u40 40),Z6392,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2626,(R Z7430 u88 88),Z2626,Z2626⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3660,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5070 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u109 Z1925 109),(R (R Z6530 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2674 84),(R (R Z7500 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z268 u14 14),Z3881,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1315,(R (R Z5176 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6817 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2840,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z463,(R (R Z4182 u14 14) u78 78),Z463,Z463⟩,⟨(R u84 Z1441 84),Z5643,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R (R Z7056 u16 16) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4899,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1627 30),Z6141,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2512 113),(R Z7305 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1153 23),(R (R Z5117 u14 14) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u104 Z1981 104),Z6678,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2748,(R Z7567 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z297 u78 78),Z4036,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1347,(R (R Z5192 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2202,(R Z6889 u88 88),Z2202,Z2202⟩,⟨(R u113 Z2924 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4354,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 (R u29 Z1475 29) 30),Z5802,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u109 Z2317 109),Z7149,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3094⟩,⟨⟨(R u84 Z923 84),(R Z4922 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1754,(R Z6234 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z7350 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1171 23),(R (R Z5134 u14 14) u78 78),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u104 Z2028 104),Z6718,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2776,(R (R Z7626 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4129 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1387,Z5269,Z1387,Z1387⟩,⟨(R u43 Z2225 43),(R Z6934 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2975⟩,⟨⟨(R u109 Z657 109),Z4678,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1573 29),Z6022,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2337 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u84 Z1030 84),(R Z4985 u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u107 Z1815 107),(R Z6304 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2578 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3493⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3848,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1273 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u104 Z2087 104),(R Z6766 u16 16),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R u23 Z2802 23),(R Z7660 u88 88),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z384,(R (R Z4154 u14 14) u78 78),Z384,Z384⟩,⟨Z1410,Z5453,Z1410,Z1410⟩,⟨(R u43 Z2244 43),(R Z6980 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2995⟩,⟨⟨Z767,(R (R Z4764 u14 14) u78 78),Z767,Z767⟩,⟨(R u23 Z1589 23),Z6092,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2435,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2435,Z2435⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z1093 u93 93),(R Z5042 u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1866,Z6440,Z1866,Z1866⟩,⟨(R Z2650 u20 20),Z7434,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40185 ok40185)
