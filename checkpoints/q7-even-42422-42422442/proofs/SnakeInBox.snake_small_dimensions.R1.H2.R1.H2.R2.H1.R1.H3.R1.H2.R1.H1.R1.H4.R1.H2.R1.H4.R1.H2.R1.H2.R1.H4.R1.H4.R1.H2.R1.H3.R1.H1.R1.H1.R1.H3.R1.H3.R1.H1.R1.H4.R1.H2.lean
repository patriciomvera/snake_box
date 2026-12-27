import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s28806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 9371846792941266337816) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 9371864829330008408128) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 6789194534027151147028) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13490266249) (lf 3449251) (lf 13490266249) (lf 13490266249)) (node (lf 95119232770189) (lf 954868679756480540) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843401) (lf 1004399483054063624) (lf 1843401) (lf 1843401)) (node (lf 1144046262788341966) (lf 6494001601647080685604) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1204243) (lf 11274838056) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 9150485867354883948574) (lf 1466515) (lf 1466515)) (node (lf 14564270233) (lf 14966816828) (lf 14564270233) (lf 14564270233)) (node (lf 2023655) (lf 9003074060844199149628) (lf 2023655) (lf 2023655))) (node (node (lf 33537050976269) (lf 1135030264486920288) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341855) (lf 8855364991469339918380) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 1044923083876270092) (lf 1925351) (lf 1925351)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 9371954879332323426328) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 9371873840927309676616) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1044925284241702948) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1135019264605519900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134704738771141) (lf 14966423564) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194345) (lf 129753378816036) (lf 16175194345) (lf 16175194345))) (node (node (lf 117108257235077) (lf 15033172003) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023593) (lf 9298239963929923944478) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 6493884492663606050824) (lf 1728715) (lf 1728715)) (lf 1121530463204868280)) (node (node (lf 8191210140627843072142) (lf 1134990677302804504) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047702584) (lf 136352327729216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 6936741460621285212172) (lf 7852564549) (lf 7852564549)) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 1116979577059786780) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758931085) (lf 9372081008709192351820) (lf 13758931085) (lf 13758931085)) (node (lf 139104127639757) (lf 1098971778305130538) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 107212987154460) (lf 1171471) (lf 1171471)) (node (lf 7449436175) (lf 1144052852273938460) (lf 7449436175) (lf 7449436175)) (node (lf 103367511432038938879508502) (lf 129756533358700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306045013) (lf 107763548586026) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546515) (lf 17046683715) (lf 10671546515) (lf 10671546515)) (node (lf 12819341491) (lf 7379562412976084877352) (lf 12819341491) (lf 12819341491)) (node (lf 15101305045) (lf 8560027915313891016712) (lf 15101305045) (lf 15101305045)) (lf 68727732084797)) (node (node (lf 417827) (lf 8855193843688383250456) (lf 417827) (lf 417827)) (node (lf 869299194036617376) (lf 138552156323916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638257863) (lf 9002857861673805905932) (lf 15638257863) (lf 15638257863)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 33538124898317) (lf 1008900880973791260) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 9371954912317672259668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1044939577892864062) (lf 1957999) (lf 1957999))) (node (node (lf 11879440521) (lf 10603487262) (lf 11879440521) (lf 11879440521)) (node (lf 62126769446957) (lf 105563719991326) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901717) (lf 14161362986) (lf 8120901717) (lf 8120901717)) (node (lf 1135041812513980628) (lf 9003074054247129382960) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7969822186296669536392) (lf 1144024269602144328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372394033306) (lf 9298275998224501112872) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457348696) (lf 129751499767816) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902529118)) (node (node (lf 8412490009117514285188) (lf 113259898847256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 139653010145376) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751456828358694338600) (lf 1071944681774759950) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211577)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 9371864807339775852568) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527523827993837576) (lf 8265096213702441074752) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9150666052578913616040) (lf 96766955749396) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 1144019866924613660) (lf 103915728511141) (lf 103915728511141)) (node (lf 696403) (lf 116009215295500) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 6936741473815424745508) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82814444134824463330082835) (lf 1134999473395925027) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819308711) (lf 9298077834343338311710) (lf 12819308711) (lf 12819308711)) (node (lf 761883) (lf 14161576004) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 8707746012778725933118) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998020038606860) (lf 1144046259834699888) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 8855446056262632734764) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 10738565132) (lf 1925283) (lf 1925283)) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 9298275989428408090648) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 9372026963314640552008) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 792724804620124198) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652997285959254020) (lf 10939990040) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449485355) (lf 1144027563506122780) (lf 7449485355) (lf 7449485355)) (node (lf 9003002018649834406036) (lf 950362885400789012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 8560081975002093977638) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954846693886673028) (lf 16107044899) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1405189058732695592) (lf 9372080983420424912926) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 9224371956932425629850) (lf 720654014831771656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523833459)) (node (node (lf 123705863954585) (lf 86871619387416) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421873) (lf 113263120072776) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241477) (lf 6789194529629104635916) (lf 15638241477) (lf 15638241477)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 900812289282998300) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 9371900865823608832078) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 1062946279820984368) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301854223) (lf 1597468) (lf 5301854223) (lf 5301854223)) (node (lf 7449600015) (lf 8855193846986918133790) (lf 7449600015) (lf 7449600015)) (node (lf 1728711) (lf 1826976) (lf 1728711) (lf 1728711)) (node (lf 13724936101522781798484) (lf 8707691961886615994416) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237127) (lf 954870336271843392) (lf 1237127) (lf 1237127)) (node (lf 12685041819) (lf 9371810772940340330536) (lf 12685041819) (lf 12685041819)) (node (lf 16980353237) (lf 91268592222216) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675216444)) (node (node (lf 1466531) (lf 94568200896536) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 131955220676686) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 107761535320076) (lf 15503777959) (lf 15503777959)) (lf 3211559))) (node (node (node (lf 9740205152082650513412) (lf 3441009) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 13422362652) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101190345) (lf 9298276022413756923988) (lf 15101190345) (lf 15101190345)) (node (lf 7584211023) (lf 1062957274937262148) (lf 7584211023) (lf 7584211023))) (node (node (lf 1450127) (lf 864777994168983582) (lf 1450127) (lf 1450127)) (node (lf 132503030833321) (lf 116558836432926) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288921) (lf 950367285326413872) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 8560136028093227171896) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080612379) (lf 1135019269370642508) (lf 2080612379) (lf 2080612379)) (node (lf 68723839311901) (lf 112161729380396) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 6493920523659648335884) (lf 15101304993) (lf 15101304993)) (lf 115457101795695841518534718)) (node (node (lf 10847144904496058220550) (lf 136349643374616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 138555109113976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 765699907515662356) (lf 132506789404873) (lf 132506789404873)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 8265096191712208519192) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012041) (lf 9371900858127027437632) (lf 15638012041) (lf 15638012041)) (node (lf 7449960523) (lf 9002893894868871446548) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 1008916274136809500) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 1004399483322499084) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 7010555471708161441828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 1008913530458210348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096216887446) (lf 8855392005370522796062) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 614427) (lf 15571083368) (lf 614427) (lf 614427)) (node (lf 13872496543862660726840) (lf 129755526299716) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777399830) (lf 756688302966538264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 9298276000423524368428) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289445) (lf 10603446300) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 9298086866831360507980) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 11141382182) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017453136196747268) (lf 900827138058944536) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228259855) (lf 1117015860944044060) (lf 4228259855) (lf 4228259855)) (node (lf 974937) (lf 14161182740) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 129753513033766) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910035) (lf 16644333688) (lf 1677910035) (lf 1677910035)) (node (lf 12416524441) (lf 112161460944936) (lf 12416524441) (lf 12416524441)) (node (lf 8389402717) (lf 765699906710355976) (lf 8389402717) (lf 8389402717)) (lf 16980599019)) (node (node (lf 12953329817) (lf 8264852997332330070040) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171377) (lf 136352864600136) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 8707655913298387664908) (lf 15906676901) (lf 15906676901)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 1080956277062172700) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9298239990318203011150) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1062950677867495480) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706439) (lf 116559171977244) (lf 13892706439) (lf 13892706439)) (node (lf 3288703017) (lf 94568603549726) (lf 3288703017) (lf 3288703017)) (node (lf 1826967) (lf 1044957720103157796) (lf 1826967) (lf 1826967)) (node (lf 139104933028069) (lf 8560136023695180660784) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819259563) (lf 8855355982071061905448) (lf 12819259563) (lf 12819259563)) (node (lf 1040479) (lf 8560081958509419560968) (lf 1040479) (lf 1040479)) (lf 139104664527037)) (node (node (lf 88255274378863047984037892) (lf 8264916047727113371672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 9003074034455920082956) (lf 62129454227529) (lf 62129454227529)) (lf 3359023))) (node (node (node (lf 10268778631) (lf 3391859) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416781) (lf 15033171996) (lf 59926672416781) (lf 59926672416781)) (node (lf 1843407) (lf 9372026976508780085344) (lf 1843407) (lf 1843407)) (node (lf 132507192090831) (lf 1071984265401319528) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879587981) (lf 918841536971112478) (lf 11879587981) (lf 11879587981)) (node (lf 12953460905) (lf 138549069316126) (lf 12953460905) (lf 12953460905)) (node (lf 15101272277) (lf 14966718512) (lf 15101272277) (lf 15101272277)) (node (lf 16712130803) (lf 129754720993336) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080595979) (lf 1080980466318344259) (lf 2080595979) (lf 2080595979)) (node (lf 16980123837) (lf 131952938975276) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 738678309214519308) (lf 942183) (lf 942183)) (lf 1148553160883421374)) (node (node (lf 1035920284480454790) (lf 7527136356769936703512) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 7600959383852160712768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 882793497827508244) (lf 136905372803301) (lf 136905372803301)) (lf 3522881)))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 9371900836136794882072) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996939) (lf 8855355999663247949896) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 130851816718356) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 927853678659469340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327135043605) (lf 1062965519932293132) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921200) (lf 101166076067876) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 46731190509573) (lf 13691805772) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974287171734) (lf 8855446048566051340318) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2056413) (lf 15973736558) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933496) (lf 134155988795496) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014031999119) (lf 918817891967795224) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356260913) (lf 113262583201856) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258149) (lf 8560036924712169029644) (lf 7047258149) (lf 7047258149)) (lf 3391763))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 128105521225897) (lf 927828389891653660) (lf 128105521225897) (lf 128105521225897)) (node (lf 13758980293) (lf 9150666036628746534988) (lf 13758980293) (lf 13758980293)) (node (lf 110016824868412175078228012) (lf 846770199171924010) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11610988677) (lf 1080947480969371672) (lf 11610988677) (lf 11610988677)) (node (lf 2886000655) (lf 1135039055815114780) (lf 2886000655) (lf 2886000655)) (node (lf 778263) (lf 122607358967856) (lf 778263) (lf 778263)) (node (lf 2007157) (lf 96768432144426) (lf 2007157) (lf 2007157))) (node (node (lf 2080563207) (lf 16912769148) (lf 2080563207) (lf 2080563207)) (node (lf 136902151184553) (lf 131952670539816) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241820701) (lf 1071944681372106760) (lf 6241820701) (lf 6241820701)) (lf 2089211)) (node (node (lf 1008911880453079192) (lf 9371657641756916432920) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 116561923440716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449944167) (lf 8707691942095406694412) (lf 7449944167) (lf 7449944167)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3359083) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416811) (lf 11543085084) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879339913230) (lf 9372081009808703979598) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855504637150434525356) (lf 1062952876890751036) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805698701) (lf 136352529055772) (lf 10805698701) (lf 10805698701)) (node (lf 7583703081) (lf 8264916051025648255006) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002143725928598) (lf 14966620196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9298276040563618513108) (lf 104465416306736) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330573028832560971784) (lf 1008916280780783688) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126004373065187498) (lf 9298167911833444024360) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2089183) (lf 8560136001704948105224) (lf 2089183) (lf 2089183)) (lf 1139548160517701820)) (node (node (lf 125905692598437) (lf 9371720692151699734552) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 139652204838996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 747685508603494414) (lf 62129453998121) (lf 62129453998121)) (lf 3309873))) (node (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (node (lf 59927477723149) (lf 17046683676) (lf 59927477723149) (lf 59927477723149)) (node (lf 16175079629) (lf 9372063014101892137072) (lf 16175079629) (lf 16175079629)) (node (lf 9372026984762366017742) (lf 1099008062188847212) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1319049) (lf 1135014319085289502) (lf 1319049) (lf 1319049)) (node (lf 1080969475564863656) (lf 9298023791147809767454) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101272265) (lf 1062965523153518652) (lf 15101272265) (lf 15101272265)) (node (lf 17114783987) (lf 8707746011679214305340) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269907) (lf 1144030864524427348) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 8265042159511796252716) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 828750301762093068) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 22542605918217) (lf 9371810764144247308312) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 7822338327135587500096) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803241) (lf 10738630676) (lf 136905372803241) (lf 136905372803241)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3408201) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 8855355973274968883224) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 7822347334334842257472) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 6936768486617095995412) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261243017) (lf 3473785) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 1008911876090232860) (lf 130303739125925) (lf 130303739125925)) (node (lf 1974473) (lf 1044957718224109576) (lf 1974473) (lf 1974473)) (node (lf 1144045712696983758) (lf 8560036937906308562980) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (node (lf 1990835) (lf 9298059819944828796958) (lf 1990835) (lf 1990835)) (node (lf 16711884953) (lf 1044951125180874820) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 129754989428796) (lf 2039929) (lf 2039929))) (node (node (lf 10478020865789331144716) (lf 1144037463741677664) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581247) (lf 8265096202707324796972) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1062937482385784844) (lf 1892547) (lf 1892547)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 9150666008041444212760) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772278987) (lf 8265096218100487585864) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1098968479770247204) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143932939) (lf 3506559) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288686631) (lf 1144026463994478620) (lf 3288686631) (lf 3288686631)) (node (lf 134704738771093) (lf 116009215361044) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 134151425392676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83572884127876) (lf 15033720928) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023577) (lf 9372026940224896368670) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 6936606350433440595976) (lf 2056403) (lf 2056403)) (lf 2056315)) (node (node (lf 8191210140077751713934) (lf 1143997876691763224) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 138551351017536) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 8707628891700623392780) (lf 6778560549) (lf 6778560549)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034107016) (lf 1134993975837704220) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906611405) (lf 8855392031758801862734) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 11409817642) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080497675) (lf 92369915805724) (lf 2080497675) (lf 2080497675)) (node (lf 4228177935) (lf 92369580261406) (lf 4228177935) (lf 4228177935)) (node (lf 1777875) (lf 134154579869812) (lf 1777875) (lf 1777875)) (node (lf 68727329300565) (lf 127554758180906) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237139) (lf 17047249022) (lf 1237139) (lf 1237139)) (node (lf 12819341483) (lf 7527136365566029725736) (lf 12819341483) (lf 12819341483)) (node (lf 15101305037) (lf 90169080578056) (lf 15101305037) (lf 15101305037)) (lf 68727329366077)) (node (node (lf 1351843) (lf 9150341748868272947224) (lf 1351843) (lf 1351843)) (node (lf 869298094524989600) (lf 139651667968076) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638257831) (lf 103363488743436) (lf 15638257831) (lf 15638257831)) (lf 3309861))) (node (node (node (lf 22541666164743) (lf 3342701) (lf 22541666164743) (lf 22541666164743)) (node (lf 59927477723179) (lf 1080958476085461020) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893214409) (lf 9150666041026793046100) (lf 13893214409) (lf 13893214409)) (node (lf 69826572574827) (lf 1098982773421408318) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171593) (lf 10940039198) (lf 1171593) (lf 1171593)) (node (lf 62126769446953) (lf 109961766567966) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973385241) (lf 950362887279837232) (lf 5973385241) (lf 5973385241)) (node (lf 1135043461982748884) (lf 129754184122416) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7969822190145161576584) (lf 1008918479804039244) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548349) (lf 9372080988917983051816) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 720654015100207116) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902398014)) (node (node (lf 1026913085091496068) (lf 116558433779736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747289221) (lf 136355548954736) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807751488355205487591464) (lf 96766553096206) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195197)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 8855364980474223640600) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098123534344) (lf 8855392024062220468288) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449976939) (lf 8707709960891962720276) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3375485) (lf 2885787659) (lf 2885787659)) (node (lf 97318390243469) (lf 918844280247222300) (lf 97318390243469) (lf 97318390243469)) (node (lf 942163) (lf 950349690724188172) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 8707628904894762926116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 1134999473396146216) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 9371864810638310735902) (lf 12819308695) (lf 12819308695)) (node (lf 1007699) (lf 1062977069569114216) (lf 1007699) (lf 1007699)) (node (lf 13872496543863466164280) (lf 129755123646526) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478164998020038557708) (lf 1135043458626453624) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114341567) (lf 9371954890327439704108) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 6272631652368769122316) (lf 1990851) (lf 1990851)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 9372062965723380514840) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 9298276015816687157320) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930661) (lf 828753601639153702) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887797112474035109892) (lf 10201096216) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4228259879) (lf 1080980466318344220) (lf 4228259879) (lf 4228259879)) (node (lf 9002984002601856041108) (lf 1044951121959649300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177905) (lf 96768163708966) (lf 16175177905) (lf 16175177905))) (node (node (lf 116558232961156) (lf 16107044931) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526441) (lf 94569274638376) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 7010429355525432049672) (lf 1810525) (lf 1810525)) (lf 8523833451)) (node (node (lf 12953329823) (lf 7379409281792660979736) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389105) (lf 116561655005256) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 6936768482219049484300) (lf 15638241445) (lf 15638241445)) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 918826688060915740) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 8855446074954330406990) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 1098975076840013872) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593097067773902854) (lf 107215269134364) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11142328850567661961254) (lf 9150341752166807830558) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 2023635) (lf 1004393987374891044) (lf 2023635) (lf 2023635)) (node (lf 139104933028083) (lf 9002839867066505691184) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 16845873331) (lf 7527172394363048755240) (lf 16845873331) (lf 16845873331)) (node (lf 16980353229) (lf 93467615510536) (lf 16980353229) (lf 16980353229)) (lf 14020088513050138345532)) (node (node (lf 1351717) (lf 7379472332187444281368) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 136353267253326) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 8707908114877520871436) (lf 1908841) (lf 1908841)) (lf 3326247))) (node (node (node (lf 79791760605869319544422404) (lf 3457393) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 13690830876) (lf 59926672416805) (lf 59926672416805)) (node (lf 16174932169) (lf 9372062998708729348180) (lf 16174932169) (lf 16174932169)) (node (lf 8523735147) (lf 1071964474192019524) (lf 8523735147) (lf 8523735147))) (node (node (lf 10805682313) (lf 864777994370547742) (lf 10805682313) (lf 10805682313)) (node (lf 12953460909) (lf 123155906297886) (lf 12953460909) (lf 12953460909)) (node (lf 8120901705) (lf 1044957720908464176) (lf 8120901705) (lf 8120901705)) (node (lf 8121147495) (lf 103366441533496) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378259) (lf 1144026468625399884) (lf 1946378259) (lf 1946378259)) (node (lf 68723570745373) (lf 113261241024556) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976714764448) (lf 6936642381429482881036) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1148555360443678942)) (node (node (lf 11342766215) (lf 138548666662936) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 139654620758136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 792721505279934484) (lf 136904835915977) (lf 136904835915977)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 8855392002071987912728) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262138234951729288) (lf 9371954901322555981888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 109412288176133265261412394) (lf 9003056024455457079316) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 1080973869248479260) (lf 103915460010125) (lf 103915460010125)) (node (lf 1990867) (lf 950362884863918092) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992432) (lf 8560081973902582349860) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270054) (lf 9150539910550412492830) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1007643) (lf 1099008065611399276) (lf 1007643) (lf 1007643)) (node (lf 13872496542763149099064) (lf 130855037943876) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777399822) (lf 10200776728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 9372062976718496792620) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 9002749775282748817420) (lf 7315726437) (lf 7315726437)) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 101716168319113) (lf 864777994168942620) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601153092) (lf 8855446073854818779212) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792233005) (lf 792727003643379754) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797121271134789636) (lf 954870333587488792) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7449600049) (lf 1135030259721961500) (lf 7449600049) (lf 7449600049)) (node (lf 729111) (lf 14966489108) (lf 729111) (lf 729111)) (node (lf 111830139851395719213236274) (lf 6789194546121779052586) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080579607) (lf 16643981379) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 113260972589096) (lf 16711622825) (lf 16711622825)) (node (lf 6510321693) (lf 792721504474628104) (lf 6510321693) (lf 6510321693)) (lf 2072827)) (node (node (lf 15100813465) (lf 8855148807692109463576) (lf 15100813465) (lf 15100813465)) (node (lf 106115557171361) (lf 138551887888456) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 9002803818478277361676) (lf 16443547845) (lf 16443547845)) (lf 3408159))) (node (node (node (lf 4764803079) (lf 3260777) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131685) (lf 1116985074618007580) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920488879339946054) (lf 9372026966613175435342) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127393965) (lf 1098979474886524984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13892837519) (lf 116561319460892) (lf 13892837519) (lf 13892837519)) (node (lf 4362477613) (lf 7379472335485979164702) (lf 4362477613) (lf 4362477613)) (node (lf 2023623) (lf 1062965521542905892) (lf 2023623) (lf 2023623)) (node (lf 139104933028053) (lf 8707709976285125509168) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573011789929414664) (lf 1144021520621748288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819194011) (lf 9298077839840896450600) (lf 12819194011) (lf 12819194011)) (node (lf 778271) (lf 96766150443016) (lf 778271) (lf 778271)) (lf 1139548161054703836)) (node (node (lf 10773348921001831055364) (lf 8855211858086892765208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 131955623329876) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 129751768203276) (lf 66527500738633) (lf 66527500738633)) (lf 3457327))) (node (node (node (lf 11342520455) (lf 3178869) (lf 11342520455) (lf 11342520455)) (node (lf 33538124849165) (lf 16107044892) (lf 33538124849165) (lf 33538124849165)) (node (lf 1974479) (lf 9372063005305799114848) (lf 1974479) (lf 1974479)) (node (lf 140203907735759) (lf 1099005863165591656) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1319053) (lf 954870333990141982) (lf 1319053) (lf 1319053)) (node (lf 132504104607913) (lf 139648580960286) (lf 132504104607913) (lf 132504104607913)) (node (lf 14564368585) (lf 14966784056) (lf 14564368585) (lf 14564368585)) (node (lf 17114800375) (lf 134152767569976) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 1080980471888609364) (lf 10671579283) (lf 10671579283)) (node (lf 16980091053) (lf 136350985551916) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 747685508469276684) (lf 843811) (lf 843811)) (lf 3162371)) (node (node (lf 1384489) (lf 7600923333064909127704) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 8855337980866691924032) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899561) (lf 1044923084413141012) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 97318121824421) (lf 8855446045267516456984) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181295691) (lf 9150503904843137646664) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 747687708834709540) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 954875276826345500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632900) (lf 1071979316256817164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 8707709969688055742500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981044251920580612) (lf 13826023502) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107989973884518550) (lf 9298167906335885885470) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810587) (lf 16376291444) (lf 1810587) (lf 1810587)) (node (lf 1121531563521802424) (lf 130857722298476) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8191075032088930599054) (lf 1008889885857382424) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356228145) (lf 116561118134336) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 91268860657676) (lf 7852630117) (lf 7852630117)) (lf 3178773))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 954849988058529820) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871693) (lf 9298239989218691383372) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623227781164) (lf 882798996190953514) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13758472325) (lf 1080971123154092056) (lf 13758472325) (lf 13758472325)) (node (lf 7449436199) (lf 1144046255204073500) (lf 7449436199) (lf 7449436199)) (node (lf 974919) (lf 122607895838776) (lf 974919) (lf 974919)) (node (lf 66528306159701) (lf 8707691958588081111082) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893331) (lf 16912449603) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 136350717116456) (lf 136902151184537) (lf 136902151184537)) (node (lf 8389369933) (lf 10738532360) (lf 8389369933) (lf 8389369933)) (lf 2056435)) (node (node (lf 303139) (lf 92369177608216) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 123158993305676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 101164465455116) (lf 7047274535) (lf 7047274535)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898341) (lf 900814488306286620) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644899552838074382) (lf 8855446078252865290324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368015970476) (lf 1071960076145508412) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11879440525) (lf 138551552344092) (lf 11879440525) (lf 11879440525)) (node (lf 7583834161) (lf 8855211861385427648542) (lf 7583834161) (lf 7583834161)) (node (lf 1777753) (lf 1004399485067329574) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863588) (lf 8707746005082144538672) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6789122479188201341064) (lf 1080973874818842696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004373065187482) (lf 9371954888128416448552) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1826975) (lf 8707709954294892953608) (lf 1826975) (lf 1826975)) (lf 9335178535360133824700)) (node (node (lf 125905424130181) (lf 105563317338136) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747322053) (lf 131956428636256) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500509225) (lf 765699907113009166) (lf 66527500509225) (lf 66527500509225)) (lf 3162419))) (node (node (node (lf 13490004101) (lf 3375481) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292645) (lf 900825483422728220) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843405) (lf 9372081028500401651824) (lf 1843405) (lf 1843405)) (node (lf 1144046262788374758) (lf 15839002732) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1450121) (lf 1144021518340046878) (lf 1450121) (lf 1450121)) (node (lf 168228701880338) (lf 9371810767442782191646) (lf 168228701880338) (lf 168228701880338)) (node (lf 16711950553) (lf 1071979319478042684) (lf 16711950553) (lf 16711950553)) (node (lf 2023667) (lf 107764756545596) (lf 2023667) (lf 2023667))) (node (node (lf 1269899) (lf 1144030866671910996) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 8855337969871575646252) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 846764700271607820) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 57727112241189) (lf 8265042148516679974936) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 8265060184905422045248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789159081) (lf 7010501419716539875348) (lf 132506789159081) (lf 132506789159081)) (lf 3260741))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 9150503878454858579992) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098123534404) (lf 8855365002464456196160) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9150634525732254580904) (lf 7010555462912068419604) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793297612932) (lf 3506553) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884139) (lf 1080969471201902620) (lf 130304812884139) (lf 130304812884139)) (node (lf 1974497) (lf 14966390792) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 91270471270436) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 1080956280485314600) (lf 3422724115) (lf 3422724115)) (node (lf 12819308723) (lf 9371846796239801221150) (lf 12819308723) (lf 12819308723)) (node (lf 761931) (lf 1062965523690389572) (lf 761931) (lf 761931)) (node (lf 66528440393785) (lf 130854501072956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10478164980977407000588) (lf 1117024662070427760) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 8855392013067104190508) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 1071944681640542220) (lf 1990891) (lf 1990891)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 9298239960631389061144) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772246155) (lf 9298113886230101524552) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 11007164452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143932933) (lf 3539327) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228259883) (lf 1008919572671741980) (lf 4228259883) (lf 4228259883)) (node (lf 9003002018649834406084) (lf 950349691261059092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194289) (lf 93469628776486) (lf 16175194289) (lf 16175194289))) (node (node (lf 954846693886673028) (lf 15033172035) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279021593) (lf 9298275992726942973982) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728667) (lf 8559919828922833928200) (lf 1728667) (lf 1728667)) (lf 8523849851)) (node (node (lf 10805829785) (lf 6198817661073102192664) (lf 10805829785) (lf 10805829785)) (node (lf 1441187619047669808) (lf 139650862661696) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 9002776796880513089548) (lf 15906709733) (lf 15906709733)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 1144001175226662940) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 9150539936938691559502) (lf 14832738445) (lf 14832738445)) (node (lf 130307900154029) (lf 828759099197292592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080497671) (lf 107213658325020) (lf 2080497671) (lf 2080497671)) (node (lf 7449600039) (lf 7379454321087469649950) (lf 7449600039) (lf 7449600039)) (node (lf 2023641) (lf 1310803) (lf 2023641) (lf 2023641)) (node (lf 13724936103172250681444) (lf 129753781469226) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671546503) (lf 900827140743299136) (lf 10671546503) (lf 10671546503)) (node (lf 12819341467) (lf 7600923341861002149928) (lf 12819341467) (lf 12819341467)) (node (lf 16980386013) (lf 6494001586253917896712) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675347548)) (node (node (lf 1368227) (lf 9297915701458217795608) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 116562057658446) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 9002866868873060663308) (lf 16040911015) (lf 16040911015)) (lf 3326245))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964941) (lf 1144008871808172060) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174932173) (lf 9298239993616737894484) (lf 16174932173) (lf 16174932173)) (node (lf 69826572574799) (lf 12751994942) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879587983) (lf 10603749406) (lf 11879587983) (lf 11879587983)) (node (lf 11216124835161333661736) (lf 112160789856286) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510288969) (lf 1004406082808283184) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 130853695766576) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161560200) (lf 1080976073842098252) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738221912093) (lf 105564659515436) (lf 35738221912093) (lf 35738221912093)) (node (lf 193520556818524) (lf 9002650696090946486284) (lf 193520556818524) (lf 193520556818524)) (lf 14093884496544365527102)) (node (node (lf 1026915284114751620) (lf 123155503644696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 138554572243056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751488355205353373736) (lf 103363622961166) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 9298086838244058185752) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532535098123517960) (lf 9150539929242110165056) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315742795) (lf 103364025614356) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 3391869) (lf 5033271307) (lf 5033271307)) (node (lf 130304007577765) (lf 927851479636181020) (lf 130304007577765) (lf 130304007577765)) (node (lf 679955) (lf 1004392886252634124) (lf 679955) (lf 679955)) (node (lf 62129722695729) (lf 93469494558756) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403094675) (lf 11543085091) (lf 10403094675) (lf 10403094675)) (node (lf 12416508055) (lf 7822347315643144585246) (lf 12416508055) (lf 12416508055)) (node (lf 679963) (lf 1062977070374420584) (lf 679963) (lf 679963)) (node (lf 13872496543863466033208) (lf 130854635290686) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 9150666019036560490540) (lf 1564831) (lf 1564831)) (node (lf 1990819) (lf 6493992581253686394892) (lf 1990819) (lf 1990819)) (lf 3178765))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222821) (lf 9372080980121890029592) (lf 101716705222821) (lf 101716705222821)) (node (lf 42336231399437) (lf 8855365009061525962828) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 1062940782262845478) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121270128132100) (lf 13087473688) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288653839) (lf 1135023662652096540) (lf 3288653839) (lf 3288653839)) (node (lf 9003002017000365523092) (lf 1062965520469164052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145137) (lf 101166210285606) (lf 16175145137) (lf 16175145137))) (node (node (lf 116558434312324) (lf 16107724912) (lf 116558434312324) (lf 116558434312324)) (node (lf 12953526425) (lf 105564391079976) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 738678308946083848) (lf 6510321749) (lf 6510321749)) (lf 17114833147)) (node (node (lf 15100813471) (lf 7526983234382605828120) (lf 15100813471) (lf 15100813471)) (node (lf 106115691389089) (lf 123158724870216) (lf 106115691389089) (lf 106115691389089)) (node (lf 16443613413) (lf 7231916387398939181068) (lf 16443613413) (lf 16443613413)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 927833887449874460) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629901) (lf 9371954909019137376334) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091565) (lf 11812470832) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480971) (lf 109964249595932) (lf 10671480971) (lf 10671480971)) (node (lf 11142328850567661928462) (lf 9297915704756752678942) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1728663) (lf 1004399484933111844) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 101166881374256) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31337759301641) (lf 1080971125838446656) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684976283) (lf 7822320299542938452008) (lf 12684976283) (lf 12684976283)) (node (lf 794719) (lf 6936768480020026228744) (lf 794719) (lf 794719)) (lf 14020088509751603462204)) (node (node (lf 10773096719422698307588) (lf 7600833261072361553944) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630403) (lf 138552290541646) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 127552744914956) (lf 66528037642343) (lf 66528037642343)) (lf 3162411))) (node (node (node (lf 9740205152083657170950) (lf 3482023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538393350157) (lf 13825064988) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695945) (lf 9372081013107238862932) (lf 1695945) (lf 1695945)) (node (lf 8523735143) (lf 13154648132) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879424137) (lf 878307491057238046) (lf 11879424137) (lf 11879424137)) (node (lf 132504104607917) (lf 131951999451166) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973286937) (lf 1098994319367241776) (lf 5973286937) (lf 5973286937)) (node (lf 8523800691) (lf 9002866893062316474424) (lf 8523800691) (lf 8523800691))) (node (node (lf 1946378251) (lf 1008922877850550356) (lf 1946378251) (lf 1946378251)) (node (lf 1423205656265465900) (lf 116559775957036) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 843877) (lf 8707529812508821061644) (lf 843877) (lf 843877)) (lf 1148555360443547838)) (node (node (lf 15503532199) (lf 139648178307096) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 139654889193596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915945) (lf 828750302298963988) (lf 136904835915945) (lf 136904835915945)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 9150539907251877609496) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 9298239982621621616704) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 127553281785876) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403045515) (lf 3506557) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884133) (lf 1117002666804314140) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728659) (lf 1004406080392364044) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171696) (lf 8707655926492527198244) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 46731190509587) (lf 13087801408) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974287270038) (lf 9298113863140357341214) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825608356753915930) (lf 15839420524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641238713) (lf 129757942218856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613777367054) (lf 864774695634042904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 90169349013516) (lf 7852597349) (lf 7852597349)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160357) (lf 900806791724777500) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052438445024641036) (lf 9298167931624653324364) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016824881924623630630956) (lf 801734202898137130) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11610988683) (lf 1008913529116033048) (lf 11610988683) (lf 11610988683)) (node (lf 7449485327) (lf 1144037459110920220) (lf 7449485327) (lf 7449485327)) (node (lf 974931) (lf 122606553661476) (lf 974931) (lf 974931)) (node (lf 16443662515) (lf 6936768498711723900970) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910023) (lf 16644595832) (lf 1677910023) (lf 1677910023)) (node (lf 16711622809) (lf 116559507521576) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 828750301493657608) (lf 6241820749) (lf 6241820749)) (lf 17114816755)) (node (node (lf 123708011454617) (lf 9150296712871999160344) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557105825) (lf 139651399532616) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443547813) (lf 96766418878476) (lf 16443547813) (lf 16443547813)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350187) (lf 1134999473395925020) (lf 33538393350187) (lf 33538393350187)) (node (lf 12322848423038629232654) (lf 9298276019115222040654) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167116) (lf 12349341752) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 927828394254614662) (lf 123158389325852) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7583703085) (lf 7527046288075924013086) (lf 7583703085) (lf 7583703085)) (node (lf 1630359) (lf 1071979317867429924) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 9002857881465015205936) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988180) (lf 918844288233209928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16845889707) (lf 8855364989270316662824) (lf 16845889707) (lf 16845889707)) (node (lf 1843423) (lf 6936804508817045258248) (lf 1843423) (lf 1843423)) (lf 1139548161054703804)) (node (node (lf 10773348923200854310916) (lf 9150359763266782461976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 136353669906516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 6493920524759159963662) (lf 66528037642313) (lf 66528037642313)) (lf 3211569))) (node (node (node (lf 13490004103) (lf 3195253) (lf 13490004103) (lf 13490004103)) (node (lf 59927477723173) (lf 16643981340) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101173961) (lf 9372081019704308629600) (lf 15101173961) (lf 15101173961)) (node (lf 140203773485263) (lf 15570567272) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1450125) (lf 1080971123556745246) (lf 1450125) (lf 1450125)) (node (lf 16174686377) (lf 7527136360068471586846) (lf 16174686377) (lf 16174686377)) (node (lf 16711885013) (lf 950367286131720252) (lf 16711885013) (lf 16711885013)) (node (lf 16712130791) (lf 8560145037491505184828) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579275) (lf 1117009268907638868) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472877) (lf 138550008840236) (lf 139101174472877) (lf 139101174472877)) (node (lf 106994141370981130044981282) (lf 765699906978791436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195139)) (node (node (lf 26940786663461) (lf 7822284261949826400280) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 9371846814931498893376) (lf 15503794375) (lf 15503794375)) (node (lf 128108474212521) (lf 1062937482922655764) (lf 128108474212521) (lf 128108474212521)) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 9150593950447406153752) (lf 101716168335525) (lf 101716168335525)) (node (lf 99740291179273090748661770) (lf 9298077857433082495048) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846282987) (lf 765702107344224292) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488486540) (lf 1008918473160097820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762089264516544363790356) (lf 1098994316951322636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 103365099356196) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182981046450943836164) (lf 14227767331) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 9371954882630858309662) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 720652915320127496) (lf 2056415) (lf 2056415)) (node (lf 9187586568371679461560) (lf 134156257230956) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191210140627843104918) (lf 1080947480969052184) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222010417) (lf 123158187999296) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693637) (lf 6494019602851450667020) (lf 7315693637) (lf 7315693637)) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 1008893184392282140) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832738501) (lf 9372026965513663807564) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091627) (lf 1044928582776586282) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758734477) (lf 1135014318682636312) (lf 13758734477) (lf 13758734477)) (node (lf 4228210703) (lf 1135043453861691420) (lf 4228210703) (lf 4228210703)) (node (lf 581655) (lf 116011094507580) (lf 581655) (lf 581655)) (node (lf 68727329415253) (lf 8707709972986590625834) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671562903) (lf 16913031292) (lf 10671562903) (lf 10671562903)) (node (lf 136901614182553) (lf 138549740404776) (lf 136901614182553) (lf 136901614182553)) (node (lf 6241755165) (lf 6125057697579801018376) (lf 6241755165) (lf 6241755165)) (lf 2056427)) (node (node (lf 319523) (lf 7379454317788934766616) (lf 319523) (lf 319523)) (node (lf 869299194305118368) (lf 131955086458956) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040927463) (lf 7231970430594467725324) (lf 16040927463) (lf 16040927463)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 918828887084204060) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714383) (lf 9150593983432754987092) (lf 16040714383) (lf 16040714383)) (node (lf 9298226494919463764140) (lf 1098981673909780540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171597) (lf 139651063988252) (lf 1171597) (lf 1171597)) (node (lf 35737416605737) (lf 9150359766565317345310) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288981) (lf 1044957720237375526) (lf 6510288981) (lf 6510288981)) (node (lf 1135043461982863572) (lf 107763951239216) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7969714099905612644488) (lf 1117002671837872200) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004373065121946) (lf 9298239969427482083368) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1843297) (lf 103363220307976) (lf 1843297) (lf 1843297)) (lf 1139544861982818492)) (node (node (lf 774711505958748292) (lf 109961363914776) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125908377215173) (lf 136354475212896) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205487820840) (lf 792721504877281294) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227955))) (node (node (node (lf 11342651529) (lf 3408249) (lf 11342651529) (lf 11342651529)) (node (lf 97318390292621) (lf 918839882200645660) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974477) (lf 9372081032898448162936) (lf 1974477) (lf 1974477)) (node (lf 1080995317913796814) (lf 15973220462) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1450145) (lf 11274616867) (lf 1450145) (lf 1450145)) (node (lf 168232929878050) (lf 8265042151815214858270) (lf 168232929878050) (lf 168232929878050)) (node (lf 15101272217) (lf 1098994320172548156) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 9003056046445689634876) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537051025429) (lf 1080987068958376032) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523358271) (lf 9150485875051465343020) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 855771899526365196) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 26940786663433) (lf 8855337958876459368472) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 8855355995265201438784) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 90169885884436) (lf 136904835670185) (lf 136904835670185)) (lf 3293509))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 9298077831044803428376) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101460469257547055112) (lf 9371873836529263165504) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150666052579047833768) (lf 8707655917696434176020) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 1135012667535654940) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069697327304) (lf 950340894631034892) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 62129856946281) (lf 6494019616045590200356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422773267) (lf 1080971124227833896) (lf 3422773267) (lf 3422773267)) (node (lf 12416606375) (lf 9150503881753393463326) (lf 12416606375) (lf 12416606375)) (node (lf 1007709) (lf 1098994320709419076) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 134153036005436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020038606868) (lf 1135039060579942512) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 9371900847131911159852) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 1098966279404814348) (lf 1925315) (lf 1925315)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 9372026936926361485336) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634004080183119200394) (lf 9298239987019668127816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 765703206855852070) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 10200834072) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288686607) (lf 1080977167783411740) (lf 3288686607) (lf 3288686607)) (node (lf 8117540287063797563540) (lf 950356288330924052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177961) (lf 7010555472807673069606) (lf 16175177961) (lf 16175177961))) (node (node (lf 116558434312338) (lf 15033983072) (lf 116558434312338) (lf 116558434312338)) (node (lf 1405158271937216536) (lf 9372062969021915398174) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 2056347) (lf 76974940848136) (lf 2056347) (lf 2056347)) (lf 8389615723)) (node (node (lf 106113677910169) (lf 6346391613663047041048) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187618913452080) (lf 112163608428616) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443580645) (lf 93467883945996) (lf 16443580645) (lf 16443580645)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 11274616860) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906480269) (lf 9298113889528636407886) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 1044931881311469616) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43432789794823) (lf 1335324) (lf 43432789794823) (lf 43432789794823)) (node (lf 7449403407) (lf 8264898036627138740254) (lf 7449403407) (lf 7449403407)) (node (lf 1777815) (lf 1728672) (lf 1777815) (lf 1777815)) (node (lf 13724918087124272316500) (lf 6936804530807277813808) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1302679) (lf 918841539252813888) (lf 1302679) (lf 1302679)) (node (lf 12685041835) (lf 8855301938875533361192) (lf 12685041835) (lf 12685041835)) (node (lf 14832804045) (lf 8560036922513145774088) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675347516)) (node (node (lf 1400995) (lf 9371702677753190219800) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 123159127523406) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 8707745985290935238668) (lf 16577781927) (lf 16577781927)) (lf 3162407))) (node (node (node (lf 9740061028098481635332) (lf 3375473) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 12885426204) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695949) (lf 9372026969911710318676) (lf 1695949) (lf 1695949)) (node (lf 8523751535) (lf 1044942876427747396) (lf 8523751535) (lf 8523751535))) (node (node (lf 1319055) (lf 13087522846) (lf 1319055) (lf 1319055)) (node (lf 11879686313) (lf 113260301500446) (lf 11879686313) (lf 11879686313)) (node (lf 8120967257) (lf 950363986791481392) (lf 8120967257) (lf 8120967257)) (node (lf 8121147507) (lf 103366038880306) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 1117004870861127756) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 109962706092076) (lf 68723839311917) (lf 68723839311917)) (node (lf 193520556818520) (lf 720657313635139596) (lf 193520556818520) (lf 193520556818520)) (lf 14093884494345342271550)) (node (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 139654083887216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803303) (lf 130851414065166) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 9371873814539030609944) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012101) (lf 9298113881832055013440) (lf 15638012101) (lf 15638012101)) (node (lf 7315742763) (lf 104463537258516) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (node (lf 130304812916909) (lf 954873077803057180) (lf 130304812916909) (lf 130304812916909)) (node (lf 1745107) (lf 950356287794053132) (lf 1745107) (lf 1745107)) (node (lf 1657386792662171752) (lf 6936768495413189017636) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013707411) (lf 11543273516) (lf 12013707411) (lf 12013707411)) (node (lf 16577405095) (lf 8265096195010743402526) (lf 16577405095) (lf 16577405095)) (node (lf 1007691) (lf 1099005866588143720) (lf 1007691) (lf 1007691)) (node (lf 113643491687329514818043960) (lf 127556503011396) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960965571011592206) (lf 711652306021744664) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2089151) (lf 9372026947921477763116) (lf 2089151) (lf 2089151)) (node (lf 8929278100447367282850) (lf 6936714439023520940044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195149))) (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 756691601501437980) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710733) (lf 9150512914241415659596) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 1098969579281874982) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887797121271134789642) (lf 878307490654584856) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7449485351) (lf 1080987063388209180) (lf 7449485351) (lf 7449485351)) (node (lf 729159) (lf 1098994317488193556) (lf 729159) (lf 729159)) (node (lf 1085498367919587504) (lf 103365233573926) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 16643981347) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 109962437656616) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 747685508200841224) (lf 6510321741) (lf 6510321741)) (lf 16980599027)) (node (node (lf 123708011454623) (lf 7822131139562495524888) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 131954818023496) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676933) (lf 8560081960708442816524) (lf 15906676933) (lf 15906676933)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 1053936882281627786) (lf 1008898681950502940) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854107422429315212) (lf 9150666037728258162766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 882806692772347960) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480967) (lf 112163272884252) (lf 10671480967) (lf 10671480967)) (node (lf 1450033) (lf 9371702681051725103134) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 1004406082002976804) (lf 2023647) (lf 2023647)) (node (lf 139104664576213) (lf 7231970450385677025328) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 1116999922857476160) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845873323) (lf 9298059825442386935848) (lf 16845873323) (lf 16845873323)) (node (lf 778319) (lf 7010555456314998652936) (lf 778319) (lf 778319)) (lf 139105067245805)) (node (node (lf 10773348923201055662114) (lf 7822194189957278826520) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1663171) (lf 139651802185806) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 8781713105571002810380) (lf 66527500755017) (lf 66527500755017)) (lf 3309867))) (node (node (node (lf 9740205152083657170948) (lf 3506545) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59927477755949) (lf 14227767324) (lf 59927477755949) (lf 59927477755949)) (node (lf 16175079631) (lf 9298240000213807661152) (lf 16175079631) (lf 16175079631)) (node (lf 8523735119) (lf 1062977066146562152) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155209) (lf 900827138461597726) (lf 1155209) (lf 1155209)) (node (lf 16174686381) (lf 136350046027806) (lf 16174686381) (lf 16174686381)) (node (lf 8120901657) (lf 14161412144) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 127555697705016) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080595987) (lf 1080980466318344227) (lf 2080595987) (lf 2080595987)) (node (lf 12953559213) (lf 123156845821996) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (lf 1148555359906676926)) (node (node (lf 15503515783) (lf 7379562404179991855128) (lf 15503515783) (lf 15503515783)) (node (lf 5302198343) (lf 7527172407557188288576) (lf 5302198343) (lf 5302198343)) (node (lf 128108608430249) (lf 846764700808478740) (lf 128108608430249) (lf 128108608430249)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 9298113859841822457880) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 9372081002112122585152) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 129752305074196) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 1144024264971190300) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 950367282910494732) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138928) (lf 96768029491236) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675349635222) (lf 9371900839435329765406) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810643) (lf 15973638254) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933528) (lf 130857453863016) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521357582479) (lf 900803493189877784) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356260921) (lf 112163071557696) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047258181) (lf 6494001588452941152268) (lf 7047258181) (lf 7047258181)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 918821190502694940) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153036) (lf 9371954907919625748556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016382146554406048989228) (lf 828755800662409258) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758472331) (lf 1080947480969109528) (lf 13758472331) (lf 13758472331)) (node (lf 4228210727) (lf 1117024657037197340) (lf 4228210727) (lf 4228210727)) (node (lf 679959) (lf 122606687879206) (lf 679959) (lf 679959)) (node (lf 9224480056519836713138) (lf 8707655929791062081578) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563219) (lf 16912449571) (lf 2080563219) (lf 2080563219)) (node (lf 106115288604825) (lf 123156577386536) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369941) (lf 1062937482117349384) (lf 8389369941) (lf 8389369941)) (lf 17114816747)) (node (node (lf 15101075617) (lf 9297870665461944008728) (lf 15101075617) (lf 15101075617)) (node (lf 106115288670369) (lf 113263388508236) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369543845) (lf 9002812825677532119052) (lf 15369543845) (lf 15369543845)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131661) (lf 1144006672784883740) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879339945998) (lf 9372062995410194464846) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167084) (lf 882808891795603516) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722761) (lf 131954482479132) (lf 9597722761) (lf 9597722761)) (node (lf 4362477609) (lf 7600833264370896437278) (lf 4362477609) (lf 4362477609)) (node (lf 2023575) (lf 14161313828) (lf 2023575) (lf 2023575)) (node (lf 139104664461525) (lf 103365904662576) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573028832560988168) (lf 954873085252239432) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 855787295240175770) (lf 8855446054063609479208) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827023) (lf 101164197019656) (lf 1827023) (lf 1827023)) (lf 1139548161054572732)) (node (node (lf 95119098552453) (lf 9297933715856727310360) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 138552693194836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 81373390077966) (lf 66528037642281) (lf 66528037642281)) (lf 3244337))) (node (node (node (lf 92919001325703) (lf 3277173) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 16912449564) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679561) (lf 9298276037806919712880) (lf 1679561) (lf 1679561)) (node (lf 140203773452495) (lf 1071986464424575084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879587977) (lf 1134996726899245086) (lf 11879587977) (lf 11879587977)) (node (lf 16174817457) (lf 7822284265248361283614) (lf 16174817457) (lf 16174817457)) (node (lf 14564368537) (lf 1044951124644003900) (lf 14564368537) (lf 14564368537)) (node (lf 2040055) (lf 104466221613116) (lf 2040055) (lf 2040055))) (node (node (lf 1302683) (lf 1135023667417153620) (lf 1302683) (lf 1302683)) (node (lf 138551351550124) (lf 139649520484396) (lf 138551351550124) (lf 138551351550124)) (node (lf 1892581) (lf 792721504743063564) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 31338833174565) (lf 8855301930079440338968) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 7600977398250670227520) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803273) (lf 1098966279941685268) (lf 136905372803273) (lf 136905372803273)) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 9298167903037351002136) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 8855365006862502707272) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 792723705108496420) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1080976068271767580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 14161117196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 127554355527716) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953443865) (lf 9150666011339979096094) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 6124949611188743929864) (lf 1826971) (lf 1826971)) (node (lf 1121531562716496056) (lf 134156391448686) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8191210140627843104910) (lf 1116976278524887064) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806208975238779568176) (lf 131954281152576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 6789167508031340363788) (lf 7315693605) (lf 7315693605)) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 1080950779503951900) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906480325) (lf 9298276018015710412876) (lf 15906480325) (lf 15906480325)) (node (lf 132507057873069) (lf 1062942981286101034) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 1144021517937393688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600043) (lf 1144050653250650140) (lf 7449600043) (lf 7449600043)) (node (lf 974871) (lf 116011631378500) (lf 974871) (lf 974871)) (node (lf 68727597867093) (lf 103365502009386) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253527) (lf 17046683683) (lf 1253527) (lf 1253527)) (node (lf 1116998273120665752) (lf 139649252048936) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8389369885) (lf 6493992579054663139336) (lf 8389369885) (lf 8389369885)) (lf 2072701)) (node (node (lf 352291) (lf 8264898033328603856920) (lf 352291) (lf 352291)) (node (lf 869299194305052832) (lf 136353133035596) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16577798375) (lf 8707709956493916209164) (lf 16577798375) (lf 16577798375)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 954857684640038940) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 9298167936022699835476) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007367613317292) (lf 12617777212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805698697) (lf 774706000279396382) (lf 10805698697) (lf 10805698697)) (node (lf 62125695672361) (lf 9371720695450234617886) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973385289) (lf 14966636582) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498644) (lf 127555160834096) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7969822190145161576596) (lf 1135017070347386952) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126003272882405530) (lf 9372026945722454507560) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1585320401457348696) (lf 127552476479496) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089087)) (node (node (lf 1026915284316102818) (lf 112160387203096) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111478853765) (lf 138553498501216) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 1062937482520002574) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178809))) (node (node (node (lf 13490135177) (lf 3424633) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577771) (lf 927847081589604380) (lf 130304007577771) (lf 130304007577771)) (node (lf 16175079625) (lf 1004392885984198664) (lf 16175079625) (lf 16175079625)) (node (lf 1144046262788374734) (lf 16375873652) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 792721504878035080) (lf 11275624488) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1378164161560985618) (lf 8855337962174994251806) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 16711885001) (lf 14161510460) (lf 16711885001) (lf 16711885001)) (node (lf 2089207) (lf 127555966140476) (lf 2089207) (lf 2089207))) (node (node (lf 33537051025421) (lf 1117015865977405536) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823350956063) (lf 8265060173910305767468) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 882793497290637324) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 57727649128487) (lf 9298059816646293913624) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 9298077853035035983936) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 93468420816916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p28806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13bc35f900a9f6b06447da83a4a0f7155483cc4fd0ad541de7d983a29fe7156c7f9501b8182406a83ac37b074141ce03f8f3aa0e3179443e506f80f201c4010506d85ee0f0a835c6e91fb141a624483d30935419e43e870ca0cb3fec43d482b913620ac26046f98df21bf42c75003a0060e92831c6b90e191fc63f987f0a0c3228440dc86d1035417e08b86bf1fad4176396876ca0b7045c0aa505986e20efa82bc4e70a66158a82ac62d0baa3c52829c7631ffa158a828c4eb209f1754388504d8aa20e047f6455f89ca157a825c4930a5141262e18602a05b0dc48165047898e3cb2822c63d0e621d4a821c5ab03bd3cb62ad8f2c899f133c26b8f2d870a3cb2820c549095140fe2998f26a01f1fa43f7889b10821ec441f900f032140f61bf85510cce0b6c1d187e911361ec444c8191097e1d9a7c3c48f1f0d40ee7938133108606443ddc7f30f7540e61bb8e5ea06f14cc2748f2702aa40d641d903391021e8a818c62d1e3940be37a86f10b1d3ede7db8190a05b1ccc3ab501586fa4052815c7e90fde226c42087b1107e064428485629f673ecc44c50158aa214cc80a5009a0121ec2814c45d0cf9400601f8123002e02fa3dcc7b920020e8a813c48f0a8e12a2812c48f09510f6e1ed84a4a0470de47f350218a9a20dc2b2501f8b4a195a80ec415089d406e05080fea033123c2525017908220fa80ac4e9200a158a809c1870f431e9c3d04fa982d204cc7d481909e633cc40aa50118a8a1d5a390c5bd0b4a1c82807c4b30ac5403616d83a4a017045c7e3c4891f8d3f462a88fd0a013226c41b50078ab60e240a3819c9fa3158c41b889b0f6222647e84fc38a063f0a7f5c5511fd53f4e29f8fd29fe315547f8417582ea03340cd4fd789c612247eb50058742400e41f900190821fba7ffc4ff0bee1c7a7fec8371ff7226c44c4ff98e66152c32587589fef0da47d64ff5906e3ca27f9c38d028e3cb27e9c37f1fa53fc627a85410ad53fbe3b1889911361fa41d04fed8cce1d927f5c5311f5a3f6444684b1111e20e42b14fe98aaa3f227f3c2db07453f9640e87489fc7223c4464fe190723ca2411c40d1007208c44788029fbf20747944825910220927eec5391fb7122426e849f1e723ca27ecc5510e4a3eb43b1888d111e22727ebc49f02aa3f56411888f0f413f4e2a887251f5a223444787b3113a3f460c884bf0ec53f3e39c86f31f9b15641c3876c9f97208c44787b29f9313ec7de4fc7893e3f1641288810f52061a40ec81d11193f0e09f815e8da31b2c368858e9f8321043dc4fbf8dee1c6a3d3c88f0f4d3ef62a2856a9f77135c38d4fb9907e21044424fb787423ed63d88fb391361fa27d8c13f0dfe0c527d7c5590de61db27d6c7250e913eae16d8e4c9f53061c7d3c7b111361e927d2c13d1e593e8e27a871a83a300d40e84fa18a8e0f6c2534f9f864613bc0ab4f9d8126197a3e3c0690f8e221c3c145c78b92171c26c4f9b8c4219ea7ccc7391f2f1bfc3b64f83838a0c3c26c85c91f053e562c4858100ae07c27c9c03f017d218e43187be9f2313fc26c4f8f8d5216942e182250c013e362d986da9f17170c1128f669f1316f433d4f878a8212a27c2c6f709fe17f438e4f8380ba07c23e6c097049d0f661e2843107b11ef63e687bc8ffb20d43fe443b887611342944f81811602c27bfc3c509320f5a7bec08901513dee27984d89ef3169c30147218d36180a38cc719098a1c82428c87910a13dde30a86569eeb05ec0bc80208f1f22243c74f73871619ea3b9c77300091dd63ba80049ee321e442e487590ea22244274f6f878a168424c83d89e47070c791479d8f3a21e43c847db910e1f6a3aec57510b6221c42247558eaa14643ae43ed87960fb27b6c05d09b13dae2de86029ed316f43004877878a0f6436487fb10cb219443b42938386010414981dc9ecf01640f8486391121f523bfc77f10c53d9644387c69ec7070c02485b703c53d8642d86368c33185c30c85289ebf163c01081ef0b1e00843808f5d82920c627a6c21b03863d6c0f085770af23d327adc007001207c42c0824e9eb3186c1274f57820a0bea7aac7cd0f193d4e1e580490b6e0fa27a8c3cb009216dc1f547cd910e1f327a7c61b0cb13d360f88011049d3d2e26383188f2720d43c94f498f223d1e43c87f89e8b070c02485b703c1212642e87c190f21f023bcc779109215d232fc621049d196e32d85790cbd3d0e44d87b09e3f16bc3a94b018d6a1b7a57fcf191e3a1a1c78f4acb848208f42d585fe958b1ba438883a510fe22043f646098c122b1458085d715fd201e43688068c13182456585d5159118262ec85db163d181e30485770c0d35060ff81f51a813d062aa84fb0ad53cfe310867c8e7b1cf439d858e8c3f05d4010461d8c3e18742944f3d8a02058279dc50102c53ce641c85e5911e208a2f1c5e50ada178a79bc539093a3cd60c2882511021ea22b0c533030a1584799c7a7103b223c41c47818f02207225cc4bf09721d8a3b7c7390edd1a06399875a8cff1a042c0867e9e631ec444d879e8a4f0cd4281816286b31d8c0b2c7b91082228a0adc165098e056a1abc3590a4e0d5a797c5a70bfd1906320864f0b1d194632186510b1d3cb60bb819c9e5724d4498858e9e53153426e852d0ac53c9e274855e9e4b16242bc8f23808a0792790c1bb03a1) (ReplayFast.packedGroup 6 0x130641784c08f3320b4260441d901210723bec80b08390fc640083f082131e6408440058efa00123bbc777000907a62dd81bd837a07a22afc54d0abd06462a9819087b713cc2a383da8ecf15443b344f98a0613e27e1c3351f853ef62ac8fbc9edf00cc7b747cd838e1f327c2c3331f093d9e0e28f669f3b071c7ce4b018b6a2c0285bc5c51e7d1dbe2ac876e83cb070c0f241e38386078a1f2c3cb07c90fae1e583ea8d6f124c35b4111892a04420efc1c303bd07860e181e083bb070c0ee456b8aaa15aa0f8c1c503e112b624784ac894f123c25344ab891e12aa213c3cf084d0f9e1e583e687d30f2c1f443fb879a0fea127c1c7049d11862ab84608ed715643b54527827e149a0d0c55b0341066e2ad819a833b156c0ce419f8ab6067a3b6c5590ed91dc62ac8770a12f0e3484b4faf8e5a3eba844c38b21113e2e0e28f8a9e9b09ec7a6503589fe17dc38e41a38ab6068a1fac3f509b104a600981289e4f15340ab90351e4d3dc627f85f70e2d0e4e396839299db057c0b1811f20dd05d62ad817490d3126467647f99ee21fe2402c8691009429644a88139082204a848c829112940fe2d58602907f200c20247a38a9a3c9c41f883b1082220444287a317251c3e2a6903e819f41c438740cd819a033c010508189de14fc8404b9389de0c9403285db172541fe3168e488ac715342b1431386261d2282dc38106b1410e0d48ff2a03b21f43844fed8aa604cc0c84fd18386410a7e4c7e907453e5e398872f0b1d378e4408804971740d40a847f38c8e2e2a3d7c7f30f5d2e4e86b8156971718f42c74b7d8e2221ec44cc89b0aa222643b149d38aaa3ef23eec8790fb927367dc8710939715447f647b19fa212cc258835889f31bdc19a871e89531a3c229862720390e4e2ad83931f2d127605d8020873f122424e405996561ccc02c84a90aaa15145b290d509f23f24242848108e203f407390b713960b5c4e6839f06f23ebc5bb439f826605a42a981910f62226c3f4879f073e0d8c3ab8b67219e13b482d49cd80b22d9486a84a909f212142aa8fc908e203f407389cb20fe27624e5cb2b216e05a41bf8b7105c6378c7da813301922732252c5d705c60dec86c43dd894a0f6c1ee865889f3437c5b290d500b212a42a2855502d2272c27c907f172513e686f84a900b215145b290d502d2272c4e98b7d09f2155417c8b8a96fb1554595856b01fa03e42408607171627545be8b8d00ca17646a84b8b8c0e2cac852907f171d274e16b8b2a93972cac86e837f13a60b8c5c58fb509b613e409989cb13a92e2e59582e30aaa15ac07e84810c0e42945c549d3971a42444e950df890a12a24e5c37f158a42442ed89caa1bb0c8418f89d4a1b742545bb4fb58aa63ed286cc553074a1fa43f6889b11021ec443f819121af12fc38850d58952434627e85450aaa06cc2b550cd86420e92852c5d71dbd2e2e5be8b8d0bb23b7a5bcc3ef081521a64408868895301640b48733165642945b290cd21a2274418f813317161ec444d879f0f4a435426d84ed09c62de45c1848f0da615241ed8b7f0a7a12a25c5c1690aa606441bf90951715435682d81551706434e0898d4f89ea353a868c05916ca433484a8b7706fe43144e450cda19a2dba7e3c5391f8d433e3698b6ca19b429428186f7066a1c6c19a813f0a061ae43698b6d1fba044c865cfc3219303e40b050c78e3e170426c50c18de61c6a852d0c116dd42461bf86e90642154c09984ef214a42423bdc005106a1dea860d0c116e5431629981692077154c81d465f838e197a861c13302a942fe41f88410fde42fa860c05916ca2cac858c32106f642c285fc3211d2112a62a4875709520d8c85ec113030d42ee10c8d4280b301648538ad09053210441450b98c0e39d285bc31f1391205644d8814a14f06b47f94f598aa21ba48534159838e3d620a8c1590966054283cc5450aaa06a483c50a78cce1a5c3b38ffb10cd0166568805906c61ccc5958b65214e2dbc1c68faf16ee3e944e4831f20293e961c68fa4a16b144c28381869a9f123c6a750a780b22d941b18b2b16e62dbc19090a687b7123c1ed4fa1891e3e827ccc55b071a3e62859c2170e21429e2a69057107e21043f790a6a1630b5c801486b90da21aa7ddc4c71f7542be2a5864b0ea542b637a85e70e2d41062a5875280b3425402c50038a9a400a02ccb7716ca01645684ea7907e21043f78e9185ae0df41d24d4f8da6410202cc38d0e6605dc1ae835b0392425c1808059012e3fcc59580e501be093c2bc81df05ae0df46a78ea703f23a4202cc09700b23d6c7b38583004142ae271905aa153152c3ac50a785ae0e9a851c3212145429644d87e910f61e7c1d28711042e055a7d2c55b034a3e92801d00320ad428e16b83a48fa721b43e950a1822e061a84fc13306f63ede2a98fb6911b1ba4392837d1fdd0c4e189888ca13b3f8c3f543598aa20d627f7c5511fdd426e35c8756a1330e2c2ac8f98a103122408b9080a12f156c0a38177034542562ac907ea1271b3c2c750538a9a14c43929052a1231ec444c81910a261d8a847c3830aaa3e62189c88f10f90c4618884d7062542363d688411129422e29c811702663f5a1acc3590321422637f905ca10f04fc27b815ea0bb156482e50858a32146c1ad50838912420635f849ea0ff0e3c7cc507d8a7e)) (q (ReplayFast.packedGroup 6 0x2b42098c3c51e5220ec8198837102a045c43b815121ae12f40988135026600ac2ea85d70b9a237c56f8ad300d21e0c23684770ee615d456b8ad50832198c2294097812e00828d4c3830775468e8d1916aa34f16943aa51a1939e296433b91a116dd27661c189d8a34314e479488390bca468437b8b65065e1a1435c87190e36131c27f837107061d541dd83190b4a0bc482451a1893e045c4e44b918c52202a5c3c5cd0d1d273e4e78b6513af06ac56849cf8cee29644e789d716d9276617883ba93af27245b78133022e14e424481690aa61c3c43b8837107220ec7a187a70bca40cc0c78187093e0e7c0a9802b009e275c5c883250e0a20ac1ff80690f0a1f8c1b649d7a1022dca4e7ca5916ca275c4e78b83218a3f3c1c08b8693af29640b48539234227444eb909513b21c948d2c3810f6146868d08b6ea3470d8c1dd51a1a12a43141c08b76a33f024c127519d879e14a28cdc32b05e60eea39bc0c9031d068e26b81a28e6b1db43b890c10e3e1cdc39a85bd0b4e163a8ccc623013a093a8cbc04103c94656374870c8beb15e412745ef8bde17d42c751939ff63d6a8c8c3250bae1c4a8c7c5fd0e3d3f6e3928fda94bb18b452e518d83c2001c0f8518b84123b3233bc677139e13a45c1467789c613744e846758cee19d42c743e98b5e0fa284dc363213546262ea84eb0dd2154420b83ef0cca114c40c881b230222842858760a30f196c72c518582d206421fdc3fb09b1460e1e98f109027204c4515071893641c438451299032227c8945181901e378c3cc8711081604bc8b8c31d22e145fe3cc889ea2fb45440c7517b8b660f928bccf330ac545de4429175a02e158a8b9c64b0c8e0fa28b8c06102c545be09f8162a1df1e9c7f190eea2db143c21b516b82d2061a8b4c4170a29459e02183e6a2cb135c0af516387de402a8b0c5030bf20cf438f515f8a5a13741e990f8a2bb1c1c7284f618aea3d828add0090ac5456603e815a8ebb1d7431c477d8de61daa35bc3030d6d00163be80048be717cc2c751578a060cf40b043ed8b6e0fb28aac7230a51454e40d883ca2a312f422a514f88621a628a6c6150cb115ae278856aa2970f4435c9018a293150c7a051478bf21c628a2c81b11421d9a411c3d30a6a208c1cf514380860fa28a0c45320c21d82408c8110f5544fe2fe85f307d144f6392912d8dd244b289dc391226d44e60098122a26f1ce43b6513590361eda899c7330a5144c63928760a25f12fc386512d8cca1d827eacfd502a144ae40a8ffb2253114c893c50f0ec144962898762a2471c94890c6e90ec1447e00b8122a23b200c24d511b812e197a88cc6e90ec5445e374861d8cde1d9a22fc61d08be109a88ad0ad1f2e1d5a889c6e920a544461f78454a21f19ac2ee8809109d443601e83e6883f107c2944091812202fa444c1491111442e45191099f82065279ac53f022e3cd4840510787024312882c13302d2063a881c7250e89440629686bf1e733ca479c849aa1ff14cc2b18169106e3d0c0c750fd87a60e7c2198811104d43ee22c90610ec943e61cf85e51072158a41fc53507a620fc1cf50f78cd243d6229868f0f031e0443750f38dd243c63928762a1df42d43a444a98cd212a2269c4ff0bfa134c20950ed91221d22833c5b307d11b8e838849a8dbb1b8c2bd86dc9faf138c35f8537093e3f5c2f284bf20cd218e790886305c943ae20b8454a1d3158c79c849e9fa714f408b90ab07a63f4a405c77b1015439e7f690e59f82228c871c6670ecd130638284c0a1c316a41f450df8d0e114a86bd033101e13bc86b90aaa1bb13bc08b90811faa054a7aec1eb1eb940ae8158708a1ab1ba4392905a8f371dcc3cd5057809216dc0f250379f720bfa815c4bb0809403e396876aa017105c22944d389a61c727fbc04707d13f6e33387609e6f3cdc0564fd39faa0e7a7d4c66508a53d6e392904c9eaf16a41f24f378eee1e426a0c7c30f2602ca3bac7750f0915ae2a0856a99db00e401e84a691370f8480c488f822612aa444c1430041221e31688818866114c43fc815101912a62a784a890f313dc67643dd891e0f7243bc54d206d21c62a6902a90db154c7d448598a72402a42bc54d201d212e2d08876908f122479b45618a9a1582422c52d1fb521061b48fd283a3168c0e848358a7e3fda419c54d20ad0f662ce83d8906307f46a0482f83823d5a2b3c1c71eb5064e2a9819285ff15342b342fd83820bf217dc1c105fd091e0e082fa837f06fc12343d5878a0f521ebc3c507ad073e0dd81ce83ab06ec0ea44558a9e115224fc489093d126e244849a8acb15342b247638aa21d8a0c7c553031d06562a981948ecb15443b247618aa21d823b4c5510ed1116e2a7845a88b3153c22c44538a9e114a22bc54f08ad074e0dd81d2839b06ec0e647ad90821eb23bbc8790eed1e1e43c878690132224404477591121dd23fbc8890fed1f8e44487e28f7f22243df481190da20423ccc8810f31203e440887e8d67223c3594801911e2002084c88f02111f9e447880e8c27226c3094515913614523e8c89b0fa11df63f3877c87e31f9c1f8482d8fce215a3ffc7e70ffd1e2641a87888aeb221c2ba441d910e10723b9c8870ee51e5e44387968d6721c4359461390b2184a2bac8450ae9202e42585749013211c2ba451590621452400c8330a29) (ReplayFast.packedGroup 6 0x47fa402c8050d31437e1f7853d09da0f4c08b839f107e208440a90de90b3150425345f38bda17ca3a6c4e310b11cd627d86f30e691d1e3a385070e9940ee27e8fbca01305a49354d118aca40240c9461d8f76229430e4cdf8a0e144c81d4cd599b234041338cf09937170c10d85ab2319321664d827319a9320604991aa98ff337c66c81f91909147e63f8c808a3b147c28e830906b533461d28fb30ecd333e5958cdf19e207d40fe81ff19b2321465d8d10999b01049124c958b56324602081e0991b33346488c9504ce3232666ccd1199a09b46675243841609a45954ce58022093a668c26904e6339265dc5ab046e00ec0f04cb78f121f0a65ac5810cb1320e65a8cb703ee32ea63fcc7f190608246684c7f841631fa679c4170e4a490a675d26f03a932066668c81042233aa17dccf31a010416358810505f531fe10b8c7ea4f331ec3378c50a4ef182c31b405780ae07c266ec05719b7170c0f84ccb99b649dc665820b19b949de0ff81f519a1336e6668ceb03f6336a93ac04f00cd49ce3e09256a4e349043b2526fa3a202a2679ccf3073a33c2936c1f1002a163a935c7250f6149a6111926780ae49962e281f0a4c701440de52618aae156433f525f8d161ef62dc85de839f1ef40e7525b8c42496a92ec1690a66061292dc5c50d0549662e28f66a4af00bc0e652558a061c7a929c03107aa3d24055525180523c82927c61b04fe1f32424c59f0ade212431b50298c2a171434e90288adf00bc790456d8ada15bc31b524d8ffe1e2a925c66f0ec9066627e81b502bd065e0cc81970781492627a85490da6406204ac10d012a0082923c4e505fd44ae27283ef0cde0bfc8958836a48b12bc25e856320120642921c66524821d8425884bb0ac6454c22952419142228c40d901708a612bc2b14e8f9b563a3c13b8ed2a47f186c2d882830cb148f61408041017d48ee46b85d5119948e6141818a9f431ba47d0523790d620f22d9c5af0b661d5291aca930bae29226a2ca510baa292269fcb390baa2cba69ecd3f041607fc10b8d3c9a7f34fc10881fb1a893a0691a92371dad34fe7408d3ea46f3a5c1398db4a46b48d474e82691b8548d6133826d1b29193e2a5864f0eb148ce01c8084a447488c7468da704e63afa911d22304c2096c6ca5223a4463a72918cd8904e63892744d2311d12368412f8d8e9d13099474452319b7e3a6c12e8ebca45f48bc13082731d1548be6d1825b1b2148b61ca82eb0362014a915c01b001e02fa914d0850eb1489e4bf85d512b148962d881e0a447370c12e8ebea44306d44e9521f8b6a077a90ed1a70c013a2613b8e88a43701040ee5219a2b6063a78fc5490dae3c7c80c4f339e66062290bce971b2a09c47504e81840a3a024e6c4e70bae27342b15215845e07720c5c5b103bd060e0c185090315484e2738562a423152432386d70ea5483e22b920d8a0a158a30fc1130c3d482e2978562a4130114256479b808a012425341718b06161c33e416f8af219f208ec0271fda0654286816902e205bc0278799023a0f1c3cd504f81e636d281bc4e7206e413a903d2070c5e18b45b45207978248163188b74a37346e441c52038392071c1ab520187de1e628ffc4ef02a947f628784529027105c332843710261d828fdc5ad0db547d680c91f5204947e63288758a3ef409480c810f23eb011c09151f38a32146c1ae4fa18e1a41943b0461f89e63e820cfc2d517b5051601f8043094d05062ea8f16819b050406681410342067c0a2861ea36b01048da51f189062eca8f7c4e90ac53f3639c8fcc89ab131c26a8412a3db04cc569414182e605040ce50e98a5a43a28f5c385033d47a62a586530eb1479e2ef91e580d21e2442a51e3882e115a8f0c64d0eb143f633287669f53105c1f78fa8a1bf105c86f90fca3bf19a462451dd8d7e39fa067c4e1019e127a8edc1171bf147660b48feca3af19343aa51d587a639b28e9c6dd1cfd47463e08790a39f18cc3a551cd8d7e2f428e5c64d054147268e491cd23963ad41398d9ca39b094c13482671b41472e12d825d1b5547268e48e8f1b1a098474351c9a392362c1368e88a393095c12a8d8e8253001c09451c7808a47162da81e4a38717547ac51bd89ce46f2798c1331e623fb28e0c5070ac546fe7fe8562a37b13842778a108b8317042df84d893f7137427184df13f546ee50a84e918b946e63f38436a34f169c8d351b784b6099c75c51b58b620a5c0f2419b81a6066a8d9c3d3073d46c68488fac9e1318cc1e98f08a35f45dc38651ad8012093a8d5c28702b117d604985f4a347092c2c751a1880639b2873c53310663ccc8b5408381060cc409f8f3a80a7014c5b64fe186e246a2029cb65036e014a7dfc32f0dee3ffa096c7a71fc1049e096800b024d2b5e1b8832f23512b4e08b887691bf454c22c405394b2014c5b288df1391275e35f870c91bf2dc446f8b6e939f0bdc1dd48df93ae0bdc09981170a723ca4862887710720de418e87a723451f8e099816921a919de1c090e68b9b0c0c37044198e0e1a42029cb65036e014a0a8c4fb02630cbc7df405396da27245b281ab14b2273c8d0867716de045c5b290890a7212247948837107220ec3d385e52066127c1cf85a116e61aec0988705064a014c0998ad080a7153439f8153105600ac1ff805300d21e143f1836d22d6))) (q (q (ReplayFast.packedGroup 6 0x13842148703027e48f48d9811302ba057c1988607221a399a174c4fd027e0ba418e832102c601f459e42e982d24cb484a8bed06fe1ba436086bb126e24ec29a84e105d24c147f783a1026e04e439587e90fd61fb47fd87a7101e1d9c0c381890e2216e408c80a310150ba65d9909507a610a41b28b7526622cf419882e91c9d4cc65f68bb30bb64cbe16b8ac4894b12949978bd714de278c0b483690646427a997d32f09022f7a252d331094a29bc1b48083264a4ccc99ad09517b14cce374837f0e4a3fba998cbd7094b1294997c6bf265b1c0c8e944a589c21c0c36e8e7f239a29dc0b48083167a0c8423f84a517c94cae29784e70ac620dc7fd930f0e061b7473f909525dd4ca637489cca64f19cc98e4b4d8baa2d32992c32116694bd697a931ea6470f4c98f46e397e61b8c5a3532180fa2ce2815c53507a61754815531f89c214d424d51cda39a2f7a1fac70107e94c7637f931b871e1dc298cc5af07c940ae275902aa62f04fc1988160a61b030498652e586624562727d2e51c9d4c56275853507a6126c3838404a0e31384838523585c248d2989c83116554c460b29118a057126c41385e5100e21f481546238bae1c2a213c623084d4c3e1bf90f2a61b0b3c07f4f8789e23e1a956d2ad17c94c2e7f18746a61310043cc5307a27a2e628d9c5350baa46cc41f85e5097621f48284d478702351a982c6e9253d207e33291e3103e206c3dd88a1031e144c890514b8f1e1e12389c80f1bc61c4c8a58404a5bb0c8c27786e906fe4b72981c631086d4c0637f876aa5ff094c74e52fd8b4a17fa97dc2d705b62d5a97cc6bf0e9101ce039802082ab0e04879411d864604cc27785530dd20dfc3928763252e227c451887b0f3e3f043868f9f02aa1afc08e52979e863fec94b52f78dae191c3ad529d8baa1a5a1fcc72d23c10346064929c80e722240f5807301a20fe402f52f59036209a979c04125851b6e2be858b0db54b362bb92cca5e315f42c185fea5df1afc5ec52278b060f342c383cf244d4bb602b8162a5d7473473f52e99ff61d9a1f6c04907d94b9e2eb82df1dbd4b961f383e51ea600f42d48242a5c716cc1f252e1808a078a96fc5ad0d651a663188698a5bb1c3443d8f431ff644947f652db8822181a96cc04525914b5e38086fb0ca14b561338ea0a5a701cc0f5823c9e5f070c0e382988bdf090c2f78243047a170c7974b4d8bae2d32832d06520a14b4634285d71a7d438620790e0a107138484152cf8b62078a966c5810ca94b2e3198b8ea55f131426383149ca315e42c286da9beb39446fa814f1a6d1ad635a92ae984713842758c22a483105c33792410ecd4ade12492b6a59316c40f252c785ee0f02955c6e907024aaa962c24906b94b0e2da81e2a583030407f52bf9d7e3ae41338e8ca57b0eb472f52bb8e5a1d6295cc55707e63dea371c5db0a6a0f4c37152b783d6008295ac3870edd0bb617683ba8c7f18fc2c74f4b898a3d2a959c6bf0c66440a958c0ed077110ae7f185e50a76138435f849b0856234279cc3d31e714abe2da86daa55b1afc5e9442b88561d121eec4f307b94aae66f8762a55314bc8f752a78d721d6a91ec31d02c6057c5eb8061022648f2952c32313b94a8e2ea918099a30b6c374866706fa334294ec66923c5427684e83a2958b0dfc94e84b315894a8689a8454a5333d0c7fd9298a53f0dfc7db85131fdd45b6283916ca53b1ba41bf83a51f6a1fa42898898a53718b43a3529986fe4a5e88c85131fd94a567a18ffb0326144c88c529397461afc5cd5291879a124426c52358c621a526a2d2350bb63512947c0b501720082371c4e10dc549b611a840f0095459626184cd02b936ce6d984991ad104ee09d8110a23b13148b24ecf975e19945d44e038392071418b48d39d9e3b5424c8e0291a3122429a880080df2344469802080db4474202400180da0004037470b8e1612c4389523d8baa208a371c6e30e2547fe09f807d0662058a47bc8f711f200827ecc6e906fe3f628ddc62d0baa105c1f790f4a32314d48d949bd8bae17544de516b838a49b2424c2771091440627791909047137c411483f89be20fa359c61b23fd12368de91ba89171374880441d8a6645aa084c48d02110fc624586b287930f2420e43c7878e0fc2420c16910814856049923ca18300ec90a41d189f643020ddc1bb03a10f6601883d8a1f3137429690f8834f04f40d3485989e22162910c4fd2441417e29f905e83330cb409f8198a51b19948fe8764a5171c941bf87b0a5131ee40c952878abe20f44358698a50b06d42b541a7834e3cb27bdc48f1ef5117e1f78452813314a404c845e9103105c4404887882e14ec443487f90fe10ca0bac1a5027a058c0ba906ea223105c888491f923e1afc49e528380fa180a940c4f10a82406293fc3cb0b1615f427b86db2031489e33d84609d0708bc0f04d518cd219bc4c44d4785aa3d6269ed22712f920c669e8d5110623a0c1048d4689ab135479d527d8ec6489625f8190a373003c00d847d017d072e0e58e8904ea48ba1a9c3530a513aa639987589d271bfc9124db9879624d4924891e9b5314bc20b91b91e51367e6d48db904b2367a6a8cd3d1aa23a4c0fc8ea89e6714b47998f28a4f708c464a526f8a0612441e686f7244b04fc26c51ff84fe19628d5c96b12c20f4c4bd518d8646) (ReplayFast.packedGroup 6 0x29fc83e905f1e6a437435f908106d60c94050806110422d947a1818f018203fc1738481168640ac5a04a7f80ee29fc5cd4c13902a0342542ca7b02d2304c099807714fe302c83e905f1e6a4374840836b064a0284030882116ca2d1c7a182e72582063a53fc56b168929ee5a2847b00ee2d146098a85090211c453e862d14f643dc53f508d8c5e396282dc13321a9204660b9155102245b260bc53f182d304e2428b4580ee2d149a281690266425486a8c12a0731ba482d4c1786d618cc8aa908d0e952d165a2913d0e1e20dc7fd8077182d2d1603b913d02d21c3c09988371e86063c8628b45064a2cb499e82e716ca0dac81c4b4580ee44f40b485330e1e20e43d38b4524024b346c48133106e3d0c0c780c1107640cc86284ef10ee055c0c080611cbe03fc23b92fd05ce0dda97ed09526764d2a966c47d1689480605080bd268d2d160a58b45227a1c3c41b8ffb00ee42549558c00a27b01dc89e8a86982f42549558c16a27b13bc9a08726968b4d240b484e70e4e20dc7a18133031e030441c87a7206e01dc90084831caa42541928b45010234ec0a7841d24ba0dac0508b6505ce03fa5a2c4e70e4e20dc7fd8b47169244f42368b44a4034d2481b807724022e545cf862d25fa4b3473d52fd8e0618b42ea8e7b25fa39d2900c133218a3954192816909ce1c9c41b8f43031e20ec03b8553198a42549a5847324020bd499e520196922d143749200a6970e045fa534980ee14c44ca91ef268320dc7fd807725564d02983c0c923c540de81b84e70e4e20dc7fd807709062e7c84a8ba508da4c1a9a3c18906d62d929a2c07714cd4d0684a8a88a06f0c7429880770aa6299c4ed8b97172a05a4387883726822e7c84a903726871ba45d2534188e642546628b99174a105c3928514a67f0b9c5b2533d8562393299dc7030c0e39d42ea85db168d4cce2c08656a61f0e2c96350838c5e420c2af4eb38c4e367c13282711d654c2e16a928693af13844eb52f58d7e40aa975d1c122314b2e15a876690e715d443951558a7a029c0c4479d825e399a08dc11b0f3a02b2897c37b21890f861f084ac84730b6c11c8e4ca13f16640ea5083a61620e283ac62d25953f66124835e9f1b168c0ea493d8c5e1d1a48ec3d325ea458a3f6c3df19da05143cd804a8f731ee40c844a586d205a484f428f849e0d8208ec37b01920b6c94440a38fd63f9a03bd095023a2fb4374837f051e2f7c03b8bd71e5220dc4218ffb252a1fc43f64077823a42545f6828f17be220c4f5813f1992331c1bf80a3178224f449c854709ee129418e8321210e058c59e8a770242047c03b81690a6600843d8817b08424552252c11d212a2fb41478bdf110627ac72a8331167a29dc5ef8bed06fe05a429988570949220e273837f0dd204cc94c8cdf100720dc7ec8358851f028c08e8bc10a860a3c83d89ea851f047484a856b17ae2fb4191813325321e7c8558a76823b1c0c401930f1146405c147887d023a1b74975411da61e228c80b887d124204744f2889d0f4e220c18e908714e2044c48e4883a61e228c80b887d26660da4538487d89ce1c9a147c803014621f414784fd261e22743d38883063a04fc0af811314d624760b483691f19220e897933290fb15ac43e86bf10824b744c9487d923a04744f14803a12a200c5f084e70a621c9c41b88391076210c7a187a720661fc443e89ed20ea29e4441836921ce0c740899086a0eb1c0c36e8b51a5de39fa441d09510062f84273872710861fc453c836920e921f619181331f3e018453c816906d206240c783a701424c32401d095014611ec5e1470b8d7e14dc1f784eb10fa1c2c18e815f02c6044c03090831006102a43ec53709d621f444185e5100e420c5bc811300c205725a5cb4b1832176c5a84b4b8bae17545a5533986463cc299bc8571fcd46be59792a509ee47fa897c36914d53f6628485629f1b14fc0c347278a62158a174c4e7235d0a561bd82db1f690a3e2a1907a850b12cc89741cf894e3e3481240a3a12a0ba42b58fd90a76028c53884e70ac620dc7fd930f14f1028e84a839505d215ac7ec853b02d20da472f837701460bbc72681cf09ce158c873928b106e210c0898f430fe20dec16b83a11fda2cfc18e915913d9073e5f08921023a4ccc4f2832109ee47fc59b40a384a20da472f81690a764cc42738563251620e45f387a70fce3f8c3168189247a39ec3a3874b01461684142828f052a1c9c7218e4d1c4a06fc17181cea6632f8481e8bdaa65b0dec1d150f7882e0fbc2ea90f6a2230324888532b86f6064a91ec53b0e96143c21951dd90d6224a8d9d1b30baa4b448ff89dca3672ebc4f385db23fe2ce2866ce4d1a7608247124fd99fb2139c2978563106e210c7fd87f1212a2fb4374837f252a1fb63b38667056a1fb45f24fd985d215ac5ef4e4f86f60e92174c2e92656393a7e9c1691ccf0dec0c84e4f85d214bc273856310861fc441b8ffb0e061b7484a8bed1cfe1ba41bf92950ece199c15a92ad0fdb433472682f5167912967488bec85d30ba425287ed14de05a41b48bd117564cd4275891d0a76154c374811d06fe1c949878fd92666278c1ac889f0e0e13f425b84bd23011fb65eb82e9894a1c0c36e82e923ba138453b8bb313d60c8c0998fd285d31c0c36e91dd094a29dc5ef8bb309fa0ba45f285d507a6)) (q (ReplayFast.packedGroup 6 0x277a2b0d09505fe05742b089e508022f822b0c169106620dc7a18ffb06f643148018b79032212fc96589ec8a1b0b6c86c42ff85c614342b082ff14e1158627e91fe85ff05742b085d508120bfc1bd8ac514f10bfe27582ff107a21ac2ea872d05b61a5c33093008ac31584539450d910642542b0815d0a1a26744d186e906fe414443d879d25d1143653c8401826613ac2a986e906fe4a64546887b0f3e143428984010e212406328928f0539221642b83a28ac30b8c2b0831d110a4564089848502ba29c48ff84f714de457c47ec47d14d522162b088838646264a2e9ce4d073a397a2b0c5610ba60b8a43cc87b213622122e9c3311ca9173e2db83ea88033e7c88c840122fd158684a848514e229e44418992880f20dc92342e385c62a3c0ae84070baa2ce2203c15d07fa1c0c85c82e3951e0b8c2428b3685c711f4171813f02ba2a3c7538169106620dc7a188390bca20ec6f1900d212a0c7429984eb0aa62cfc374837f0f620644285872b0e5212f409c813711fe23f4480890316624c5499284f7210e21e40b191810226021c03085d30b9e15844058031080d40365478ea7212a418c59f4ecf894e419c8124ea7951e291a748c3ef248e399e41b881520152a3e7338169064205742ed84eb151d399e0ae83fd0e06399c30385db1ce9399e84a815d090a0c842ed8e67265e2ad2733c37b0642176c27582d721b240341d24b7da2ea1fba542c6e9150a1c442839176950b1ba45be49bd808a07723cec66713390b8e0ae83fd0f3a121484a8a8505c627044e389bd06fe2b1616d8f5885c7057427585db06420b8c0b48a8f86f60b5c86c42e382ba1e7424283210bb62a1484a899d05c6268a542c15d0f3a121484a813306462a145478169151a0a545af4a8f950a0c8c3ce8485212a057452b86e9253221ec8288a508f3b2a3c4dd8a8f212a05742ed83210f3a4cbc510479da1621e72547c15d0f3a05a45469095225e2a145ad4a8d864604cc27585530dd24a641bf835910f61e7c7f6850b0e223e7c98487b4950b05743ce8323026605a4275806502ae1e7c7a18e668f3b1e74381833f1ca92646190832313751e76190832313210576542815d09fa47fc0ae8409150a40ec242848108e241f43f48ffb176a1ba41bf8ecf0ecd0b8e1718ac482bb2a14546815d212a020c82e8b3717c20dfc74887e9252a11b40648bc682bb2a34542909502ba04fc0419073063a29e41bf879d1d22291a3cec4e721ed05760ae8833106e3d0c0b4807f063a41cc0ad812f0226417a0aec833106e3d0c41c87a702d201fc0ae811324ba02841bd9003261a064a0aec1690a021e740ae4a8d975a42545428a8d00fa46bc5478ea722792a3e5478a97149242fc79451af94d244f419091aea27b0dec80182d7165d43de3f487ef21373fec80b92eaa0fb41f4753c321165d2a3684a8a851d4e29a441988371ff62ed4374837f0ece426c18e815b02262a343338baea13729a45da9063906620dc1bf92950dd23fec3b382b520053a9e542813f212a052c20487030a9213dc8ff815d02c6044c18e8ea70c0e46cc73a4ea789ce1ccc753883321ce0d9441d836316ce2ed4407864d0dd2418a753c4e70e662a5c52486e906fe3a9c2b185070a5e3fbc88c8a8b06c6227c325880f20c7418c3ad4a8d88122a340b4883321ce20dc41c83651e861e9c0c9925d0182028407f82f505de0162546ca8f152e3ca441b9295019211cc546507d96822eba838c7eb0f4e42d282fd0e7072e064282ec31d206f04fc839500d8fde14248ba4a85950a12048069095140212144fe92a519a1403654284090a8a120409983230e6642545da92dd21364c127dacfbd098a41725a1c6b91f0d2a165a189e516862a14191837b0266120c8068fb502d229c2806c2db17b53f4e36786b696872a145a1909506f6264c4f688330dd220dc7fd87670906199c4f34b799e864a540c9816913452d0e54283230266120c5a191ef255220cc794850916f20a545554b79864604cc273837b052a3cc430f8a9e96870c8c42187f1225e29cc5a0c37b20192a165d689dd110642545da4a7f86ca455253dc1331fa5102653f870308121afc24b91d2904f06046c446e3863a1c42204c6e320e2102423b882709ee01dc8ff9036904f11f4204480787de10141e884a88e170e040c946e394f62d0a204ca7b00ee2a145a0840913e22fe42408bef090a2ff42ea813f09fa11c43858bf68813417c5428b7909fa14ec03b813f23fe43dc1fe84eb20fa1afc81583d3168e1b8c24d85db063a209c0b1880700c2102287bca8500ee43562408b94a0fb2d04838c0771735417e2428a84881313ac83884bb08112de65428b4114f601dc4fa86bf00ee29ec5bc931f07a612044f74b7990423fec84a815513f12d062b58a85950a01dc38186dd252639fa542c077150a2de45ce8a7b00ee139c393883b101e276c27b813f23fe42545a0831d20e640de99d8b9496832d042eb8b2c9e6b16bc2d6901896f32a1403b8b9e950b01dc5ce8a85063a29ec03b84e70e4e20ec6f18b4309ee04fc8ff907302c62e540308b2d0bb62de45a2c47317312d0e03b89da950b01dc5ce807709ce1c9c41d880f150a13dc8ff909516822cb42ed848317292d069a18710950b40dc72a4a7b94f629fe03b8ba294f72d1423d8a7b02d22d140998077150a) (ReplayFast.packedGroup 6 0x43e632f801103e143de281871a9d37082c2b74e8f811202b2133ce9b1d1e099c1348dbe9d1f3a6c6d882731d1d3a6e13a827704d636aa6c7ce9b1b1e363413c8e8e9b1f09bc6c74e9b9d2a36441368e9a87f7171c1fd50618a9e14bc8b4410d821a048a3b4c48f09261b8239ac37d21c511661c7873488af116422b84bb224d06560ca8193097a12fc288851308b641843b441a1827a06a40d050e7804a164c21890d988060f5286ac283259142fe30d87cca163045c79850a3836247fa84dc5330ac5380e08b886c895f0dfc25744b9827e1bdc25c45f78bee13e225cc3351c0512be7fd8f4309710b8e3db82e3103612bc22c507d8a62159244dc6d509ea226a833c3711ff104ee0bc813a8d6f1bec35b4c2389ce308a831c4df2321417e298928aa0bb0cbc1dd504b8bd61c5a81dc4f50da604c280dc3810cce406a815c37f0cca4032812c5f10e3912e60c981950a2612e2202c0c90809226644c87e8a03720dc806cf431ff61d943b38513244921c61bf87e90fde21c47fd9017238212e27dec29d259e0a626c7c2711b1d33ee37a871e990b321467d4fb58be6090a7d5ce99076e3a5a1f0d1c507c207927cfc3010629337e1e783cb089d3316392874a98030e046004c1390e61b12601c0c917952fc60648bf098031c949258c01114612cc80b87269803492c45180c922112fee1c0866719be1d9445190171f8247bc2848fec97f318bc3a54bf789ea409a5fac38124952fce2f8871890f3139c43c480399be04cc27386e9252e200a5f8c37b03292fbe2398bce958b0dec85149f7863a0c5214ac133052927ce248919c93df098475c481f85a60e8a403d2e9106d1db62988fac82770c0409d476b8ca61d6a389c81d0e95129e40a8f430a26143c8be43e387c6129a34cc7f7109d12a619289cc88131edc7a1881b106e483422a44058ed61db4330837905c6064c28485110ac6454c22b44018b1e1cf482542e38f6e3d0c40d8837241d08e6287845e8223175c11c408386020442033c067010611ec5ce84010e261014204808305c6019c8ff92e509ee044c5338467173e175429984eb0ac620f4435883b1bc620dc40a850b0142152c34c90f917320f441f784a88803019c20284010e2711f4041469989d6152c6058c030baa201a285c53322f24972202c69908ee020e17180670812154c2028713010613ac2858bfb17f213f481d8485091230045fe84710dd22fdc1f78665254644a2285c08305c6019c204881f13de13f481d8471174a142c5cf49ef880a019c5ce481f880a019c3ccc4851739020e03390d501051c4e204806705c6101438943f787ee1362389c4f7173a2e5c81d848509022e945cf8b9508e2142e8c48b98880b1c4c2ae808305c6019c2738b97173614bc8af83d30ac6044c41d92e5101e378c59685db080a142c206471380ce2e5c171855d010604fc27b91ff081215241718067165a176c389840107de2d12389c4e70a5e158c41d8de309ee1c4c8b8840a8107019c0418b9c8e5b19948a2900a8107425434c8067172e0b8c09f9073063a020c033852f09062e945cf932916591b8e29792408d33019c5ca4561982620da285c06109761b8c0ad42e38ac20b8c23d850a8ba7045c24f44c18226107217fc00d003a048a171c0670812174c2a2848509020b8c4f889f713de0bfc4fc84c108e227ca260c6e909d6175420b83ef0cca3ea487a91411032189c3188723101e2d943848373254d0bfe2a2848113de12144fb85d50e5a3ef42b584c513ea11c43b5902b13e6198435c841707de1d4c31390f485c7019c5cb86990ba60bfc260806708e22e642a98067090a04cc2778b9f174a1ba417146998ba611c417f84c102661204242806717ea2fcc5f78bf10192207a260c4ef02661024240848502d2019c2a9872d1f7a3ed42b58cc5098a0de4238876b1fda19843d987b50f6e1eec2f2903310361a645f78bf917ee14e408b90ab07de130424f469989de1a648b18c03022e464234ccbf301a22fc22e9c50b0ac3019c4ed450b85fe42540338b9d00ce43141c08ba488030ff499d42ff80ce299a171cfa90cca105c1f788192282142c3cc423985be1a620e9c9db064a2cb20aece2503ea38c2033c15d05c60bfc0e984010ba60d941b185d5029647fc19884fd047215841cb82e700ce2dba2e9d09508021a1417181d305fe05a48ff92e509fa044c87393308803074c17f82e308020d941b1807d23fe0cc497284fd06f6044c2e98bdb16e20b9c5624401a12a0b8c0e9807d05fe10248ff92e509fa13dc08990e717c20dfc20082d316de0dcc72f4ea7808a04aa5bcc3d312c52b160b48833106e20e47a187a70326406c92e45d385ea15862e98e54880305a41d192890fd603043d38183030e028429c80ff05ea316a0e9c2ff02d20b8c84a81d308020c8c56289ed207a0d8c1b2856113912b16191850c8ac30b9c2e9450d890a279a200c1d3212a0bfc0b4815d09d60dec20085d50a19100624289e708022f9a0e9c2ff05c605742b085d504720c8c1bd89e500cf175473a816903e613ac2998833106e20ec9228f43101e378c0c88405081612fc09c802b0e12019c2d087850f7e074c71282311f5508e673a82391ca915862b0832313ca42542b0832306f60bfc0b4815d106620dc7a18191097e279c4f6912b151f11cc4f0479d817a)))) (q (q (q (ReplayFast.packedGroup 6 0x125c214812b002e3e4a013c25100d63874313937126de01046ed8d311bd2000471d8f530b9e11241f0400183e609440358e1d0c4e4dc49b780411c664714720859b004e1ff43ff88550f1637d471b814f0002100c71e8e598b56465a6fac1f3043a08d47138e3d0b76100c34685de804f009c128806b1c3a189c9b8936f00824714720859b1efe100c71e85ab03c9376e0358e1d0c4e37d49b88e3326de396410f8e27055a035c6ed4e5984a238b601d81dc9beb01ac70e8d7984a2430269bc225209101ae12f8e428047094490f91c70b6a47148cb81f30046012401d8d7926e234dc952821b045a39647348e6f1bea38b42dd805100d61e0c873cf6524c539661328de91c7638f471b8e270806439c0a780511b071ffc3c5806a9af307cc1288d6726de360c6bf8d1d254a086c116859d1b0235cc6bc84030b7601440a7878580d61e143c587f7105a0f5431885de9af739646bd8d7504c6360a741c4991cd934de69b82651a6139e601d8e82807b00f41f446e18b0a1b822c8c251238e3c8c2c885b104a24a9401280451cf207740f9821b1c7e09947378e691c5a16ec02891e50bc138fe71f8e3d1c76389c87384030b764a629bac7511ca21972734ce6f080639a273cc25126ea011479185ab0b6207741168e78a6eb011412882651c823c8c2d581dd1c7a08b48aec7071c6d39e673c915d1cdd39669ba8e3f04c239629bac27904ca38e29b9d3731aea094c6b8537384d2095c70e5371a6e209c41328e32a6e338fc12b8e48a6df35dc6c182591ae90cf603e833ca6db06cc033533986f64ce27ebc1171fad22160b483690a6622129b5c2d707454da67a284aa9d9f3b3c0b05367835215aa8c7c37f201913fe27f86f70666463a9acd35920c548260249208a3c30dd48f053658dee140c27c8f790e350cf6281833ca1f719bc87d5125a24a3ca29b1c50f08b50cf619e81628ec705a43dc83a3097e1fa43f58ffb0f4e42d43b151cf8a7e0dac8e751278abe19bc41b88151ff6449c22f5361822e0e7a9afc37f21894d7616983a6900f201c3874135809e04d40a9535b8d7e43a29acc821102a458a9abc6f3226d4d560db8f40a6a704cc0b4837f06b14d460db856aa14b42943a545d38a72174a8c6c323050a4632876c8250a2643b29a7c369074d4d3629c811703094d2e2a48528a0bf05a482f53498962158a9a3c66f1cf94d160d98fe88ca7152c32987cea68705a41bf836903121e947a18ffb230a12fc87853418b4e4cf62e08602a6770df437153338b521c5a889c52f22254cc622e867e80ab04f402a52e18b6a4b820e4c1c9038a0c4286cc59721b14cbe3748766a41f199c9078b40a653169432a53259e0a3afc15dc2bb1d5d4c7e29b86bf20d54c3637b83350a0613e438d85a70b9941361c0904d02ca46127eac31f022e01947ea4b8b9716158a802d0050e1d4c260898f86a60307240e38360a5fb2b8c1e98ae8a5d723d403b8984a5d34b0457852e5923e24d2968cf4901614b3620192529d27156474952c5a58a387a675c2770b3e33aa743c2651d0d4b2e2bb9332a58b38cc12e8d76a5274a4c5d052c18d7e2ba2956d2ad17c52e06333866f17013ede1bf81690e4a0da47f784bf1f6d3e4627e81b323fd180630186010dee3e42954ceeb1d3a07dc75752a79e0e1c1c77f52a584623f42951c0211eea4b12950c0270b2a100c24c83d725331a642f0529585124302945c59f04ee15ba8f5c1af23d54a2640a8ffb20161d8625d8760812b1ba404a5271865e1bdc18a4b858c6618b45c24bf98a7e0dac5fc50538702414a922c381100500e67e18527007204aa920c383077948be1b59154a2eb04ac0b049cb8e4a272a889c66f082e49c2829c4e722252df65be83a290e712c48ba46c786fa1c9429884e92382158c829883710721bbc3768ffb1fc61d943a587490cd6166c43986c6a4330dec908445b8976116a908c16906d21ee2907d00d0fd1107e20f858e83430b6c8e14055835213f402a81a0a41b0c8c668520180ba07c28f7c6f322750676379931a80ab01540ce512588ae20da438c7e910e2215c7fd84b12249474e333900c8b7f1d5c38c871b0b7e3e5a8e0c6e906463fba8d9c5450c9a1f3e39983730eb11dee3bd87ce9f930dfc8068fc89d9f33b476751af8b4a1c628cec5c31ecd464612886589f070c347c151818c1e06fa744ce89245e09e41318d8aa2ff1a2493b4cb7805632dc034517d9cbe39941d48e4c90db0dfc436507b836641ea7d4c62d082e14fc33287250aa20fbc7d49141102e12d43f38fe3100210dc0bf874aa2f306d483d4fd59faa418a425c0c906f6064c92292a08d631ac4425517783f2082475551719aba100c77d5037865a06c481b4a9b8a5a14bc2998a9a996f32dc0dd51698a7a14fc61a515f8f4e20e42b251459ec6078c2d58412a27b05a42738533243144ae0d882eb1f7134460b48d109f730dbc1e1409589ce17542af8fb90e1101560b1815f00aa00e404a5129807616ac0f15093892a123c0954d3fa5a234fc2ed8bae8ea7152490890930ea5363e027840b804a01a2133c2671b1d068e04c81a2829b13b425e814d08151fb627987eca21306d402948998e4a0dfc0b483690f720e8c25f889888af20547fd845697e714dc1b48e029687044c5a146f18dea1bc42c786d117e5185e30d861706b9) (ReplayFast.packedGroup 6 0x4a4203bc1b900ed27ce2ad817713e5411e273935a8257003c00f812b033140262aa84fb25213e9e2c180151f4d3fd619787fa9faf08dc8944fa785e207c27c9c16923493dfe1c090089edb1ccc9144c078cd2301a791c289243d19261b8836f0cb518fe324863e9cdf13ec38b488787de0f4c4434e698a66273425f88769cb316d42e64e4b81be0f0a723c27b1cf1391611992c2901b153c20b85151019390680b907c8ae315c41e592489c7f1c9c25890f09c7b199473e457189ea15c271dd0170e1d38e62af83ef11bd38de19583c294b7157c52d4e358cca44926ecc2db1bb138ce4508e2f9036458a70ecffb0e6901ae03590da97030c8c6b14b7b82d20a52224c3ef0cca47f4890406b96ea01ac2a2907b139101ae853806b08924834240848515b6298c5bd8169151911265ba806b08921d7c70e847101fa12145c08e2b8cfe3b92714c5d326c2304e2d08c129c3b0b5c16d8b2b1c3a12145c64e1d9c4e2dc2224cfe916e635ec1be8395214e019c2428adb0cce3872035cb7516ca052c0358053089240ec1c08b730dd24a5c43d879f1c520c945958a5907060dc40b4867723362dc2714c4ef21862d0c386406b8ad6052c0358d749c4f13ec70fc6f70bf20ccc38f4e1d8dd20c8c832932e83430df40d04e1b835e15aa701c6fb06060c526fac039060249c26f4c32d22dd37768c78ff48f030fbc16d8669253a1e048054ddb8c5a1c9466286652512222a406c80d086d376683b87649b030c8c7eb4d7d86fe173a6bdc48116cd35de08b8d75824e37e26b9d04713a501ae0358a589ae30dec5f94d6386f6173a699c3e7221a056a698c54322f134be3cd91c49a5b0c8c2e743fb9eda0fea036c4df07a60fbc0364d2982d21d3268ec169083a3e9c0c84ba78456337243ac13f25d9179e37a85e70e3d1fee1b892408f4306c483646c58f4242aa2f1c02b21b10f9e02383e68b9f05a427190b08ae3492436985490b66445226ac18b243e1d52224c1af15a10f6e0d78ff287af487c90481dc820b14e4701406b822e2db2019c5a50d36195a013c6150d3e1962011c44121c100060358e2500020f84736400180d63894011800104ca09640138e4701ea3602013c00104ca189c1288027254a4dba013c2511cb1008e0358e250046100c013800104ca09640198d7701de34ca019d29501ea3472011c0270002099412c806b004600cc70f82931aed00ce0118027000213541328251052600cc6be83a905f203a46b182c10d4a3612019c2b7057e0af46b98d8524b2358a011c00104ca01ac011802b006604146b880ed1a59041601983db04ca096411782b9020900ce13282591c3e34cc10f83d7057238a2011c00104ca09640358251006615c42dd80231c3e35dc7148041043a087c8e28e45089234ca011c0330b7615c4000826500d609441ed85cf045a086c7158d73008247140118e2e8b9f01ac000826501ea35c2224c0231c9500ce0f9859d0002099412c806b04a2112401985cf1c3e35dc1eb8e290082041410e91c51c8a392c38392a10bc22e9c6f545cf889200cc000826509aa086c6b980db1bb113560358e24889307cc000826504b201ac15c844910aa1e2426a83db0b23013c03444d580020964726444983e6167412885e10892387c6bb8e29008208748e28e450e0e392a224ce25045a086c7158d730e0e01048e28e2e87b70f6c697821b1a590f6e111822f1c350f5e6bb80d71bb900ce0f9800104ca096403582b900660414726822f1c4904166998d1d01b634a2019c03321ce2132019c59d0bbe18c486c90e70fe9009e00082631cbd008e383859d0056086401183d50c6618c436288750bc5008e3fd87fd10ca2154362862f0bc50006035862704a238741eb8e37000235ec71c804104de38cc11681dc80030f5c71b84491c761674013806b1c3a189c1288023006608cc11682351a624dc47198e3d00024dbc2c88df4806739042ce83fd03ba0a4c0ef8045007635d42d58de91a6210c471e849900661fd43ed8e4107b608147138307020a38d21edcb3107b62cd21ebc449004e01ac70e8251063a0f5c0ee81df008a00ec2d58de91a62135471e8219029e26ea1ebc06b1c3a189c011806b1c3a0f5c71c826f1c6608c471e8449045e009c18e86271c82134c3a187070eaa2fa21ebc1f3089238ec2ce802707fa01ac70e862704a20f5c01192a5252a086c7208e3d1a62389c38385bb1c7e17849508d750b23213c6f480410b9d0f5e0358e1d089238ec2ce802707fa07cc313825126e238cc9b78041238a39048cb85ab1c7a1a3438385e3109e1fdc0198de907ae0204698403380663dfa224c06b1c3a0f861289056804f01ac70e8251004e415c71d40278c4e01ac70e8ddb004e11240f9822d046238f42c9821b1c4e16ec698840307a238dc12880231c820f8438380450b2217846ba8ba7909e173e3fb83d68893009c0358e1d04a211249528e3c889301ac70e8251137a376c698806b1c3a09447a28e3b080637a490d8d750862077490f8e41093211220dec0510b7608140de444997562e9c2a3920887c337a46988e3702b6053c4ee402780d63874313825126e24dbc02081dd04a201ac70e862726e24dbc0208e33238a39042cd8ddb1a6207cc0138f230b5616dc71e8e3b08061a341eb87fd10aa37d48ae85e287af00ac20183d721b2)) (q (ReplayFast.packedGroup 6 0x5c448d847d116a0dc484484a712c6260c488864d23c21d542a486b912da19bc241891d12b1129e48d817115a603540b38543116a14cc273908908fa05a42b188370192320c89e84a712d612dc83048b588fa252c4a384e7082e482c41b88150192454489e46798a86059c06a8ad302e2246c33c884b9196422446a8c8311b919e623e89190906029c12891b902d211f41e5891505ee19e42a48c2311e2212c4b68b79108e35fc08b81b11169212e053853d082e482c41c87a70fce4554425843691e3029c4ac89571e6636a4425c26f1b6919e61b880a70a7a105c39987590c4e10dc3f388390cf22564273920a8cf313ac90589268a87121406a416795a605c448d909502cd124620b884a82cf250c37488c902d205068fe81650ecd035606a90890282059c56940d58282161c2c1867915a6063448d801b002a03546a8854282cf019c0b84141a12a050447b897d0922059c47d81711312151456988f112b62a3483d88ba91e312044be41418b0e160c33c88fb11ee23c4569817112360504332898309022b4c0b8870307964bc44b085d51e1e4db423d906523550506481898309021c0c978814112c1240e374837f21fa228c7e080c9032923ee47b88f102e2246c2c38583129a252c84a89530cf219944a6870309022514978814091ef23dc478909512362b4c4a9889f11b923de5698c83123523c6569891b11e2320c47b48f989ce05a484d88371e8647f247bc17115a623c427390891236237484d88371e8606c48d248f18b0e160c844867911ee23c40db898291ef06dc4be48f19236199456980e71bcd227e29980c906f6344240cc819113e112236dc6db024612b2477c3cb001e007c09186db0955234608b90e88ecf19bc1be87668ac3254c4bd898d11ba360445f454f92be255a25dc4031715115e1be931e83c74884832417183c6239c0b885610976153c4a9848508ad153e49a8fcf0976250a2a1c0c91bc112ee0b884bb0ebe246c2c38583036e121433c9346897715840b888ef0a82252446581691236153c2a289510e4a150c4a3841711a2227440b84bb090a253225dc665201612ec89848ef91de15840b8891b11e2252483d8485090211ec457894d1196251486f894691e324d40b8855524de4192477c93526aa05c22b0c56102e223bc3428457128523be84a8485131115860b88561090a24b22b0c91b06fe05c449a9009025e15845f844918aaa0f3c2488545226515863db87bb1036229487e84bb2519115e49a85870b061bcc33e931a847305a40c941e39fe606b40b8c927126a05c40f191ef1285078e49a81e302e208e448d852f0cde115a202c52f096212ec7338562847308e48f7896a8473246c20289650906255411c819d128d08e69238837102a3fec337837d0472492a202c91b033a251c332875f06fa101422bc565106e425c0608456880b157429585070a6227cc4b4419d83563fca0b8c1e3126a067420285611236320c0b8931d12d5158649a81e3033a15840b8931c8ac3246c2028561190626223bec07f1e79158648d852f080a15842b244058b0e160c47a891b11e21014476867d263a23ec481866511ee3ca441b88150ef9101647a891b065e0e0c7e788fb120623e41b883bb01fa0ef20cec1e3126a246c63f840511de067433788fa91df246c49a81e318fe06742418d1909ca23bc9058837102a4442477cc8312d510164778fa709ca3a4464184049f4f120c0ce8d1999062582477c48311dd31fe241891b0cc231fc477c8f11d2223ba63fc48318fe2554272891b0b0e160c202875f0d0510164b586f30e721012679d247231e20da63fc91b0b0e160c63f8fcf0d0531fe3308e910a5e105c2418cf318fe2512679ce911199320e064866f07020b8c0ca4c7f82d2212a481c52f19e51df680584bb2675078e0f1893485f71d0485a41e38aba246c3be90b115a6479423b81e311ba23342af883705f6232c337918e85f704fc19a86f707060c647d391a083c7479417d813f066a140c37b858303c60e0c0d88de92146015c18c42fb827e0cd428190ca83c71df456991e50a0649bc19a81e30b06161c341891b02261574858847d0aca20e43d3841d06c60bec68c86691299078e0f180fd23fd078e00785830afa00540f881e31206320c07c8c7ea3cb246c2ae877d21622b4c8f58565106e3d0c8f291a4a3fb032438551eb8efa157456990b1123623742b2883723cb19bc1c0900ca34b1cdc45f4ad3a2de239a1cbc8390f4e2b4c1cb90a08efb160c2c387390efa11f433e51a183620cec1e0516f9fe6039c84b515d86d233128adc5870b16160c2be8f2a8e6f04cc0b48736a25305dc8f550a18a664282734c3251cd1379e0648de6a24b06c4196930ea227472498948b391661afc45e498192f61afc4c6495f8d7e257a4b4c98112d2444c4c65115834a04f48394e938a023a4a5bccb7912d9438675f8ed704b23c0a80ec54724fd3ce642c91c725011d263a48fe320393a2626e8f3888130fbc20441cb83963a2286dd15b230923de1e5800f003e006c00a88f3249223da858d0db11aa14fc29c90b0a1b714c486d48878cca221a86dc5330a5a41b286cd1a11ce942c61e58981249225b2836c3cb001e007c00d801500de492446d5013a026430a804c6f7201127ce39989f2a0cb0f2c007801f02462162824c4f50dee) (ReplayFast.packedGroup 6 0xe0482c46c5960240640db837121120bdc1ca8fe120ce0c7469291cb00a634ac53889e517a2173c36280a7070230da692c2f71fc20cac18e8383160240640d581b7211202840758d251a56365c6cc86c514e136661c08a208d8b05a409986c49b2f0e0463046c58d8a4d32695d019035606dc5754d25824e349451e89b1161e2b1c08b8dfb1c0a08246954d2594e227948ec81690f661e9c9a68bd09727174c7e591d896030bdc5c9864d06e21d545808da09a3f347c0ff81fd1a49347e68f82171b3134866908d97040a36ba6d0c3831ed92c067f087cf065e15245804b9386e20bdc26a832b1fc12e2e12b82551b8509665c582591b42095c5c94da184b23af41368da284b309bc13882591b41002e00b800b017d00de01b80be90072cfc4dd8b371586200c59d5059932628c453c880314e9402e09382ff201540661c19018a083123c9a5501985ee41620aec15d1c99402e7cb87528de3140c2f386d10de243da5bcc32d07812a360ee89bd1b21275e54689d695a72de45694fefa43e3f4438c4d2f9a5e40627c4c6f71f760c62743c25304d2369a6cecfef1d2d363630a869b1f11275e4eb8d8d04ee3a1a6c6cd8d04be3672804c6f706313fbe75c825d1b693f4e13b8db49d1b365474b82571d193ed62da91969f4f08847e84fa19f7649c27b0c2cf242e09ac1348dd29ebf39ec1da8ee29e770c1c1ab4eb78b86015c75b4f378d72410275bc13f0a4e3cec3034b4f96ba17545a7476b8e66152c3b54e95959a0e045b14d91836201e40ad44b586fe43c437686ef096a1c942a8853f02d2210444c8d9126861ecc7f1880112ae18342cd8271085e3d826c8c1691b210ba637484e705d2141c7d04db1863e26a24ebca8d1d2a3adc12e8db0862714dc39283230dd21afc18989d69e670e8c3f487ef1ff6405c71f43fb87f60c5a3fcc59d1d6a1fe431c4f21849e46640bd85288347132c0d14f0f8a7e43ba769d2811fee3e1a764c3b31c993aee34392769d6b167401883d49d6716641088f209d371e1c2054cb58aee32d2013c9cb004d28762d582310c05020e7ba8889010510de2888513214a10da246c48d237a13742718a1c9d1713c48fa4e6f806a218a733c2ad1d5d39160039138825b04b48504e318012447a709c4f51bce1b5438b4e11856e38c26fbc79b258536a61978da90261379e2d485a72031378641b909a9b5b42743a54dab858e3aba6d4c5a70e3d367e38f925509f606e26c8c37f1b174894878487387423fbc43987ee9a0b145c2918758995b32b468984991a0918de344860b086218da6b9c7431a1d35462de85ab0b1d34662c9863691f316d447c871f0dbd34463fe886110aa15b42ef4ceb89322f5a666c48f092a3a9a641c30506b91c56249848f0b4e1c5436f4c7f94e6045c5e94c2396e61afc5b64c018d3e185433e4bf184463372542c75115092e4e12a8dbe97172e2c5c98d9d04c636aa5c9c27904ca3ad25c5cdb11d6e09847694b799d66367c12b8eba95a73acc7644a8d951a09a413882571d152a365468d9104a6368a546c25904d6362a4c8c991212220d2542c5ad0ed127ce18f8b3a939715dc2bc867a9323137c834435586aa0f4c1b48a68931b203c8198b9286ab2f5c1e98bb286a70d541a949899b6636b24c3d3732589260e1f2917b266525ce29884e712db46fc89149699ffa448a4b2c6bf264521c61bf887092bf00bc675495b89ce2a124acc02524e9234626e88d092af14fc8ae406d8a6a01b24aac4e326c1247e1348e9a923b14bc744491b835e35ca48cc6f31cdd00ce30a80328ba7138c2e949118a6645a237dc73b0df5240e913807691f711c403b48f98076391247bc28b24f5109e14b8ccc813b0274213489b8a8e226a478c47300ed17be7da85ee917f07247af48bd8a764aca45dc23b24d922d627490c28df71bec7e941d39322074a459c54925ed22c602281228deb1bd42e19254909714cc86d47a993da045c53c46b78e761ada370d21f26d118ee2cb843107b21a343fc863a8cf3167c79043e38a8e0f8a2b0cd5703f23a622a7c5790dc1150e2cf925082e30df44e5412586ca0e8a06ac07d22ad031e04480c71e6d01de48d817115a603544648169024a01dc41988371e86150c25389508a87246c0b88ad31192049403b8833106e3d0c84a85431802254a2a1c169094f0324995407782e22b4c06a88c9024a05a425380770a86254445e83230a9e358c4bb454f917a13bc1e5885902264ce22a1c125094e150c457891b02e22b4c46481250e6e1eec4528155212a254a2a1c17115a603544648125094e150c84a85611f6e210419188b28a8705c456988c906d214fc06a8125094e01dc0b483cb10b24a0408986b9030e21043d4880f2066463484a88be80ef063403b894a894f249c0b88ad326da04960b89095024a2324569891b124e23e44a141678e4a305a092c0d502e21c0c2c5857d024a4d4436c412b8e4a04cc826412589020f2c9408ad3119203540b8812b07964a04007801f024a059c458854f12ae045c0db8df682cf0f2c940891f001e0f2c940801f024a1c0c253848525e2059c45e8987022e17547094167801e0f2c940801f024a1c0c9788167117604cc08b90dd1c22100c70944a787964a04381848512e64bc40b3c5d51e310356569891b02ce150c42586790a86059c06a873315a6))) (q (q (ReplayFast.packedGroup 6 0xe4e1c990db07210e4e2468bd1106620f443588371ff6139c16d837b2186212c25f873517b24c742368661253a2eaa1c8cbd313c60e445ea42998532092c2f74391891a0e443d08393241a2f623d0c48d212a48341918b4c8e6f3d0c53d448d82222e6a1c8c1110e6e25b41c88a1718ca31a484a920d18d90e4639b855d091a0444327842912da1e8441c8fe30722318c3168957212a31aa1c8c737022225b41b48391142625bc4b890950d8e319a1c8c64f0aba123421487a11072210c3f88fe30c5a255c84a8a1906460e424b6c53312d91cde088873713ea26bc6348c6318ba2bdc8538b12935f044439b89f5135e285c9068c64935f044439b89f506d21c944d78a1306fa47024d7d20d14222bdc85389ae95ef0da475e49f593ea30346058c090dd243dc8538af68e6f1cdc84a8a1918c2319c6358323214e2d365bd8b16966b04cc16d92188e6f044484a8c1081a3034489a87368847108c3124111822229ba095c1b50779044609581a715d204441d68b4d212a2f5c5c88bd8822304ac0d88b4d21d22d441b88bb90a7a0cb41c18df507720bc41758565107a21ac5b68bd3166a04445ea4b51825606c41c18df5170a04ac5a681b1070637d43af8b50969b2d342428bd0969b3094095832d027e0e0c5a685030dee49c47f084f906320c042e1822521392d361c1812b065a069c6129221161e316c844837118ba41a41dc82cf18c240dc1788b4d1b2e3d62612cc2502560e0c6fa81b517a1309676f9069170b04ac1c1832d034e43a45dc83c1077a0dbc3249075059e40dc5c28c65162a31a4612838123852e1636e8b851e163c741c092c115dd41d636e8c6d18d64bbc83a8f1ca0d306c40954edfa11e2f4273ed1931115273e16c8ede825729bc4e784850255310e7a1838123b1059e0b481668257273c1ed89cf025642240db84710cfe39f4877866f0cce310a095c12b13c531261c183be8257273c62481b708e219fc73e90ef0cde41a4623812b188543be8ef8c669893423c4e7ca6f033a2f444e7908918920cbc695cfe101fa1fea624cd2b17b1273e0ce90951892273a5c1cfe30f4e48bc28991ce939f2844587813302d2317c8748bb9070643bc62e8fcf065e31843928c1717060dbc4e7904d18b543be099816918be42548775111814e4c0a87dc2b105921a52874c47b21d143de0b48676a1e33fec0aa50ef98c21ba43928d9706b143a621490e58c9e2f4286ec317174e13e21d7ced7075e3bda865c503066a1c740b08ba706313f2e19a86f721ed25ee18b90cb002607c24bcc97b12f2008203fc07f250512a637484a88c9f193c5374df5827e37d23aec2db06fa199c8718171024a1d9434b86950dda1bbc39585930eb9193e3278fcb21b525b684a8c0b181a303c60884e70cce25b23f7c2db06fa0e8c3f487ef1ff6405c9a490e2a1b73e9457450cb8a06179c8b0909c8ed70dcc3b54f3386fa3cca834c66716213f2e7e590691771430e41988371e8605a42538bc4903f0d9440f488585ae2212852d03d18d941a684a9068a13b07c402b800722e941a623e90690a662f4c806c37b17b2199c8069020a0d305a46058c110702199c8068837213612cc25890e50321419e1b48bd6a0c33a0482ccc810e5d406623080769f97193c7e581a715d13f2e80c933496a3416481b81b1065a0e0c2998fcb06de418484a86dd16a231aa830cc6d18d230946328b751f62175416a834700024a1a82cd12517b140661c18381036239927e5c32d070606c41de4e419c822252327c64f14dd3f265ec8f9f8e1e20dc7fd837d17aa445c5e2464f8c9e278c8b7909517b22e6c9af8ae89eff20e484d464f833a193c7bf8d2b26693dfe7e78c4997b22f5c5c88ae88c9f278c5dc8c4907121ccc1b88177212e0d6c1ae830306e21ccc2a5902d1006193c927905d0dbd312638788371e8642247bf8b170e6e119c6244f7fa20e2ba27b6c37b05b622125c8c5331efd127605b849c8c5718ac5c8412585c2049276cc38123a50e4616d934e83471ce40bb855b072244ec0d1876e9d7b199c16d8fc89d53059425a4b619f3e00e25a7cb4f16c1381604e83529bf70fbc1c080c921f53166333866918b136be1a6809d0a51368e0ef85ab243e1c5a6d0c669237536660699096953727ac1b4899293e7357474e82111dfd1e8654d856283a7074c4f489f317410eb61d68371065a1e8219bc1b1066e4562323c6470c96492481780471ee20fa2692d2c9238a1d52667c007002202fa646c0510b76479a61bc0f904852e2e399835e93df2c0476b89ef1b692c065c58ebf04da369a56bcad71d323a5c1098d4295af2b5c6ab82071aa52b5e106918a8e5f4afc39792ff1dad1cbe8db82551d2d00de04980368d8b46b40f043ad85ee0eb47f0463d8a921cbc3678756875b2c0480c837105ee0eb41958ad70c9a18f41ab830701e603e435391128c7b1b142a4901906e20eb43998ad70c7a1934195848f16020bdc127817b01260d6c7908307191a333a56bc6c50a92200e1b88ea88d8b2c0480c837105ee0e54362805301e6472a362c2f715ae40640db848d0d8a06ac84482f708fa34944018c371461200e0d58d2b024e42247f081ab075a0cac401838113522b0c08b82d11c11200e0d581b710060b4476c4d2b95d22f5492289e29a4b2bcc53c8bd917861ea4053850a986f) (ReplayFast.packedGroup 6 0xb340b98539027a05d484a800517ce0cd409f84b90a061cfc24f836306ca2bb4494892b125a2dc47c98ddd0e561ca433685a7022604ec0cd8fc2893f14e426e8335027e12e4281837d16fa0b3c16b82d3093e044c9908160893f1bdc79488390f4e21140c1841d0d72028447a8ac915b61c7435b85f30bda284209ec2cd092e156c25c926f02790b360b9916f10bd069615a918e82eb2f6c0b9c0050e7e425429c89090a06248416d817306fa199c0ba84dd1e522df46ee883710860d8c1b288e511c2239c4718ffb0fe22b4439a8765074a1bbc376872b063a04fc0d285a682eb199c1be82db0a06248c4938aeb02d219149078ebd231e0c741b183651042219c5b786f7027e05d40d2c1130276057c0cdc16101ee01e403e80eb20de09247de41758a72127c35c88070e3905ce5f082db1e5220dc7a18335027e1bdc42187f10a0624fc4a08af302d20dec0c99185024a030c062813710a6044c864815e827b0cd409e855b0a0606940ba82cd02e6066a492d3630ec924867d2890892171bdc09f90ca921342548b7890913ca27b43338ddd135124268b780050e7e425429c81171212242c7948397106e20e47fd85e512aa0f141be86670e6a1d9437786ed0e5623842d3490ba12a242427185390cce24944908aeb026643dc8c78b4c92132f841cb8af29173171c18b48b7822e279a42fc9e717b60e5c57647d386ca2dc216ec2dd16f91dee1b28b6e8ec74bf4572474d86fe1d8a2e3c4d90b8e48022e6c5390e9a43b42e945a79e5220e42f284dd108a304c1cf44d3945a31d41cb8b2887f7125c09387a91bf10d560d9855508e20b3609e85030dee0cd47e18039222a125408783fa847b217c7f541bf8e363de438f4163838a070c11e40058b4e13ec00281bf027e0cd423d81b31f22058c7e1907302262f940308b3d1766208c5e041bf800a169c84a88fb09f62fb42e688b714f60d542698a9a8293199c0b48191209a1edc391872b0fa6052418b81e7059a0b2c06280c30ef606fa0a4c14911123dd47ec464586fe12cc258819102ca1cd2269c37f02d214e408b84e302663cc48ec831f0f662d74484890b0bca19dc608904c86ab22dc1bf82e715360ccc1b181690dee14e424b811709c604cc8ec87b30f6a1e9c2f29033269a25542e9815301420f4435c80611e5e134c35b871d0be6092c14e864506aa2f0245bc37f02d2041481e8a248c1b04144f545cda12a169c853800517da26dc59081170cd6028e16d837d162641c41d140058b4e429c27d90950a72125c1b48005027e0cd423d81b31f22058c7e1907300c2044c25a8379014617345768169030e1e947a18ffb1b15028e1b4853901462c8c61e8c2902d2031e7e2906281470da429c80c702d2061c3d380a2896b0cd409f86f716c1031e5858acf10462c12002c3690b4e14e42448c0d0aa21c942e68c5b02d20dfc44c934317e622e445b84b5113a228c3d38fe310023f040c38957011a18340c9819102320454138842f018e04e40024c5ba14e2bb2622d1b1093d303684a85a7181242546b889ec9813429c5794b4da09a1bbc37688211819173639283691625169e84a8497169a0da437b8bdf1812140c27c813f1f960cd42d386b90b9a211418b81130dea01fc0b04c09872a2d341b48c4517be3ca442187f106ca2dd48b781b918122c841be82db074a39341738c46981337741cb8c08988f26dc18f8acc988b2d34612c36917d9304637786ed181b1cac7144c098cce28925a6c539169a30241bf8105143613746ee8f2916fa302e41b82b5095d286e0b4903d18de286c42f884098132d345f68be11eda2f9a5c2ca271eda28b25a6d16f0a722bcc5758aed09ba2d325b6c4971aee26a25a8c66706fa1c946ec4b4d85b60df45be4b138cce0df46ec4b0f86e6475a586c3ef102a43aa411c5d910452bde2ec840c94f70d941b4806a907f0fbc41f4a179dee0e6c7754a15822e27a2508c3730496194414e49f59bde395c24c8e5c935f2c0476b496d93e62caa4adc29b25e60a72204c0c90812129a43ccfe50e4d219619a84b924de116242fc6b91f95214e26e85390ac620f443588390bca1e9c422839f24ba1ae4018871d0ee6172c3c6914f0159201e2e586968f430dec08247378bb21a5a386c66908bd1b2616d8aec8cd70da4578464b82d2045c29c8635030e1cdc3d2463586d22f7a1cbc13302d243141cb870e8bdf0b6c34b4595892e06e46ba44bb85b618b46d6443391161d2a1d3cbd513c64254246843302220e9c0dc839100ce2c5c1be8b170dd211cc5878b17161a1b8c32743a7891a10cc1c89095074d129639f91b300d50e9e19184a50e7e46cc035836505a60e9c3f48f4314f62ba2252c32309762c5c2528c6c897717bc5eb4433897610cc50a90a718ba1c3c41b881518ba193c84b931d0182034c33091e3188912ee219848d142a429c62e8c6b212e034c7cf443393c642543258391091a12141c8843318c2425c0698fc888671cfc27783230d0a1ba41be90e50a7a2f444199005200621e44ad8807106e20e41b282d70e1a1654335866d1ff61f9c88c850f0e521b24432885f10a618d42ef916d0866060425d464b87221234242864b18be31b432786e926763664623464b86460da44468bd88bdf0df4392836923810e4e3258f3687232f4c5ea8391072604449b6904315d1)) (q (ReplayFast.packedGroup 6 0x40840d2c1a5095d0b762998169225e0b7423b846d1412124450742dd82d22804272840908e6283a0b8cbe110822f7a0b0d0950cd605845758af302e226dc623901482e314cc3928171134a36c43064171a02a36c45614161a12a0fec35c8aeb15e62bc4335859480ff19b48b787630b4e05c484a82dd17ca3f2c36a86b909f20cd409f84f506d213fc03f837b02c2044c32542dd82d23db45f686670c8a463c6f041718cd642547e586b902e22c8c2ca8b2082e319ac27f8335027e1bdc27a8171037e174c3be82dd0226201a27fc4f9066a04fc37b84f5091e1bd42e08319062e0d0468041719f961ae403e931709fe044c0b8880781462ca20b8cf0f1072227492381711609174e23b8ae485bb14cc16e45a797b645bc3b19095100e18d40a585a7143631d22d3d0950ec645bc4038fcb0d720cd409f86f70c6a19b4420816909ea123c1bd811d05b631341d1855725721fac86385a70ba606fa403c63516322c6c5a88b1c8ec745bc00290950ec614cc40381691042209454d8729144920969af8bec9043417c8978b84900f2bc4335880713662d444dc48078cd6239447086c715e51d8e575876317be2cd45ed47638c6a286c510472986f64cda336d16f000a2f44574866d17ad186620e8d1d0f4e1862336d09520be2f62325cd1d0b4e18662598f7e8c1b0df443945d3822603522d3c3691e1d107e247889b0a8e1cf420f4397872e478a1efc3df095516561be8fea87cb1bdc27a848f07ca0c52269c31f166d0fee37b83331f4506b60d6856a87cb0c6c1998f82872f454c2b242dd8aca20e43d387e71fc60b721c9c2b91d7d0d0e15c8eae85bb4a6c35c862d0e9648f485a83d1111d074e3168694825303f477240c78c32195a038c539018d00160e98071036613f44e9812905ba01c40028be911320b5c7c88b3a85bb00147d28aee83a704a40388005092e0e540938a1505ba29ec4f490a715de35f41ce81d305ce382216ec005142a04a429c82dd10da27a216ec071214e0014577424da5c60f4c77d412f8966063a038c00500e245bc0948f29106e2bbc6ee84af0cce300c2398be28253001406fd09517d501c60028bdc80db1ae448e4005800a1214038800522de04a406f837f00da3ca441b8f43230a04bc28184970dee0cd47e591610d7209347ee83010226432401c406d8dee0cd427c8fcb1ffe172c35c8bad08fa2eec03682cd88e62f1a06fc503092e037c0f9813f066a3f2c35c824d060200e45758fdd02264322126c3350a06179c09f86f712f5037e37b9161158501c6094916f000a425419a82cd268a01c203cc343068e0c52038c2cd0a721bdc7e58fff0d722bcc0b48be109ba01c41b18ff9176a3a245e140719f961ae409f84b90a063f1c4a181130de23f0c09d816100e2037c075807920de3dd41268425013d0b3619a8503092e1bdc09f82cd0aaa389c27c8fcb261a17c418b87690b8d0b365f68af306d20b345f084dd0e4e210c59f837b0fe24daa166c6f70a0617e438e86b917c22114089819b80fa4c5a094c129063a00148b790950a72066c24282cd05ba26a41bf89e510e237747948c0b07490b7608b800522de0e542428594859b27b4399831d15e6422c35c86f706663dc4166419b82520c748b79095033627b44d48fb713d5066e094831d22de42540cd8d7d025200148b782dd066611e45728ac31faa11fc57142dd82520c748b7866b202a2baa0cdc31d1ac62bca094c00522de425429c8497072a04a41c984850372049c37b8fff13f60e5c1bf91db07ca1ae40cd8b0f00b20d944dd82dd13c90f964f289dd123a0e6e23e89de872f0e5424281b90dee3ffc24b81270e660e5c35c90af0e3217c41f289a9092e045c3b18df0872f26a408b884515d50e4e39983970dee3ffc1cd89ed059b2cfc166831f17860e4c845439b8dee3ffc1cb8497072a26e4567864b022e0c7c23c8127037237b21cbc3950bf21bdc6cf83fa825300148b7909507360e5c09484d320be4d7c1bf860c89a7134c4db89a506d2169a269c3950aba06e4269831f1585134e08b8497024e37b2094d095000a45bc1cd83970dee04a427d847908fe1c6c35c84d306fe21045c989ea89a714e426989b7135a26444d544d38ba62094448883516062b347ea8b0882531bdc094837f09a617ce50f89bf0b9f0b5c44c44d397e6173c18f8b5882530e540dc8497163626c45638369022e173418f8ded0d7204a481a8afd2466019469a43978cda17cc57984d3072e271c1bd88848cdb1bdc27d847908fe2fb438d83690d72192c69489ec8c9726e45678b0b1faa2c122f9c53916b62c7463a8a21063e05a41b4811709c6404a1cdd16f000a42542f9839b06fa192c82f935f0c1b2a6c306464b892e049c8b783950aba06e44d4916f0cd63ca441c85e50f4e20dc7fd80050bf207cc3428539022e23444aa90b51be623944708af10b421d942dc86bd221d0e6e1ca855d0372125c09387a913da37b417a8deb15e60e6c86245f3a2de00147138aeb0c9627922d3c2d71e65127e83b8766859b2ed47ea8b3e83370ccc8a34175822e38320b9cbcd027b0df433789250ecd0016002813d268a4254002813d02e63fa4238867f01fa039c24b8127116e38246eb82b51c3105ce002813d212a4d147f4847101fa19fc0b982db0cce3b920b9c497024e1ea416d8e08827b) (ReplayFast.packedGroup 6 0x37e86880588147004c06f4059863e028c2998013052a052409f81d109ee123c02c830b02d20f4414c9327072e05141be88710f621c8c16b85490df60b741b18365116624c449a8f2b16e61fcc1d043d188fa01621d0c6710496108a1cbc5570e020fda18fc0a3113e0c2e009829515dd0b7627b86190742044c18e877d1d9d0b5e0098aef20be2fa214cc01317950a567d28148847b19bc1cb41d1802600145ea41859bca05c61538ebe8293004c4f48149002605c4051935f15dd05c60a4909500262c9c8978c728293004c4f4855b212a001400983a7091e05dc84b80c101a6028c3878837102a3fec0a485490e6614a420a8145179619bc22d8766829342540028013024605145f4892f12661b1a02cc07f212a0164051814502920d94009812315de2dcc329866702d22efc8c78645106e482a0a4c5330fdd05160098bea8133026478640599f4a0162092c3cd079e4062091c01306d22fa202cc0590026028c4f4912f0203004c57740a380262f7203fc01317c501667cc80131fe6425c06980e517c6016416d86671c55016662b82db0cd238aa009c059090a016403f80a322de016403f8171002608f435c86d30202042e84a8be6820321045f24013a2de016403f817102d20b5c00986d302160dfc81e8a9b241e040418f8b3c82030dfc3698169207a2a6c32282db127224dc49d8a7b06ca0d8c36690650dee150427d833305ce04940808e0910b20f441bf91d90f7622947a187e90f6e21ac3d987e7026641342878507030210d43ae4101a3b21ed481987b30f4e04cc826850702d2044c0918153030a04040878025029104960a28ced0f360a62085c6d3212a2fb2009c07f00b241948b781710dee150424784fb0aaa3e1c0e88e8b23ee0bfc009810b07ca0de409288b9063a483c0b4829513d9049635b8f872502011c37b84fb0aaa0ccc092871c85af45bc02c807f02e20b5c35c8841212a2cd44f641258bda049489f42d78a7e0da403f805922de05c40b4854109f615547c38113030e1e9c3f58e8b23ee042c81183e482e305c457641d18dee150424784fb0aaa074448c84811c264d5c199830b267905c60b8823d0da62bc211ec6f703d715042408e1308f63b4a0b8c369212a05865a88af2824b3dd420f40a38a8241ea03fc05922de001403f9345090211ec2388bb915d22f4c84a8bd906fe278c5e2866502d23fb43db8bab1c5e2f1203fc00522de016403f80a3024a31940b4855524de0cd425c845918da419c81e4125800a01648b780a300fe0dec5e9853f06d205a416d83a30fd606cc3d390bd1f8501fe0518b11162a0da403f855510c9028e83380a302d242541bd8125214a3192092c12502d225c44b78a1318ce3aa47f6412585b6226490881331431028e5888b1506d2425403fcb51162d016603f8059014613d42a486d31a9e492482290ad0796011c37b8fcb05ba3dc48b9900a81ab492436983cb09ea42b42a490451a9e191c3998752814701fc02c800522de028c7e586cb0dee0cd47ff85030bce458425c8ae902d22f443278db917561bc43f984e5213620e43d38a7f219e0bbc1b9824b12b5028e5748bd1212a035202cc07f22de00140b0909502e207ac0518059212a353c0898be706fe08f43e9861880b305a436984f50dee0cd438e84b90a66353c9248047079615241ca86fb047a0b5c1bf8871024a016489f85ed0c821a041b1872885af14cc6a7811316ee0d948af841c81472bb40f58d4f212a044c579823d15a20d9405141eb872a42540dc81eb05ae279c9af8be685af1bdc6a781130da6152427a91f705fe49241e580471c62222416b810d0a66425424789ed0df60dfc438812513920dcc3b5868117160fa491f865104fe3e142f583f513761c7428e8cca85af04cc862887706f227da0f5caed212a353c17f92490796011c7188889021a1b4c2a484f523ee044c2478af30df6028c1b183650d022e2c5688f3504fe1dac3288ff707ea0b6c65c417197b605840b88aeb212a353c08981eb047b13d42a486d30dee0cd438e8de7097249241e58d4f0df60dcc3b586811fee17ac328417197b6353c17f92490796011c7188889021a1b4c2a484f523ee0e540dc8aeb212a08f46a79249008e1b4c2a484f5091e1bec0b8423d9a9e044c0f5cbe116de0d94170874c82e30f2c3b583730d022e2c1f4865104fe3e141fa92fb197105865e98bd115d24254299900c81ab2f649af89e2813f0df47f3407fa2de19b403f8161047a05a404f80d50a66417c23e8bc1092204be2398bcc81ab18d406a8bdf0b9e2cda06ac6f7066a05c409f8409097205a403e83fb05ea17e412180d504821b34089811f0242471c0f681eb0c7e11f42c7873d004224441258425030e18943d28661231d027e0b09095184a134c04f8533184a05a41bd885707460b5c59f409f8a661bdc19a8171027e102425c816900fa0fec17a85f90486035412086cd0226047c09091c703da07ac2c7818700424a3c7ba824b0f4a1e9c2128f431072027c2b180c1025d134e84a8be085bb13d436a85f10e2d08f68b7866d00fe058457582dd0cd60df411e8af0881301dc2ab904885bb4254579417189ea1b548124161a12a05840b882dd0812417c9af89ea88130b7489789ec85bb2f842f984d31f6e2f7a0b8c3fb0d7205c429982dd06fe4d7c4388a9b0746))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7241b980a505b624b45e4928f0ca219d40ec82a0814b339c165824512020f344968e93253a245a03ec12f00b24c743308241034605a404f8103107a21ac42187f1106e3d0c00282cf05ce01cc1b2932c80e72dc4253929d16d611b45b34059825e09040d18169013e040c41b8f4306f6064411c84bf0182240c166811d066201f40b1809f020620dc7a181a3047205a40c88139026e12fc25e8013048207cc01688430fe220ec6f188390bca3fec00284a7103e02948c781a521c60b040e88b71179211b475c8653175e09245de9315072201640cd812100e502960d180c3000a0e540338241005a2f9c4a0893f16ee0b6c3298d531786413c0528408859b040c41b8ffb000a14cc27382cf05ce2df41b28b7721c62dc2097c241034605a404f8103107a21ac42187f1106e3fec7a18005023a0b340978559071e4c7437f866106420dec09f8ac516722d0416d831d19ce4a7418c85c70a022cba190c2cf1c9e0b3c330832116724a742538b2f08da2cca166c6e9158a1cd459c4241823a027c0818839034620dc7a1802d06f60e5c00282cd05ea01f423988f102d2064425f84bd10861fc441d8de30bca14cc27381a5094e06845be83a506c62dac120847d09062ea45db931517890906326811d0662058c04f81031076203c00284e700b215240cd84010226048435c850b0e1202842e5829d256e0902166c09f0346425408188371e860b321cbc005020620dc0b488430fe23d0c2538ac508e62cca097cac5167d00b60d1809f025e42540b48103106e3fec7a1837b032212fc1cb802d21c62f921cbcbe71eda2fb2097d095034605a404f8103106e3d0c1cb802d094e04ba1cbc09f020620dc7a181a3059b05a42538bee833713dc0cd41a3a12a0fdc04f8103106e3fec0028af30dd2068c39a8aec83470fdc57980050dd20fdc04f8103106e3fec0a0c76708e62b9a04fc00500fe108c1cb8415083e0dfc0b486e90e66027c1b18365073a2dbc0a08bdb23d22eec0d18bc721c6199c450886b253a108204fc07f000a1ba40a0809f17b5050603f8169000a1ba40a082cc88470e5c20a807f02d20014374814119a22f1c2398bda884311b45d6441f805a01fc5ef441580fe0fdc57544098eea2562200c3730c9a1a021fdc0db1bc90fde7d2811c872f425403f8be083430df440f417b8e4a2fe208ec00507ee1ba40bd811d0206387441b417b823a040c41b8ffb000a0fdc37489e70ece2a3a08ec9e500ff0014009839500fe06849b683a717020684002840102f605a4374875f072a4db439a82db0cce2284435929d023a27720bdc07f002600141ca81a126da0e9c0bd837f072e14320bdc17b14f60fec200c005072a06849b683f687f701fc0098005072a06849b687a1074d0fde84a89ec82f705ec8d9807f002600141ca81a126da0e9c84a8b81144d0e8629c853d17710686240800507ee0e8485381a087ef429c1fac48515d90f962ea83e487434254604417b82f60e840168005072a4db41bf807f00260e9c1cb89ea87a3138435f8c4487430e848538af0813f1cd47d9809e874300140bd807f00260da4242845707210e5e696800482f700140bd83d1074105ee1d0817b072e42540028b81145905ee1d08397212a05ec00283d1872a4db21d0d0950742410c57943a1872e429c1d0417b82f627b21d0c9b902f62ca21cbc07f002612141c8407f890201fa0d1c37f21fa1cb445184bd1f82064203fc3d100fe00141cb81a3072a4db42788ae308f611c40d983a115c906860d08ae287cb199434b8867102a3fec22443d1a12a068c03f8005072a4db457943a1a3122b9a1cbc07f000a0e54242936d03462bb21acc7331b8636543a88dd304be36bc6d341a3a6ce01fa08ec9ed0282042e23489e080ff1204002807f06b20c8c66890a700fe0d6484a800506462dec579407f86b20014191848500fe2bb408e810a80ff0014242854108f6068c5f386e9175e2ef4238807f17910d6623d8485000a279c4ef89dd08e21e044f0431f8a76376a185d2e915dd0b762c98eba85af0ec476442998dee36a214ac9bd0dc107468018004835b00a4759419388623ad20bdcd810009051629c89548237166448f404382222a02011c0430045040e419800480271c0c009402d86d21c9429f800506fe43cc44e8fe30e9605142a981690dd20d6425b8801085e22644518fc103261e9c0c3802d04e202249a98103263e046a0a4c32d10e9051629f9342827709c431d41238b5a4dd208fc5d7169d047600284ef02d24b741bf86b926123cc2080c37b111a2bca06fc17b08421002051cde5055a3b5a04cd0571e7101fe3378e330ecd016608f813a800b00140098059028a0e4202cc07f08f6016203fc0df0132004c03f8369212a31f203fc0a300b20264009807f164a05a40a28c77023a11c462a407f80b2004c0a2807f18722c1c0b4811d08e230ba03fc14500b204041bd807f05b614fc25d83a30a261fac3d38fe3030e2d0c94d40df81be026409140df81460264009814502921c9406f8b13187105265928ebd18ed037e29e801306fa1c9425d8be2814706b402c409980b2004c0028545013241ec1d340998146016423d801300b2037c04c848517c62bbc4f48bbf01a211c45e54099828a123c02c85450aaa004c1be8be3071a1ccc0bb90970cce02620a2c48500b1) (ReplayFast.packedGroup 6 0x2c4f2837117be14fc0818bdd014a428c19b84f702260f4408840a5801600e44f28371206e2eb45ee84eb02061ba45ef87250a7e2cdc2ed8749014a47320a8ce2d03ba01140ad411d86321bd49b2410184a20542052c383065a06c427b8de901f60f0204ec3af1cbd00e6005809c80270e0430e91fc8017040c016800b002648841b8847b26a2277c0888481049a2772009c013007213f40da81a3036a13f40b4847b250a04441d08481090a02940808be917822ecc8c48471179904063928239182e2efa052cbe504722f8a01cc16913d61c9423d8c1713bd004e01c922113520dc40094039807213f40da928508f607640528111034e2bbc5788ae525ea120457140a5834e0fd201cc25126a2029401c81010cb606dc73d810b823a28943198a02820300e44f589a913be1c9489491cf08fe11bc060888b13ba2c344f0403980724522052c1110a720944052810113d627a44ef89e7240e1c9437480a725ea204c08589dc823b18bc3188a068203044423f89eb13d2277c4ee88bd21222592052c1110a7211e423a89eb13d2279c4ee87250dd21afc27085d50e9100e60d789a8801700b4080800b03224d14052400b84a200141bb819108f6121432d811d02e602940d98b97014e36fc005803882e705cc0524101820202940b9800506aa2b8208ec11d0c5e18c45ff411d982a18cc5fe4101805a0294080819904a200141bb92930dba047472e4199823a15aa0a8c26723923cd47a7411d83520472082c3591da5040e0168be104a2040c4f69221036a041419d8ff1229204445f68bc3090212143198bb51a66196c8c14105a4422fb40f38bea80ff471c74e402d80fe00b40828b7716de05440cc8b7282a300145b281510d7234a49a88110833305a45b7905b00d504160cc836f00fe00b412481ed059a2f741c091d9020a07ac3dd8111114a40ec5ef8f5b07060bb45ed42cd80fe00b40cc824903da1ba41668bdf0e6605a41c08677020a2f6c088854923c10b3603f802d0fc60922165c6b9013e310c4454249833200b45f081eda6a20dbc09c4143a3ee47d40a19270833301fc016800502062e74002819903da2e8c2428177090211c45cf8b9b172a11ec5cc90df172d09061c0810483db1c940028133090a41345cf419982d200140cc8ba317421ba48d98677173d06660998169000a1c9481c8ba0805b00b45b7819900fe00b41c181ed17c107ae95e8ef683370cb48954199813a00b603f802d0e7e01ac0cc837524420e0c77b838113d9066639f806b0a8a15540c884fb0dee029409f84b9066a3f2c93786cb06e61f3c67f90c70ca106460cd80a4805b01fc0c881eb005a13f40da819903473fc40ec4199a50a044429c81a316ea35ec61184df188a044c0cc42398e4a1ba41e884e10d7e044c3a483371a7d00b60c8802d26a2044427d81b708f6120437b89df13ba260c8ea41ed86de0e0477b402d832227ac4f4935102221afc1c0802c83d701fc0c889ed03462dda0f3c47b26a212042428bc302222ed497a8be683b30cec0e8c13f0dee37a498690dc834706d41b78e5e832300144ed819b02e62e6c09f833508f606cc2428f9120e62e5c7e18527173e2cb45ca81130321066e002936d17410646030882282e706cc7f84121868a0d2418a407f80fe04840c8819b02e506861538de483371cfc035837526a204e60a58138832300145ce90a715c105de37b86d303d504ae333866f1809048603f8121025605ce0ce8aea8283044c08b8bf7022104f6775812f876e397a095c14b025e04ac0db935116da044209cc111024e05d209bc36f235104ae0a581af1fe204aa097c12f15de2bc4579853f26a2044408b83d0825f06bc0a58e1b025735dc0884121813a00145d18ba50a7e1c94238847b090a2e645cb8b9f0cca18b49448432823b00145704103800a2e92080c00520f22b82052c00513b501fe002807f16ca02944e881a715b1029603f800516ca02940d38ad0814b00145b283db134d027e29f8fac80ff01fc4f2809d034e2baa04ec005173901fe002807f20862b841c1832d06de04aa03fc00513b60f6c4d4407d9fae3572016c53f20d5004e0d78e5e800b004c002839500fe00b40a5818d0372019a039c15904ee3b8a009d09500e6040c42187f1002601f457981a115a101f608188371ff6205400990970182034c03e8365000a00b4191810310861fc40098837102a3fec84b80c101a64d7403ecb77027a2daa039d09500fe2bac039801300fe001484b80d316de2f845e382d30dd20df424f4073802601fc3bd4013a12a01fc016814b072a01cc0dc80050646004c033807d1caa0cfc17386c91c9901f6002807d072a01fc016814b00e606e40338103106e3fec57986e9028101f603f802d02960e5403981b9000a019c575407380e6156c016814b00260dcc399838d02ee425c7f9865306ba034c072809d20820e9c09381171c1a38241cc8e0e80e7425403e8073005a20945788103106e3fec40a90970182034c0b98bec80fb01cc016800506460da4802916f020101ce03f8635005a00141918bdf212a22345f040599eaa4602016c1a306f601f408e812f00b24c743308241005a068c0b4809f020620f443588430fe220dc3e88f43000a129c40f80a516e20b6c03940a5866204fc1c786ff063207b40f38fb106060c047ae931d0cc2)) (q (ReplayFast.packedGroup 6 0x164465b878b0e5e20b492f8f9d1e090fd62d286a70cb2453430d81b51e090f661848ef6875f0c3c26c43a58aee07c21d0c59102710e7634387bc800700940014399804a3df48a5859080071e4c3c480a9000601a2166cebf059a0ab41548eaf03823c121cbc3651d7d0e462d8828d1cf10e3e08d83778f861e4c7be82cc86eb00c496883d486d3085c428878724be01a42c88f0500a237948148eae86cb0a8c75782a70b8608841accf671bc90d5601882710862064c7a480b286a303946f241d59d3a168c01881d4866303e472f41c1843e499a083c5bd046e40fa065c3c5004a01c42ae82710b3a10c405987910f1a1e547a387870f2e1dfc2f183d90c6e3bfc7948f05106e1a847a1848708a211746f2804f01120a9c0658ebf055a0ac47578ef706120d447758ee7042607044ac8773020e3fb2190c21705523afc30d84030b2e497c42788550f7e1e2408d8d8f1d3a379414187cc85eb165c92942398b2610c496641eb8116022411c8ebe83b316bc8a14071869601c209ccde501b2397a07fc0f71cbd01c6038848300e203fc236909503b101c66e180ff00e204e407d8ed703d60cc453041eb81fe2a740718de501f63b5c18a869d030b0ad4782413980e203fc07d80e3090e3b5c6f28aaf05b60a9c15a8a831d7e0c84782407181fe2a446e18071027229840c28ed71d0209c47a98f0322e21a9c77f418581fe2a4417a8a4f0d5a3bfc4f98f5322e104e60388dc31aba03fc5488a9d05de3b5c18a86270c9a2acc29d84730d4e1a745528eff1e0a105c1f78403056a21fc22a407181fe2a4454e8aaf090e04e453080710c623c0c0c28659229a3c140f5861b135d07ae0748de50d6606d20c2c5b30b4a07aa09ccaaf02723b5c16d8a83030a3c1495a8667156904e65578d5d152203f41738a4f0bb2019477f899b0a4e181a07fc48501fe0d0c76b847101c6379409c817081ff120407f8dc3069703cc72f4139855a0ad475790b71e0903fe1a180a101fe04e439f85450e661d5c3ac806b0b5a3d3c4d740ff86863b5c07f8ebf054e0aa46f28f05212a4cc207fcd5d004a094405083431dae03fc073856b06960c5414193191d3a3bec10481bb0f861e4c0548003196e0f4c55582db00850d2e54f82db05b229f471b8a4a81ff11c41a18ed719fe34046f280ff0ad238141588ef686930b04782434581ea370a1a1c0fd1cbd0cf604c8ebe866326bc740827100764354781418588ba0614190c45d1bca0ab41588eaf1dee17141c38f9a862b028478182a108620a6217fc7c1213d0bb66ae8e9d13e607e42d28d371d5d0b360718de485970ae46f242999ea63bea126c3431bc909260758e808473493c6f241fd88ba3cfa072c0e51cbd07b61578eae83d745c477f41e78a8a4aea0c8c667032107660ec867f1e0a199c3348c4c83b3312c638867f0cde3c120dac2c11d7d01f60ff81f503fa3bfc03e8e9c835328dc51a83d31475068e51f8a410baa28d20cfc0e51bc906661608de483232aec3348aa882eb2a8c1e98a9682e749a475740718cb601c478141398cb6041478141318a763312090c2251d5d043633389a2820b04145318a9f0c662ae2082c10500d618c455041058c5e2972080ceeb1d3a4aa410692691ab901c60388c6f240a30d204cc2a91e0901c60388b890c5a2dfa03fc62f0c6630f201fcd671afe12646c340398af6161432b402d882e19942a88801102e22743b084528017001401682510016052c01c80330e7e340467f8101024e38c472282ff092e152404c8b9d124e01fc800803f08521274692810d021e3a747738803089610ec77d874f006a1ac47834101806600e4005802d1c1a045c080809917c2383408b8101013200145ce83ad17b6353c5ee86e91cbe06ac87b8aea8203001409c8b9a80ff09446e1810104a23c0c3aa827700fd040696c8e9d04ba0482019c039001600b4080813926a2041476b819f007200b4080800b02724d440828ed7006613d4128832f1c3e0a647758b3703be081c74e410597be2f8412882f717b6199c3178f051e06272c7bb40338202002c01c8139005a4d445f08bdd006606640d58105077d00ce5ef825105e20bdc59b8bdb0bae199c3178eff1e0a00cc78141018072002c0a5802d000a2e7404c812702ea2e6a04cc25101320402090c1591d7d040627885410ad611ec24280f301fa0402082c005070a2e72038c62f0c6630ca01cc00b005a001401c8371173a04145cd8117214e2b842408169172a01c423d8b96820b09441b887330a8a1554002848f0ad613c404c8f1f090203cc23d8471172e029c08240398016052c016825106ee04c4088812709c614e408b8cb1196605cc5f08bdf07a231145ee86b907060cbc37b8f890e323eec7d08fa702420d2c1a38dfd1bfe097412f82531ade385c70486a9007105ce12883770222045c0a58127036e37e2098c02d04a20ddc005817317c22f7c0c88aeb033213d4165813083332f7c3928aeb02d204cc08e419184a206741bb417384a24d441bb411da0722f72063cf35018d040e17883c080e7094474b8db500e63672052c1fd1d0900e621d865a801700e400589e50362040c0d38aeb014a0e0c196813f206e0ee45d682f105ee0e0459b8bdb0bb23bd43038eb720110296005803913ca06c41c1832d027e40dc05292c70dee0cf408e40a58072) (ReplayFast.packedGroup 6 0x2a412880af01da3afc12f90c11d3903b612880ed1cf23d342bc8eaf0f9a013a076cf031d3a09dc0768dc2815f02a41288f051e0600f40018429015e070475f82651b86010447b8eff0b260a5c11782bb83e6077214bcf4504360aea0e0c03d1e9a070475740af81523c14781803d1d3a09dc6e180af1d5e09f606d804e815f3c0c0548e9d04ee370c2cf8f05000610a40578eff13e61104117cd5d052e3bea057c0a904a23c0c12f8ebf04ee370c049803d049e161c2c08579038e33fc68082250ace07c4444805d0d5a1802054cf051e0600f40018429015e3bfc16e885d1e8e09f41628d5d01524c941178e4704f616d42db8f071df63dbc4de8e0c81533d340548ebe858b09f4782800308520b74430879310ba3d1c67f8d010bc63bec1a98eaf264a0b1421c843d03990d4e01e80030852086c7a68f451d7e0a2c6e1808b004a02c213ecf05000610a416e88610f2600f474e827d1d7e0b046f2835101b6370a1a8c02f1f0109f6001842905ba21743e08e9d035a357413e8eaf03f64a2c16382cd1b8509f674e81ad1aba00f41118f950332370c017909e833309f48cf40af815e046e01e8f05023608c413d8fd0815f00f47828f03015e35745f88eaf01c2013a057ce9d1e0a02bc6e1835103323aba1a8c03d03830b1c1a841999d3a00f47c58de50112257a057cf05007a02bc08dcebf264a032e7c58198815f00f40018cff1a0209f40578eaf058a3bdc8cc844506a502be01e827d1f1608946f28b2b041a3bac184809185923bda027c2c71bc900f6027803d1dae032c057804f0b6200f401d8ed705523afc1418090809f02bc00184471d02370c21f8efb0062013c01e40af9dae046c01e80af01973c140e080ca815f3c0c001803d06d203bc6e18ed704e23bfc21482dd10c21e4c001842901c6379404480ae86ef0a047ce436982363f5c01e41078822041a1b2ceaf06430ab4166c0d71bc907b62e28621212a19ea08dcf031dae3a741358003085207b46e182a1005e0c8475782cd1dfe1a34105811b10921f0c305860f0f263c1475f80b1010e197a190c02f1dae09ac01e81f506ee19e2166cba7007907b6077803c81973abc059c0e3066100f676b8d5d019600f40f680b2815700940448d8f229602aa14cc2af1e0a446c19841ed84a2000c214843f088e3bec6e18b01005607b4782911b1bca022405587911e8e178c77f82991ccd07b600184471b8610fc77d83211dfe3e9c0f640b3807a032c6ae80b31dad0a6634d85bd0c2a088439081d588c619f2059c003085210fc2238efb1b8600ac05987911e8e178c77f81d51d5e0abc7828299072d0756110836524723afa01ec0cb1aba3b5c00184291e0600f46e1802504e202cc3c887950f2621447a387870efe1f6416681d51d7d0b36138860f06ca3bfc3468d1883ab10a413881d51e0a33fc68082991dfe1a342c982170bc615b41728efb0bba10e421e82cd1d5e0d6615581cc859b0a8c6f2895905620c8c153cef706123baa151c5c50c42117484a868285331a842de81fd1bca399c2de85ab216e0884231860283ab45fc15782dd0b3a166c7578eff1df63c1c1108049258500f678180cb1dae00f412890e11f3a3c1482b8efb0b3a3574001842903aa3bfc10b8297a2e2178c34c839c83ab325411081ec807b3c0c0658d5d1dae000c21484411df6167401e81d51dfe1a3410b91711a22178a0eaced71e0607547828c9504423abc7ce824d85463afa0ecced7142e0eec5b241d588823bec2ce842922fe21747a382af0bc63abc77f85c3044232541408ebf054e0d62065cd5d1dae000c2148e9d0052082406584471b863a0405992730f2107361a98ef68197357476b8e9d041200a400184291e0609ac33c87c30f26032c0598dc28197000c2148ed71e063a742cf826b1aba00a410486790f8a1dfc8bf8f05007a03746f282a71f3a3afa05ec4151d7d00f605e8003807a03fc00140a9858201c60708de4807b000c01e803b019616c476b80a9080207840388f048153000c01e80cb1dae0a0c166409183c201c610f81ec807b3a7476b800301de370c740802f007a10441c78efe807b3a7400180cb01de370c0178e81007a3bec027c37703a9000e1a18d5d1dae013c6e18003019601c41fe80911dfe085c241923f135e0a62048c0cb1dae1a9c91f839680e3357476b804f1b86009406580030b623d4c77d80711dfe45c42cb83690f22024420083211e09024612882830152022c75f40719dae032c038855d0d4e48fc2438ebf05523c14390845d04420932027ced70006485475f80cb052e010404881a080073b5c6ae8e9d0412013c1fe81cd1b863a0400187c324ad07366ae804f1dae032c82c83fd1d3a082401481cd0f861e241d0404f8196013c7408dc31aba3b5c74e8209005210840e6404f9aba3b5c74e820903b2037477d8de5009e0e6477f917107ee094465b43999dae0fd4143817086973d8c77d40cb8686032a198c2ad1bc9032e06583311ab9041e350810681970d2c6e18f031dae09c421180cb07fa0d5477d840f1dfe085c14cc41f07323792065c34b1b863c0c06582988847370c0128f031dae09c474e8209251610863e187931efa379420fc0e71cbd02660d0925901323b5a20ac2a31d5d102691b920a88031a748a643f79d3a16646ae804f1dae08240148efb22e2))) (q (q (ReplayFast.packedGroup 6 0xd9476b40df80b20d0c76b8eaf00e208fc06f82810531016600180051d5e3c0c03881ad0bf217b402c8ed703aa1a2478281931b8609c45b2817305390786214831482e305c476b41d580e206b42fc81cd800600145cf41c1850206d688d8120835b000c0028eaf1e0601c40f980591dae064c6e1827116ca0a741578f050b7a06b43eb82e50d0a05ca0d6c003000a016476b8eaf1e06064c6e1827100e207cc5b282a1046e35741578f050b7a014411a81b50d422b2a0c9c0591dae3abc156813881bf093476b40d78b3e09ac00180050051016600180051e0601c41188e9d00b202ce6e18277267d01f61198e4a80e30d0c757807100fa3bfc0598ed703fe3c0c3468907000600145a389050b26357406b80df16560abc78281931b860a740128621055a32346f291710b6e4cc437c8fcc832707fc0e040df9dae3c0c12890e104e2370c2fa8c9081af357478185931dae1a3406b407d86863abc06f8d5d1fae037c6ae8f031dae06b403e8b2b06420a8206fc0711dae01f478181cd055e3c1406f83fd081e3bec0ea8dc3020e49340c941d5835a01f40e0c1c1165507367818ed7035a01f4595829b055e3c142de817383fa0cc2090c2af1e0901c676b8f030d0a01c438181211dfe16ec2c981ff055a17746f2884d1eca038c76b81ff0b76498c6ae41219dae0abc3508f0480e301c4059c0b31dad01c676b80711dfe07fc78185930d0a35740b9848308fa3d4c77d9171024105ce6ae8f030b263b5c06bc003000a3a7413580298052218a038ced71e06000c002817300e235741568de51e063b5c0d68fd71656035c1504071835a2cac3428051055e3c1417287d70f82150c74e8071036a370c0e0c281049906b6128827104d6370c64a8e9c82e701f476b412180563232083c051081503b673c8cbb0b6a1c62072c1df03ba15e48d6405980b2046c757827d1e09016606d80591d5d038602d860081bf16ac7b540b1800e0e92054c43106e9021600880090109023e2d58f6880e316f42d58604809f33f467a8499195100f601e8d5904263ba201ec217042a3552017c0d90785000e01e804f005e01c41c8828d0b6235749528eff000607cc10281e11d5e001c9324003805e000c21f8003085200f40178071051a0e449528eff01be0e446ae8429089623dc2138efb1dfe086c2f18eaf0fea16ec8734071809e00f401780031d3a01c40f9808f1aba49a475781fb1dfe1044390408f8c2a1a7c03089f305da16f40ea40719d3a00bc027803d000610a467f8d01087e111c2218efb1b8601a475f825d06a247440dd40698c2a1a7c13f8f210e661ce44e5865680b30e4c6f2404d9d7e00d615e8ef6805f00f401780fb1ab900be0178eff009a3abc001803d009e3c0c01a8dc319fe340402c8de5011208e477d8439087a0ae416181cd1d7d0166074803c809b000c01e804f1e0600bc77f80351b86013410d92591e9a379475f808f04720d2a026c02f1dfe013c01e8e9d009a27cc0fd8172809b000c01e804f1e0600bc77f803501da370a01ac0351d3a010414582bb02363afc0268d5d24d23abc15c82cc809b00d474e828b0852016403085c5043607c47a2804d1df645c42f1802b0ffe1e2c034403582363afc12f80351aba49a402cc0e51d5d00d621481ad0f861ff42f184411df500be781804f007a02a475780e51b8604840178107007a013c0f985ab03d63afc132808b000610a40128059038100be090803d01523abc74e81f91aba00bc75f82b900e100be0548eaf02423a740fc8d5d000600f402780e51b8600bc781827703e616f435184291e7e03846f284630112180c05885a90f2200d477d4121807a013c0548eaf01ca370c2de86a31e06048474e85ab046228740f58ebf0446041e0838d5c8447000c2148051004a06d43c881c083d709ec31086c48383022c13280b0836b0ff474d4121800600f402780a91d5e03946e18f0301db10a413b802f1a824a2a01ac03501d9039608d8ebf01ca0b2a08dc621033102a602785bd007a1a8c0018cff1a0208940f8805d00b618042bc84670cf9013e01e8f050152013c7578087858e37949279324809f021c77f803d0152013c1c8828d000610a410d84271e8a037e6e18efb22e207ac17a40878236013e7828e9d010e00f40278ebf04ba02be6e180ab85820fea027c04f015200f49278de51902370c07d8eff000610a46ae89f3015610fc8b8404f9d3a02bc054803d0006037c9928003007a02a474e80af01be3abc782924f009d037e2d286a91e0a3e2c69b8de508c601dc0da8f8f0b8608940e285a50d52186c80f916b0da21ada043ce9d0152000c21480df1dfe16640438ebf02423abc0fd84471b860d448e8856e824302a40908d5d1e0a02bc01e82231656083c77582bf07b104860018429035a1f0c3c987fd06a2178c09040879d3a037c05780870151048677d844b1b85021e74e8eff000610a464081591b86021c01780b105fe1e4206fc0df1d7e4c9401e80cb1e09037e01e80a91e0a493c6f280df17e236aa076c7c11f19037e00180a91d3a02bc01e86a90c36407c2a5924f1bca071c2d28f051a02357407681f905da3abc23185c300ee037c0ac40ed96560b1c09040af81523c1401e800308520944148827f1b863afc1a887910f820b049928de51f163bfc0d680e11ab902a6782803d1e06) (ReplayFast.packedGroup 6 0xd47c580cb1d3a27cc06d82eb1b8609745954035800e33fc6808027000600a402680351d7d013630d827f00e21acc32b854b005d00d66f28349004e001c30a81ed006a0132014c2f10007009c0018de501ce02ba001c0031dae021c0c240039dae009c6ae800300d23bfc10b80290132030492c80af1e0a1a2c5ab81ab03622b244e08091826613a487f4029804e02646ae80691dfe3b5c003809d1e0a1a2c10b8003000a0aa475f90bf012209440148e9c813b0cac05583ba81333b5c6f281851dae379401380070c2a171415880df0cf501a601385c300d202647b38027045246a204ccf0501323792034cd0119fe001c034822907760e1c6c640698b4a02f2013c0071d5e009c04e869f00d102767578ed70242009c043c69d000d009e757800701da009c034c0871e09009e1678007004e493c04e8ebe804f37946808cff000e0b0c15c8ef71d7e0bac03483870886009a076ceaf1dae048475780a31dae0aac99880df870e3bda065c21b01670a340c540af87860c241df40ab8c2a00d2048c283217d017618683ae806b17147b940298b3200a2017c61b0e663c82012cd6b1b7a12646e040238b5a46ba003c02f00063c0c002800700463d3476b803503e6088410f821d1dfe3574346805d06ee370c13882e50fae1f543c3878f054637940128b6507060762012c0251dae3c0c1388d8f1d1e0ff40f0405d804600bc01a80071e9a3b5c10e8f0500ba0f0c15a80ec80bb008c017803504423bfc78180071e9a1abc76b868d039900d6017800700ba00bc0118007006a3d340488ed681330ad476b4035806a017606f81ec806b3d3476b8003000a3c0c6808cff1e0a1a2401a8b47033e3bfc1598215054d00d67a68ed71e0a1abc8ce82b51bc9008e003802f006a008c02e80990b8a02ac7cd838706560eea055c3832335026601a8ed700ba024678282b307063bda02ec0231d3a3c0c01a8ed704d6001c0018005005e2d94150805d03da07cc7818ed704d6167c00180050d0a03bc04c405d806a000c0028e9d1e063b5c1358b6505423c1415a813880473a7478180351dae09ac2cf8007005e0174782802301222cac15082b3056a3bdc6f280d906120f0a048c0231d3a3b5c10382091dd6357418480f9077d008e74e8f030b3e3b5c135805d000600145b280230541017600180050b8a07b402b86851aba082401440239e063b5c135859f00060014782868900ba2d1c35780231cde3bea02eced70412082c02e40359d3a00d41788f030006001407a80b2806b00bc003803500fa0bbc0f640359d3a3c0c01a80af01ea370c13b817280b309dc6e140359e0a3a740018005006a01643339095169101667818003000a2d1c02c82ef16c9016613b8344806b00bc74e80ab1dd63c1401a80ff13e500d67c5830901223792003cf031a0233fc01780070d0a00d41a18ed70d1a3bfc110819e806b001c3428ebf00060014781802f1d3a097c01a8ed705361a343448b651dfe3c1402c8229077605c46f2838b26610166001800516ca2cac10382091dd6357419792da806b00d41788058806b3afc7818e9d04be016401a8172815f3a7409e802e80b33afc7818e9d04be000c0028b6501ea0a7a01acebf005e01647829259020200d46f240599d7e3c0c003802f0d0e032c77f4007805e016400380af043608741e1817101db039c6f240af800e01640178e9d05e202bc0768227235102be00180051d7e07cc781825f0b3e02bc76b40ed8656090a057c22b013300a46ae4007800e3afc01780991dad001e0c98059005e02bc2e281f1000e0bac0ee40af805e01640c982f7015e05cc09782eb01d9067e2d580bc81db3bac64d8eff0432357473c80ed0b6a4a9c5c640af9e0a3c0c75f8265015d064e7818ebf005e3a7412f81931dae0a6c5958209041635745d38efe83273afc74e80591e06097c017813d02e70bac595413d827a02ae106820f00b901660018005005e0164055821b21c22d940b88139053902ae02c8f031d7e000c0028e9d04be2d94173829a80b33afc01780591dae02ac92c81a08157016419e8ed680bb3bfc66e8d5c80b302ac75f802f02e61714934925903e2379402e805b00b23bac01ac309006901666ae8003000a340467f86a5168e01640c9417382e63afa0c9c2191dfd05ce7828e5f0582067a055cf031d7e000c002802f1d3a097c5b2829b015642540b940ab8006001475f8f031d3a097c5b2829b01560a7a0b9c003000a340467f926902e627cc35189cb017905ce5b282ef168d02ae0558f0481c3170c90e403d807a3b4476382191a99037e84a847324b502f62e18cdb00ba038203ec5c521f101c62bb857919ca07c202cc5ab0c0100be03881f31e063abc02c80df1dae02f40178dc3035a3bfc2c9868d055a37940c9807d02e506b676b82ad1bca064c11a83bb055e3c142de83870d423e6a0c9ced7054206d2017ced71d5e00bc1568de503823b5c7578321047d00be76b8f03005e1a143448f050b7a07f405140d784a2093a017ced703e60ab46f2802f1d3a035c6ae823b1c9500be11a802e817b037c05e8ed6813b0adc04e40df80b20bc40384059800600147578f0300e207cc02c8eff0b260d0c76b868d01be370c13882ad16ca3794150829d01c605ce6808cff1aba009464683fd22e23d447a9854708720d6206fc0df0686)) (q (ReplayFast.packedGroup 6 0xc26a812100c7018c3d44121839a142a06ccfcf0222014c794883d10d620e43d388371e86074406c87a913da2fb45f3841d108a4314882874321f50366794883717223b645f240ad9e5220dc031ced9116d014e088916f00a6018c1d6830b075a425446884dd22de14cc57789a915e22bcc0cd90370e4a1ba45688ae306d604e43a481130bb60cdc561406380c606c419687fb00c640dc0cd805322de0c2c8b7853315da2bc45688ae306d6420a031c0530222049c031908922de14cc5798aef15da26a42548ac306560bc43338533242620e42f28145107a21ac3d388371ff6234436086bb0dd2053408b916f11c2239439f80052242144c39590b5269a02b41b681a90fca2e1c3bc40ad84da09e420c8e0080c704448b7830b11a226a2029c063075a0bdc08884dd22de14cc00283830dee0cbc0e892c70776049c1b1836f0ac626a40298839022e23443d38e090d72060c12b8fbb00f237fa031c06306e204448b7832f1fc21fec17582f1245a03c40d884d5000e049c4d48117039a35ba031cfcf00c645bc579406382220744093832f0e0645bc4d48af111a213742998563107217940a285a1078a045c41d90331fc620dc7fd916f000a1c9435e88e115da02b40bd86670a2205b40b58ad122621d941758fb9097e1bbc85581530056018c3148613198a0af4152817f1baa03646b440c38bae030c38440c582d20dac09040c38dca12fc37586e70ee243fc33082d9018a030c315869082131f74084877680c7202440587e100c60ca2056c4dd0a66158c41b8ffb10721e9c08b88d105f6199c3b28fe302f617940a2883d10d612242a6812d269a14543a1842d015a43ec71a417d8dd23f8c7fd84dd091214cc2a686bf208e448c24587251f5a1c2408a85b90b2e14540be861110b61f6c2ba824707e1081e0fc808883ff26d44d281fd8bae273a044cf29107640cc41c85e50f4e20dc7a1816909ba045c4688133220a4d340a28e69011107e62ea88d1029a1c1486b41a182660682044c6bb02a604d404481f91b1d07ee332912d0d1e1cac13c81a883f300c43c187db0ee6042617e810883db40dc58241d18676140c0d881d0815b23443618f29107217940a281170e4a20f4435883b20661e9c41b8ffb09ba1224299854d0a2a4d34018808d015a1e443c68f4707920f5433191310d1e12fc2018152825f0b5c09741eb86c60ef20f0c8271bf107666938dbb043237320eac2f3078107361398dfc828f051c1c4855b09ea0cbc37b8e1f01ff03fc18c41c18c5a2e8a0bec36b10fa20ec40788391fc6139c299854d0d7e411c3a2870902fa10ac16e412f825e3b5a057c531015d03b634280ec836b001453841b38a5e08f20d6c509086d06ae68f8d20835310c43fc414d8e1e20ec8198de3101e20e42f2883709d215342ea9051029a06862448117028a20ac1ff815282e70dfc0b9419f91aa00144a54197948a001457d4193a42e3d847e98f5e82ef36747438e8c82e71fa44388f431ff61424283927c82c3406c4194155a0363ca20a0c6b9028104f6387881d02f504c67038edb09323b82090c62f01c61d1c7ef864e820314c443c40ff891e13d42e340e38c5e029c40840df82d24282066c62f05aa1a42065c4f307bd02be389887c8003000473d4069856243fa014d095005100d61e98535006900a60988a79026211ec0148069015e120424280cb019a15ac08880df01c611c4539888714d9038e01480cb1fd229da06fc48114d103367f48a8b146e2a8439284711bf62a62065c1b700d102be03481af0ad6069c093847100ee01a42408029035e3d0428d85190ad613ec23d836f22523cb4267838501d203740718983260203340cb804b0672368a04cc6671e35021e8bd8f570e3101a60988a67005201a47f480fd090213ec242847b0dee05dc4c1847b14d61cfc537812114d229cc1e982e11db901a653c8a67005201a483d85170902121427d855509f23f2c09f8f91268101a61b1847b214e02bc2428069133a3af44c74069820202740658160809b342468a8431193d00a6098802914e900d61f78880805300a41b8802926a200d4014847b06c629e4240809914ed00d61ed802986c6429c014854520f629e453386e902e628c494f8133132500a61b190a7009a00a42b58471090a06cc53c847b0aba0d8c0438069013a02bc06580fe805300a406f8034805300a403380bc805306cc0148068809b04f40264099872a010c35f84e101323eb444588951ff620a424d8155035100d64ca8a89006a010a09ed36d027901360268a86830b37e47418e7e82e700144414029805205c61d38a6e805300a453c831314cd04f657c8005148504e657883d115e504c62ae812b86c6002a04cc5370131013602689a082430dcc0354101800a29da07fc005146e0c7c51c40ed8256301a063c48f018d037e9b68a3281b7029c07a8dce819704cc16d853b06f612ec28987b8817b001451840af800a29aa055c62d0261028e3378a0a813b001453940878016299a01ac09d0e4a021c01a8117111643c4519409d950e090457c40998a762ee2043c4e10d7e14dc6224069800a264a026c323000a2b045218133260900d629b92f880531afc2e64027952a01944cf40078686107c6f28ed7030a37940518eaf03da05c2001c00305ee000c0138d0119fe001c014804d1d7e) (ReplayFast.packedGroup 6 0xef202ec0290779016e1928a748097190c328902f20950046195819d06de016c17583830096004409c90890241012e0db83be80230dbc195805b21120bac1d680a5027206741c1832f063a1ae40a283bf240602242a487cf25ae1ccc008804b00ea01745ed40758a92181c03a84f31bed01760fe8bdc80970dbc195805b21120bac1d680a5027206741c1832f02860c7435c8145077e012c2a487cf01564bcc96192e100760a0c3f6800306ae181c183805d0356025c0c086091c2902ae02d836f0706480c1d6908905d60efc04492d70c4e1ccc008832f033a04e405286b906560c7403a805d09d21c3c41d883d101e21ac04b80ab163e465459140aba2022c9c33382d90d29025e387883b206614cc18e808d116a01840558181012d017606f88371076203c070805d03fd03865118a2709ce465202ec6231db228aa025c6b900962ac451e899b156a2abc8808ed910f5012e2a486b9063a043402592c325c21fb4303815702a6019401381fd1525012e90180890a921f3c96b86cf0ca2123c3998011063a01d4070815702a6018428f8831060e17240f7805d06b6128c250804b1ee9055e52081fd147d054e2748133011a055c297879f153e3b6455140e181d60a1c79d883080eb480c07080750c0d04364cf899d1346043417441458222051453889931e5220dc53c8ffb023205369558a30828b00c44f2908b15d5050e329805a82730cec02d83ad065604d60d89037018b181c0628e74814b0e0c05240f7824e0612052c36f00b61ccc0089203075a0bac844832b01ee06dc044902d0eaa152484291f305064b5c1838115065e01d430380f9106101d603a80a48233290455b8ed9157d04565238031166d029608c811522ee0292090cb371376291c5619107167d047e19689ba80b70dbc02d82eb023b06dc6244119822a350c0fa8d48822b354c8bb8e96821348dc0e9405ba2de016a056c9691065016e84a832d00b602b41978114815b29c402dc32f02120cb484a832b015a0cb41958109212a0bac02d80d997da2bc488389ea80b7016c5c889a90a662bbc25487a315da120c571405b8a6600c418e8af301b20244862808d01920b0c16482b100ca2f3c6788eab1dca2ed41f9926500b60c3c7bd4109865e4254196807b1462042453c411597c22bac4f2813317be05a4392811c815b2cec4198ffd015901ee55e8ac100f6290a084d05314e902b656180ad16c64aac4e240ad97222cfa03dd245134101d603d807511120084180831a802f2f740188a748023006c0088009002e02b207fc52d139903de175836f077d037e299856481b32e444f640c59a7e2cec5f185d91761030e37b80fe81730dac49e40ada4064a8a055c55d0005025e079904f042e3732046c4e902663c9a044c0e71205020e0d8908680d3390405540638f4e13047e1405785624a72029c4f5028500fe1c18b78806300c41d682f70222014c794883b101e20e43d3883702d214cc84a8383007e015c0d8813f03360cb41de8363083a062408980a1066e44745468079130e243c5ba8b77121a05f202bc0570f52411c5f640579e5220ec819880f1072179441b816909ba15343748057210206848f84057915627ac453817c807f00c41d6803f212a014c5f48b9117d500fe1c18031075a0bdc08880531e5220e43d381d1065e0eec1b1836f01be27244f58b83073500c6018837121120e0c06c811100a63ca441c87a7106e137403181b1033640dc19683b905e20544303803f0a16107402b8be717c634fc1c08e6080af181c0418d3f1c4209cc76c8b76807f0e0c19681b107720bc481b813f0222044c0ad8d9102be447495892af06320c0c02b857707d61b7c4fa8181007d018e018908901b20444029806300d24314044838117cd022602981111e5220ec81984dd0266054c41b8f43220a04d48f68533107217941cf83c5108a1e9c20e850b21121cfc41e886b1ff612242a6808d03f20c9438287070112363c4158573127e1e2c0fd83c6811b014c0888f29211220dc041ced917d501a67949089106e27b476c89e680c742247948063106d00c606c81111e5220ec6f18031033640dc196806900620cb40d883830222014c79488390f4e07ac20e406983621b7426e8113066e056c0a8806101064ab424c806917d22ecc08f840c8107181c7298e231ce634fc1078b3a80d3137495684990d7e2ec457b8b3a8063036408880531e5220ec81988390bca20dc7a184dd0a6601a42858845073e4ab41e2803117d227ac49b8206806314cc2f284dd073e00c41e287a7083a05a4244854d0d7e1af43a0836b125e27a44008133220a10b404681351d1e04243c84069815a049c06c86dd0d6e0e0c08880531e5220f4435883b101e20e47f187a702d213742998119022a045c3d488b713d222ac4f588a7115222b498e86bf0916198406289c906de0bac07b81810242030c034832b137501a64e486ff115a22a445388ab000a030c03489bb064e3d743ef87e10fb61efc41781bb010637146c98db705620a940eb83011aca025c6d24083817202d4041928e8243074c3ce8db280d30a1476580691dd903de0c487471daa0284313868d053a0a8477e824b1aa102b609383830222014c05683811c1d03667e7811100a63ca441b84dd0aba0e0c19780d906e20ef41dd81b101ee0bac178922d024e)))) (q (q (q (ReplayFast.packedGroup 6 0xdc14a81dd243e136c02092090e4e151c41c8fe317062f0c66282711b1100de1b5812f059e00441df8cc91c4a094c13582691c8639ec04b8d89069a0d3c866843b006d00f61c1802700a6004417b803d00ae0eec1e08a471326016c052829503160a4c957834715a502967668ad71d3203ac1348dba80af0214013403f836200fa01ec02705ee0e0c84c853100220dac02b82951c5a07747e884db255e0104393847d10723f8c5c18bc3198a2cc401e834703b209c41328eb880af009c17b838300ae0eea04bc531167e1c9466280af112a38ec4e14057812e06c401382f70706426400880a501761cfc2ae805702ee03ac56b8120814b11f4013409787064b1c0134071811a28c202bc3470c360c44038865c804f45bc008805714b2014c0718057004e0cac84c8531148e264c5398a75095229e2013d0990e7e014c0718027014a136c393883700ae046404b8a78814b040c063402780ae038c02980a509e6181c2988a471326016c7778d450346009c04640a580221cfc02980e30706072401c829500ae291c05680fd014a3952056c3c1019a03ac56b405781c6014c00880cb026a20f443580b109e602b498e866116e627245b88ad116ce431402b80908163004402980e3019604d441e886b10721e9c058873f017e27245b88ad1218a024490390fa817f004439f83830656072447782f1091e151c05f92d307760d8c09e8113204e0f8c0e78e511eea1cec1818e0306c21344790413d883a2b4209ac70f10662752065c0b106561cfc1c180e300a614c4065810309b64abc393830110721e9c7f18b83026a1ad40089057116242642568547178605ec5de413586560e0c39f8103098e131417883bb06560dac178807902ee02840c4851302d22fe4576410387060044081810fa0ae02fc28c851b026a12ac71888b11e4a043c14741359ca21ad48e291ad06c1040e00883830656072401c82f10175032e05880c787060cac08140bfa0ae34ba058c0530162426409a40b186d602fc05883b3000d02de71682488163426405840398cb6151c01c40b1817e0dac1c185310022031c1dd80b7098a131c26d8f4b00f21c9c41c87a71fc6032c0ee80b103bd032e1b58177014203ac0c48ad70a2605a45fc8ac8818f0ed400340b780220a5439f80bf070602dc32d80bb81e6033205bc011052a1cfc02980e311de0e0c0e480bf06d6151c01c80cd014203ac05d80b715ae222459f8e03039e044c0c187a70f5e20e444b870f02f6270201cc8ef00724b2c8fd8f3523ee47d42c7873d02f2186c1b040bf80a60dac05f812f06d61cfc29880111cbe031c26d84f30e4e181c41c8e750f4e18240b4818904e2490c0658e7a818f332400882951c4a09a413582531b1239ec7218649089a0d3406340bf8706038c0298011078202fc27980c48197062c71240bf852a1cfc06284770cb6000403480930332400405f8e51019504d600880ad82b62b740568ade82032dcc4e48b7109522dda04ac607012a3a8c779820f1e3102565288a5714a6025452440e389ee428c0298134819b064c1dd40699c4a39ec13b8d8880a7014c0a38068810b06c417b803e80d301a437b832f00a63e8c35c90991f7e02141c1809f05ee0eec1b180b982021c9453c409f89d213944cb4085865e06c417b808387060f02034c011213201a4039c15b15a101a61c186f7065e014c7d186b9002213d470f921f21323efc0418069258e0bdc59f8ad705a203ac042807281070cbc1c186f709ea387c2f3813f063206c40a44053833a3f3c00881570106014c0ad809f1f9e055c02980830279014e0418fcf02ae2bb40088ad11f9e18bc02986b901722254449901710d61c3c4dc82d50cce1a52041cfcf02ae00440a080cd01062e445c7408387060dac04186b91216044c20e87a710722e44071408386d60cbc5c880e31072020c78740cd819a00440adcb9116ed03360b4838309ea1bdc197836b02b602e435c871d1216172c0898619083a1e943d587a71e8621ac41c909b0966063c16480cc82b70dac19788950f5a1074041c113010505067e7815715da13d40088ad11f9e1bdc19785310c5e050435c871d0b964c2c0f6817b0cce056a0a0c5310172222c44a8ffb202e157c0f68fdb09621c9a071d09b09ca40dc614406986d639043b640538c5e0dac1c18fcf00a6151c0348b0b01c6029c0d6406986d605ec44a90170e1e01a44d6409f82d23f3c298836b02be1c3c41c8be70f4e3f8c5c18187013e05045de415f86d605a41c18fcf144e1c9460b8a030a8e014c35c810109ca11dc4fe413d86d605a4071862f07063f3c298813d0a8e014c35c8747112a405c3d6870f0abe061c30f89dc827b2f0c09e89de82af28c453985310022057c35c8a791cfa055a0afc15302be13d437b832f0e3a172c53c8f5b0cce228443580cc82bf14c40088a651eb6228c80b903714b5054e518815314e5056e8ee80cc82a7054c53c415794e629e452c862f220503668b780d882a72fec4c9414585b21cda008c2eb002104e652181391341050e76c840682732b045fd8ab88153167405441379f2e47e2095c5d9185504367568d49041a3a12070c5ed19f5037e68d8d09093232c2008c011026d02b6056866715d902ae0fb8d42814b016c4c9409790fa20dc7fd91230cce29ca044ce9f1dde08346af40758256) (ReplayFast.packedGroup 6 0x23403b85870b0615f4233846d12c6196491585ff1a7a18c40538dca80df23ec8b79095001e007c00d801511ba01bc46088d5002e023446c88cb00ce377433080e7024902360488011003623c42c3857d013e196491580970119029600881930059025e04b8fcf0121027e2338076812301dc23388f100ee0f2c048873f013e029400288d7119e41b416d8edd07a611b446640a58796024492488fb033e23c4052409f8796024492488fb033e23c404f80a5929a232c4a4916f1e5223b441b8f43014a3b644a940a5a2de23b403b85571f5e0de48ec926f115d027e03b873f11e2001446b88cf20da3ca441e886b012e1bcc80786610bde48d401682e708da23142ec88cc812f23c40748902812301dc2ab926f012e23ec0cf90b111e201dc23680a5018203a4069809f11da22bc04888ca814b067c03b83cf079a118433080a5059e02bc00288d7119a233c05688da815f25344a3894512a202b6084855e814b15f42c38655013e25344a388af128a232c4a8862d09da45bc7248ddf11da0ac4099884a813f15f42c38655000a235c46788db05b641fa04bc8fb22de06e2039c0731191025613a8e96811b093c008802d001e15f40f289d6810f00c4005407d99be119432b407b8b0e006c127803680e7001448a407184b20a74016406b80e2438475c82631dc500de14f81cb005b01f45b78a59000a2d949a88a59000a2d9401b807300f63d048a4851b005a01ac043900715a9021e8ea8d7a80d72964002807b1af60ff401b8b65229200a40438f51221a3d5c8b383e7067207844b6402d94b2001401b8b651f9e29640b48005006e01ec8a48073091201ac29f8b7716d201ac392848508e22dc40168b6a806f29640028b6500fa023404a8b75212a2dbc5b98b77006e125c36e838316de00dc002849700f61afc1c08e62812b01f439f806b16dd023603e8a59000a2d945b783db15a101f652c8005002e2d9203dd10916c901e65fa8165032900de039803726a22d92039c11116ca001452f4071a1c209541378ec480b7244c00288c6807b071c8d1403986320d0418b4037800a2962013ce2522fa094c7214017a132009c195801706e22762013c0270706005c1b88011243e062c34080e523e5009e00b83ad0022009c196832f007200dc5954039804e0cbc196831d002e0eb41b8819d0aba00e41db8cd50e5e00f40188111022a29e453a8a730dd203fa01ec011091e1524017880280730eb40a98371002200c424785491c4a332472f880304b600bc7214037820214cc52c40279a56005e0138017033a00f41c18039006e016c1958e1f228e13d472c92ae8073009c00b819d007a00dc01c805b81b201ea01cc2f107060cac1e085f9186d00de00b819d007a00da013c017033a00f401382f7006f036409c4027802e00445ba855d0072009c59e805b1c5a07740c58fd1008200dc12c86af000601f40d5826d00c309e4771405b802e009c01e8b3d063a00445ba819d00e643340308a7715e227ac299808c804f00e400b803d002201c490f8fd109061c6459e8027052a0f5c26d852b0ac6016c41d407187060f0400b8b3d01f22b5a02dcbe913d626345d94039802e00f40088b7500720cbc59e805b1fa201c455e92e7157100de1d9803680b7005c0088b7500b601ce1d980f31d0101c62998be917ca27ac2548bec80b7393416f8be48073005c01e801116ea0e0c03883bb167a009c01c8e2d03163f44149829507ae076426284c70a8e01e4569807300b62682039c0a7178100e61c183bb0782072400880ad15ae00e407584c5098e01e40bb407180223fbc37b8383002e00445ba8a77006213d459e80ad0cb64b2c23b81be807b00f4029c2f1007d00f600b803f05ee0cb400881b102a240dc0ce8383007a181c72a8e651cea38941078e94807b0cb40d8813f070612d466480c2804f00c453b4017802e0044013803114b1005e0ce9099004e0e0c01e82f700a641740188a79006204442ae8f29002e20e47f188bd11f9014e01e8383004e044426e803106c601c402980b880e30d8c17b8027022200c42988011065e3ca441c8fe314f233143b686270d72451c38c8a471fa202b202bd03703620cb401381110e7e00c41c184b50dba014c04281b10a6200441e082f102a20252029c6bf14e900f6013811100623ca441b8a7314623b6453c4027a2de009a01bc2d71a76085c73a4027804e004452c8027002242640394027833a00dc013909900a6015c241809f0e4e20dc7fd899314ea053453c4037804e00dc179832b07064264029873f0022015c01e919b00e211f408784db1e961c9c11088390d5e2e0c3308bc312e62efa038d0570a62189c96c847d024601c4255883909b6158a01ec057007a0e0c01b832b004e0bcc84c8053017614c4313847d00e220e43878833145626d40b38a0480e30dac7f18b83198a2f0a02bc03709ee428a01ec383006e0cac0ea8026806f0e0c84c80530a62004401e831d065a00dc523899309d21c9c41d880f00ae025c1d983b7015e0a5427980a500e102be7d58e8101d629d453c8d430dd242ca04bca471326004404b82951c5a13cc69d80a580ca29a204bc531063a291c4c984e90e4e20ec4078e2500af13a453a8a7914621ba404682110e2100de008855d06d604bc1678037076602dc001403786d604bc24785310022)) (q (ReplayFast.packedGroup 6 0xfc17b847100a600c402a8117090214e41788057183e314c6288c4f16aa176c2a283250dd240b435c80ce80af00d49a88111004600fc17b847100a600c402a811709020bc43378c2916be31e42ed847b107e30f202ac0a3144d00c60298481007e0bdc238867f006a4d4408881b700460044016805506d6015c17882f70c0e0044016836b26a206dc014803108f64b8c07a80fb1ce239ac69c8d850806029c60c40318c0e2d740188e7080af3fa48a48c27144a314461d811726b1015601f82f708e219fc01481b71cb5014e240803f05ee11c433f803505e24d440db802900a63fa423d92e301ea03ec02a8fe90c0e00440168e711cd634e46c28403014e2d2c60d40559a764b8c85c8e6d0806199c3348c2080a700fc17b801100a611ec32d405388f6014c01a8481007e0bdc238867f059e06dc0148011005a017462c80551cee18c461f8c1d07ca30c2029c03500a6120401f82f708e219fc17881b700520044016914901f6015c02ec36b2119015e62c8e770c6230745a980651a71014e240803f05ee11c433f8035059e06dc0118011005a015c5068c59145a27fc1f28a292292196c085805280af11ec008802d0c5e00d41b5803f05ee06dc014918680ab310462c863101b5014e06d8a06806b11c423d80530902015401f82f705e24d4408881b700520044016867f00ae3fa4303809f01ea373477f8f1704f2199c01a4057807e0bdc33f847b090201549a881110022041432d8099006b2a4c54f8aa70cde00d2029c47b00aa00fc17882f714a2199c2408a4926a20444008802d149618c401a805280ab12049a881110046268c271803f05ee2aec1788a57059e00440168a9700ca176423d8aa302ea18c4402840c80a711c4526403f80520472018c03118ee176c61340318bae04aa005c36b0015008e029814b007e047c011803f011200c49a88055010a295202ac1b10706022403a803f011200c49a8805700ed00c61c180890362015402e8031007e021c5ac4055811200fc52a8055010b015c5274055801e022401f8a5714aa230c0888383010a06c4008802d090211ec02a8a490cb634cc5258a2f07023c22044c0851f9e06c47e684d720e6031203bc01716b100fe196803f010a07cc0d8801102a201da01fc0fb007d01de0f980771d6e0224052820f0422355a052d0bb1d31027e0f98d45156e176454a4087802200b41b58086813b0044740802c812f2bd40028a36812333a44348ca6811b38447324077821a158410080aa804f0de400880270059016602c8e9d1b2a09e4750405980ee0164781407784ea01da013c02700fb389412d8e4280ef09cc6e9405b802200b4039864905aa00441b892071ebd007601490108033390c712825d1b11003602d800f0b12007403b807d0762003400c857f0b1a0ea445f407d80ee070c0e2807d11fe02341d9815c811b0e0c0e4407d8656004403b816300fa03ac1e0837903860d8c01681c7004d01f60e18011005a071c0bb40778706480a039c07300fa2bb403b8bdb035e15ac48d807717b601f457681af002200b45f2808d13ce01dc5ed802914e6049c63f836b1bdd023603e8aed14e600140d38b9e80fb01cc539816900fa279c5398011005a01dc5ed935109022f4c63f847b175e138c5de83d3014e211a03ec169002200b484a8be700ee2f6c9109179250a34c45f2852b17a62ef431987250912029c4068471179101ee2bb816e80ef027400b8b9e80e702745cf406780ce2e82037c18b03ba01040384023802e006e868802300363fd4868801e804706c400f401ba1a2006c5ed83ad003f06d45ce401ba1a206d45ce801b206e2eb200dd0d114e243440028b9d211200145ce8011005a2f742ea8be1034e351c5754015801e1d54011854509f616fa007c073002e003c039801b124d003e478809f001e01bc04685870b0615f432a801f0bfe00544a28951128e41544a64015800a15f400f809f0b0e195446b88db119e18b400a401f88da01da00ac06f011a160c2be85ff24763c52007c011002a02341e5800f003e01ec915901d0a8e1b6a03dc011002a01dc2c3857d00f6151c03e407b8022003c2c3857d0cba0794008807b002200b405283b500d101be046915a8037078c00ac8fb00de023403b8091015a027c00a8951129e25244a386bf123a2514235806f012200544a8808d129e252435f809f128e162c2be86d90b0e1954818894c802b001403788db012e02c404f80ad002a139c03b8727106e3fec05c932712d5005604b80ad0162139c0578077016e11ac2b188371ff602e498e80ad00de003c00f801b002a25e44c0891d12c102e61be90f2816f025c03b86730cc202c400280ad12e6237204bc0ad0162139c002809f016e198404b88cf11ae0b6c20481d2812f001404b40b7800a01bc46d8125011a0244037857d013e161c32a80b10b161b6403b858301a611b407385ff25d6019c57f86bf11e502c604f808d00de01dc1e585870afa25d44c58967016219544c2862d1e220f4c236895c816302b40468975013e259c037807708d62574972891c815f01bc296853112ed02b60cf80918122005c46a409780de236a048c031124d01be04688fb00de0014048897f0062253a048c06f000a23ec8b790950122067c4768953106620dc76c88f11299024603788fb002200b401883ad12fa) (ReplayFast.packedGroup 6 0xff46448cc1197e32f4651808b030202a2010c0410386132426180ef082645142d58221016e0374023802080c71d643b440498a46145c3ad8525091e32ac6878d0300c633aa019c03319260954647403384c2095c6714027891e076c0248045004e0444071848f0656124c26584c30dbe1c7c1188082804f01140208c891946007c65e81810111008e011806d076a00cc013801105ee0bc403a8053244501b6019801f00d901be64f802e80c3004c91f405b99ae336429440338c3600cc0089191075a01ba019c03300460dc42d8802701fa0272019c027002201d417b85b100c1008e0088023002601d2011c0110066186c00991910b5a16bc02d85490222008c07b405b8066004c008861b232216b481640338026004402d802713de004402d8075004e488c1788052804f46d46408011018a007c07880271902004401982f7236a031600f872e806700cc00891b5003e4162019c011018a031c1d583b705e232040f88032804f009c1de40e58806178c0158d8281b702d403380da81c732fc65184991985008626684c9092a008206accf9193209cc66940d384c6374a044c01b14cd01f630d808880db0044032c0650e5d016600f805880cf033400490d480c3004402fc01f1d0100f676b80611b69007603e8e5e8027006c00e806d003600743cc801b003a299c00f800d22de2b845c88169174600f45cd857117421ba40098b44807b006c00e8a6722de2b840b48f29106e3d0c8fe8b44803b007417b8011003e017c01e832b2351019603591b513dd017e17b8011003e418417b801f01e6017a00ec01f05ee312200dd095000a45bc5188a7901a601cc00d801d14d2199c679401d800a006c0328837017a0072032d16f01a601cc0028a79146240ac2368a6c803b11dc535401b800a007453c801b14ee1c948b78a3106fe11b40328a6c803b0014069807314f2199c0028a6914f2006c53b872514e245bc518837f0eca228440d847b14d6458c2388a6c8037001453880d300e629e4006801f01c629b4332801b1326035453a8fe9003a11ec24080fd14de019c5358a6907a619fc78940d5800a034c06a807281c700142388a7081a70014069800514f245bc51880e3019211cc53640e3a2de0014518837f001a007c25788371e52038c5378a770ae229d490985090a0e4c4438540e38e4e38fc259910a81b3219c4378815202e1c34282855e81ab483453c40d3890a29c205ec52f0ac9023610181e880ab00a402a408981ae004203cc19100e5019e98c83ed22ce017a032c0c90cde01e202fc26700c9008602f802080c7148c29080631ae633da031cd0d1a1614a2019c08d1c85007e01480630066007a02bc0571dc900ce014806306e20d8c53890950065018e00b80d300da019c06c916f017a034c00b8063174202245d180d517222e9206ac87d106e205498e93270cc22e6498380e28113035404480d3002e018c5d080d922de02f40b48363106620e43d3915501c711f45cb40d581a6005c033806da12a2e92033c01701a603648b780bd00c62e840b0807280c7034c00b9095174a03648b780bd001a019c039806301aa038a031c06700e6034c00b802922de018c0dc8b9b0bee11f47e58b9500da2e5a033c0d3002e42545d2916f017a019c0aa8b9a80cf034c00b9095174a03648b780bd02d214cc1b1806724d618648698ba280cf034c00b9095174a45bc1c080bc80c7425406c916f017a05a4299836301ca019c0318d4f0226457c0c34067a2de02f400b80d300cd018e0698017173603648b780bd02d2005c06983631e5204b441c806313b503960698017174a03648b780bd01c72e445d140d9802e036206dc3e1089d036653380d381b2063406940d9817a00141b1909514f20dfc0b983a305a60694044883720fa29da069d16f017b034c05e8ae081a700a400b8aea807f164c2dd82050bbd00f6128803e805b00f40164011802200b2017c251005d033e128921a819b09440ac40cb84a23492063c251199d03161288cb4818709447da40c184a23c8205fc2511f4d02ee1288fd08173094495240b784a2465a05ac251233102c612891c4815f0fe401640ad84a24b22055c25125b1029612891c681470a34016409f84a2079204cc289005902261b9802c810f0a2c0164085850600b203fc27b005901de12882f880eb094432d406f84a21972032c2a100590176128865680af0b9c0164047816a00b201ac653005900762a084f10052353c36992490c7a015c00e8755008e1cc421f83e9006a0f72007c00f0059015e01485b30dae4a0202ac5450eb5012e6ae8d4b04c2349a012c025009609b41378dc71ba212646b6405380220dc426a404b826209e44c4402591a600941388e0b1df21264780403f81ca01ba005c0170015003e0078136807b003c01e4035801e012a010c00f0041002e0188011005a00d40058a70806b2f7c018c029004600fc17882f7006a11c424080530062015402e8057183e2d5403280750c0e313c2ed80fb1ab101d617b81b700520044016914901ea03ec61680a71a45015e02e8023007e0bdc23880530062015424082f1036e00a4008802d00ea30a45af806500ae3fa48a480fb18f6196c03f8d5a80eb19bc018405d8062014c2388035007e0bdc0db8011005a0dac02e8fe924f10176008802d006a0dac9a881110046))) (q (q (ReplayFast.packedGroup 6 0x436469d40498092009c08b848c80d301e40028062800f004c0034067890200a2018c7090c4e00c2029c999000a014a001c003012d0196001819680c7000c076405d800623aa02dc00311d101660018b9680ab000c5cc4053800627c2028c00313f1013e0018ba28097000c5ce40498006276a023c00315c1010e0018ba4806700cc6c4401180060044021404582d214cc171818f096612f446f85628087000c5d04037806e03f482740379c9a03d46c440358e6601f2018c6b900a900a600d80031729009e00180888047000c0134019800601da00bc0fd0031004600280888017017c031800b0a8e036a005c0630052010c05840038062002c001800b0022005c04980d70af202da00bc011002e013c02e8017a36a002e022800b070e44dc3b786fd01ea005c01b802308ce300200bc2f700223cfc07e8467004601a2005c0110016005c01180350a963204015403f990e09cc6524017808a03d400b401d807e0072022c011007b00b401e402b808a00ac0374045806a00bc015806a807b00f4022804900e9011602d92d4807b01fc02d8ee2802f01640084015808e36d2001c03d002235e400180b907c2005c029801f008a08b410d82f303e6004400a824504c201b402580830102366c6dd8d6f004601440a78066802f004401e8d790006005c032401f803e032a025c01f0095023600f80ae8117007c4f74087803e3212042c01f0ead01f600f8758806f007c01b406f803e3402035c01f19fd01965ef836b14e100f600f8011007a02b4004807d00c90126135804880c7007c032403d803e00f4008405d803e01ac008405b84de025200ec01f003900d600f80350e6642a42239222800f007c003403f81e200ee00f9222805b007c830402b803e488c066809b016a152c399805b04e632840374015802207cc118821b045a005401f802d005609e46b08f111e2a018c758402b9b92374c6e68d271b361674201802b00a216ec3c2402d802200b413c8dc91b9a349c6cd805100760232016cd61005a053c0528e16802b004401185b108520054014805c802b007c0258ec11d4a020400a85e2810737241308ec081033b0c1308dcc8007007c001407f803e3b5a03ac01f1d3901c600f80d504ea09e4645406d84c2034a01cc01f007900b66b08f111e2a374c758802d0071000607e800080cf10a407240438012019a014c54b01b5003e01483330086469c00740438666010a018d0990061019e2a780d680bb186c02e403d808e00f201cc5970071018e015840300a21f1c0de404f81e20002026c01300e5011e023827104da012600f8f02808f374c137801f1b8500e620185bb0072178200ac7f50b760814873400f8a8a13ec01480e1002a1b2c00740438dee13ec38f403f9de209e46dd403b8f9620b43e487f70806178c318803e8073100c42a8789020d00ce1308e42805b3c743838f14804f006c59640258052079a010c0f50042123c7a88027004a148428b844f177200842478f510099009e05185b10166027c07e8026804b00b40128033150a123c0108f5101bd00b666380f1004a028c0338033004a028c2d8802d091e00847a884930996130c67080390dbe02e438f4039809e098464b8043190d00ce01280ab0145009624784951d4e007c01c848f00423d440128087007602dc027857904c6066467040258072123c0108f51003e145c012852300661d6472c40258a2e148422785230eb600940088013003601cc0e08b968087126464e4039806600b424780211ea2132c2668ccd195a3964682803904363c8a01dc0c3010d00ce292852300663d3400f835e806700b426584cd062d00b6016822d019e021a016c01f045a02cc247849500663a9c01640338a46145c2da8062805b148428b848f00423d4411680b3089e1494291802d004a01fc641402d8a2e149424780211ea2148c290844f004a00b2010c021091e11dc1f6402d80fe0d7a012c5230a2e1d6c012802d009e32b40198279193900b62478bb9155a010c319836719f1009629185170eb6123c0168033022200945dc4033809e32b413c8c870932325a012c48f000a029c607836b1925008600f80251fae124c24784cb098623e4012803b00420204967402d995e32740c08cfc8043009407c8ccd004a3f5c0248021008e020c6448cc1197e32f40718cc30e8604ea012c025002200b2012c4c30992104c666802100da0092016c01f0986132420985ab0386124c247851700e23334016848f0036038c5cd402d803e0094008802c804b130c26484130b563334023802108ee124c24784cd013e02ec01988bb0bf617f46708f3d0dbe48fc0128170805b007c26184c9082616ac0e18493091e145c01680718ed21b7c2f5800e805b02240108047199a007c04184c3099a00b479e807107fa148c24784cb0a2e0014042875b00ea1c6c9494085810a1494291838d06b901c624081b8805b007c26184c9082611dc29185170e2a00b404286a70eae01c2041c48f194e338c6478091030229ba038d3290a4a148c30b830506bd00b626184c90826007c0238021005a01c203accaf1a0e32746898cfd03020d52016c4930b5608d401685eb0bd20cfc19a808f00e6345c67786891a2901b62d584cb099a027c05d80bf117600e2023c48f092a3a9c01084c9098603ec20980b9013201fc0518ce101fa) (ReplayFast.packedGroup 4 0x3022007c00d001619a4008841700ce1ba41f785d509d620648a090f5101e1c8c018400d8016105c29e804d0cd212040149163102e20543f388672222051401180151f52013c006800e802b42540028042801711ec0028058801319a40648044800f01a403940018026007c000808b000e000400f8035002a48fc00587330109001e000802d00690006009800700120002003c0fd002e001c8da80090065005e00e8009801200543998c8100f9002600a80350012036c91f4009802a1ccc01a80fb016a033404d80090c3601cc00c801701fa00840609041000e424c00d9165009200fa010c559010e006c0314019802a046c31092610e660304010801900e2001a00cd261002a1ccc31080c10042005c03d811b00561aca00bc0150aae005c39980f508ce001c00c86210182008403892df0109006607480170e6602d42ab801508c21324017807c802f03d400c80370462005a01bc03b01f611b401480fd08ce3d4c0354035806a005601c80fd002a001c13c80371cf500e600a8037014200e201bc015000e028401b805f01fa48c201bc0150142152c01b8061011500de2d88015000e02842a586ab0d6603f40194015802a007e07a803d0082007a00ac037002a152c045806100bd00de1678036809f009c002804e80db20dc76c804c80d7)) (q (ReplayFast.packedGroup 3 0x4c03980090cd2114433f8065000200a423b80030366101437182b1025238f2000c01300e6001c004916f00ca114433f800500ba016c29986691d220fbc2af8e3901b2449c41b8839028a1bbc37688151ff63f8c011845f251a106c15890fb0d2e17443bc885d0002013c0bd805680031cfc0008638800f001c002804a800f002c00680070026013c00880731b42019a003c00d0022002c0078023000e009400b86270cd20b642eb80190d25001e0078023001a00440058451002601cc00382d90bae1a5c00cc867102a458c033400f8002003c2528072802f1514000808d00e5003e84a800b000a003c7c8805101a2) (ReplayFast.packedGroup 2 0x9c002916f008e000c002804b002a0004008806d1065000600a8007027e000437b801300e6050c76c8029106e4ae479480bd0c9d001e0018005009642540028007220e010a003d09500020014028804d1db220dc05e846700a5000e2388001800a015484a800722de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28806 : (runProg 6 (evenMask 217) (s28806,get4 s28806 0) p28806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h64 h72 h78 h87 h90 h91 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,Z5028,Z997,Z997⟩,⟨Z1847,Z5767,Z1847,Z1847⟩,⟨Z2676,Z7228,Z2676,Z2676⟩⟩,⟨⟨(R u72 Z186 72),Z3861,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1127,(R Z5151 u78 78),Z1127,Z1127⟩,⟨(R u104 (R u72 Z2093 72) 104),Z5984,(R u104 (R u72 Z2093 72) 104),(R u104 (R u72 Z2093 72) 104)⟩,⟨(R Z2838 u87 87),Z7399,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z406,(R (R Z4263 u26 26) u90 90),Z406,Z406⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5282,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u107 Z2277 107),(R (R Z6600 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7792,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z688,Z4704,Z688,Z688⟩,⟨(R u23 Z1592 23),Z5490,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2511 113),(R Z6927 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,Z5050,Z1019,Z1019⟩,⟨(R u109 Z1925 109),Z5801,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7302 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1147,(R Z5170 u78 78),Z1147,Z1147⟩,⟨Z2195,(R (R Z6100 u64 64) u128 128),Z2195,Z2195⟩,⟨(R u104 Z2872 104),(R (R Z7485 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z500,(R (R Z4449 u26 26) u90 90),Z500,Z500⟩,⟨Z1431,Z5308,Z1431,Z1431⟩,⟨(R u109 Z2322 109),Z6719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z775,(R Z4919 u78 78),Z775,Z775⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5614 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6962,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1040,(R Z5070 u78 78),Z1040,Z1040⟩,⟨(R u104 Z1982 104),Z5837,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2768,(R Z7330 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z300,(R Z4124 u78 78),Z300,Z300⟩,⟨(R u23 Z1164 23),(R Z5192 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2225 43),(R Z6278 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2960,(R (R Z7617 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4467 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1493 93),Z5373,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6788,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3165⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4948,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1676 u128 128),(R (R Z5630 u26 26) u90 90),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2604 113),Z7007,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z1103,(R Z5097 u78 78),Z1103,Z1103⟩,⟨Z2048,Z5856,Z2048,Z2048⟩,⟨Z2787,(R Z7372 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4201 u26 26) u90 90),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1216,(R (R Z5237 u26 26) u90 90),Z1216,Z1216⟩,⟨(R u43 Z2245 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2997 u90 90),Z7683,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z615,Z4620,Z615,Z615⟩,⟨(R u93 Z1518 93),Z5415,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6880 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3232 u64 64)⟩,⟨⟨Z932,(R (R Z4984 u26 26) u90 90),Z932,Z932⟩,⟨Z1774,(R (R Z5646 u26 26) u90 90),Z1774,Z1774⟩,⟨Z2652,(R Z7065 u16 16),Z2652,Z2652⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,Z5035,Z1001,Z1001⟩,⟨Z1861,Z5774,Z1861,Z1861⟩,⟨Z2680,(R (R Z7237 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1132,(R Z5156 u78 78),Z1132,Z1132⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,Z7414,Z2844,Z2844⟩⟩,⟨⟨Z429,Z4305,Z429,Z429⟩,⟨(R u91 Z1391 91),Z5290,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u45 Z2301 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),Z7799,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4720,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1604 91),Z5499,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u113 Z2517 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1024,Z5054,Z1024,Z1024⟩,⟨Z1943,Z5813,Z1943,Z1943⟩,⟨Z2736,(R Z7308 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4070 u26 26) u90 90),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u23 Z1152 23),(R Z5177 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2204,Z6198,Z2204,Z2204⟩,⟨Z2879,Z7507,Z2879,Z2879⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4453 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1435 u26 26) u27 27),Z5312,(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u109 Z2328 109),(R Z6732 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z810,(R (R Z4924 u26 26) u90 90),Z810,Z810⟩,⟨Z1653,(R (R Z5618 u26 26) u90 90),Z1653,Z1653⟩,⟨(R u113 Z2551 113),Z6972,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R Z5079 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,Z5842,Z1987,Z1987⟩,⟨Z2773,(R Z7339 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4140 u26 26) u78 78) u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1168 23),Z5204,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2232 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2971 u26 26),Z7648,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4568,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u93 Z1498 93),Z5381,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4953 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5634 u26 26) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3500⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3828,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1107,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1107,Z1107⟩,⟨(R u104 Z2080 104),Z5860,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u23 Z2797 23),(R Z7379 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4213,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1240,(R (R Z5241 u26 26) u90 90),Z1240,Z1240⟩,⟨(R u43 Z2249 43),Z6466,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3005 43),Z7736,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z622 45),Z4644,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1535,(R (R Z5435 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u104 Z2476 104),Z6905,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3237⟩,⟨⟨(R Z960 u27 27),(R (R Z4988 u26 26) u90 90),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1780,(R (R Z5650 u26 26) u90 90),Z1780,Z1780⟩,⟨Z2660,(R Z7175 u16 16),Z2660,Z2660⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z5042,Z1005,Z1005⟩,⟨(R u104 Z1882 104),Z5778,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u49 Z2693 49),Z7276,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,(R Z5160 u78 78),Z1137,Z1137⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6056,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2862 u64 64),Z7426,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z455,Z4352,Z455,Z455⟩,⟨(R u91 Z1407 91),Z5299,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2310 45),(R (R Z6688 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3077 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4905 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1614 93),Z5506,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2522,Z6942,Z2522,Z2522⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1028,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1028,Z1028⟩,⟨Z1962,Z5821,Z1962,Z1962⟩,⟨Z2750,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z272,Z4088,Z272,Z272⟩,⟨(R u23 Z1156 23),(R Z5184 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z2213 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4458 u26 26) u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1447 91),(R (R Z5344 u26 26) u90 90),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 Z2332 45),(R Z6766 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u72 Z820 72),Z4932,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1662,(R (R Z5622 u26 26) u90 90),Z1662,Z1662⟩,⟨(R u113 Z2555 113),Z6978,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R Z5084 u78 78),Z1095,Z1095⟩,⟨Z1996,Z5848,Z1996,Z1996⟩,⟨Z2778,(R Z7358 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z333 72),(R Z4166 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u23 Z1202 23),(R (R Z5209 u26 26) u90 90),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2237 107),Z6332,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2983,Z7655,Z2983,Z2983⟩⟩,⟨⟨(R Z586 u16 16),Z4584,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1503 93),Z5393,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6824,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3202⟩,⟨⟨Z906,Z4961,Z906,Z906⟩,⟨Z1731,(R (R Z5638 u26 26) u90 90),Z1731,Z1731⟩,⟨Z2640,Z7032,Z2640,Z2640⟩,Z3536⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3835,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1111,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1111,Z1111⟩,⟨(R u104 (R u72 Z2084 72) 104),Z5865,(R u104 (R u72 Z2084 72) 104),(R u104 (R u72 Z2084 72) 104)⟩,⟨Z2816,(R Z7389 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u72 Z393 72),Z4224,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u72 Z1244 72),(R (R Z5245 u26 26) u90 90),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2269 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3028 107),(R (R Z7765 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4679,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1549 93),(R (R Z5439 u26 26) u90 90),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u49 Z2496 49),(R Z6917 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z985 u87 87),Z5013,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1807,Z5754,Z1807,Z1807⟩,⟨Z2665,(R Z7181 u16 16),Z2665,Z2665⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,Z5046,Z1009,Z1009⟩,⟨(R u45 Z1899 45),Z5792,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R Z5165 u78 78),Z1142,Z1142⟩,⟨Z2175,Z6086,Z2175,Z2175⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7452 u64 64) u128 128),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z477,(R (R Z4440 u26 26) u90 90),Z477,Z477⟩,⟨(R u91 Z1411 91),Z5303,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2316 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3100 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z767,(R Z4913 u78 78),Z767,Z767⟩,⟨Z1627,(R (R Z5610 u26 26) u90 90),Z1627,Z1627⟩,⟨(R u49 Z2526 49),Z6954,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1033,(R Z5066 u78 78),Z1033,Z1033⟩,⟨(R u104 Z1970 104),Z5832,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2759,(R Z7323 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u72 Z285 72),Z4107,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u23 Z1160 23),(R Z5188 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2221 43),(R Z6248 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2946,(R (R Z7577 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4462 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1457,(R (R Z5348 u26 26) u90 90),Z1457,Z1457⟩,⟨(R u45 Z2336 45),(R Z6776 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z826 u78 78),Z4936,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1672,(R (R Z5626 u26 26) u90 90),Z1672,Z1672⟩,⟨(R u49 Z2576 49),Z6997,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3801,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1099,(R (R (R Z5089 u26 26) u78 78) u90 90),Z1099,Z1099⟩,⟨(R Z2021 u40 40),Z5852,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2783,(R Z7366 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z381 72),(R Z4180 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u23 Z1208 23),Z5217,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2241 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2993,(R (R Z7666 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z591 u16 16),Z4604,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1514 93),Z5410,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6851,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z922,Z4965,Z922,Z922⟩,⟨Z1756,(R (R Z5642 u26 26) u90 90),Z1756,Z1756⟩,⟨Z2647,(R Z7054 u16 16),Z2647,Z2647⟩,Z3550⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3854,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1115,(R (R (R Z5126 u26 26) u78 78) u90 90),Z1115,Z1115⟩,⟨(R u104 Z2089 104),Z5870,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2834,(R Z7393 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4248,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R Z1249 u87 87),Z5275,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2273 107),Z6586,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3037 107),Z7778,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4690,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1572,Z5476,Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R Z6922 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3322⟩,⟨⟨Z992,Z5020,Z992,Z992⟩,⟨(R u107 Z1828 107),Z5762,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2672,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2672,Z2672⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3653,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z998,Z5032,Z998,Z998⟩,⟨Z1853,Z5768,Z1853,Z1853⟩,⟨Z2677,Z7229,Z2677,Z2677⟩⟩,⟨⟨Z187,Z3862,Z187,Z187⟩,⟨Z1128,(R Z5152 u78 78),Z1128,Z1128⟩,⟨(R u104 (R u72 Z2094 72) 104),Z6012,(R u104 (R u72 Z2094 72) 104),(R u104 (R u72 Z2094 72) 104)⟩,⟨(R Z2839 u87 87),Z7406,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4264 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5283,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u107 Z2278 107),Z6634,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3052,(R (R Z7793 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z692 u16 16),Z4708,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R u91 Z1599 91) 93),Z5494,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u113 Z2513 113),(R Z6928 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z1021,Z5051,Z1021,Z1021⟩,⟨(R u109 Z1930 109),Z5802,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z7305 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z256,Z3885,Z256,Z256⟩,⟨(R u23 Z1149 23),(R Z5171 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2197,(R Z6170 u16 16),Z2197,Z2197⟩,⟨Z2873,(R (R Z7488 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4450 u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1432,Z5309,Z1432,Z1432⟩,⟨(R u109 Z2323 109),Z6722,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩,⟨⟨Z776,(R Z4920 u78 78),Z776,Z776⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5615 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6967,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,(R Z5071 u78 78),Z1041,Z1041⟩,⟨(R u104 Z1983 104),Z5839,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2769,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u23 Z314 23),(R Z4126 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1165 23),(R (R Z5195 u26 26) u90 90),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2226 107),(R Z6286 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2963,(R (R Z7626 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4468 u26 26) u90 90),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u93 Z1494 93),Z5374,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3176⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4949,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1677 u128 128),(R (R Z5631 u26 26) u90 90),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2605 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3495⟩⟩,⟨⟨⟨Z149,Z3817,Z149,Z149⟩,⟨Z1104,(R Z5098 u78 78),Z1104,Z1104⟩,⟨(R u104 Z2076 104),Z5857,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2789,(R Z7375 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z4202 u26 26) u90 90),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1219,(R (R Z5238 u26 26) u90 90),Z1219,Z1219⟩,⟨(R u43 Z2246 43),Z6458,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2998 u90 90),(R (R Z7684 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z616,Z4632,Z616,Z616⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6885 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z933 u90 90),(R (R Z4985 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1775,(R (R Z5647 u26 26) u90 90),Z1775,Z1775⟩,⟨Z2653,(R (R Z7117 u64 64) u128 128),Z2653,Z2653⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z5038,Z1002,Z1002⟩,⟨(R Z1862 u40 40),Z5775,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2682 49),Z7261,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1133,(R Z5157 u78 78),Z1133,Z1133⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6042,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,Z7419,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),Z4307,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1392 91),Z5291,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u45 Z2307 45),Z6674,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3074 u64 64),(R (R Z7814 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4724,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u91 Z1605 91),Z5502,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u113 Z2518 113),Z6933,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z5055,Z1025,Z1025⟩,⟨Z1949,Z5814,Z1949,Z1949⟩,⟨Z2745,(R Z7310 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4071 u26 26) u90 90),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u23 Z1153 23),(R Z5179 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2205,Z6214,Z2205,Z2205⟩,⟨(R u104 Z2882 104),(R (R Z7511 u64 64) u128 128),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4455 u26 26) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u91 Z1444 91),(R (R Z5314 u26 26) u90 90),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2329,Z6756,Z2329,Z2329⟩,(R u45 Z3119 45)⟩,⟨⟨(R u72 Z811 72),Z4928,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1656,(R (R Z5619 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u113 Z2552 113),Z6973,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3455⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨(R u93 Z1077 93),(R Z5080 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1988,Z5843,Z1988,Z1988⟩,⟨Z2774,(R Z7341 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R Z322 u8 8),(R Z4152 u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u23 Z1170 23),Z5205,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u107 Z2233 107),Z6296,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2973,Z7650,Z2973,Z2973⟩⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨(R u93 Z1499 93),Z5382,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z883,Z4957,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5635 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,Z7027,Z2628,Z2628⟩,Z3506⟩⟩,⟨⟨⟨Z165,Z3829,Z165,Z165⟩,⟨Z1108,(R (R (R Z5119 u26 26) u78 78) u90 90),Z1108,Z1108⟩,⟨(R u104 Z2081 104),Z5861,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u23 Z2802 23),(R Z7380 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u72 Z390 72),Z4215,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u72 Z1241 72),(R (R Z5242 u26 26) u90 90),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u43 Z2250 43),Z6476,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3007 43),(R (R Z7740 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4648,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1539,(R (R Z5436 u26 26) u90 90),Z1539,Z1539⟩,⟨(R Z2484 u128 128),Z6908,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u91 Z970 91),(R (R Z4989 u26 26) u90 90),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1781,(R (R Z5651 u26 26) u90 90),Z1781,Z1781⟩,⟨Z2662,(R Z7176 u16 16),Z2662,Z2662⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,Z5043,Z1006,Z1006⟩,⟨Z1887,Z5782,Z1887,Z1887⟩,⟨Z2705,Z7285,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z226 65),Z3877,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,(R Z5161 u78 78),Z1138,Z1138⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6066,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2863 u40 40),Z7429,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z459,(R (R Z4430 u26 26) u90 90),Z459,Z459⟩,⟨(R u91 Z1408 91),Z5300,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2311 45),Z6694,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3078 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4908 u26 26) u78 78) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1617 91),Z5507,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2523 49),Z6944,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1029,(R Z5063 u78 78),Z1029,Z1029⟩,⟨(R Z1964 u40 40),Z5828,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2754,(R Z7320 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R Z273 u8 8),Z4100,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u23 Z1157 23),(R Z5185 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u43 Z2214 43),(R (R Z6232 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2916,Z7568,Z2916,Z2916⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4459 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1448 91),(R (R Z5345 u26 26) u90 90),(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨(R u45 Z2333 45),(R Z6767 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u72 Z821 72),Z4933,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1663,(R (R Z5623 u26 26) u90 90),Z1663,Z1663⟩,⟨(R u113 Z2556 113),Z6980,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,(R Z5085 u78 78),Z1096,Z1096⟩,⟨(R Z2017 u40 40),Z5849,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2780,(R Z7360 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z335 72),(R Z4168 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u23 Z1203 23),Z5213,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u107 Z2238 107),Z6334,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2984,Z7656,Z2984,Z2984⟩⟩,⟨⟨(R Z587 u16 16),Z4588,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1506 93),Z5395,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6828 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z907 u26 26),Z4962,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1742,(R (R Z5639 u26 26) u90 90),Z1742,Z1742⟩,⟨Z2642,(R (R Z7033 u64 64) u128 128),Z2642,Z2642⟩,Z3540⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3842,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1112,(R (R (R Z5123 u26 26) u78 78) u90 90),Z1112,Z1112⟩,⟨(R u104 (R u72 Z2085 72) 104),Z5867,(R u104 (R u72 Z2085 72) 104),(R u104 (R u72 Z2085 72) 104)⟩,⟨Z2821,(R Z7390 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4232,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1245,(R (R Z5246 u26 26) u90 90),Z1245,Z1245⟩,⟨(R u107 Z2270 107),(R (R Z6568 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3031 107),(R (R Z7768 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4680,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1554 93),(R (R Z5440 u26 26) u90 90),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2498 49),(R Z6918 u16 16),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3317⟩,⟨⟨Z989,Z5014,Z989,Z989⟩,⟨(R u107 Z1815 107),Z5757,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2669,(R Z7183 u16 16),Z2669,Z2669⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1016,Z5047,Z1016,Z1016⟩,⟨(R u45 Z1904 45),Z5793,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2714 113),(R Z7293 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1143,(R Z5166 u78 78),Z1143,Z1143⟩,⟨Z2176,Z6092,Z2176,Z2176⟩,⟨Z2867,Z7457,Z2867,Z2867⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4444 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u91 Z1412 91),Z5305,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2317 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3101 u128 128),(R (R Z7850 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z772,(R Z4916 u78 78),Z772,Z772⟩,⟨Z1630,(R (R Z5611 u26 26) u90 90),Z1630,Z1630⟩,⟨(R u49 Z2527 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,(R Z5067 u78 78),Z1035,Z1035⟩,⟨Z1979,Z5833,Z1979,Z1979⟩,⟨Z2760,(R Z7325 u16 16),Z2760,Z2760⟩⟩,⟨⟨(R u72 Z286 72),Z4108,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u23 Z1161 23),(R Z5189 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2222 43),(R Z6256 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2949,Z7593,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4463 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1458,(R (R Z5349 u26 26) u90 90),Z1458,Z1458⟩,⟨(R u45 Z2337 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4939 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1673 u128 128),(R (R Z5627 u26 26) u90 90),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2579 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1100,(R Z5093 u78 78),Z1100,Z1100⟩,⟨Z2022,Z5853,Z2022,Z2022⟩,⟨Z2784,(R Z7367 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z382 72),(R Z4184 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u23 Z1210 23),Z5218,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,⟨(R Z2994 u90 90),Z7669,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z612,Z4608,Z612,Z612⟩,⟨(R u93 Z1515 93),Z5411,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6852,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3209⟩,⟨⟨Z925,(R (R Z4981 u26 26) u90 90),Z925,Z925⟩,⟨Z1768,(R (R Z5643 u26 26) u90 90),Z1768,Z1768⟩,⟨Z2648,(R Z7055 u16 16),Z2648,Z2648⟩,Z3553⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3858,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1122,(R Z5148 u78 78),Z1122,Z1122⟩,⟨(R u104 (R u72 Z2090 72) 104),Z5871,(R u104 (R u72 Z2090 72) 104),(R u104 (R u72 Z2090 72) 104)⟩,⟨(R Z2835 u87 87),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4252,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z5276,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2274 107),Z6592,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7781 u64 64) u128 128),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4692,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u23 Z1580 23),Z5477,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2508 113),(R Z6923 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩,⟨⟨Z993,Z5024,Z993,Z993⟩,⟨Z1833,Z5763,Z1833,Z1833⟩,⟨Z2673,Z7194,Z2673,Z2673⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5033,Z999,Z999⟩,⟨(R Z1858 u40 40),Z5770,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2678,Z7230,Z2678,Z2678⟩⟩,⟨⟨Z191,Z3863,Z191,Z191⟩,⟨Z1130,(R Z5153 u78 78),Z1130,Z1130⟩,⟨(R u104 (R u72 Z2095 72) 104),(R (R Z6028 u64 64) u128 128),(R u104 (R u72 Z2095 72) 104),(R u104 (R u72 Z2095 72) 104)⟩,⟨Z2840,(R (R Z7410 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z414 1),Z4298,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1387 91),Z5284,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u45 Z2299 45),Z6638,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3056,(R (R Z7795 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R Z693 u16 16),Z4712,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1601 93),Z5495,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2515 113),(R Z6929 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1022,Z5052,Z1022,Z1022⟩,⟨(R u109 Z1936 109),Z5805,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z265,Z3886,Z265,Z265⟩,⟨(R u23 Z1150 23),(R Z5173 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2202,Z6174,Z2202,Z2202⟩,⟨(R u104 Z2876 104),(R (R Z7500 u64 64) u128 128),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4451 u26 26) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1433,Z5310,Z1433,Z1433⟩,⟨(R u109 Z2324 109),Z6726,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u72 Z808 72),Z4921,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5616 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z6969,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R Z5072 u78 78),Z1042,Z1042⟩,⟨(R u104 Z1984 104),Z5840,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2770,(R Z7333 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u23 Z317 23),(R Z4128 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1166 23),Z5199,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2229 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2968 u26 26),(R (R Z7629 u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z556 107),Z4556,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1495 93),Z5375,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z6794,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4950,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5632 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z7014,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3496⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,⟨Z1105,(R Z5101 u78 78),Z1105,Z1105⟩,⟨(R u104 Z2078 104),Z5858,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2795,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z387 72),(R (R Z4203 u26 26) u90 90),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1227 u8 8),(R (R Z5239 u26 26) u90 90),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2247 43),Z6460,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,(R (R Z7686 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z617,Z4636,Z617,Z617⟩,⟨Z1533,(R (R Z5433 u26 26) u90 90),Z1533,Z1533⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6899,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z934 u90 90),(R (R Z4986 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1778,(R (R Z5648 u26 26) u90 90),Z1778,Z1778⟩,⟨Z2654,(R (R Z7144 u64 64) u128 128),Z2654,Z2654⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z5040,Z1003,Z1003⟩,⟨(R Z1863 u40 40),Z5776,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2687 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1134,(R Z5158 u78 78),Z1134,Z1134⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6044,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2853,(R (R Z7422 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4317 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1394 91),Z5292,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2308 45),Z6676,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3075 u64 64),(R (R Z7816 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R u93 (R u91 Z1610 91) 93),Z5503,(R u93 (R u91 Z1610 91) 93),(R u93 (R u91 Z1610 91) 93)⟩,⟨(R u113 Z2519 113),Z6934,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1026,Z5056,Z1026,Z1026⟩,⟨Z1950,Z5819,Z1950,Z1950⟩,⟨Z2748,(R Z7316 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4072 u26 26) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u23 Z1154 23),(R Z5181 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2206,Z6218,Z2206,Z2206⟩,⟨(R u104 Z2885 104),(R (R Z7530 u64 64) u128 128),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4456 u26 26) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u91 Z1445 91),(R (R Z5342 u26 26) u90 90),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2330 45),(R Z6764 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u72 Z812 72),Z4929,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1657,(R (R Z5620 u26 26) u90 90),Z1657,Z1657⟩,⟨(R u113 Z2553 113),Z6975,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R u93 Z1088 93),(R Z5081 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1989,Z5846,Z1989,Z1989⟩,⟨Z2775,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z328 72),(R Z4156 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u23 Z1173 23),Z5206,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u107 Z2234 107),Z6304,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,(R (R Z7651 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z573,Z4576,Z573,Z573⟩,⟨(R u93 Z1500 93),Z5384,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6820,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z904 u26 26),Z4959,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5636 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2633,(R (R Z7030 u64 64) u128 128),Z2633,Z2633⟩,Z3517⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3830,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1109,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1109,Z1109⟩,⟨(R u104 (R u72 Z2082 72) 104),Z5862,(R u104 (R u72 Z2082 72) 104),(R u104 (R u72 Z2082 72) 104)⟩,⟨(R u23 Z2805 23),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u72 Z391 72),Z4216,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1242,(R (R Z5243 u26 26) u90 90),Z1242,Z1242⟩,⟨(R u43 Z2251 43),Z6486,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3011 43),Z7746,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 Z627 45),Z4676,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1541 u26 26) u29 29),(R (R Z5437 u26 26) u90 90),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u49 Z2490 49),Z6913,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u91 Z971 91),(R (R Z4990 u26 26) u90 90),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1782,(R (R Z5652 u26 26) u90 90),Z1782,Z1782⟩,⟨Z2663,(R Z7178 u16 16),Z2663,Z2663⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1007,Z5044,Z1007,Z1007⟩,⟨Z1890,Z5784,Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3878,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1139,(R Z5162 u78 78),Z1139,Z1139⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6068,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7430,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4432 u26 26) u90 90),Z466,Z466⟩,⟨(R u91 Z1409 91),Z5301,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2312 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3093,(R (R Z7845 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z749 u16 16),(R Z4911 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1625,(R (R Z5608 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u49 Z2524 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,(R Z5064 u78 78),Z1030,Z1030⟩,⟨(R Z1965 u40 40),Z5830,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2756,(R Z7321 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u72 Z276 72),Z4104,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u23 Z1158 23),(R Z5186 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2217 43),(R Z6236 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2928 113),Z7569,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4460 u26 26) u90 90),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1449 91),(R (R Z5346 u26 26) u90 90),(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R u45 Z2334 45),(R Z6769 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z822,Z4934,Z822,Z822⟩,⟨Z1665,(R (R Z5624 u26 26) u90 90),Z1665,Z1665⟩,⟨(R u113 Z2557 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1097,(R Z5086 u78 78),Z1097,Z1097⟩,⟨(R Z2018 u40 40),Z5850,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2781,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R Z352 u87 87),(R Z4172 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1205 23),Z5214,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2239 107),Z6340,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,Z7658,Z2986,Z2986⟩⟩,⟨⟨(R Z588 u16 16),Z4592,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1507 93),Z5399,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6839,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z908 u26 26),Z4963,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1754,(R (R Z5640 u26 26) u90 90),Z1754,Z1754⟩,⟨Z2645,Z7041,Z2645,Z2645⟩,Z3546⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3843,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1113,(R (R (R Z5124 u26 26) u78 78) u90 90),Z1113,Z1113⟩,⟨(R u104 Z2086 104),Z5868,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2827,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4240,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u72 Z1246 72),Z5269,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2271 107),Z6574,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3033 107),Z7771,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4684,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1560,(R (R Z5441 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u49 Z2505 49),(R Z6919 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3319⟩,⟨⟨Z990,Z5015,Z990,Z990⟩,⟨(R u107 Z1818 107),Z5760,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2670,(R Z7184 u16 16),Z2670,Z2670⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z5048,Z1017,Z1017⟩,⟨Z1913,Z5794,Z1913,Z1913⟩,⟨(R u113 Z2718 113),(R Z7294 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1145,(R Z5167 u78 78),Z1145,Z1145⟩,⟨Z2177,Z6094,Z2177,Z2177⟩,⟨(R u104 Z2869 104),(R (R Z7460 u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4445 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1413,Z5306,Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R Z6715 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3102,(R (R Z7851 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z773,(R Z4917 u78 78),Z773,Z773⟩,⟨Z1636,(R (R Z5612 u26 26) u90 90),Z1636,Z1636⟩,⟨(R u49 Z2528 49),Z6959,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1036,(R Z5068 u78 78),Z1036,Z1036⟩,⟨(R u104 Z1980 104),Z5834,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2762,(R Z7327 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z289 72),Z4116,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u23 Z1162 23),(R Z5190 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2223 43),(R Z6258 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2952,Z7601,Z2952,Z2952⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4464 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1459,(R (R Z5350 u26 26) u90 90),Z1459,Z1459⟩,⟨(R u45 Z2338 45),Z6779,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4943,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1674 u128 128),(R (R Z5628 u26 26) u90 90),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2602 113),Z7002,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,(R Z5094 u78 78),Z1101,Z1101⟩,⟨(R u104 Z2032 104),Z5854,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2785,(R Z7368 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4188 u78 78),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1212,Z5219,Z1212,Z1212⟩,⟨(R u43 Z2243 43),Z6384,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2995 u90 90),(R (R Z7672 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z613,Z4612,Z613,Z613⟩,⟨(R u93 Z1516 93),Z5413,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2435,(R (R Z6855 u64 64) u128 128),Z2435,Z2435⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z930 u90 90),(R (R Z4982 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1771,(R (R Z5644 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2650,(R Z7056 u16 16),Z2650,Z2650⟩,Z3557⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3859,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1124,(R Z5149 u78 78),Z1124,Z1124⟩,⟨(R u104 (R u72 Z2091 72) 104),Z5872,(R u104 (R u72 Z2091 72) 104),(R u104 (R u72 Z2091 72) 104)⟩,⟨(R Z2836 u87 87),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),(R (R Z4261 u26 26) u90 90),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z5280,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2275 107),Z6594,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3042 107),Z7789,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z677,Z4696,Z677,Z677⟩,⟨(R u23 Z1581 23),Z5478,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2509 113),(R Z6924 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3327⟩,⟨⟨Z995,Z5025,Z995,Z995⟩,⟨Z1837,Z5764,Z1837,Z1837⟩,⟨Z2674,(R (R Z7201 u64 64) u128 128),Z2674,Z2674⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,Z5034,Z1000,Z1000⟩,⟨(R Z1859 u40 40),Z5773,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2679,Z7234,Z2679,Z2679⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨Z1131,(R Z5155 u78 78),Z1131,Z1131⟩,⟨(R u104 Z2096 104),Z6034,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2841,Z7411,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z423 1),Z4300,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u91 Z1388 91),Z5289,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2300 45),Z6646,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,(R (R Z7796 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z694 u16 16),Z4716,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1602 93),Z5498,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2516 113),(R Z6930 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5053,Z1023,Z1023⟩,⟨Z1939,Z5812,Z1939,Z1939⟩,⟨Z2734,(R Z7307 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z267,(R (R Z4069 u26 26) u90 90),Z267,Z267⟩,⟨(R u23 Z1151 23),(R Z5174 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2203,Z6186,Z2203,Z2203⟩,⟨(R u104 Z2878 104),Z7504,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4452 u26 26) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1434 u26 26) u27 27),Z5311,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u109 Z2327 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z809,Z4922,Z809,Z809⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5617 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1067 u29 29),(R (R (R Z5075 u26 26) u78 78) u90 90),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z1985 104),Z5841,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2771,(R Z7338 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z318,(R (R (R Z4138 u26 26) u78 78) u90 90),Z318,Z318⟩,⟨(R u23 Z1167 23),Z5203,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2230 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2970 u26 26),Z7643,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4560,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u93 Z1497 93),Z5378,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6801,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4951,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5633 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2616 113),Z7018,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3498⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3826,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1106,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1106,Z1106⟩,⟨(R u104 (R u72 Z2079 72) 104),Z5859,(R u104 (R u72 Z2079 72) 104),(R u104 (R u72 Z2079 72) 104)⟩,⟨(R u23 Z2796 23),(R Z7378 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R (R Z4204 u26 26) u90 90),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u72 Z1239 72),(R (R Z5240 u26 26) u90 90),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u43 Z2248 43),Z6462,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3002 43),(R (R Z7704 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z618,Z4640,Z618,Z618⟩,⟨Z1534,(R (R Z5434 u26 26) u90 90),Z1534,Z1534⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6901 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨Z936,(R (R Z4987 u26 26) u90 90),Z936,Z936⟩,⟨Z1779,(R (R Z5649 u26 26) u90 90),Z1779,Z1779⟩,⟨Z2659,(R (R Z7171 u64 64) u128 128),Z2659,Z2659⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z5041,Z1004,Z1004⟩,⟨(R u104 Z1875 104),Z5777,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2688 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3875,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1136,(R Z5159 u78 78),Z1136,Z1136⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6054,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7425,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4319 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1395 91),Z5298,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2309 45),Z6682,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3076,(R (R Z7826 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z746 u16 16),(R Z4904 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 (R u91 Z1611 91) 93),Z5505,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u113 Z2521 113),Z6937,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,(R Z5057 u78 78),Z1027,Z1027⟩,⟨Z1953,Z5820,Z1953,Z1953⟩,⟨Z2749,(R Z7318 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R Z271 u8 8),Z4084,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u23 Z1155 23),(R Z5183 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2212 43),Z6226,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u128 128),(R (R Z7538 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z512,(R (R Z4457 u26 26) u90 90),Z512,Z512⟩,⟨(R u91 Z1446 91),(R (R Z5343 u26 26) u90 90),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u45 Z2331 45),(R Z6765 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z813,Z4931,Z813,Z813⟩,⟨Z1659,(R (R Z5621 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z6977,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1091 u87 87),(R Z5083 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1994,Z5847,Z1994,Z1994⟩,⟨Z2777,(R Z7355 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z331 72),(R Z4160 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1201,Z5207,Z1201,Z1201⟩,⟨(R u107 Z2236 107),Z6316,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2978,Z7653,Z2978,Z2978⟩⟩,⟨⟨Z579,Z4580,Z579,Z579⟩,⟨(R u93 Z1501 93),Z5388,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6821,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3189⟩,⟨⟨(R Z905 u26 26),Z4960,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5637 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2636,Z7031,Z2636,Z2636⟩,Z3524⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3831,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1110,(R (R (R Z5121 u26 26) u78 78) u90 90),Z1110,Z1110⟩,⟨(R u104 Z2083 104),Z5864,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R u23 Z2807 23),(R Z7388 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4220,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u72 Z1243 72),(R (R Z5244 u26 26) u90 90),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u43 Z2252 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3016 43),(R (R Z7762 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z631 45),Z4677,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1547 93),(R (R Z5438 u26 26) u90 90),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u49 Z2495 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u91 Z982 91),Z5012,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u43 Z1789 43),Z5753,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2664,(R Z7179 u16 16),Z2664,Z2664⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,Z5045,Z1008,Z1008⟩,⟨(R u45 Z1892 45),Z5788,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R Z5164 u78 78),Z1140,Z1140⟩,⟨Z2155,Z6074,Z2155,Z2155⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7433 u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4436 u26 26) u90 90),Z472,Z472⟩,⟨(R u91 Z1410 91),Z5302,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2314 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3099 u128 128),(R (R Z7847 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z755,(R Z4912 u78 78),Z755,Z755⟩,⟨Z1626,(R (R Z5609 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u49 Z2525 49),Z6947,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,(R Z5065 u78 78),Z1031,Z1031⟩,⟨(R Z1967 u40 40),Z5831,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2757,(R Z7322 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z277 72),Z4105,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u23 Z1159 23),(R Z5187 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2218 43),(R Z6240 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2942,Z7574,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4461 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1456,(R (R Z5347 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u45 Z2335 45),(R Z6775 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u72 Z823 72),Z4935,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1668,(R (R Z5625 u26 26) u90 90),Z1668,Z1668⟩,⟨(R u113 Z2558 113),Z6990,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1098,(R Z5087 u78 78),Z1098,Z1098⟩,⟨(R Z2020 u40 40),Z5851,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2782,(R Z7363 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z380 72),(R Z4176 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u23 Z1206 23),Z5215,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2240 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2989,(R (R Z7659 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z590 u16 16),Z4600,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1513 93),Z5408,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z921,Z4964,Z921,Z921⟩,⟨Z1755,(R (R Z5641 u26 26) u90 90),Z1755,Z1755⟩,⟨Z2646,(R (R Z7052 u64 64) u128 128),Z2646,Z2646⟩,Z3547⟩⟩,⟨⟨⟨Z175,Z3847,Z175,Z175⟩,⟨Z1114,(R (R (R Z5125 u26 26) u78 78) u90 90),Z1114,Z1114⟩,⟨(R u104 (R u72 Z2088 72) 104),Z5869,(R u104 (R u72 Z2088 72) 104),(R u104 (R u72 Z2088 72) 104)⟩,⟨Z2830,(R Z7392 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z396 72),Z4246,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u72 Z1247 72),Z5271,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2272 107),Z6582,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R (R Z7775 u64 64) u128 128),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4688,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5442 u26 26) u90 90),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u113 Z2506 113),(R Z6920 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3321⟩,⟨⟨Z991,Z5017,Z991,Z991⟩,⟨(R u107 Z1827 107),Z5761,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2671,(R Z7186 u16 16),Z2671,Z2671⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z5049,Z1018,Z1018⟩,⟨(R u109 Z1924 109),Z5798,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7295 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1146,(R Z5168 u78 78),Z1146,Z1146⟩,⟨Z2178,(R (R Z6098 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2870,(R (R Z7482 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z489,(R (R Z4448 u26 26) u90 90),Z489,Z489⟩,⟨Z1430,Z5307,Z1430,Z1430⟩,⟨(R u109 Z2321 109),Z6717,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3103 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z774,(R Z4918 u78 78),Z774,Z774⟩,⟨(R Z1646 u16 16),(R (R Z5613 u26 26) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2529 49),Z6961,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z5069 u78 78),Z1038,Z1038⟩,⟨(R u104 Z1981 104),Z5835,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2764,(R Z7328 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R Z298 u78 78),Z4120,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1163 23),(R Z5191 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2224 43),(R Z6266 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2958,(R (R Z7604 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4465 u26 26) u90 90),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1465 u90 90),(R (R Z5351 u26 26) u90 90),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u45 Z2339 45),Z6781,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3158⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4947,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1675 u128 128),(R (R Z5629 u26 26) u90 90),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2603 113),Z7005,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3814,Z139,Z139⟩,⟨Z1102,(R Z5096 u78 78),Z1102,Z1102⟩,⟨Z2038,Z5855,Z2038,Z2038⟩,⟨Z2786,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z384 72),Z4193,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1214,Z5221,Z1214,Z1214⟩,⟨(R u43 Z2244 43),(R (R Z6400 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2996 u90 90),(R (R Z7681 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z614,Z4616,Z614,Z614⟩,⟨(R u93 Z1517 93),Z5414,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3211⟩,⟨⟨(R Z931 u90 90),(R (R Z4983 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1772,(R (R Z5645 u26 26) u90 90),Z1772,Z1772⟩,⟨Z2651,(R Z7064 u16 16),Z2651,Z2651⟩,Z3581⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3860,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1125,(R Z5150 u78 78),Z1125,Z1125⟩,⟨(R u104 Z2092 104),Z5972,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2837 u87 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z400 72),(R (R Z4262 u26 26) u90 90),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5281,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2276 107),(R (R Z6598 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7790 u64 64) u128 128),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z679,Z4700,Z679,Z679⟩,⟨Z1582,Z5483,Z1582,Z1582⟩,⟨(R u113 Z2510 113),(R Z6925 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3328⟩,⟨⟨Z996,Z5027,Z996,Z996⟩,⟨Z1841,Z5766,Z1841,Z1841⟩,⟨Z2675,(R (R Z7226 u64 64) u128 128),Z2675,Z2675⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28806 ok28806)
