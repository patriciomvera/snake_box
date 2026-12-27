import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s21617 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371630615761105649680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 139654620758136) (lf 57727649128457) (lf 57727649128457)) (node (lf 1777815) (lf 129752305074196) (lf 1777815) (lf 1777815)) (lf 1121530463204868280)) (node (node (lf 1138699) (lf 113259898847256) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 1004392886252634124) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241755165) (lf 8560118003799113007142) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 11879456909) (lf 105558217064476) (lf 11879456909) (lf 11879456909)) (node (lf 8523341855) (lf 1062965523690389572) (lf 8523341855) (lf 8523341855)) (lf 66528037642313) (lf 3408249)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (node (lf 13893197963) (lf 1098966279404814348) (lf 13893197963) (lf 13893197963)) (lf 1144045712696983758) (lf 12886237248))) (node (node (node (lf 4630585349) (lf 9664299024) (lf 4630585349) (lf 4630585349)) (node (lf 401451) (lf 9371873836529263165504) (lf 401451) (lf 401451)) (node (lf 6510288969) (lf 11141382182) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347548)) (node (node (lf 42333143965709) (lf 7822320290746845429784) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443187379) (lf 1004392886386851854) (lf 16443187379) (lf 16443187379)) (node (lf 1585320401457348696) (lf 134151828045866) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195205)) (node (node (lf 14295408787) (lf 136347495530524) (lf 14295408787) (lf 14295408787)) (node (lf 106115624272048) (lf 6789032397843495747592) (lf 106115624272048) (lf 106115624272048)) (lf 132506789159081) (lf 878285499884830736)) (node (node (lf 123705863954585) (lf 9298059825442386935848) (lf 123705863954585) (lf 123705863954585)) (node (lf 16040714439) (lf 8707628891700623392780) (lf 16040714439) (lf 16040714439)) (lf 132507057856689) (lf 16912449603))) (node (node (node (lf 9597689991) (lf 1134986279256686608) (lf 9597689991) (lf 9597689991)) (node (lf 7449485355) (lf 9298239987019668127816) (lf 7449485355) (lf 7449485355)) (node (lf 761931) (lf 12751994942) (lf 761931) (lf 761931)) (lf 1148555360443547838)) (node (node (lf 87420906365067) (lf 9150539907251877609496) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524279021593) (lf 129756533358700) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 127556503011396) (lf 1990891) (lf 1990891)) (lf 3539279)) (node (node (lf 10671546503) (lf 7379454321087469649950) (lf 10671546503) (lf 10671546503)) (node (lf 117111478853765) (lf 6494019600652427411464) (lf 117111478853765) (lf 117111478853765)) (lf 68727060930637) (lf 900827138058944536)) (node (node (lf 1351843) (lf 123158187999296) (lf 1351843) (lf 1351843)) (node (lf 131956429406352) (lf 8781713105571002810380) (lf 131956429406352) (lf 131956429406352)) (lf 139104933028053) (lf 1116999922857476160))) (node (node (node (lf 84122371432583) (lf 1143997876691763224) (lf 84122371432583) (lf 84122371432583)) (node (lf 401449) (lf 9298276037806919712880) (lf 401449) (lf 401449)) (node (lf 1728715) (lf 91270471270436) (lf 1728715) (lf 1728715)) (lf 3490065)) (node (node (lf 26939175854089) (lf 927833887449874460) (lf 26939175854089) (lf 26939175854089)) (node (lf 12013887643) (lf 1044957720237375526) (lf 12013887643) (lf 12013887643)) (lf 15906676933) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 7379562407478526738462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1646665) (lf 78074720927756) (lf 1646665) (lf 1646665)) (lf 69826438324303) (lf 131954482479132)) (node (node (lf 31338833174565) (lf 116562057658446) (lf 31338833174565) (lf 31338833174565)) (node (lf 9002984002601856041108) (lf 134149948997646) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783987) (lf 1080980471888609364)))) (node (node (node (node (lf 1335429) (lf 900799095143366672) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 7822320312737077985344) (lf 128104447402149) (lf 128104447402149)) (node (lf 1827015) (lf 792723705108496420) (lf 1827015) (lf 1827015)) (lf 8523833451)) (node (node (lf 10403029131) (lf 136349643374616) (lf 10403029131) (lf 10403029131)) (node (lf 132504104607889) (lf 1004399483322499084) (lf 132504104607889) (lf 132504104607889)) (node (lf 16980353237) (lf 134151559610406) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 11879587985) (lf 1080969471201902620) (lf 11879587985) (lf 11879587985)) (node (lf 17114325151) (lf 15570985064) (lf 17114325151) (lf 17114325151)) (lf 108807751488355205487820840) (lf 3506553)) (node (node (lf 10551960982613777367054) (lf 131952670539816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12249052438445024641036) (lf 6493992581253686394892) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 62129856913457) (lf 1597516))) (node (node (node (lf 10000343173) (lf 136349106503696) (lf 10000343173) (lf 10000343173)) (node (lf 892971) (lf 9371900858127027437632) (lf 892971) (lf 892971)) (node (lf 5973286937) (lf 1062942981286101034) (lf 5973286937) (lf 5973286937)) (lf 139105000128748)) (node (node (lf 79174300680324) (lf 9371846792941266337816) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416491669) (lf 1071979316391034894) (lf 12416491669) (lf 12416491669)) (node (lf 15101272225) (lf 8707746005082144538672) (lf 15101272225) (lf 15101272225)) (lf 3375433)) (node (node (lf 14295408773) (lf 1080977167783411740) (lf 14295408773) (lf 14295408773)) (node (lf 106115221553312) (lf 792721504474628104) (lf 106115221553312) (lf 106115221553312)) (lf 8855486620552901755048) (lf 13087408144)) (node (node (lf 106113677861009) (lf 8855364989270316662824) (lf 106113677861009) (lf 106113677861009)) (node (lf 16174932169) (lf 8560081960708442816524) (lf 16174932169) (lf 16174932169)) (lf 16846348531) (lf 17047249022))) (node (node (node (lf 13355835527) (lf 9150593946049359642640) (lf 13355835527) (lf 13355835527)) (node (lf 7449600049) (lf 1144046255204073548) (lf 7449600049) (lf 7449600049)) (node (lf 1007691) (lf 13154648132) (lf 1007691) (lf 1007691)) (lf 3162371)) (node (node (lf 113810124972175) (lf 9372026936926361485336) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711688377) (lf 1826976) (lf 16711688377) (lf 16711688377)) (node (lf 8929278100447367282850) (lf 129757942218856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473749)) (node (node (lf 31337759285257) (lf 9150341752166807830558) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026930679425286276) (lf 96766150443016) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 139104396091627) (lf 1080971123154092056)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (node (lf 1745107) (lf 134149814779916) (lf 1745107) (lf 1745107)) (lf 139104664461525) (lf 109964249628744))) (node (node (node (lf 84122371432581) (lf 7822131139562495524888) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362477609) (lf 1004379691844468744) (lf 4362477609) (lf 4362477609)) (node (lf 1663131) (lf 7010555471708161441828) (lf 1663131) (lf 1663131)) (lf 3375385)) (node (node (lf 1225005488064806920) (lf 1134999473395925020) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 137451705614490) (lf 14161362986) (lf 137451705614490) (lf 137451705614490)) (lf 15369543845) (lf 3309923)) (node (node (lf 1269787) (lf 8265006123018195828766) (lf 1269787) (lf 1269787)) (node (lf 12101532535098123534404) (lf 7231790286609372577804) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 7449927759) (lf 10940039198)) (node (node (lf 26940786663433) (lf 123159530176596) (lf 26940786663433) (lf 26940786663433)) (node (lf 974937) (lf 1062937482922655764) (lf 974937) (lf 974937)) (lf 66528440393785) (lf 1117015865977405536)))) (node (node (node (node (lf 1597575) (lf 1134986279256293392) (lf 1597575) (lf 1597575)) (node (lf 128104984289445) (lf 927847081589702720) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630359) (lf 1062939682751217700) (lf 1630359) (lf 1630359)) (lf 2072827)) (node (node (lf 11476885643) (lf 864774696439644184) (lf 11476885643) (lf 11476885643)) (node (lf 131954281685136) (lf 950367282910494732) (lf 131954281685136) (lf 131954281685136)) (node (lf 778271) (lf 96768432144426) (lf 778271) (lf 778271)) (lf 3309881)) (node (node (lf 7748434236364146507923) (lf 1008916274136809500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592305) (lf 15839518828) (lf 4362592305) (lf 4362592305)) (lf 132506789404841) (lf 3416479)) (node (node (lf 105014166282383) (lf 7379562412976084877352) (lf 105014166282383) (lf 105014166282383)) (node (lf 1695823) (lf 9002749775282748817420) (lf 1695823) (lf 1695823)) (lf 1657386792662171696) (lf 14228676692))) (node (node (node (lf 11074117765) (lf 864770298393133072) (lf 11074117765) (lf 11074117765)) (node (lf 7315267621) (lf 1080973869248512072) (lf 7315267621) (lf 7315267621)) (node (lf 16711885013) (lf 1044931881311469616) (lf 16711885013) (lf 16711885013)) (lf 139104597410012)) (node (node (lf 9664831620) (lf 1116976278525280280) (lf 9664831620) (lf 9664831620)) (node (lf 101167016476820) (lf 1062965520469164052) (lf 101167016476820) (lf 101167016476820)) (node (lf 1925349) (lf 129754184122416) (lf 1925349) (lf 1925349)) (lf 3375437)) (node (node (lf 2080579607) (lf 1144030862041055260) (lf 2080579607) (lf 2080579607)) (node (lf 1630403) (lf 6125057697579801018376) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 107212048007184)) (node (node (lf 864779649745617040) (lf 9371954888128416448552) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 16174932113) (lf 97865930522636) (lf 16174932113) (lf 16174932113)) (lf 68727597867093) (lf 107215269232704))) (node (node (node (lf 13745036271623) (lf 10200776728) (lf 13745036271623) (lf 13745036271623)) (node (lf 7449436199) (lf 9371900865823608832078) (lf 7449436199) (lf 7449436199)) (node (lf 1827037) (lf 1071986464424575084) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 7600770206283894702214) (lf 864777994168942620) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106115288604825) (lf 1004399484933111844) (lf 106115288604825) (lf 106115288604825)) (node (lf 7315693637) (lf 134156391448686) (lf 7315693637) (lf 7315693637)) (lf 3539287)) (node (node (lf 10330573028832560988168) (lf 10603823134) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 5302198343) (lf 127552476479496) (lf 5302198343) (lf 5302198343)) (lf 131957302051044) (lf 1335324)) (node (node (lf 1026913085091496068) (lf 136352864600136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 64327135043605) (lf 792721504877281294) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040563618513108) (lf 1135017070347386952))) (node (node (node (lf 110512261177481) (lf 7379454317788934766616) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583834161) (lf 1044957718224109576) (lf 7583834161) (lf 7583834161)) (node (lf 6510321749) (lf 96768029491236) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 9731956877) (lf 622620) (lf 9731956877) (lf 9731956877)) (node (lf 532509) (lf 1062972119417978928) (lf 532509) (lf 532509)) (lf 15638257831) (lf 3285391)) (node (node (lf 10671579283) (lf 7822347315643144585246) (lf 10671579283) (lf 10671579283)) (node (lf 15638012101) (lf 747685508469276684) (lf 15638012101) (lf 15638012101)) (lf 140203907735759) (lf 107212987531294)) (node (node (lf 57727112241161) (lf 139652204838996) (lf 57727112241161) (lf 57727112241161)) (node (lf 778263) (lf 6494001592850987663380) (lf 778263) (lf 778263)) (lf 113643491687329514818043960) (lf 1144046259834699888)))) (node (node (node (node (lf 1597587) (lf 9297870661063897497616) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 1116998268757835840) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6510288981) (lf 828753601639153702) (lf 6510288981) (lf 6510288981)) (lf 2056435)) (node (node (lf 15944059559947) (lf 8855301930079440338968) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466515) (lf 1071972719187050508) (lf 1466515) (lf 1466515)) (node (lf 1826975) (lf 107763548586026) (lf 1826975) (lf 1826975)) (lf 3506497)) (node (node (lf 46731190509573) (lf 113254932774940) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115691389089) (lf 6051162634893771505672) (lf 106115691389089) (lf 106115691389089)) (lf 136904835899561) (lf 3441023)) (node (node (lf 8191210140627843072142) (lf 900812289551695912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12322920488879339945998) (lf 91268860657676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16175194349) (lf 16107044931))) (node (node (node (lf 13221798021) (lf 7822320286348798918672) (lf 13221798021) (lf 13221798021)) (node (lf 303117) (lf 9371873840927309676616) (lf 303117) (lf 303117)) (node (lf 15101272217) (lf 11946688562) (lf 15101272217) (lf 15101272217)) (lf 14093884496544365527102)) (node (node (lf 5301739535) (lf 8855364980474223640600) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 122606553661476) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 127555697705016) (lf 1925351) (lf 1925351)) (lf 3408207)) (node (node (lf 10268893331) (lf 1135039055815114780) (lf 10268893331) (lf 10268893331)) (node (lf 55531042086981) (lf 6494001586253917896712) (lf 55531042086981) (lf 55531042086981)) (lf 16040943787) (lf 1144021517400522768)) (node (node (lf 1008911880453030032) (lf 109964048269376) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 16175079569) (lf 8707745985290935238668) (lf 16175079569) (lf 16175079569)) (lf 139104933028083) (lf 1008913531800387648))) (node (node (node (lf 40134926016521) (lf 954846689523630104) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600039) (lf 9372081009808703979598) (lf 7449600039) (lf 7449600039)) (node (lf 1810587) (lf 15973220462) (lf 1810587) (lf 1810587)) (lf 3375377)) (node (node (lf 927828394254614662) (lf 1008893184392282140) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1116998273120665752) (lf 1071972720797663268) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16443580645) (lf 3408225)) (node (node (lf 101715631349909) (lf 131951999451166) (lf 101715631349909) (lf 101715631349909)) (node (lf 13490512007) (lf 720654015100207116) (lf 13490512007) (lf 13490512007)) (lf 1957999) (lf 13086851100)) (node (node (lf 1035920284480454790) (lf 16107044940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 134704470204565) (lf 10738581518) (lf 134704470204565) (lf 134704470204565)) (lf 8523800679) (lf 131954482479180))) (node (node (node (lf 7379454313395251101828) (lf 9150341748868272947224) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362477585) (lf 950340894631034892) (lf 4362477585) (lf 4362477585)) (node (lf 6241820749) (lf 134151425392676) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 97316510998665) (lf 16107044892) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564735) (lf 14966718512) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 3482023)) (node (node (lf 1269899) (lf 9298113863140357341214) (lf 1269899) (lf 1269899)) (node (lf 5302231115) (lf 882793497290637324) (lf 5302231115) (lf 5302231115)) (lf 1144046262788374758) (lf 1144021518340046878)) (node (node (lf 57728185999397) (lf 136355548954736) (lf 57728185999397) (lf 57728185999397)) (node (lf 103367511432038938879508502) (lf 96766955749396) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1121531563521933496) (lf 7084234350616960499728))))) (node (node (node (node (node (lf 1106053) (lf 756683904920027152) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 139654889193596) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728711) (lf 130851816718356) (lf 1728711) (lf 1728711)) (lf 2056315)) (node (node (lf 1006739467) (lf 116558433779736) (lf 1006739467) (lf 1006739467)) (node (lf 106114751733905) (lf 950350790235832332) (lf 106114751733905) (lf 106114751733905)) (node (lf 8389369885) (lf 101166210285606) (lf 8389369885) (lf 8389369885)) (lf 3522847)) (node (node (lf 97317584773257) (lf 927847081589604380) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953575583) (lf 1098994320709419076) (lf 12953575583) (lf 12953575583)) (lf 66528037642281) (lf 3424633)) (node (node (lf 10551960965571011592206) (lf 11274911784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1053955576127045770) (lf 10738565132) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1974385) (lf 12885450816))) (node (node (node (lf 4630618117) (lf 116557896908816) (lf 4630618117) (lf 4630618117)) (node (lf 3288686605) (lf 8265096213702441074752) (lf 3288686605) (lf 3288686605)) (node (lf 8120967257) (lf 792727003643379754) (lf 8120967257) (lf 8120967257)) (lf 139105067245805)) (node (node (lf 5167521805) (lf 8265042148516679974936) (lf 5167521805) (lf 5167521805)) (node (lf 12013838485) (lf 1004393985898496014) (lf 12013838485) (lf 12013838485)) (node (lf 193520556818524) (lf 8560118009296671146032) (lf 193520556818524) (lf 193520556818524)) (lf 3260741)) (node (node (lf 10268876933) (lf 138546787221532) (lf 10268876933) (lf 10268876933)) (node (lf 106115624272032) (lf 76974940848136) (lf 106115624272032) (lf 106115624272032)) (lf 136904835670185) (lf 107212047613968)) (node (node (lf 106113677910161) (lf 9371846801737359360040) (lf 106113677910161) (lf 106113677910161)) (node (lf 16040714383) (lf 93467883945996) (lf 16040714383) (lf 16040714383)) (lf 16175177905) (lf 16913031292))) (node (node (node (lf 11208302727) (lf 1143993478645645328) (lf 11208302727) (lf 11208302727)) (node (lf 3288653839) (lf 9372026963314640552008) (lf 3288653839) (lf 3288653839)) (node (lf 1007709) (lf 1044942876427747396) (lf 1007709) (lf 1007709)) (lf 1148555359906676926)) (node (node (lf 113809185431691) (lf 9371900836136794882072) (lf 113809185431691) (lf 113809185431691)) (node (lf 1405158271937216536) (lf 129757338665068) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1925315) (lf 8781713136357328388164) (lf 1925315) (lf 1925315)) (lf 3375445)) (node (node (lf 711652314142883974) (lf 756691603917439006) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 125908377182341) (lf 93467615510536) (lf 125908377182341) (lf 125908377182341)) (lf 8389533805) (lf 107212584878104)) (node (node (lf 1368227) (lf 131954281152576) (lf 1368227) (lf 1368227)) (node (lf 131956429357200) (lf 9003074034455920082956) (lf 131956429357200) (lf 131956429357200)) (lf 16980582645) (lf 1135012670153392192))) (node (node (node (lf 92919001325703) (lf 6198817661073102192664) (lf 92919001325703) (lf 92919001325703)) (node (lf 532529) (lf 9372063014101892137072) (lf 532529) (lf 532529)) (node (lf 2056403) (lf 6494019616045590200356) (lf 2056403) (lf 2056403)) (lf 3522833)) (node (node (lf 26939175837705) (lf 1008898681950502940) (lf 26939175837705) (lf 26939175837705)) (node (lf 16845791403) (lf 1062965521677123622) (lf 16845791403) (lf 16845791403)) (lf 15906676901) (lf 3539297)) (node (node (lf 7969822186296669536392) (lf 864777994974527518) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729259987013) (lf 720657313635139596) (lf 57729259987013) (lf 57729259987013)) (lf 8523735147) (lf 138551552344092)) (node (node (lf 22542605918217) (lf 131955220676686) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002017000365523092) (lf 738678309751390228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783975) (lf 1135023667417153620)))) (node (node (node (node (lf 1597573) (lf 79169937702928) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 8265042170506912530496) (lf 128104984289447) (lf 128104984289447)) (node (lf 2023647) (lf 828752502127525924) (lf 2023647) (lf 2023647)) (lf 17114833147)) (node (node (lf 11476770955) (lf 138548666662936) (lf 11476770955) (lf 11476770955)) (node (lf 105564995911824) (lf 950360685840629772) (lf 105564995911824) (lf 105564995911824)) (node (lf 794719) (lf 7231916403891613597738) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 6493974569610265067656) (lf 109956263641116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 139650863194270) (lf 15571083368) (lf 139650863194270) (lf 139650863194270)) (lf 108807456308923179341512744) (lf 3187075)) (node (node (lf 86441664369572064459407374) (lf 136350717116456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12249124496039062568972) (lf 7231862344203410636812) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 62129722695729) (lf 13826023502))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (node (lf 7315218445) (lf 8855446067257749012544) (lf 7315218445) (lf 7315218445)) (node (lf 8120901657) (lf 1098971778305130538) (lf 8120901657) (lf 8120901657)) (lf 139105000128732)) (node (node (lf 79174300680324) (lf 927825091357147160) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443187365) (lf 14966439950) (lf 16443187365) (lf 16443187365)) (node (lf 1013431976714764448) (lf 107763951239216) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408201)) (node (node (lf 954846693886673028) (lf 1144027563506122780) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 565315) (lf 1062937482117349384) (lf 565315) (lf 565315)) (lf 9150634525732254580904) (lf 864780748316999696)) (node (node (lf 123705863905425) (lf 8855446054063609479208) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893181585) (lf 8707655913298387664908) (lf 13893181585) (lf 13893181585)) (lf 9224480056519836713138) (lf 900825489529700416))) (node (node (node (lf 11208417415) (lf 9371954874934276915216) (lf 11208417415) (lf 11208417415)) (node (lf 7449485327) (lf 1144050653250650188) (lf 7449485327) (lf 7449485327)) (node (lf 614427) (lf 1062977066146562152) (lf 614427) (lf 614427)) (lf 3293443)) (node (node (lf 113810124955787) (lf 9372062965723380514840) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416524441) (lf 1004393987374891044) (lf 12416524441) (lf 12416524441)) (node (lf 7315726437) (lf 130857453863016) (lf 7315726437) (lf 7315726437)) (lf 3539285)) (node (node (lf 10330428896601853558792) (lf 9297915704756752678942) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670170696942895236) (lf 8560117987306438590472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104396091621) (lf 1135014318682636312)) (node (node (lf 10773348921001831055364) (lf 113263120072776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728707) (lf 6493920524759159963662) (lf 1728707) (lf 1728707)) (lf 16980549861) (lf 954873085252239432))) (node (node (node (lf 92919001325701) (lf 9150296712871999160344) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670225) (lf 1004392885984198664) (lf 3288670225) (lf 3288670225)) (node (lf 2056347) (lf 8560081973902582349860) (lf 2056347) (lf 2056347)) (lf 3408153)) (node (node (lf 1225005488064790536) (lf 1144006672784883740) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 137451705548954) (lf 950360688256548912) (lf 137451705548954) (lf 137451705548954)) (lf 7047274535) (lf 3211625)) (node (node (lf 2080612379) (lf 7822320294045380313118) (lf 2080612379) (lf 2080612379)) (node (lf 12101460469257547055112) (lf 8707529812508821061644) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 8523735119) (lf 13087522846)) (node (node (lf 57727649128487) (lf 131955623329876) (lf 57727649128487) (lf 57727649128487)) (node (lf 729111) (lf 1098966279941685268) (lf 729111) (lf 729111)) (lf 66528306077753) (lf 1135030264486920288)))) (node (node (node (node (lf 1204363) (lf 1143993478645252112) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 954868679756578880) (lf 101716168319113) (lf 101716168319113)) (node (lf 2023575) (lf 1098968479770247204) (lf 2023575) (lf 2023575)) (lf 17114816755)) (node (node (lf 13624500363) (lf 7600923333064909127704) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564830864) (lf 1044951121422778380) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1843423) (lf 97867943788586) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 1220629) (lf 1080973869248479260) (lf 1220629) (lf 1220629)) (node (lf 4362543153) (lf 16376291444) (lf 4362543153) (lf 4362543153)) (lf 136904835915945) (lf 3359103)) (node (node (lf 8191075032088930599054) (lf 7600923341861002149928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 61028197523471) (lf 90169349013516) (lf 61028197523471) (lf 61028197523471)) (lf 1657386792662138928) (lf 15033983072))) (node (node (node (lf 13221601413) (lf 7600923328666862616592) (lf 13221601413) (lf 13221601413)) (node (lf 401421) (lf 1117002666804346952) (lf 401421) (lf 401421)) (node (lf 14564368537) (lf 1062946279820984368) (lf 14564368537) (lf 14564368537)) (lf 2089087)) (node (node (lf 1171471) (lf 1134990677303197720) (lf 1171471) (lf 1171471)) (node (lf 134152768077988) (lf 1098994317488193556) (lf 134152768077988) (lf 134152768077988)) (node (lf 1990885) (lf 130853695766576) (lf 1990885) (lf 1990885)) (lf 3391821)) (node (node (lf 1677910023) (lf 1080987063388209180) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 6493992579054663139336) (lf 1663171) (lf 1663171)) (lf 16846266603) (lf 1008913528579162128)) (node (node (lf 1008894837821472912) (lf 9298239969427482083368) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16175079625) (lf 8707691942095406694412) (lf 16175079625) (lf 16175079625)) (lf 66528306045013) (lf 927847087293972544))) (node (node (node (lf 13745036271621) (lf 864774695634042904) (lf 13745036271621) (lf 13745036271621)) (node (lf 4228210703) (lf 9150666037728258162766) (lf 4228210703) (lf 4228210703)) (node (lf 1810643) (lf 1099008062188847212) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 927820697673220230) (lf 86866519113756) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 136902151184553) (lf 1044957720103157796) (lf 136902151184553) (lf 136902151184553)) (lf 7852564549) (lf 3391835)) (node (node (lf 10330573028832560971784) (lf 113260301500446) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 6912860231) (lf 129751499767816) (lf 6912860231) (lf 6912860231)) (lf 138554573168874) (lf 1597468)) (node (node (lf 10847144904496058220550) (lf 138551887888456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 102762974726248130400632900) (lf 1044923084010487822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023543) (lf 1144024269602144328))) (node (node (node (lf 110512261243017) (lf 756688305382555672) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703057) (lf 1062965519663857672) (lf 7583703057) (lf 7583703057)) (node (lf 6510321741) (lf 101166076067876) (lf 6510321741) (lf 6510321741)) (lf 3440925)) (node (node (lf 9731956873) (lf 13825064988) (lf 9731956873) (lf 9731956873)) (node (lf 1024065) (lf 1071972721602969648) (lf 1024065) (lf 1024065)) (lf 16577847527) (lf 3375473)) (node (node (lf 10671579275) (lf 9150512888952648220702) (lf 10671579275) (lf 10671579275)) (node (lf 128106595131529) (lf 765699906978791436) (lf 128106595131529) (lf 128106595131529)) (lf 140203773485263) (lf 954870333990141982)) (node (node (lf 26940786647049) (lf 131956428636256) (lf 26940786647049) (lf 26940786647049)) (node (lf 974919) (lf 6494019607249497178132) (lf 974919) (lf 974919)) (lf 13872496543862660726840) (lf 1144052856904466556)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084306408210998558736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118005452542083208) (lf 1144019866924712000) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5973385289) (lf 1044926383753330726) (lf 5973385289) (lf 5973385289)) (lf 2056427)) (node (node (lf 1946263563) (lf 9150449835259330035736) (lf 1946263563) (lf 1946263563)) (node (lf 1990835) (lf 1098994316951322636) (lf 1990835) (lf 1990835)) (node (lf 1843297) (lf 127554758180906) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 10182728842672787832836) (lf 116553870311452) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115691323553) (lf 6124949611188743929864) (lf 106115691323553) (lf 106115691323553)) (lf 128108474212521) (lf 3473791)) (node (node (lf 8191210140077751713934) (lf 7600959370658021179432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12322920488879339913230) (lf 6494019602851450667020) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 132507192107185) (lf 16107724912))) (node (node (node (lf 7231862348606289805445) (lf 9298059812248247402512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 892965) (lf 8265096218100487585864) (lf 892965) (lf 892965)) (node (lf 16711885001) (lf 1044936279357980728) (lf 16711885001) (lf 16711885001)) (lf 14093884494345342271550)) (node (node (lf 2080497675) (lf 9150512885654113337368) (lf 2080497675) (lf 2080497675)) (node (lf 35737953443865) (lf 122606956314666) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 129754720993336) (lf 1990887) (lf 1990887)) (lf 3440975)) (node (node (lf 10671562903) (lf 1144046255204073500) (lf 10671562903) (lf 10671562903)) (node (lf 46734412128261) (lf 6789149491433807593480) (lf 46734412128261) (lf 46734412128261)) (lf 16846250155) (lf 107212584484888)) (node (node (lf 303139) (lf 12885524544) (lf 303139) (lf 303139)) (node (lf 131956429406408) (lf 107761535320076) (lf 131956429406408) (lf 131956429406408)) (lf 16712114419) (lf 1080969474624847936))) (node (node (node (lf 40134926082057) (lf 1008889885857382424) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449403407) (lf 8855446078252865290324) (lf 7449403407) (lf 7449403407)) (node (lf 1827027) (lf 16375873652) (lf 1827027) (lf 1827027)) (lf 3408145)) (node (node (lf 1187857) (lf 11274616860) (lf 1187857) (lf 1187857)) (node (lf 12819259563) (lf 1071979317867429924) (lf 12819259563) (lf 12819259563)) (lf 15638241477) (lf 3440993)) (node (node (lf 119307817394313) (lf 136350046027806) (lf 119307817394313) (lf 119307817394313)) (node (lf 15503843527) (lf 6124958620587021942796) (lf 15503843527) (lf 15503843527)) (lf 69826572574799) (lf 116559171977244)) (node (node (lf 126455045701766) (lf 16643981388) (lf 126455045701766) (lf 126455045701766)) (node (lf 9003002018649834406084) (lf 90169483231246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130803) (lf 138551552344140))) (node (node (node (lf 7379454317793297612932) (lf 105563317338136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583834161) (lf 116009215295500) (lf 7583834161) (lf 7583834161)) (node (lf 8389369941) (lf 93469628776486) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 9731940489) (lf 16643981340) (lf 9731940489) (lf 9731940489)) (node (lf 4362592287) (lf 1062965522885083192) (lf 4362592287) (lf 4362592287)) (lf 9076870068535266164902) (lf 3506545)) (node (node (lf 1946378253) (lf 9371900839435329765406) (lf 1946378253) (lf 1946378253)) (node (lf 7181279307) (lf 1044923083876270092) (lf 7181279307) (lf 7181279307)) (lf 1080995317913796814) (lf 900827139132686376)) (node (node (lf 57727112224777) (lf 138554572243056) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777875) (lf 101165002326036) (lf 1777875) (lf 1777875)) (lf 1121531563521802424) (lf 684626313297985552))))) (node (node (node (node (node (lf 1138821) (lf 9663905808) (lf 1138821) (lf 1138821)) (node (lf 97318121824421) (lf 900825483691229248) (lf 97318121824421) (lf 97318121824421)) (node (lf 2023635) (lf 747687708834709540) (lf 2023635) (lf 2023635)) (lf 8523849851)) (node (node (lf 1812062219) (lf 123155503644696) (lf 1812062219) (lf 1812062219)) (node (lf 132504104607913) (lf 1004393985764278284) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101305045) (lf 127554489745446) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 10805715081) (lf 954868679756480540) (lf 10805715081) (lf 10805715081)) (node (lf 17114341567) (lf 14161576004) (lf 17114341567) (lf 17114341567)) (lf 62129453998121) (lf 3449251)) (node (node (lf 10551960982613777399830) (lf 116559507521576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 59928551661581) (lf 6125057699778824273932) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946281) (lf 13087801408))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (node (lf 352293) (lf 8855392024062220468288) (lf 352293) (lf 352293)) (node (lf 6510288921) (lf 882798996190953514) (lf 6510288921) (lf 6510288921)) (lf 139104664527069)) (node (node (lf 5167620109) (lf 8855337958876459368472) (lf 5167620109) (lf 5167620109)) (node (lf 16443138213) (lf 950356287928270862) (lf 16443138213) (lf 16443138213)) (node (lf 193520556818520) (lf 8707691961886615994416) (lf 193520556818520) (lf 193520556818520)) (lf 3293509)) (node (node (lf 117108257235077) (lf 139646433067036) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115624206496) (lf 78074452492296) (lf 106115624206496) (lf 106115624206496)) (lf 9150666052579048063176) (lf 9663963152)) (node (node (lf 123705863954577) (lf 1080956277062467624) (lf 123705863954577) (lf 123705863954577)) (node (lf 8781650092016033906830) (lf 6789194529629104635916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175145137) (lf 17046683683))) (node (node (node (lf 10134610055) (lf 9150512881256066826256) (lf 10134610055) (lf 10134610055)) (node (lf 7449485351) (lf 9298276015816687157320) (lf 7449485351) (lf 7449485351)) (node (lf 761883) (lf 1071964474192019524) (lf 761883) (lf 761883)) (lf 1148553160883421374)) (node (node (lf 87420906365063) (lf 9150593950447406153752) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526441) (lf 1310803) (lf 12953526441) (lf 12953526441)) (node (lf 1925283) (lf 129755526299716) (lf 1925283) (lf 1925283)) (lf 3391829)) (node (node (lf 1253401) (lf 7600815249972386922526) (lf 1253401) (lf 1253401)) (node (lf 1026937276696404162) (lf 6789194527430081380360) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7584194637) (lf 954870333587488792)) (node (node (lf 1400995) (lf 136352327729216) (lf 1400995) (lf 1400995)) (node (lf 696403) (lf 129751768203276) (lf 696403) (lf 696403)) (lf 16712114405) (lf 1135014321366990912))) (node (node (node (lf 110511187370119) (lf 86871619387416) (lf 110511187370119) (lf 110511187370119)) (node (lf 401425) (lf 9372081028500401651824) (lf 401425) (lf 401425)) (node (lf 1728667) (lf 8707628904894762926116) (lf 1728667) (lf 1728667)) (lf 3391763)) (node (node (lf 1224988445433233416) (lf 1080956277062172700) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 104465551409306) (lf 1071979318001647654) (lf 104465551409306) (lf 104465551409306)) (lf 16443547845) (lf 3162467)) (node (node (lf 7969822190145161576584) (lf 7600923336363444011038) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 40136939708425) (lf 6051198665889813790732) (lf 40136939708425) (lf 40136939708425)) (lf 7449960527) (lf 139651063988252)) (node (node (lf 57727112241189) (lf 138552290541646) (lf 57727112241189) (lf 57727112241189)) (node (lf 729171) (lf 765699907515662356) (lf 729171) (lf 729171)) (lf 1144050661371822310) (lf 1144030866671910996)))) (node (node (node (node (lf 1138823) (lf 1008885487810871312) (lf 1138823) (lf 1138823)) (node (lf 101716705222821) (lf 8855337980866691924032) (lf 101716705222821) (lf 101716705222821)) (node (lf 1826967) (lf 882795697656070180) (lf 1826967) (lf 1826967)) (lf 16980599027)) (node (node (lf 13624254603) (lf 139648178307096) (lf 13624254603) (lf 13624254603)) (node (lf 131954281685160) (lf 950363984375562252) (lf 131954281685160) (lf 131954281685160)) (node (lf 778319) (lf 8560081977201117233194) (lf 778319) (lf 778319)) (lf 3162419)) (node (node (lf 3422724115) (lf 927851479636181020) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 1099008065611399276) (lf 1581121) (lf 1581121)) (lf 108807751456828358694338600) (lf 3219847)) (node (node (lf 88521357615247) (lf 138549740404776) (lf 88521357615247) (lf 88521357615247)) (node (lf 12249124504285601153036) (lf 8560027917512914272268) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1657386792662171752) (lf 14227767331))) (node (node (node (lf 13221568645) (lf 139647641436176) (lf 13221568645) (lf 13221568645)) (node (lf 401445) (lf 9371954901322555981888) (lf 401445) (lf 401445)) (node (lf 15101272277) (lf 11409817642) (lf 15101272277) (lf 15101272277)) (lf 139105000063196)) (node (node (lf 9664831626) (lf 1008889885857775640) (lf 9664831626) (lf 9664831626)) (node (lf 16443187349) (lf 950349691261059092) (lf 16443187349) (lf 16443187349)) (node (lf 106994141370981130044981282) (lf 127555160834096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424585)) (node (node (lf 1237015) (lf 1008922871206674460) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 1071944681372106760) (lf 614467) (lf 614467)) (lf 9150666052579047833768) (lf 878307490117713936)) (node (node (lf 123708011454617) (lf 9150593959243499175976) (lf 123708011454617) (lf 123708011454617)) (node (lf 16175079631) (lf 9002803818478277361676) (lf 16175079631) (lf 16175079631)) (lf 2007157) (lf 900827140743299136))) (node (node (node (lf 7305658333200028598407) (lf 9372062961325334003728) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228210727) (lf 8855392031758801862734) (lf 4228210727) (lf 4228210727)) (node (lf 1007643) (lf 1071984265401319528) (lf 1007643) (lf 1007643)) (lf 3326211)) (node (node (lf 113810124955783) (lf 756691601501437980) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622825) (lf 1004396186398179364) (lf 16711622825) (lf 16711622825)) (node (lf 7047258181) (lf 130857722298476) (lf 7047258181) (lf 7047258181)) (lf 3359063)) (node (node (lf 10330573011789929414664) (lf 105563719991326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1026937276495052932) (lf 101164197019656) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135039063399416036) (lf 1144021517937393688)) (node (node (lf 11342749829) (lf 116561655005256) (lf 11342749829) (lf 11342749829)) (node (lf 1990867) (lf 81373390077966) (lf 1990867) (lf 1990867)) (lf 16980549845) (lf 1008916280780783688))) (node (node (node (lf 92919001391241) (lf 92369177608216) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703081) (lf 1004393985495842824) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956932425629850) (lf 8707655926492527198244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424537)) (node (node (lf 88520417992845) (lf 12885426204) (lf 88520417992845) (lf 88520417992845)) (node (lf 137450900242586) (lf 950367285326413872) (lf 137450900242586) (lf 137450900242586)) (lf 16040927463) (lf 3309929)) (node (node (lf 1946378259) (lf 8855337962174994251806) (lf 1946378259) (lf 1946378259)) (node (lf 12101532535098123534344) (lf 81373255860236) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 140203907735787) (lf 878307491057238046)) (node (node (lf 31338833174537) (lf 136353669906516) (lf 31338833174537) (lf 31338833174537)) (node (lf 680007) (lf 10738630676) (lf 680007) (lf 680007)) (lf 13872496543863466164312) (lf 1144037463741677664)))) (node (node (node (node (lf 1335435) (lf 86871082516496) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 1008911876090331200) (lf 128104447385737) (lf 128104447385737)) (node (lf 9076798002143725928598) (lf 11007164452) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816747)) (node (node (lf 7453250302387237781643) (lf 7822284261949826400280) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 168228701880338) (lf 1062965519932293132) (lf 168228701880338) (lf 168228701880338)) (node (lf 1827023) (lf 101166478721066) (lf 1827023) (lf 1827023)) (lf 3375425)) (node (node (lf 46731190509587) (lf 1117002666804314140) (lf 46731190509587) (lf 46731190509587)) (node (lf 1441187619047669808) (lf 16376389748) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 128108608430249) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 9298023796645367906344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12322920488879339946054) (lf 6494001588452941152268) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1657386792527921200) (lf 16107044899))) (node (node (node (lf 11074183301) (lf 8855301925681393827856) (lf 11074183301) (lf 11074183301)) (node (lf 892977) (lf 1135017065582264392) (lf 892977) (lf 892977)) (node (lf 15101272265) (lf 1071953479075741744) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902529118)) (node (node (lf 2080514063) (lf 1143997876692156440) (lf 2080514063) (lf 2080514063)) (node (lf 134152768077972) (lf 14161182740) (lf 134152768077972) (lf 134152768077972)) (node (lf 1876163) (lf 134152230699056) (lf 1876163) (lf 1876163)) (lf 3457357)) (node (node (lf 2080563219) (lf 1144037459110920220) (lf 2080563219) (lf 2080563219)) (node (lf 1613893) (lf 8560027915313891016712) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 1080971122617221136)) (node (node (lf 1008911880453079192) (lf 9372026945722454507560) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15101141137) (lf 101164465455116) (lf 15101141137) (lf 15101141137)) (lf 68727329300565) (lf 954868685058244672))) (node (node (node (lf 22541666230281) (lf 900803493189877784) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449600043) (lf 9298239990318203011150) (lf 7449600043) (lf 7449600043)) (node (lf 1810635) (lf 15839002732) (lf 1810635) (lf 1810635)) (lf 3293449)) (node (node (lf 927828394321764490) (lf 927828389891653660) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 136902151184537) (lf 1062965521542905892) (lf 136902151184537) (lf 136902151184537)) (lf 6778560549) (lf 3318163)) (node (node (lf 101715631349911) (lf 116558836432926) (lf 101715631349911) (lf 101715631349911)) (node (lf 5302181895) (lf 130851011411976) (lf 5302181895) (lf 5302181895)) (lf 138554371817700) (lf 107215269134364)) (node (node (lf 92370185240710) (lf 139651399532616) (lf 92370185240710) (lf 92370185240710)) (node (lf 102762089264516544363790356) (lf 1071944681774759950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523817079) (lf 116561319460940))) (node (node (node (lf 6198790635083801870468) (lf 7822176175558769311768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670225) (lf 950337596096102412) (lf 3288670225) (lf 3288670225)) (node (lf 8389402717) (lf 127554355527716) (lf 8389402717) (lf 8389402717)) (lf 3473693)) (node (node (lf 97317584773263) (lf 14227767324) (lf 97317584773263) (lf 97317584773263)) (node (lf 8389140509) (lf 1098994319367241776) (lf 8389140509) (lf 8389140509)) (lf 16040911015) (lf 3441009)) (node (node (lf 1302683) (lf 9298086841542593069086) (lf 1302683) (lf 1302683)) (node (lf 8560262138234951729288) (lf 792721504743063564) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203773452495) (lf 1134996726899245086)) (node (node (lf 57727649128485) (lf 138553498501216) (lf 57727649128485) (lf 57727649128485)) (node (lf 581655) (lf 93468420816916) (lf 581655) (lf 581655)) (lf 136905641238713) (lf 684626310076760080)))) (node (node (node (node (lf 1089541) (lf 7822176171160722800656) (lf 1089541) (lf 1089541)) (node (lf 128654337392778) (lf 7822347334334842257472) (lf 128654337392778) (lf 128654337392778)) (node (lf 8120901717) (lf 1062940782262845478) (lf 8120901717) (lf 8120901717)) (lf 2072701)) (node (node (lf 15944059559941) (lf 9371810764144247308312) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416606373) (lf 14161117196) (lf 12416606373) (lf 12416606373)) (node (lf 1585320401457348696) (lf 129753781469226) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 10268876947) (lf 123151745384476) (lf 10268876947) (lf 10268876947)) (node (lf 106115288670369) (lf 6272523563778688778248) (lf 106115288670369) (lf 106115288670369)) (lf 136905372803273) (lf 3506559)) (node (node (lf 88521357598865) (lf 7822320299542938452008) (lf 88521357598865) (lf 88521357598865)) (node (lf 100949364644899552838074382) (lf 7231889365801174908940) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175194289) (lf 16644595832))) (node (node (node (lf 1006706695) (lf 1008885487811264528) (lf 1006706695) (lf 1006706695)) (node (lf 7315169293) (lf 8855392028460266979400) (lf 7315169293) (lf 7315169293)) (node (lf 14564270233) (lf 1062950677867495480) (lf 14564270233) (lf 14564270233)) (lf 115457101795695841518534718)) (node (node (lf 2080497671) (lf 8265096191712208519192) (lf 2080497671) (lf 2080497671)) (node (lf 66524816023593) (lf 116010289201200) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 134152767569976) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 10268893319) (lf 92369580261406) (lf 10268893319) (lf 10268893319)) (node (lf 97926681079912863791333380) (lf 8560036922513145774088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15772246187) (lf 13087473688)) (node (node (lf 319523) (lf 113262583201856) (lf 319523) (lf 319523)) (node (lf 123159128375440) (lf 8707908114877520871436) (lf 123159128375440) (lf 123159128375440)) (lf 16980549875) (lf 1080971125838446656))) (node (node (node (lf 79791760605864921497911300) (lf 1080947480969052184) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600015) (lf 9298239993616737894484) (lf 7449600015) (lf 7449600015)) (node (lf 2056415) (lf 6494001601647080685604) (lf 2056415) (lf 2056415)) (lf 3440913)) (node (node (lf 9346855575561) (lf 900812289282998300) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819194011) (lf 14966620196) (lf 12819194011) (lf 12819194011)) (lf 15638241445) (lf 3473761)) (node (node (lf 6789122479188201341064) (lf 138549069316126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13893165191) (lf 6493893502061884063756) (lf 13893165191) (lf 13893165191)) (lf 8523751535) (lf 116561319460892)) (node (node (lf 1384489) (lf 16912449612) (lf 1384489) (lf 1384489)) (node (lf 8117540287063797563540) (lf 107761669537806) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114800375) (lf 139651063988300))) (node (node (node (lf 7379454317793767399558) (lf 109961363914776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583703057) (lf 122606285062156) (lf 7583703057) (lf 7583703057)) (node (lf 6241820701) (lf 6789194543922755797030) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 97317584773261) (lf 16912449564) (lf 97317584773261) (lf 97317584773261)) (node (lf 8523358271) (lf 14966784056) (lf 8523358271) (lf 8523358271)) (lf 1908841) (lf 3277173)) (node (node (lf 1946329101) (lf 9150666011339979096094) (lf 1946329101) (lf 1946329101)) (node (lf 5167996939) (lf 1062937482385784844) (lf 5167996939) (lf 5167996939)) (lf 1144046262788374734) (lf 1080971124227833896)) (node (node (lf 31339370061833) (lf 139654083887216) (lf 31339370061833) (lf 31339370061833)) (node (lf 1827033) (lf 9002893894868871446548) (lf 1827033) (lf 1827033)) (lf 9187586568371679461560) (lf 7822104113566684741648))))) (node (node (node (node (node (lf 1204357) (lf 864770297587531792) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 7600959383852160712768) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728663) (lf 765702107344224292) (lf 1728663) (lf 1728663)) (lf 8523833459)) (node (node (lf 9597722763) (lf 131951596797976) (lf 9597722763) (lf 9597722763)) (node (lf 132503030800529) (lf 950356287794053132) (lf 132503030800529) (lf 132503030800529)) (node (lf 16980386013) (lf 129753513033766) (lf 16980386013) (lf 16980386013)) (lf 3162407)) (node (node (lf 11879456905) (lf 1008911876090232860) (lf 11879456905) (lf 11879456905)) (node (lf 140200686117023) (lf 1062977069569114216) (lf 140200686117023) (lf 140200686117023)) (lf 66527500509225) (lf 3473785)) (node (node (lf 10551960982613777399822) (lf 123156577386536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12249124504285601153092) (lf 6272631652368769122316) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 62129856946225) (lf 13423370312))) (node (node (node (lf 9463472261) (lf 131951059927056) (lf 9463472261) (lf 9463472261)) (node (lf 352269) (lf 9298113881832055013440) (lf 352269) (lf 352269)) (node (lf 8120901705) (lf 1044928582776586282) (lf 8120901705) (lf 8120901705)) (lf 1139548161054703836)) (node (node (lf 79174300680324) (lf 9150485864056349065240) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443138197) (lf 1004407180038225934) (lf 16443138197) (lf 16443138197)) (node (lf 15101304993) (lf 101166881374256) (lf 15101304993) (lf 15101304993)) (lf 3342661)) (node (node (lf 14295441557) (lf 954876376337989660) (lf 14295441557) (lf 14295441557)) (node (lf 869299194036617376) (lf 81372987424776) (lf 869299194036617376) (lf 869299194036617376)) (lf 9150666052579048063144) (lf 9664225296)) (node (node (lf 123708011454623) (lf 1134999473396219944) (lf 123708011454623) (lf 123708011454623)) (node (lf 15101190345) (lf 7231916387398939181068) (lf 15101190345) (lf 15101190345)) (lf 1085498367919587504) (lf 17046683715))) (node (node (node (lf 11208351879) (lf 9298086833846011674640) (lf 11208351879) (lf 11208351879)) (node (lf 4228259855) (lf 1135039055815114828) (lf 4228259855) (lf 4228259855)) (node (lf 1007699) (lf 1098986071956291652) (lf 1007699) (lf 1007699)) (lf 9408965512754617893054)) (node (node (lf 113809185431687) (lf 9298239960631389061144) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953526425) (lf 1728672) (lf 12953526425) (lf 12953526425)) (node (lf 1990851) (lf 130855037943876) (lf 1990851) (lf 1990851)) (lf 3424597)) (node (node (lf 31337759301641) (lf 8855193846986918133790) (lf 31337759301641) (lf 31337759301641)) (node (lf 954873085387358340) (lf 8560081958509419560968) (lf 954873085387358340) (lf 954873085387358340)) (lf 8389501005) (lf 1008913529116033048)) (node (node (lf 1466531) (lf 138551351017536) (lf 1466531) (lf 1466531)) (node (lf 679955) (lf 130851279847436) (lf 679955) (lf 679955)) (lf 16712114389) (lf 1144021520621748288))) (node (node (node (lf 110512261111943) (lf 7379409281792660979736) (lf 110512261111943) (lf 110512261111943)) (node (lf 925745) (lf 950336496316022792) (lf 925745) (lf 925745)) (node (lf 2056395) (lf 93469494558756) (lf 2056395) (lf 2056395)) (lf 3178773)) (node (node (lf 1225005488064806924) (lf 1116985074618007580) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 137451705614506) (lf 1004399485335765034) (lf 137451705614506) (lf 137451705614506)) (lf 16443547813) (lf 3195235)) (node (node (lf 7969822190145161560200) (lf 7822284265248361283614) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729259970569) (lf 6493920523659648335884) (lf 57729259970569) (lf 57729259970569)) (lf 8523735143) (lf 10603487262)) (node (node (lf 31339370061863) (lf 139651802185806) (lf 31339370061863) (lf 31339370061863)) (node (lf 729159) (lf 882793497827508244) (lf 729159) (lf 729159)) (lf 2039929) (lf 1080987068958376032)))) (node (node (node (node (lf 1204359) (lf 1116971880478375952) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 9371846814931498893376) (lf 97318121808009) (lf 97318121808009)) (node (lf 2023623) (lf 1044925284241702948) (lf 2023623) (lf 2023623)) (lf 16980599019)) (node (node (lf 11476787339) (lf 7379562404179991855128) (lf 11476787339) (lf 11476787339)) (node (lf 131953274978448) (lf 1004407179904008204) (lf 131953274978448) (lf 131953274978448)) (node (lf 1040479) (lf 8707655929791062081578) (lf 1040479) (lf 1040479)) (lf 3178809)) (node (node (lf 82814444134824463330082835) (lf 954873077803057180) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362592313) (lf 15839420524) (lf 4362592313) (lf 4362592313)) (lf 136905372803303) (lf 3391869)) (node (node (lf 105014166282395) (lf 139649252048936) (lf 105014166282395) (lf 105014166282395)) (node (lf 12249124504285601103884) (lf 8707601870102859120652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 13577312605488510992432) (lf 14227767363))) (node (node (node (lf 10000375941) (lf 7379562399781945344016) (lf 10000375941) (lf 10000375941)) (node (lf 3288637453) (lf 9372026958916594040896) (lf 3288637453) (lf 3288637453)) (node (lf 14564368585) (lf 882802294725836848) (lf 14564368585) (lf 14564368585)) (lf 1139548161054703836)) (node (node (lf 9463480452) (lf 1080947480969445400) (lf 9463480452) (lf 9463480452)) (node (lf 16443023509) (lf 950356288330924052) (lf 16443023509) (lf 16443023509)) (node (lf 1892581) (lf 9003074054247129382960) (lf 1892581) (lf 1892581)) (lf 3457353)) (node (node (lf 1677910035) (lf 1135023662652096540) (lf 1677910035) (lf 1677910035)) (node (lf 1614019) (lf 10738532360) (lf 1614019) (lf 1614019)) (lf 9150666052578913616040) (lf 900827137522073616)) (node (node (lf 123708011454609) (lf 9298167911833444024360) (lf 123708011454609) (lf 123708011454609)) (node (lf 15101190289) (lf 96766418878476) (lf 15101190289) (lf 15101190289)) (lf 66528306159701) (lf 105564055633984))) (node (node (node (lf 1122313) (lf 756688302966538264) (lf 1122313) (lf 1122313)) (node (lf 2886000655) (lf 9298113889528636407886) (lf 2886000655) (lf 2886000655)) (node (lf 104576584825608356753915930) (lf 15570567272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3514795)) (node (node (lf 711647915559436422) (lf 10603446300) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16711622809) (lf 950356289404665892) (lf 16711622809) (lf 16711622809)) (node (lf 7852630117) (lf 134156257230956) (lf 7852630117) (lf 7852630117)) (lf 3424599)) (node (node (lf 10330573028832560988180) (lf 109961766567966) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630279) (lf 107761266884616) (lf 1630279) (lf 1630279)) (lf 1135039063399416036) (lf 107212987154460)) (node (node (lf 15369314469) (lf 131954818023496) (lf 15369314469) (lf 15369314469)) (node (lf 1728659) (lf 747685508603494414) (lf 1728659) (lf 1728659)) (lf 16443547861) (lf 1080973874818842696))) (node (node (node (lf 110511187435657) (lf 7084306412609045069848) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362477585) (lf 950356287525617672) (lf 4362477585) (lf 4362477585)) (node (lf 1810525) (lf 9002803831672416895012) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 97316511015053) (lf 13422362652) (lf 97316511015053) (lf 97316511015053)) (node (lf 1126004372394033306) (lf 1062965522348212272) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 16577798375) (lf 3342697)) (node (node (lf 1946378251) (lf 9150485867354883948574) (lf 1946378251) (lf 1946378251)) (node (lf 12101532535098123517960) (lf 738678309214519308) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 140203907735783) (lf 900827138461597726)) (node (node (lf 57728185999399) (lf 138552693194836) (lf 57728185999399) (lf 57728185999399)) (node (lf 974931) (lf 6493992585651732906004) (lf 974931) (lf 974931)) (lf 13872496543863466033208) (lf 1135039060579942512)))) (node (node (node (node (lf 1597579) (lf 9150296708473952649232) (lf 1597579) (lf 1597579)) (node (lf 128104984289417) (lf 1080969471202000960) (lf 128104984289417) (lf 128104984289417)) (node (lf 1777753) (lf 792724804620124198) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 1155085) (lf 8265006119719660945432) (lf 1155085) (lf 1155085)) (node (lf 168232929878050) (lf 1062972117002059788) (lf 168232929878050) (lf 168232929878050)) (node (lf 2089183) (lf 104465013653546) (lf 2089183) (lf 2089183)) (lf 3440961)) (node (node (lf 46731190542357) (lf 1144024264971190300) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691389105) (lf 720652915320127496) (lf 106115691389105) (lf 106115691389105)) (lf 136905372803301) (lf 3408255)) (node (node (lf 8191210140627843104910) (lf 9371810772940340330536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12322848423038629232654) (lf 8781397853597086302220) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 132507192107241) (lf 16107462768))) (node (node (node (lf 13221666949) (lf 9150449830861283524624) (lf 13221666949) (lf 13221666949)) (node (lf 7315267597) (lf 8855365006862502707272) (lf 7315267597) (lf 7315267597)) (node (lf 16711950553) (lf 11812470832) (lf 16711950553) (lf 16711950553)) (lf 14093884496544902398014)) (node (node (lf 43432789811215) (lf 7822347312344609701912) (lf 43432789811215) (lf 43432789811215)) (node (lf 134152767963284) (lf 116009483894820) (lf 134152767963284) (lf 134152767963284)) (node (lf 1876131) (lf 107764488110136) (lf 1876131) (lf 1876131)) (lf 3359055)) (node (node (lf 2080563207) (lf 1117024657037197340) (lf 2080563207) (lf 2080563207)) (node (lf 46734412161093) (lf 90169080578056) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059) (lf 1135014318145765392)) (node (node (lf 1008911880453079184) (lf 9298275998224501112872) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16174882961) (lf 104463000387596) (lf 16174882961) (lf 16174882961)) (lf 13724936103172250566740) (lf 954870336271843392))) (node (node (node (lf 40133852274697) (lf 83567984214040) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228177935) (lf 9372026966613175435342) (lf 4228177935) (lf 4228177935)) (node (lf 2056413) (lf 1099009161700474990) (lf 2056413) (lf 2056413)) (lf 3326217)) (node (node (lf 927828394321764486) (lf 954849988058529820) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 136901614182553) (lf 1062972118612672548) (lf 136901614182553) (lf 136901614182553)) (lf 15906709733) (lf 3375457)) (node (node (lf 88520954912905) (lf 123155906297886) (lf 88520954912905) (lf 88520954912905)) (node (lf 13893181639) (lf 134149546344456) (lf 13893181639) (lf 13893181639)) (lf 138554573168868) (lf 109964249595932)) (node (node (lf 126455112851618) (lf 14227767372) (lf 126455112851618) (lf 126455112851618)) (node (lf 102762974726248130400632852) (lf 1098966279539032078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800691) (lf 123158389325900))) (node (node (node (lf 7379382255801213173892) (lf 8855193843688383250456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703081) (lf 1004380791624548364) (lf 7583703081) (lf 7583703081)) (node (lf 6510321693) (lf 129753378816036) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 11879456911) (lf 15033171996) (lf 11879456911) (lf 11879456911)) (node (lf 1024029) (lf 14161412144) (lf 1024029) (lf 1024029)) (lf 16577781927) (lf 3457393)) (node (node (lf 1269907) (lf 8855392005370522796062) (lf 1269907) (lf 1269907)) (node (lf 1663051) (lf 828750301762093068) (lf 1663051) (lf 1663051)) (lf 9372026984762366017742) (lf 1135014319085289502)) (node (node (lf 31338833158153) (lf 139653010145376) (lf 31338833158153) (lf 31338833158153)) (node (lf 974871) (lf 8707655917696434176020) (lf 974871) (lf 974871)) (lf 1121531563521933528) (lf 83572547584016)))) (node (node (node (node (lf 872488965) (lf 105562780467216) (lf 872488965) (lf 872488965)) (node (lf 3288686629) (lf 9150512907644345892928) (lf 3288686629) (lf 3288686629)) (node (lf 5973385241) (lf 1071947981517602854) (lf 5973385241) (lf 5973385241)) (lf 8389566573)) (node (node (lf 1946296333) (lf 900803493458673688) (lf 1946296333) (lf 1946296333)) (node (lf 12416606357) (lf 14966423564) (lf 12416606357) (lf 12416606357)) (node (lf 1585320401457348696) (lf 130853293113386) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178821)) (node (node (lf 117108257235091) (lf 131948912148508) (lf 117108257235091) (lf 117108257235091)) (node (lf 869299194036617376) (lf 6493884492663606050824) (lf 869299194036617376) (lf 869299194036617376)) (lf 136905372803241) (lf 3539327)) (node (node (lf 106113677910169) (lf 8855337967672552390696) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893197967) (lf 8560054939110678544396) (lf 13893197967) (lf 13893197967)) (lf 16175177961) (lf 16912449571))) (node (node (node (lf 2617319431) (lf 1116971880478769168) (lf 2617319431) (lf 2617319431)) (node (lf 892941) (lf 9150539933640156676168) (lf 892941) (lf 892941)) (node (lf 16711884953) (lf 12349341752) (lf 16711884953) (lf 16711884953)) (lf 1148555360443678942)) (node (node (lf 5301854223) (lf 8855392002071987912728) (lf 5301854223) (lf 5301854223)) (node (lf 66524816023577) (lf 122607358967856) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 134153170223166) (lf 1892515) (lf 1892515)) (lf 3490127)) (node (node (lf 10671546515) (lf 7084306415907579953182) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115941660810297348) (lf 91268592222216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613) (lf 878307490654584856)) (node (node (lf 417827) (lf 116561118134336) (lf 417827) (lf 417827)) (node (lf 131955221397648) (lf 127552744914956) (lf 131955221397648) (lf 131955221397648)) (lf 139104933028069) (lf 1116998271643877440))) (node (node (node (lf 79791760605869319544422404) (lf 1116976278524887064) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1450033) (lf 9372026969911710318676) (lf 1450033) (lf 1450033)) (node (lf 1826971) (lf 8560036937906308562980) (lf 1826971) (lf 1826971)) (lf 3457297)) (node (node (lf 26939175854093) (lf 92364077334556) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845889707) (lf 950356289538883622) (lf 16845889707) (lf 16845889707)) (lf 16443613413) (lf 3490145)) (node (node (lf 7969714099905612644488) (lf 139648580960286) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8486430125394151096454) (lf 8781289767206029213708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584211023) (lf 123158389325852)) (node (node (lf 26940786663461) (lf 17046683724) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834406036) (lf 130851414065166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130791) (lf 1008922877850550356))) (node (node (node (lf 7379454317793767399556) (lf 10201169944) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 62126769446953) (lf 950349690724188172) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389369933) (lf 8560081975002093977638) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 10805715085) (lf 17046683676) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956063) (lf 14966833214) (lf 69823350956063) (lf 69823350956063)) (lf 66528037642343) (lf 3375481)) (node (node (lf 10478164980977407000588) (lf 9372062969021915398174) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302214667) (lf 1071944681640542220) (lf 5302214667) (lf 5302214667)) (lf 1144046262788341966) (lf 12885426211)) (node (node (lf 57728186064937) (lf 138555109113976) (lf 57728186064937) (lf 57728186064937)) (node (lf 2023641) (lf 107762072190996) (lf 2023641) (lf 2023641)) (lf 1121531562716496056) (lf 9297843639466133225488))))))
set_option maxRecDepth 524288 in
private def p21617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6461f4ddb892204c40c24dd98a0e17ca307c60f0c1a13226ebc7050d59052e6b7814a9bab13242dc85db0bed1a762a58dd48cef1a7433b4dd58a92132238ac13b033a01bc0af47138e2a123c38986369a73124c69847098e1217ca173cd3907d60fa41734d898b860b3c2fc4d3d88663622354c6b70d510f561e283d49a5b11f408b8d3c8d2f1244696467989220c5434a86970e2a1c1433c8703030a374e1fb85f29ba3140c6564db3890236ca37ac7050de935ee2188d7a9b9f170c2fd4dcd83820aca6e5c5dd0bf5372619b83689b7b0acc6de82b48c97000436a864a9aef11dc0b584911aed36262e68d888aaf07142ab43df879212241ef4dc784062cda6e2c3c502260f5a6dec03503a105665fc8159194d1c1e2f9855b1b7a1c1a6e1c52d189d198e34e86628d6f1c5435b4dc1804e029a6dfc48f0baa36fa689c1c51a25054e30885c30c55052e0a983eb029536fe2ae85930c76351c3794d7b879235ea6dec5930def1be437b4d2f880234ba6ddc5df0a1e17da6a6c48b1a991a361e484890b9a1a326dcc2cf0b8618a46dc85fa9af717046bd4d95883e36526c4c3c9091236226dbc13b093206740c9816502c203046db457f98fe080c2bf4db98a9615246b44db7823a01826a6cd4d1b1d33b61e48d8885cf123c173466d829a1204050866d19da05fa6d6c3c5022e36b2090c1290242006a6dac4890c5d36ce050817e9b1b122c23a86051b1936c623e8117026234f26c1cd830bd90b9e17381849b37125c6cd4daf88ae11641744dad8b620f5a696c1851a5a0c526d3c4931b4d36ae2808541189536a61d180d49b4f10e42554da580de33d26d1ccf10e01018603480610035368614483288dff351c37f46cd8e2a1b341fc4d9f8bc2178c2644d4d9a9a0c521efc43307bd1a6e34e869a9b3b1c6c35ec6f90d79366e30586409b33015c0a84d978b9a12243154d95822e053a6c9c0a11705364616383289b1f108c23b84a09b1b18dc6a484a09b1712641848ce09b13049c1ef4d87884e14042f94d41891e0c046a04d85879a11b26c1c3f306d936062008d7d893235f224fc421093d35fe20584131afb0c0c6704d7b89120f7a6abc47709391b7e34a86990e2a1b8433c86df1aae06126bcc55d0b25347e1e48d1e9aef127409886e3030a1a0e34e86829aeb11ac3154d7388ee109424e8d71829e35be36d8d6d8e0a19b26b5c541199d35a62ef85db0991359e2438d658c2218aa6b1c6950d321c5437086790dbe061422284a09aa3125c183819508d6190230acd510cf1184e30a86130991358600980ae8c8f125c30b83090c8d357e1e483de9abb122c36b84a287b70f241ed46698dc21b7a03fc669029d01f603e800300fd356e243862a9ab3124405a81889aaf0fac25045bb8b7617142644d5584e20c526a9c56d0ade132269cc48f1a71354638a86d69a73128436b87150cf21c4c69c4d438926350a6a7c1730182064a69ec41f078a34f26a6c6df0dc21a626a5c43b0a3a17fa6a4c6d71a8f1c543894d4581ba05fa6a1c431090a12aa6a0c55d0c7134ce2498d328e1f1c443874d3f8142015c58b46c586de1aae36287110d551b1e38286c69a7b0f5c0a78d3b8d8a1c443354d39830a0fdc31b4d378c2e177469ac497060a1902699c4371a6116fe276863e8b7316e42df84c88d031b8434046718e2219c2698c487095534be20985fa8e131b7c37087089a5b19e438a86949a5709c461b4d2986a20daa343c08b0aad13e602e86870e16194227bc4f909ee1052693c5390af1349601780ae8d0b18c43424d2389ae149a058c0ef014d02b605680050161082e2d084d709e2082c2934d2189da15e268fc48507bd347621d85230bf9346e047821c8d4b1b543524d1986b2006a19fc32b07a20cfa300c42f08290f6601b83d88bf317e41ff86008dfb05e40bb801a8c93192400046f189c6153a346c42f07bd199e33386318e161a32314c62908ae18c21a6c32f06991a8e35186f10df9345e2a68d158a6614d42364d07840a070468a81d1095e12c46834d15800600140ec84b90439344e29b821c9a23043414a4d0f865e00e427483489a1b18ac2a74d0b865e00e4274834a9a1314dc2a84d0783b2003410e4d05838200e427481d08aaf14e410e45538aa612c42ab4d038cb22cd638a867881af138431340d581aa003406b486d857a0afc436497d858221ea4b6c09308d925262ea85f3128f0c5438187050d2d14be297894112de140c4b646af8df21aba297c52f129214044a3452f8a0a141c4be452d8a5e12bc29641df83d6077c59a4d01892610dc2554cff8116029a547c5390af52a365468a8f082914ee29d821c8b53105423685a9099218542f24cfd85da33ee30d86190991338e671819b19f305cc00d43d9865e0f64272834c99ef10f40b14cf5887a0592679c6d919e31c443624cef88fa0f540bf86c719db1c143394ceb88ee05fc24f8ce98ce21c4436c46bf86f20e22327c64f0d7d339e165812702c50fc61fb83f10c6d339630b86428aff2ce45a281ef168d15f62bf84b90af919a633c87150cd10b9e31b81678d021b8438e415d82ce10040ae42e585ce11ac1724ce3827e05c40cd4ce182ea065266fc40f07fe01cc1ba4cdd8916106423884a099b711cc1c44cd988e6335e245849d884a127266ac089011a11b2669c02f0151) (ReplayFast.packedGroup 6 0x8e45cd4ed39da62e241138c629da708841198b8680ff04c403f8dda9c8b015c7224ed1888612826a4c63b1a921282767c47107ad3a8e359838c89b313647514ecd844a08b46484eb79d6e12826b8cd7119b12c56588861f16293b2e19b83d48dff181437f86369d9317544464ec785d214ec1724ec5800a0872761c43509553b061b38c489d7f01f45914ebd8c82190c2f08de31aa63aee2e586289d73028419b8bba9d6f1c4c36b4eb586060c82759c1170ddd3ac62d885ee9d5f1754756c3011bd5351600280769a7704c40b5841f022e11f469d83d70d861b2c59a86771a8a060a6f8c5ad1be13aae20d83869d53028404c8001867a1a9c0004d7984e635e2753c08f00353a962e185f89d47135c3144ea185060c82378c5370de13a7e302830105cd3a7671b83989d37170c1908e999d2a18a274bc08b04393a562d085f89d270ccc2364e9189ce1742747c28506413a3605f81829d1719a466e4d5986023562744c53d01260872743c5d50bdd3a1628a851b09911b3e29884c88d4b1b3c352833c9d07185c1744e55816e39540e54e8188960e324bec60512f939fe05b80e497f302dc0c1457599560f445fc45738aea15cc2644e7d89c20d2273dc501084e1754247837906a2156c1ca86bb0d7a39ac38d84470c6939e60b581849cef02dc3324e0987a638241c74e7588f21afc70483d29c5b1aec38c8e2c9cd71b446eb864d0be60db409682b91cd539ce16581649cb339640c14e71816a061a737c12707b933a667484a09cdb19a42504e6b809e0592734c4490719378e2a58de29ccf00cc1a3416188260582732c3511a21398e2388419066e381a063c0c70035360e02c85071b053986036815c9cbf182c2ee863e8a33146426444e989d20d3272ec41302c9396e35e86dc9cb30fd41cb4e579be20e3272ac44b0305394e1ab83c09ca314c42a8470b885a1c2a727c67102fd39360508e2e8a3f147c2fc46c5866e11e436283d49c97156431a4e4980660d22713ce270e35391e1ca8d9d0c69391609880b7029a12766b6849c9c87104c0ca4e418a3e0b342fc4d3b9a760f5a71fc0b901c938f630886269c6318142ea8e309c770c2471cc6170c8138de35e867e9c6b18442364dc58b5a3712719c6050c6938c62ad86349c5f120433886b302fe112c1c44e2d872a38ae22486349c53113431b4e278d7a072a712c6051c47175431a44bb89761742710c08f0aad127633e86bb0939387e2ea86369c3b17546c6466586a20e5a284c5090cca1baa70dc02d068d386604380ae9c2f1a040c44e15860235da709c13102d6060a708c1750335383e23885b119e7337467983d29c1b11dc250816b1c171b5c59a8182870f0cdc1ea83871c131ad43644e0787aa33c4702c6d90941368e23c83371b460f52701c3950b1a193e32786fa9c0304fc00d4dff8baa37f630286369bf705d40c94cef8876148c67783749bf317341f14df789ca0d226fac44b072d37ce23885b10d57128467983d686d71aac1b54df18a7e18a26f7c60b0c851c4624081171b2a0cdc3884ded8c961b3a6f5cddb0d021c746e9c55d0c750fe62f483f89b1f16141ca4d739ada1b442158dd31b2934ee69d814c9ac7358c2f64d6f8a020dba6b1c3f306d134c6305863e9a230de41ca4cef881e17f2675c6b70729339e1ed8d5f02520d22671c5230bf125f62ae86348e2334ec1ea470d8ab60e52385c48509551c166b78d568e0700a401683dc8df30e1c1ca86b70d611276246849c8ddf122c6b946e98916358a36fc48b0dbd1b9e24c8ce28dcb0f1467746e1891633aa36ac48b1b1d1b4e15e897c83bf07a40ef41bf837e344231ec43319cd061e2488186894b122c2524297837e0a5a14ac1bf05290cf6195833c872f12341cb43d7878a0f5a1e9c3c507a5128e24584a28c6f123c31b418b8922062a0c1c4910305062624881888c73123c31c4635891e18d21cec48f0c790e6e246839c873312341cd4395891a0e520e5c48d073106ee0dd81ca8cc31b8433046658e1a1992350c70d0d411ad637c86b48cbf1be432f464d8e0a1932368c7050e05113e388844e821f1c4408746b38e221aca349c6930ddd1a9e34986a68cab1b5432a44ad8e1612b2324c70b0c9112b637284ac8d9f1ba425646658dce12b2227c6d3089d0fe636883f88c9b1b3c1fc410f8cca043a000c64d0001074e27581bd837a074a24fc48b093d061624881848c77123c31d45bf892e16fa38ac43d0e29346e24b8d3099cb071468d4687838a1a1a29dc1c50a7516ae24b8ce4868b0cbc1a2434b865e0d2a0edc3cd0b5504461e7811083a307040e841c38386076a255c493095507660e181d883af070c0eb41d5838607521f1c3c907c50f761e483dc87c30f241f0438386660e0a1a3c32f068d0d26197834886bf0cc41af421d838a08721d2c495074918fe24b863e8c87125c3214199893206620c9c4990325338624c8ce0832b12640ca41978932065a320c4970c81191624b86449bd304e40af4de7887614742fe419b8932066a24ec18308960e5a0a8c425091605446b7849c9bcb10ec28e85f68dff1bfc2f745bf8bc616fa6f1c5491b3d353e24c8d4e8deb0f4457a42818502164a356c6f50d59368e35583689aaf122c6ab45f19b4617c26f0c0c1018a006a6d6c42b090636b26efc13b1b15128624584a09bbb)) (q (ReplayFast.packedGroup 6 0xa347bb810301fa2a0422f845d08a20ba47bd8f6505460a9c1898537043a00340e1821b09ae34320e1c45d08a2070c2578d0c927f3ddc07e831115020a1c49f8a6b1a0e0c4c29b821d001a075249fc495092e126407a8287132624fc4cb80bf06022a9a535ca8108be11740ee828b01fa040c53582e9053a0a8c7b24a6b862616845354a81892e1264564831b0615103605a80b912e90c4e7a98a8104762a5a077c495093203ba188cac9062210341894acb843a0bb2538c1c7038a0bb2536c08b1a250c46186849306220b2c24c8f7494d729b45658ad303e229aa536cae114da07945384ae183c607ec57043119e560c44186828b01fa2b227b5c4b904393cae1318af8801300240574ab980623caa555c4b103a12a3626e8a8980620742188ca8906220c4a544cac9081b0c347bb8f6b01ea2aaa188cf6b15563e247b7831114fa08e455c4311861a3ddc07a840d06223e54544440d8812102c20683fd1f2a2a327c4cf6f08be11747c44f9981ea03527cbcf95151208b45404f95847208cc5684f87801a08727b5c30d1ed63e1a7c9c23915b93e1e57f830d1f0d3e461518f7095fb2bf457c4f8d892612647c681b69c0b109c702421589ba08527b2c493081a12641fe8f64842b08547c7c02b03a13d4e11c8f529f1b01b40da4f8b897215427a9c23f15ad2c2e1bc86051ea52bf657e81ff161525864b3833712c12996532856b14a93e2614e82e883b70a6c0ed44f189e2075a023c04703a93e1e24c8f8705fa0c044a64f87892e12644af8495092e0bec05f8a208d0b1a140df4043808607627c2c04303a93e0e27881d89f0300f402e4f7f817202d44a24f7d8592373a7bdc49309323de616581b494131084504431395fa0c4c57c4f77892612640db4f7188be117424b84991ee13dd60da8ac89ee718141734f7186160ba2542c03f037913d627a8a849edf125c24c830d06153db624a84970af93dae24b849906153da624a84970b3615f2077c0ef01a913d624a84970a7213d27b3c16b08ee05fa7b2c16303693d8e17c82ea89eb13d42c04f61887e17fa7afc53719c93d762b586389eb714c42a64f59886212242e083da9c13106c7044f57884212927aac3e707ea128430a81849ea7156c26d863507d20fcc2508e5b0729136e38d871d0d7a19a41ca83e709410dce2198069024a057a016c02d09b60dcc1a44f4f8a6e3d2e27185509e7300c405740d79e723bfc06b860b0c5a130c00b8f489e733bfc06b800b0986005c25a860b0c861544057859b1e5208740e88ed29e6f166c2a846cb854a0b9233bc42b08fa045c1eb86cb0cee05fc78ec09f0e51367e2118d9f09493c1e37b86dc9b3f3c1c36e4b3989120d32272c4e109ca18a2599c9130a062372598c8e50a0223720facb3303ea07ac1008b3096672ccc0fd81e51671035e3058d9f0962190c6cd85e301ae0c841628f1d064a104c2e5862b0c5211642438de30af60b1c79c8f370d0e31767a58f4e966731745994f51847207945ca4f4f98e208e45d74f4d98de08e45d64f4b845a08cc5c94f3983663ce40cd80cb04393c7615586290a623c725c6cf4b175208b45c64f4b847208cc6354f49843a3be206bcd9f1b363aec6f180d719bf040405640d78c163aec26f84b109b2366c1ff80d709c6138466f8f479e8a319c11c8ba29e8b089c1128b9299bf182c31584871b360874002801301163cfc14783c3058a337c7a1c12b056d3cfe0848b83047230526cfcd9b0c16190c79f8d9e9e833d04113823918c93d065d08225171d3cfe29885391df218b279ecef90c553cee27186289e7302b41478ed29e6f0c9407f8ed29e6b0014009812a801f000c007812a9d430b147504f33802e002c0574f319b5e18b2797c7e90a021f32796c15700e93c762718f1d03a13cae27181d09e530a1416283209e4f198c3714f25814203aa791c1ad1a712dce5b9822516dd3c8640280a311e1334e052809f1041172666a8cd281af12242e480d707b53c7e5c18c55045630b262ec1f118b91c2621185030e12128278ec0090016367a78dc42309413c66244854b0b92189a78bc1cb0882128278ac47309413c4e06680cb00353c4601a803907b93c3e25e84c30af53c36258857a9e17068c6be4f0981fe2eba783c6f70b213c1675186d89e070b94174817904393c0623a84a09dff071c0e282e49c9f19ec05084811c9d053e215814e9dfb11241ca4efb82ea06ca77cc45708b20baa60fc243183d3b96017803307b937867728de119f33b940cc8197028233e277bc08701a539a631080a31cd13bd630f838c9a6b185c69a4ef383463b9a702c33708e21afc3598e049de30c0c0ba82e89ddf05d40cb4eed880210441ba4eeb8db6355a774c1311d653b9e18183248ac318242b086349dcb05c409f81948d5711c43554ea98606065a6f8c41908fa028425086e10db2112c3598cf1071a37c41eb409d813a3aa2771c37903952da6050833716d13b8630882e89dbf156c31d4e01816a09cc0734d8f82823802386c37906a21c321c3c3791b1e0e1a721c41d084e2282528c55f14a1354672184ab07fe10046a84e4388b2115c1838e43060e190276ec5590c7d17c620e85f107ad3b6e0b58dda9db30cdc6244ed78982154274ec0bf03173a740c54e0988f20cdc7044e4586a2391276ac40109553b4e769822d044a) (q (ReplayFast.packedGroup 6 0x17346da491185f63552333cfc90cce28ec4518911057e05ac08b82fb00fd28ee43e8cdd0db635b409882bf1b2a23ba333cfb70cce2b9451d46679f8e2284333890e9f93108c21588a29f8f2b947db4fc5809e044c0ae4fc382fa2e0a2f9c2b90be53f0618081869f7f00bc0954fbd8d821a0c0c14fbb8d6e390a7dbcfa9138e0bdc7db4fb98602283a7dbcfa911d93ed60a48bec9d631074758411182ee04427d4c2f305e223f27c9c03101162aac10e4f11825a3ea2772cf93030d199e17d8d76852b0ec4479411b874e278a086c10d052a199c08d4341859630fa01dc3410e063b94788803a9f67108c78049a59f6628c428389a49f67140c28089989f630afc03f4faf888a12827d6c2fb04e21a5a332c0bf0cc93eae17d81869f530bec0c24fa784d21c4a383c37904fe1c1a380c479066e14043804fa587ea0612380c4270e013e860598fa08b97172c2de84c89ac709ec59949478a8a2df2380c3d30d9233c435787011ac517be4a385ee8a7b14f41c14fa384de039a310c5b10c4139de1bc8e769f43097c0854d1f885a347a7cfc3f31a2134661988d189f3b0bec13183148c9f09cc3274f9b885a3b946fb4e078602381a7cac0a30a8a0e327c9cd0301cd0fb61f6844e9f230c046ff4e07966a351c7034e43817e390a1acc4af06b13e3625e84c70bca348a7c4c4b5097a1492554c4bd0662130c1998aa88ffb21d402c87fc89d300e4274434589ca0d127bdc4b10972149a7bcc4df1a1113de2a28594896f12dc2628550809707540eb804b09ed37de2168d1f1bee11427bbc3011b453b5e2598ed69eeb08b463b438f8a8a31521c5c38b08820e3a74dc3051d3612aa7b9c8830582261230dcf7309c211b430d854c9ee7138429a854c86b312e42a6406786b2019c1ba46218c0a1882454c8c3066e22a25f4cbe918793dc625884c10ba12fa65f4814916550d5e1ab83a49edf3dbc7b146218c4237fa1fec3fd08d93dbe25984c10a993da620e84271475031e1bc856b09b618ea061c0c3018d3d9614483269ec7137c2e84f53992208b46334601892a0d5c3004f39860a16aa797c2f906493cb618283229e5702d4791c26501cd3c16162831e9e07151c051838c9dbb0c141904ed58baa27f2765c7970f36006a729ce5306e93a6e1ff8e3899e70cdc6794e69874a0d5c1e1496d892e185c4b682ea8e1f1c3c359847f0a8e39a2737c44d030d39ae2808e6a8c9f157c721864f0b21390e2af8ee29c6f000c00280ce9293174c76e471385fe1c4c1f589489c1f38dc1cb47138baa0bfc18a86970d2a11343894e079c3e11346ed4de998da08946474d2386620f2c20a4b338a8a1642598cb330a0e2cc265ec433023e37a265bcd2309ae3e2a088c29902212eb65d683d116cd04e625884b90a55044609c811082c30ffc0b04bfb997a2fec1e88cb69be70f1423c844e8eb71d6c3ae801a9b971d4c3a8801a99d7160c2808b328e0f156c383859307ce33ac37947078baa1c1a6d1c5d50ab618ec6ce8ee29aa70b2c73047698ed21dac00d47758eea1ddc00d4199832e066422c8ed49aa31504280837906a2380a686c4791d9531fe281850110e11b1620d86c498d7106c6d14c5f80523cb258ac2c91d350f1e20c8e0e821f0f1c0874adb892e2b6a588c08b1e712bfe2158e4295fb10dc6e54af9883211c470346138276184a228c42d08a12bc621c8f2295cf069c6a84ae58c22365a570c49f15bb1b7437b85948c27067c6be45e18bc617843098d530c8518061e48600872b0d441ca46f986f21be24cac38f132a3372030c19d027605946a780608ccb0de43324adb87960cc421f85dd08290eee1d283ba95af170c3144ad195a21f6c2a287ee95a701b42944ad18a8e150c3ec46218e2e1c3c3104acd885a12141ed4ac9814a3822561c7230eba1d643ab80a31c112afe1978abb886639ba554c57907492a9e00584b51547083c0e8499388d618b20fac55f0ad61fc20f9cf2f0fcd077e0fa899303be317c0f98b3c954310f41ba4a979dda33d231bc63715030fdc0c24a7d80aa054253bc285065107260e4823b1e810b7616e846c94d71844316499788e60de47828cdc932b1ad436e499383ea2d1c63581e318fd24fe1088dbc8d5b084454646158b8610fc1678dca8a331ec419b87b689eb1f743e983370fc9053e15f814e88bf1ab42ca438786a212042148337022e0f546d186c30d6e0e1a228c48507b9102e28985188813150c2c843138872346a188c4231be5086e0b58f728387128c30a81868207036408140ef81b203bc7cb81c315a2089411d8ae714da2bc20e1c0d901de3e5c1168221046a2b345368ad682072b741168af881df124c24c80ef02063de407781031f223e347b2410381b22afc0818221046a2aec5368ac281df03bc14e8f7081df0c4406c80ef03a200c401a802b1eca040e55f823314f903be22e845109c6139c26e862b162a2bf44ca40d988be117406c8f630435036606c8a811ed214dc22e8f0305360874002801701de022c7c98a9e81df138c0e1821103a1036658880d9043608fc11d840881b32a0408184950932023c67280d501b203bc2588ea100060744189440988122a8453b8d070d0e2a8c12c8aa88813097412b84090d0e13d2204cadb1a0e2b9210dca8115fd070e29b81c50812102c68384e309f61322081cac9127e) (ReplayFast.packedGroup 6 0x61c1fa8df493070b24190493384de209a423c2cb108d244605a8fa2921b0cdc6b7490b806233fa479c43d1dda058a44ec04f04d603a244cc3cb1d25217674882b080cb019467b43d388e20f4a423c07319ed1c6e05f88468e27174c3204701816e1c02383c27d16651c0672a83f507311a1613e85948cfb18fc320855905f217840c384450896128472d81ca8cf3132467d8d848c4f0de405b8e588bc319fc59a86bd0dae3c5a131c98d0a0627ea0ddc47719d23d9a092c1bb024a3edc24885e11f8e19e42138263142a284c21c831307720f1450d8a17075e175450883510ab639ac71642638376098c21c86791f6e0c4c1d781250cfa189c4e4467d84c604941dc89c28cf3049413183b51371189e73d89bc8be709b46df45e18936098a063c473018d111e7dd86d686830ffc72e4263824a27042f0847704c6109c25086db1bae1b441b081bb1f6e34f409289bf1376398c19b81131aa62604283836f0682013c1f985f302b9098e2f08125088e27041db816b08ee189c21184a10dae2cd40dd81251376098c4c082cb1b4a0eac0968e8d1379098e21184a10dba1bdc28182628c4f04944e14447824a26e21fcc11707ad06ee0928fb703760ee41da83f9112222644478447113a189c1d788928c4f14041bc83510ab615147014447890e0ed444783b9113214043058d1b0e160ffc44a83af0c7e1c0444985590b5a0de41a886270a7e380a1fcc1bb077217840b5812507f2111c50d8eaf142d111e09285e103760ee41da83f90cf219f4215813109221a1438385d5088e0ebc4de470794520e1c1d78a208d0b10ac5128707145d19f60b58a0f141a17545078fb91bd519e60dd842d1f6e121c1da85cd159a38f42708ce687f310ac0988fb7076a0ee40b581250922182c68d86970e162b141ff82f9075e18fc6ed85590cf619f433f868319e235b435e8679140a284c508847d022e36541a883f907ad19e621586791cca287408b8d0c8cf328347218a068377049443d85e1024a10ac0dd8fc70d0a19e450a8a2d14461c1e2408337022e0f5470386c28cf310ac2f081251aae35dc36c8cf10cf2045c68689ba8d0b17840dd816b024a1a145168a0b0baa0edc7568a2a8d0b17840dd813102d604946ab8d770dae2cd40c189b9076e0eac2be825d18b113de66a80ae837710ac2f0816b024a06ec7e38685142a288c08b8337014a1b920ddc1bb0bc2049427b89c10bc21a160928d570db219c43428f67014a26ea342c117137d13de09289c1024a3edc27b89b902d604c46ab86d7166a060c36c86711aee04947db89c300e202cc244860b0b9a1a340898f67012e042c317825f0a7e09746cf44f78c160edc78c84f68cf30c0451441bb824a179c16c81bb187d13de50587ad0f5635dc17c84f6888f1c342ad837906a21aec72384470c99199e6af83e3085e343a2f0c12511d913de2f08640868326e46e489be84c709dc27b41bb8da626020afc3370fad04961788fb7024a06ec131815f11f20d043338439075e23fc4788e7b11e5199e0af88f686830c4c47b415f84c6057c0928fb706820ae473081131a7a23d473188f08683057c1a082628b7f08f46194263837604947db866704be0bec13182bf10a1098e33c842704c616fc280885c8ccf3edc0dd81250cce0afc695885c8ccf199c33cc36111ee1c2c1a28c4911ea0cdc478466790a2098e213813105f61ba448888f88377057c1438263186d057e0dd815f024a3edc1b08d3d130a0d1476c898284ff0d447ab82698dae1adc68841bb84d205ac15e81250a0e109c0dd4269824a0d842f382690a5a141c627426984fe04941dc82bd0a0e09a47d3893484d30bec15e8507084e09a42dfc6790cce0c5213fcfb7024a141c1b085e70c16313c2df84d90a5506ee17d82690cf1057e43685e71bb904967db81bb024a10e418983b9076a0ebc13f806d02be05ac1658165025a27542ea82ff030a1a0c38f863b139e156c4e5415f837604947db83af076a0ee418989171226242c486815f017e368a13fc1251f6e06ec1d783b507720c4c342816b0e0e0af418983b9076a0ebc342816b0e0e0ed41dc831304fd1c1e4d1899b1332267c2ea82ff0ab618ec38d871d0d7a1a047d28d1084ff275413f89ce8d0b245c46e89131662242c48682bd0e0d044608e8110824b0bc409288f682bf0bfc47f4125837623bc092815f0daa1b5c59a816b05723694096868482bf1b5436b8b350db219c40b5806f02be044c7b3809705f635347d0818682bf05ac21e8f1102bd04960dd88ef1266049415c8da511ea04b466e86d705f62cd40c480bf075623ca092c423024a369409682fb0dd23e72092c3b705960bec09283150d3219a4389412584d209c4472403b887a049401d48ef85e223ba499c1bb1a7a3eda389ccdd11e91a16187818484ff09fc28187128ccf1a642228e6c89ab3c1c2c941bb8cce0ed443e8fb7057e199c2f38611090e0ed43858c3f0c560b641a282ad05420aac0ee8c4917da30e460a802509aa1a140dd469b8b9a347a34bcd1b07fe366a333c69b110a3edc34d82bf085604c433383b705f624cc138869702d623da499c93302d601fc08981170d1a296a6dac1191bd91a6e34d82f110a11a6e33382bf02620edc34d8cd719b21b542228fad123d1a6e15f86e30d36244417d8d7711f13556272834c9477)))) (q (q (ReplayFast.packedGroup 6 0x27ec10bc2f711f1018e32588f908ee270c03189fd06ae06a410b89f91e361b5c6a3848f13f6389441c825d17b1123e1ab821713f2108c03189fd11f211dc78d82c70dae2cd40d4861312b220742478da5025a244240ec1a900da0a0c6a9810b0226025c0dd448f939e23e469e89eb00c611dc4fc8f1b0db61b4476a8423131214b428385ed091e398c4ec448f8b5a044c1e882b71a0a310a10bc61312b206a447c8477103a018c4fe82171d3e27ea10bc2d50646170c10b406b80d6058a1abc357104d113e05a8fc087cb104c7be435786ae23e423b84a10dae018c4fe8613140a25621abca1111f211dc40e806313fa123c1f583e507d210842118419139e27e44f58d9d13f6181422784a306ee1b5c3098b351a8e25645fc863513c615641ab4d9d91f23d646bd8d9b93b2366619a81131c99284630989590db219ec47c847700c627f425083eb12230c0473c464b8c96270a40ec8f902d6184c4ac464b816623e423b806313fa184c4ac83010385018e031864b0c26270a325c0630276192c4f9881d104e05d4184819b016624cc47c8477013e1a4240ecced00c51a4651584a28c972074031c8f912b2192c4e1816b00c6209c04f8d9b1a062442189c6270cdd018e32589c300c627cc0d583131f51192e03189f3078f06b41638f2c80c7018c69a8db686c70bc447c406380c627ac47c8d3d02c30bdc4fd408185ea27ea031c5dd13f2108c2e9841307fe36644fd85b11f661aac36d81130da23ac415c816102c6018c41381a91b3a270a031c3ff082617744fc842311f2256424d8d9913f616c435581130ba63ecc36d86d11d620ae40b181610bda044437186631bae1b5c08a83c7004a0f1424881450f321e5406d81b7061a36e44e78a1106c6262416186cd00c601ac34881371d9602043254db987fe104c15c8163009e23e4423898903fe03ae04f80ea9b33126c4ac8d991b72036c06b81b69b73366441381a91b6f23e46d1c2f113853676037806d139e262415e8dd89b3317744fc842311f21c0436b8b351b32209c47c816b01ae270c6cdc2fb1ce1366606b81249b0b0bf40634d8380ae03aa6b8c14d07ae015c2d68d1d139d3566677898894fb0ae453e8d5887b327cc4ec882719b21b6c6b68425022635c40a682b9009e015c02a89cf131210ec68e852307b2394a6b7cf0b12b135664e182d313110e8e1d1857c89b3133426c4cc782ea185c18482ea96ab2d546658367198d35060508e810dc133d61808d4102ce39e2039c2cb00e633d20a5c14b09410a0628182809a9b170c7204d2b81ba053268dc2f91c7134360508b6082e705cc0c94cfd9ebe18a206bc30501ad33de2a58eba83170d4405b818a99db06746ef4ce983223e62673c1a71d5130d62b580b91c4e18d2510c6b71a8e288260fc3511d39305e17c8e1e97a310fc6dc48398846387240ec1a11bbd1ff62ee8e3a8dbf177431f46698d2a19a436f8d4707d238a22fdc55d0d3113be31585f90bf613bc3074703890a1c0c6fb46a58b8a135c2fc432b86561a922dbc4d30b6d1a8e351881d00b6015441c46a38ffa22822dbc3d1067e1a8c2db4bcf979e30d460f8bd4979f2f3c125825b182d2f3e5e88245179d01e6006800500f101d6006800500e92e1e7a0823f04522e1a386c1ab1b4d0fbe2148d98860f0c1c06b417182e2064a0bdc54106f2120c2ad8605091e0d443868e470d720fbc359844f02f60e3266ac1ad1b4d189e35b8b3502d6189a61cc0bf05f6061c7aa8e0e982704f40ce80c503252f8e5f18e530785303600b800b01552f8e21d8437078516262c4858b199911c6238847308ee246a5c7c16b1c16128a562c12702b9296e23b8f670ce21b642514a2f884638320e1c16b038528b62208a2b9e4e039a514c30902ea38e42d584131c42066a4ccccad0bd632d245ac03d003e037402e4041808201dc00280d286db266445a414788520fd40a3836c944b10cc67645db8d6e351c0e545178bbe176c26485b90a2d288e6a386b70ad628867cf86348a6714dc29982ea941710fc2fd4999845a08ec11c8baa916b22d411a823f171122d66368233171d22a66098be307a23032220c47309450e7645488b487330c3409241cb8732072c1f98e2a8737129436b8a0b088106260c4818707ea0fdc225844d073636741ce45e193320f9c36b85e08c7f185c31f44d986ce0cf210bc6111aca11645388629087e0b542fd85f90826177c26c821703520c6c0568a210b3e1542510c4c30a6e33f476982150546058a10bc41306520d042d08217051e36942944a1d866e30ba030cdb702e20182507c11700fd217642e82b48e0311dc25045e18312061c1f58fae894b1adc59a870087cf19fc2f086bd07ce0e62220c4a3094a11045074a1b88ea128a50bc4191d9d0f4e20c83d29427108c7b4441b88363432508c4271b0528361168f508e23107c3884a05860228121a7c34f07e6392c1d246e9860215743744a05966a28345024a0f87d6281a506c0b51cdd282e22284a2940f02dc7de81ca8cfb02fc33e46e98dae1a6659a8d470c7218ec2268a808cd30bfc34a86990dd2351c3348ed107e128166a38b3506020fc46ac499d8bbe17fa40ec81d00ae26724cfc301133d272e05f89e2933f18147ae899f0e3a0fac3348f00933f3d7438e80bf1c2d145e28b85f893331adc59a80b70312) (q (ReplayFast.packedGroup 6 0x5821c9c48f110e23e423b83570ab20e4c72f8b8f13f225640a783071385046e2458d1112921932042c6d90ce21b5c35b848f110e23e41fa812f026634441cb808502350e8e1bc89d886ff1b1c1b1c41b13b1021604180850101046e2ac83570f321e542b485651bda16bc4fc8e5f02350d3e01e81330299085e36186b71cc905fe2ee8e3882df06bc680416d835e1c2a0b0c9cb12b1054624788871aae23e208dc56b13f9039e23e83f880a323e46d188f9104e123c443805101ce256469d89eb02d604c404e89d90142046c4e7842900ae19b4242842d02261c0c7cd8b228243028431386591cfd046e07389590236209c4ec88f9013a05ac0a88db28237123c443882701ce256447c80511a7627ac04e81130d360582073c09d00a223e42478887104e069c0ba83031afa065c200812d01660d3c4fd8483024227ac08b841f1a5a0f5c15c86c90cbe2764050811b01cd048604e8ae713fa069c6be8401069e27ec3028141060605d40cb88271a8627e476a89d90c96209c47c89d90142121424788870f2e1e6c4e783bf00ae032c09087031f362c5a04ec09d13b1054e331809f01c9046e12f831e813b0144247888711f227cc23b84251aae1b6467883f913d6027441386b3023635042e6854713f5046e1e18051091e221c47c89f308ee10946ab86d919e20fe44f5882702261a3438789fa813b27cc04e83c2804f009c03b800d01510276028848f110e23e423b84251aae1b6467883f913d6209c217821713f612246af8d9907b5014647c848f110e209c2d6805112b204c40b5809d00ae273c08d89f308ee355c36b86d9166a19c4359818301ba02040bf89d913d6044c2178d5f07c2122419a89fb0c3e0e2a08dc827091e221c04e8057139e01444ac85ad13b223e40b5848f110e028408d89eb0102054633783a70c4e278a08dc8f902d62b3468f8335022636cc208811a813b23e4028895902d6123c44381310b5a209c04e89eb13b205445668d1f066a044c7268db30cd610440a689e3085219d20a8c82711f22764240805112b205ac2478887026227cc0d98d5702a21b5c37182b9166a198c6ed8f2505f20c3c12f831f1385027647c816b091e221c0988117083e053433586711b662762040c47d022e05fa000c47d0ce233c40bf83d502da05bc269800080a7177468e405186c627ac1d189f300a2014c4e188f90b5a359c04040538b5a014c4e783d911f2123c44381170b5a16c44fc82c90bf213f428a4053834e16b421a834f13f616c44fc82c91a5e35f2028c3a313e60d8c4f585ad104e123c443805700aa273c4c4843500a2270c162834f13f616c467189f880a3209c247888700ae273c02883a313e60d8c4f5841f11f2045c23e8153016616b43cc879500a6186c32c865b0cba1adc6788d6d07aa14cc26983f5025e0e9c04e89e31bea05fa029c48f110e015c4e7805100a6107c47c811708fa16b43cc87950cde19cc35b8d6d0d8e14cc1ea83f5025e0dfa30dc1530166186a1bfc4d3074e278c1cb837906fe000230dc82711f2027c413893301cd14ce247888700aa262402b89cf11f2045c0a78d9513f20ae467143a3891e221c1b189eb083e23e408b81530166209c3cc879519ba2be437184d30cc60e8c04f80e50dc2014c02b805102da05bc00043a391f2123c443882706c627ac66e86d90d66045c20f847d1a82187c6f889fa86c7054c059882706c627cc247888711f2355c371866313b2028479143638792054c24c85ad0f2e1e6c2168485159a347c01b83631386069c573834f13fa27ec30f81751afa363c1d180cb13c615ac30d8c50869f069c69c4153869e14cc0a94675874e273a299c17519ce270c28dc8f905ea2b944fd44118cea1ad447c89d90703120405086be82a70d3c4f583811386054c47c84870101054e1a789eb0702270c208815313f1145636289d882a723e417a815313f510461a789eb0b5a16c41eccd6713f50e062d681a7070234044fc85b113f634e4200862b08d6064a1c0c1a70b5a1164243819313f616c44fc82c91a5d0d3e2d688f9091e221c41389f3091611dc21284a10dae1b6436d8d470ce235b41c089eb078a045c57c833508220c0c1ec8e1108aa04b46ca814d0572013c02b8055139e262467789f90b6217a44fd86cd01ae27f44ec83c11b6611341a74411904e27cc47c848f110e045c23b842509421b6c6b686d919e2270c0dc8dfb025a104c6ca814f05720aec4fc8d7113110f664f5817511f2123c443811715f20cd423b842509421b6c6b685ad0f2e1e6c1818e11025a36540a682b9009e015c02a89cf131233bc77689f90a2a146c2d88cfb13f618bc174853305363a121c0c36313860c0c7088413070238ec4fe4381904e16b4247888713e6109447c847709421b641b189c3060638446cd89d9091227ec0a08411080205d436b8d4709320f644fc838113c636de3028a229b37100447c83db1b36357a1c0c7970f3636dc22a83810242357a6dbc6331daa0f241d285591c4a18d44fd860314fb122423643d993e6104c0968401104e23e423b85ad091e221c53e85fd091e221c1e183d906e20f826cec57d13c6354e2b58c58988705d409d819d032930d604f80e697b310fc1678162942304ec0ce8dfa891f0d8c247481d8172176a325c3a713c60de461a448f80c627cc4e18af106af) (ReplayFast.packedGroup 6 0x28c73f43e789360f021f2c79d0e521e2c00b801107ce05d43fe84710c260c0c27a865d01a6066c20083e48cbb1fcc3ed874b0fde11cc66b855b13e513d61f387a306062c52238c79d07ce1e2c394849b065e0cc423887b10f8a11cc7ac87b70eaa106405084a10db21b8c3598663070214643d6843b078214741ba804f1c7d11c624d83c10f3a283c1978f590e521ff41f3878b066211c438887dd0eca337436c86e30d66198c1c084f5087614741ba804f0cb911c63ce8a0f065e3d6423887290f16128c36b87751039283e3ce83e70f4527f63fe87c687cf1e2c3fe87890f5211d42518db70dad062605f856b06020f9c0c449fb82d630e24fcc473161527ce40e86d693d7045c3c849e385f239e24ecc9cf0e991da60058019002e00443b4493f8af624fa4e7c13102d63a324e5c17519cd145623b816b016e0f9c25285148d3f0b0434f49c38b6206b462d4993817e2f7a3e7c75d10461f2c02b81208efb045c5f3477b8ef61404283877c8ef71f3c281877a93131f842d887ee92b316c43e849498b62334249fc55f17a924ce39a83b50fcd248678a8cdd0fa9057e0af87de92370cbc2e68acc91f3069438584f4910f221c69c4899816e2f82443c3ff1e1e34c2421c117179920fe22882af1599209e069819a8ff7106467947f58e96015c3e84799898612f47b2857a8eeb15ac3c541c983922e1a3b9c32f0016006400b80110ee63d643ba47978f6206bc39847958016006400b80111b951d6e7608c4e8e230cbc3f28f590fe51c3e197800b0032005c008875b1eb21d8a1cbc057072d1c0e19787028e13121c382c6110dc11c0e2e38acc8dff044c2448df88ddf171c32d46e1893205d444c46c9890a2afa32dc4330cb50f6624984371a450e8e1d183d8832f068c0cb421b8602086a363c16b1c9e39e222ec46308ba1052362ca2b09411afe22c89928d7b184479846b589120f6a357c0ff01591aa6052809f10851a7e23b870907ee1bba34dcbff02fa2eea34bc03503a10d561aa8b7a872f0d4419b83791a521aa41cb468d8ab6316233fc2ab1e76074233acdcd1b7919ce1648328891f0a0c782419782ea1844181819706460ba424782ea8cdf3a2c38e466d86a2156c77e8e228cd702fc7bb416782ce113a1d0c3a10af919761378f248cb7049c1f0414f85fe053a1f6c6050baa0de4718855b1c8e0fb438b414f8ab6053c05b8188805f00bc6b0812a8853360469c436b88fa10a41b580528ca705ac189c3131b65127617d84ac87df02dc1a88131093a0fba01bc0371c360572326c1310e2115960b580b50ac9192e60d81f91809177e2ef850f0bfd189e49f82b28c37170c74c45698352368226cc02109b1159613980a11dc915865148cc68a67004400c81431a45146e0d48f648a2b060c36b83eb87d6128201bc037068d12b60b5841f141d123e1508cfc8823016c08b86c4831705ac0c543f982d6307a03cc5311e6d00ae107802b00f103e607c80ac87eb08a429f8f1f046a337c611433f804a0cfa0dec03f09d607c40de407981f201e405340b1810e02c21f8c6a70cae017a19ec05f0ca6195c3508693067a151428543d9980e08a460843d787a231221d1c23b044a30a21cac02b15450e4e1138239180d0dfe1bf891a87230e4405180a50fe90e463fd809f10ad0dfe051882286c7089c616430f861e027c051892086af08342fc4355844e309a1a9cc5b189e17ac61f433b8b46154a187c83f014a203a183c0ad042f2e0c61b82231859072e2608554830b06ac092416185f63ec20a8cd0507c1053e341871f0cfe1af405b855b0395052e10b841a826706e40db813b1c2104be141806d0215046e2ea807e81d7107404dc5b10baa1bfa042c26501d501fe24f856b0dae1adc6a38e2b0729014e08b83d48003123c44388f900020d5c08b805280030d5c02888f9000227cc243807f138606bc0b783b51a721c2c4fc89cf082e27ac1d789d908fa278c20d833706f20d4436186c918d61adc35786b50a0e0e5c69486bf131202cc02780970506042a03fc357000227cc028808513fa01fc4ac81a506121a5a03fc2fb11f205ac2478887000227cc1ab8051010a27f41da89cf085201fc7d882b913f2170c57e408591f2123c443800113e601440428959026205ac17f81850cf633c41da89cf13b2106c28d89ea810b18cc00089f300a20ebc0d28d9c80030d5c000805395ca27aa000c48f110e23e4382848f110e23e477586c70002278c0298363139d014e1d580508003123c44380510002270c029812d026235ba029c05313fa0dfc3638a1711f211dc2478887084a0f5426983c50916014406d87990f2a36540a68021010a27e42d785e91e360b0432686d706a60d546a3805d0ca21584256408591f20d5c56b89d90a7e02944cb400180a627f41bf89cf11f211dc2478887084a1b1c1ea8335142e16b40008d95029a053c15c82bb009e35644fc4001891e221c47c8d570db219c436b8d4708ee109436383d500020084011814b0102113418783f08003123c4438133025e1b643638a1711f211dc21283d50746134c3cc8795010a000419e869f01361922029c37f139e1b1c50b85ad11f211dc2478887084a0f540a886d70d6e0d5c30583a30722134c1e289d90676021475982b902360e4c771816113860afc15d89f900a626220b0c357060e))) (q (ReplayFast.packedGroup 6 0x1de3b48175002e004403b80a904d21e1203bc07704d21e2c0288769013606942098175029e0ed4787864703ea05fc3e287b10f7a35443d6417f8606179c7c4848f0ef6313203bc3b90ed205fc0ba81a504d2005c00883b300ee02a60698ce680ef002c0088077002e02a439f87b10eaa1cb469f87ac84d31da40ba814f04d106960ba814f04d20a9a04dc769002e004404d83091b1638440d280d281371da404d82a71afa1e12153c1a70f09026e02885e70ed212647c684a900a2179c3b484991f1a10b420b8175029e05fc67082f90f461e4439e87a9057e026a0bfc769093201442f3813b02fe05ec21c8f8c82f705ec3c9417f82fe1da20d5c6bb0e3219b20bdc76902f6184c15381a30356126c1de43d987b60abc1ee42a786063bbc05982a71afe38ec02884230f161ea449086d7070315ac2ed42a782ea35f42008303054d06ae02881ab0606068c7778d7d08020e042f384bd096a123c29382891de50e5e3ea85b10fb50e06197833101e60dd20d5c3970b5a0144211878b065e002c00c801700220e040d5842f07b611bc25086d90d661ca46e587a30f120de40508ef487031d4c1c083970e52355c36c86b308ee16b402883d90f2216c43d143d98f121e2c1bc80a11cad0e061cb805108461e2c0058019002e1c841ec874519ba1b643598743015204ac39d838101420f961e88b6c87b306ac3a5873b0e8611d41bc8f1501421b6430f8ea2872f0e5c217830302ea0a9e19784c3002e0f641538f4907b90a9e1538ec687b30cbc26180171e920f6a1cbc0510e7a108c3c88753070f045c355417b82f61da20d5c4890e0905ee3c2817b0f521e2402885d51b0a1e2a0c5c9590f9504ce0998eee82ff0c240ba8017002204ec676882682f7185c370846f061205d402884230f1638ec32184130ab2066c05984a10dae1adc7718788824315ac71240c7898612f42bd8f3880a301443b4879d02421e2c06381ab070e1f1c2ee817f0c7e05ec1ec82f90ab20ecc09683b90eaa1eb40c5872c870f06ac3ce8d370f5106ae09081ab094e005c1c3801100a20344319878b0ad61e2c1cb80bf17a90e5e26184bd0b010e1e09083870c661e2c26184bd035e0ee42bb8d52870f031c09081ab090a1edc3aa816b0f16123424387c50c0a1ec41bc8df30e2e1ae41c387bd07720e5a1c3c55b1a220fcc71941ab8356031c090878b07ca1edc1f3870d07720ed439f87bd0eaa1eb41c387b087cf06ac1f283978f16031c39680b70022014400b80d102420cbc1cb83b30f5a14645ee43e58f3a1c0c09043978c661e2c26184bd0f7a15dc2ad8bde83571e7409080510f16005c008816f01a21c0c0d58823016e1d740058017015234343ea41ab8f3a048466a816f0f1606ac39d8723083e02dc3ac83e50ab61d841d983970ead0f9623c878b06f204c40908a07094a05a4358814f1e061d8a0d5c1210f3a0044028801702de03443c581ab02de3354390811700160064381812b017e2f320d5c00b02421e7466a80190e0604ac0088051002e05bc068878b016e02a468680b710861d0a0a7c49306660f2c2438e34818f1e74090843700a21e2c00584c30032005c25e8011018e3b2c0bd87a90aee0bfc249814f0e7a14cc09885d31dbe1c743408e790ea5053e2ad8c59029e06ac394417b8f3a130c25e85dd0af618fa063c3b30f0e031c3d485dd1a3618fc1ec8559025a0fe43a940c78f120ecc3c383b90e520bfc05b8e770d821a0c3a9816b030d014606380510f2503961fa8c3280a303943ce817b07ca06843948703065e002c00b80510e761d243a283b301521d0c75c874080a31e54394800b00321c0c095832f002e01443c883b3022e02a43c48b690f0d0f963ce817b0e061e2c26184bd0b061ff42bb87a90ab6002c0d080190256300c39e89eb0ea505ee07287290016005c05487951b261e22072c0c70f3a03943c9817b07ca27f40d28d33096a130c1dc854d0f160cbc25e8ae70aee1fc43f983b511f2157c2a08cc287cb1f7457387b082f71e2c3c481a51a660ee41da879b0f461d4c0bd878681cb1e7407281211a6609a63d1815385ea1d4a090c0c70f25039606381a50f25031e3ce8121018e1ff43d440c781ca04843c4878b08e615ac0a98d85018e0be413480b304ff176c6ae42699dde068c3c2415388e60fa41f98269094104863c4812100021e2c2398769088e128a090c0e50f3a1e2c090815304fe1b7c2b5877884ff1e2c3ce80e502421b7c1db83e7084209fc78a86d70d6e199213fc1890fb9054e1f28471084209fc0c4815288e30edc36f83e783121f4a1f2c3b707c904861db878b0ab204841f2c77104fe1dba090c3b702421f24210878b098612f40a986330b01054e3ee85dd0c2e19f2090c78b098612f40908d370b0104862ac827f08e60de41db812113f61eb2090c27f0ead03963ce878b0e520f9407280b902a615643c581210bba38e417c85e10ee21ddc7718e5b143504862ac878b07361dc43bb87790c0a04820a9c1530eee1b7c0c487f282a7054c36f87a882a7062430287710ad60486239837909b6288431a86d707d21282072c3e70e52126c3c5832f06620ef421d851d06ea013c05c861d02421dc43b9847308321d3c25080a10dc6198c0724121865e3d6430e812119ba11c437181530eb1048638781210fa911c666e86e30cc6) (q (ReplayFast.packedGroup 6 0x13d613a8b2889db12241f144db8a62165c69044bb895e12ea252c305064912761828c4083cb07943258c1883cb079461d81e1181d07960f281ef1815123602b8940890715744d8448182ea0baa23ac9b30a022682238c873066e21d2034c1a900d20572032c13d00c90fae166807119dd060e32c865f166a1b741f5818283173f140c54179843a3a240bc846c88af104c1ff8109020e0592228c8db057a23ea165c42b10da0aec444406b859601aa223c3030645102e169840b0bf110be21f82cf1b9d09c6184827081a7023c069442b930221b44c54415895e3e2a07ac41501ea2b1a214c4dd042214a2213c4dd0422149a210c0571e4909361268c20882f115c25543fd88ee127a1fcca811bf90f9e1f38b0687d32ac458683d116010f9e58685eb15f50f6e0e283cd079614dc27184c887ab0a9417443bd82fa0e6e1e488f484830904574439789da0f341e584d70d9d00a61e483cf0052055c095438787920f3c7df436b955e0524537433f87f60ff2189c313047e08a45cd43139756089c64742f58022005c06742dd863633a407a819105ba0eb40db42dd81ea0c6c14842bf97ea2d0c0a48c94854f0b7c16e427d975a2e9a138c1751d0509be05a871a84d30cdc5dc424b84fa30d2122c2450f7a09cc396424584e209bc39a423185fe19a2100c0250b6d07fe20c8386825f06a40974053883e014a0fec4730ff507d60d3842881cf107c07341e989a60cfa0f3caa900a1078e1d780508387024c29e41a5876201420c5c41d12190616239899482ff02e4327417b82f225b20b0c4791d55057e2c98f0719b9054e118823716dd053e2ba8cb481a303440a7857f03fe07f459e414f81a22cec63e820119010346068814f03d207ac5a5414f81a22d140f88ca281a3079c0f781ed168d031e5a681e318e502de0e28005002e023c67c40ab815609141218b5e81572e5c1258b5a8153362c209864681370c0c0648eee80ef06ec01183d480a301443ca878b00ee026c05486d50dae2cd40b58785017e3eaa054c05100ee02a43ca809b02d602ac05b80c70f8a1d2c15f80d1093a1f8a068c74b08560cbc228811302c1031e04d81530f0902de7d487b881571e4c3c5805100ee02a43ca809b0302179c2638017096a004436485d1030a034405587c50f6e1cb42d8889881570bd43d1409b81361e4c05487a301561ea403b899f0f1502ae05b80770f163ce42ac839b0e523ce418280ab03520b1c3cc40b781361e4a055c78b00a201dc3ca809b0e7a05ec3c9409b815201442f384c7096a026c2e8816d098e02a425a80510bce026c19785d108a2044c36480770f2a1e2c05580c7016d03b6302813119e902de24d879500ee05ac05480510f160efc05b8131029e2fe432986830fb603b43ee871f1c49053e24689330e6e1cc439c848307d902ae197845102260ecc05b842b01560de4329872f06a202fc70789ce816f05ac39083130e85026e05487a30f16014403b80a90136053c0088181002e0ecc1da80d1096a16c405b8f391eb6226439a8d6b0e6102de028878b00ee02a404d814f0b6200440c080170bce0ecc1da80d1086a124c26184c7097a12d42f285770a6606b45eb8c5701da153405b8c530a821cd20a7c32f159a1e4204dc32f159a1e4405487a300a201dc05487950f16270c1978acd00160064095809b0e82062c3e581171a762fac0d7872e81370cbc566809b072e0c340a7800b065e2b3400c812b0e86045c69d879717d5053e1978acd0fa9026e1978acd15fe026c3c8800b065e2b3400c812b066e39d46238bfd014206bc08b87208137002c00c812b065e053c2d8833701361d2c0d7877c829f179c26184b50fc61d143e781af077215344c48f891b5503b63ec855b0fb902ae39887431c8a1f22054c0ed02fe02a403b818100a21e2c00b801102be03440558f331e3a053c39440ab8eb2057c005801701561c8c05b80a316c1057e0af875501ae1d7c0c4876482bf1e241db815e82d32d9c1168b6482bf0294799816b065e05a414481a50912284c0fa81c30fbe057c3728b79022e06a43a341c3814a12041bc8f150db21acc0e1838c83eb02943e687cb132e070e11a8bae834b029424083790c22359431685ad0a7e0e3435986d9034a1f342118f14834b109c7048f151b2e1f7a0b4c7b90f5a381457287b681db02a41dc8077030202a41d98611090e05fc028878b002e004406880ed1aca18b448d85ad0a7e2b0a076cf331e3a03b40a7c0b716c103b60a78169090e1cb45788d6512361c842d68677104502a600081c301ae1e140e180d7034a01dc0c080ed00a2130c0928011002e03443c584bd015202dc49f40a980ee1e2c39980a90e45070e07684c3097a070a0d2c0ed098612f40d281c38aee1e6c3c5868d0f51069644380ed81da05fe178875281db1e1403b878b01da0624028807701da108c06b878b0eca1c0436b8b3502fe06a44ec417f81da01dc06b817f0f1503b626184bd01ae15dc3088077034a03b43f6848715e206bc3b2862b12361d3439c85ad1a761f920d2c7e7090e2bc40d7862b12361d243b087350b5a34ec3f040ed8f16156c03b8181002e00444c980d101ea03b46598233178d05fe0c4873903ea0e6a0bdc131017e28ba054c477017e0bec0e1407780ee05ea04dc74b0e6e1d8c3f187db0fa21fd41a8833706d5) (ReplayFast.packedGroup 6 0x54309895500bf017c2ca804080bf00543098955008234dc02f8014808301044f489d7002a06b41dc88230142369c229843909260b1c19480ad050a16945bb8b7b009626140f78b708083010400a8af113d1027621f8ad71efa362420a86a50cfa0d02020c9ef008227a400089d70a82275c04e88230142194a04ecd37075e1b242be85531999010600a82c7013a005402089e9002a184c4eb832901da208c05089d70aa602b432986c3178903b600a8027076a0ebc1418107068e14b44aa86c90afa2d546658a3d07da28fa04ec015078e27a2020c1ad13d1009e0918068802b23d4441809d01da275c00a81750606069c4e58195076605041dc83ad104602840b78ef700820a143518b16802b027407689d7004e0ecc00a80ad014a05fc142847482ff029400a8823076605fc1628f2905f20c9c1d68823010a196459a868c864f029402b842112d6044c09886c682ff208c351807d04ca2c7a013c56501da02740bf83b3004e27320b7c9d710460284076809d076605bc193456581da0ee404e4421809e108223ac6a31d7d05fe04e80ed075a05fa210c2650b2d05fe04e81af01aa02b44eb882301422d8417b826f12f105be16280ad0d461b02076c00102de03b404e81a703ea208c4eb80a10d7105be04e80ed139603dc77940ed813a275c076848702fe21a445f85fb02de208c180856482df0ebc0b788b70cd623020bfc00113ae027407686cf10461844243862d0a7e035c23a897b0cf609cc0bf859112e21bec1d38661084225aa23ac9d7013a03b423a86cf81ae06bc1d7857d18b21b26364856b0aba2932076c883000203b44eb895508eb208c05080b508ea3802361c54514b903b604e86c3035e0ebc2be8c590d9215ac33d8a4f01da2932364ca5114bd1b0e04e81af060a185c74d8d351e7211642f183af151e0baa360c07d162d009e4eb88230142015c5c18027165d1ae62a980ad128d194e4eb8553015a151c5e2409d91ea02744414469814228b204ec65308d202744f48d570dc6198c1818b15002a208c4eb80a113da1ae4162898500aa021235cc015064202b41428f7317690276329846901ae27a40cb86b901391aee1648ad70d4a342235cc9d71046355c36e86f713e21ac62ae87068d5739a41e0446993d2194c06b84688ca70bdc4f742499072092471244698ca627c2233c46708d20ba2346c955139e2782341c45508ce18aa097c0b3025d128e23b84a28d03131400d467d80de2b4a33dc55d12ed19de26e84e70bf9165633b89f08a37317409bca6d03d503a61d280508133184c4aa405f861a27b428d80630daa1b7437b86e30cc61b6c36880d713de108c182878d0f1e11dc0a2867b104609cc05a8e0d01d21a441fb8135026e007c04c86490ca21654280850300bd16562ca861f0bd919ee16381a90645146e79c85590ae2278428a8823058e0c1428d467788ee05ac18082e70c0a27ba334c2d50ad1086e23b821a8ccb01d46e0465f880e384232eceed1c21194e70a89548bf7035c4614491860217ea23fc265175d113e0b5844e88eb340c709447188e221c21f6c50308ea12444d28ceb0a0211fc0b5899b07da268a23ac475136d193e0e182a68c97343c1ec46478aba157c52c463f8192284204dc1a3013514ae308852b1ac917d62fa822d1e9917d663782331721179614480150bc306a46c8429583520b44730410b808e3e1408540158512005414a803119ee074416285db81fe0ca22dfc2c5157116de001800d015d165e5b38b1f02922e922bfc999194d15ee30882ec8a7b32341138ba88a672e9c1138c8a802b0a2400a85298a5232441138bae8a5711641764529844208cc5d14295851200540f5cf531d9a088463840e781ce07ac110823518c907ae636822918c5039e116823b1bd1005600a80e70a5606bc0d1862901ae29ac2448528831306245d282351765062611f82331949039e0738ae50a920a240c48321043a00141db801302560b6c0d181af0a7e005415a85ad03d623dc4f4853d12ad07ae45e885b115a2b2445141898a92035c2a58015051229b410e8611032e003400280130122039c0d7831905d20a843158489058a04ac0ea81d1130e06242cf8b8c831328340c48b6504662fba0c4ca0d03122e240f58b84831305f4119893511b20c04634401581ae065c29980150a56068c46780d711fe062414a457785923a922bacec503a114ae073862905120ca41db85750116087425884b90a7214ac2d345758c520a242ba832881cf0a2419283290a920edc162857a802b00542a483b715ca109423b84a10db233c436b81970512039c162857b064a03fc2bb457b843a29b418c800d000a023c03d810a81cf2cd419082f9043a0b6c76d8005002604ac15a85ad01ce25522bbc61106423174155829d1b5e18aa00ac289002a18a46bb82f90d7a0c9415280ff06d915d6155836c802b00542ba86288a570b142fa852a8aeb15d41448ef312a915d62d681fe8a7b04c46d880e705721b0c1908b3513c514ce446886507620624440452993ee22144ab85ad11ee04c4488867b19e2039c4f44015891229aa004c01500110c4e1898221046a08cc5d04527879229f228bc43f0bbe16e428b8a0a845f08bc0458152845f0fd428c822f186514661fa8c28845f087c60841538a32054c608822f16f9146660485bf16e9))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad412f82890252050421c8cf70c22051c572867505d618a414c8d130e6600147a144399056027c2c8843909b51646160898c8283108c1818141015a0e445db8b990fee21fc12b84728253013c75a828906060bdc2c88129162a2b9400a8117105237c44ed4129809e0bdc1818eb505121644212825f08ee27fc415809f025217144d08d4b0826384405986c48b8b0bdc02782891056097c1fec05507fa27722c8c88b162a222226dcbb50cca2d32228cbbf176a17ac5e443fd99b23c9c792412987fa3c9c6c140c18c660c0c77f8175034603242288d7d1dde378415c8401018204a47438ec70b5a0a746af83e11df200cc689836c84cb11dc04f826489171d8c720445183460c8a027c561009d02a60548745198d0176018805c85770aec3694383890a17121b8c3711a1d0d9600a874884e71c141c1409d8bca02720cbc2f108a1051e2d685cd0d99026e6ab86db1ada375c36886d919e21b5c212848b0a02361c0a38364809f000404d84db032e013c2c88d570dae351c2ea855d1ba618d417c844d0c0609ca027c04f0cba21345728015022e37c4525465d9aae1b7437b857715ae13f429f86851059013e6ab86dd0dee013c2c6c55d0aee2b5c27e853f0b19136e26d888d0aba099c6cf854510fd136e0cb809b09b6232c3b2857715ae128c27e853f15b9136e23b88890aee2b5c26d853f09fa15741338cb315c20a3c291887c832f065c04d45919aae20b436c86b30ce212640ba86110ed211dc04f808108963e544ef42739aae1b64338849902ea0bac7448527002a0204133823f1b3d013e6ab86dd0dee1b8c33186d919e2157441482731af20c0c308859109fa14fc51d801500a60cd44ed80a108d2360c79280b313a2013c32e476986060bac744852700291d9613988008283011c0ea81411c21026e000809b05ee222c6ab86dd0dee20ac501855d0e0e27723b1c5ad0b8e1b360ff8014878b0bdc445409b8346026c2be82f718b2191c5324365878a045c02986cd06ca0532118c2ff04611d7e3af82f10f711a564e082f111ed18de4dc8847130108c634a8231166a351c22284430c6d1ba63748cdc8ec306d4620475d97ee32a41e88cae8d2310645044195838e07140ca440999ba3c1c204415f8abe057a239c47301461b12132c2650d2111e61fa8c5486a30cdc23c83508eaf157466640598eae015c02c88548eb32c1458783851539037e06f8b228eaf051402a80568eab16942fc46f9861e2f121a8c3510df10f5e5f683d718b51d3e6c084aa8e9b0bc447d474b9bfe27123a4c96705e2235a3a3c82f05e22022369c1450da627123a2ce211ddd1cfe052810117811cf617888ce8e7715ac45c4121824220ca39cc6d308551cd625787348e6f138c2aa473589721552399c53709c615d2398c497054d05c677d846c827f04fc0b847218a6e1c82397c00d1a891ca626b8537038a143c6b484c90b76076a390c61102f1058e20381628e3f378c698471d895e12c47c381d8803f00fc00f471b89ce0e5238cc395042a139c2fc47178d0e3ce2388cce51c6e2aaa0ebc1d703aa12bc00181d08c9707540eb800d1ed51716216864a89773dc425d8580891b02d4246407b801a001403d43ef87de233202eca8d03a20b242e285f8803f007c02e470f8b3a0a3a386c5a3051d1c0607d80ac8df7365c27446f38b323942372c4e307291b862708e4880af200c427805711b91b7e05c89028d93157436446cf8ff2223c02c886e891b1234433805910c5123602a848c81d7239c07588e887df200c42788e107de2372364c93b0abe24aa363c925066e245a361c0a312491b062ae88608d731ae448f854712711ae62a1854512451a8e04f80a510811a365b18b7907a22e02340c96112c519f61788980839712cc0e5467b8cf6231c2a388ae8cf7150c2a288b28cdb0bc404f80a51061106e0d483288317062c20d412f812e04ba335c66b1036016c417466b80ae01544c8466185e226fa32dc2f1138d196617889ba8ca70bc44e4461985e221ea064c051019206940f34541813e15022fdc87d066e21fa0b3c1671c3d17ce0e08ed28b2714042c945978612064a2c9c55b0b261bcc35b8d470cd90b2e18682ca832b185c0ca4027858e009a0edc61903b5014e23e80528adf0054482456d8ade15b42b8805109910bf607b8da885f70bf417d40df81be2c922cac0b5017225ca13fc56b04fd1596572809881d30cc419980e88687173c1a1865a805b2f6401685f8870704ec0ce8d4f093205d4308863f182611b4340838288b311646ba42b185620aca2a0c0a5107911d602c8f24887301544c644218802104c2fb42fb85f6257a1f6c12d1d650ac66e282b0868f35e42e984fd1ec1064e1a381931bdd0f1e1a88c6a80d7048c03543279c760c9c17743478c2e3af2193c5e3151d0bbe18485aa849f2f2c5f9824f17e10656184817505dd064e2b88050830711940c9417f8a7e13f42c740c5818a01320b7c309026502661788063937e005600a88f480bf0a0c1944041835a0c8a00ac04101320052020c9d70082018c02f85e51046035c22086d7140a27c2076cf2b016a060a031c041002a03b4309895513ae0c340b788230142110437186631c02018a0b7c9d701ae0c3404e80a514b6044c14a89f1130a0c040b7409d83520b1c04e416f80c627b428185f281db) (ReplayFast.packedGroup 6 0x1ce0398d37002a337436b82f70106021404cc4910001021604e8a028107000466e86dd0dee1b5c59a8d370dd222345018d771c2615dc56b825d048e05fa039c02d00e60bdc04e895c80ff071c0e082b080e70bdc01688651aae1b7437b8d37000225742c6895e80df0b1c2b4406b9aee1fda030c0470079013e13189fe807b337436d8d6d0db233c433886d7166a05ac20c811703fe04c4709808100a61a7c01e40478a0207fc04d85e91ae500f62d7814d069e020c45a80230ca218c43248297021d00ee19c85b307a500b601d803d005a06542cb403b84ea126c027808519da05bc1848275009e00ec042403d80c200f413a802d0936013c676816f016606540888271198e0a6c1778327008e15cc1a18f1280c3000413a802d0936013c676816f016600f404c841908ee128437186630495011e178824508d21ec201ec02d009e09d401dcced015100b613a8653009e09d424c847705e205d401e843d008e00b401d80db04d61844244852706ee0da422080a10dae1b6406486710d6617041c4833507ba044c6d9844d0752351c0e180c1182e0baa01dc047009e00f413a82f1007601bc40f403b8c6609d4178878100e500b6023817504ea1264178803b005a184429383771376122423b844101421b64359838d0a7e18b2016c03b008e00f4319804f027609d4178802d0f861eec251811f0dae18046a385d312f900ee023804f007a05d409d8275093211dc24d82f100c218442448527007601ac0378835106e108c2ea807f05f238441cf83c080df122401d83c9033a01bc65e827280d712241e480cb1af501863198275009e0bc403987c30e561eec31f87b313f21eba023c121007a03341d4804719ba01841b4827500d637c408986dd0dee013c01e836102760bc4000855d138a0a0431b406b808e337436e86f70dc6198c36b8d47019a0184308804f007a10f40ba827505e2170c5388001059e04ec2ae8d7900d613f470885fd05f2174c31d40618c6609d4178802d0f6a337436b86d91a8e33c403040cd88ee04cc0234061883218cc13a804f08ee0bc401687c3038e07041588eff059e0182023c03d02ea18cc027813b04ea0bc402381c7097e0714262872b0f6a067431f87151b4a1ecc2c082ad0ad60b3c2bd87bf12921f0a01ec03d024609aa042c2f104ea092201ec04f019a04ec13a82f10d220d1c70882f9069a0da44df80a108ee128437186630db21acc13a82f103fa398c19b8119022a336c0c2808508920cb41bd837d099e099401e8eb70bb2175c3bf8dec86d309d432c434d85e209d44dc4347819a0c26059826484d709d4178863304931e04016413384fe09d417889bc823f11dc319827505e200b413f87b2819b18cc027827505e2033408f41239a7a013a064c66d0191047e027827508ee0bc408f87b30f561cac24f8a110dae02cc1c0411f8c66011a066c63f0e56011a065c11f04e6207a064c43307be1ad408983351c5d01fe2ae8d48808f09d402782f10196013c064827505e2014402382f108ee09d44e285d5137201fc4de402d84ea0bc44e4802d04ea196a016c073005a033413a849b01b620e417c813301663ecc36b8d4705e2092423489ba819b09d417889c481530bc440f407385e209d4054804f00e6207c0ba813b033a353c1b98c130222006a039c275005a0bc44e480cd04ea0bc409089c704ea013c178866f00e5048613a8660819b09d4178804f019718fc40f407380e6048441b40739886018617c874a808f011c40f402d8192013c030826b005a09d4329402d809e0b3c09d8073024e171c01686ee80e709d417889c704ea0bc44df847704fe18142c185e704ea013c24d82f10832337436b86db0dc61dfc3c189bd1a8e375c331806b02660be46fe863907e6175c2ec8563075226e44dd81fd066e01cc2da850906d101ae3c28111087e04ec05980cd0196006c091806b17b222744c0427f817209fa135c0c9009e0b3c13a82f1009e00044e389c90946157436b86dd1a8e1bdc1a38e3281930bc40278275103e0186167843f0192018208ec0b904d61b12062c1151b6901ce1358474808f01bc38a843d027606746a780730246047402380c48307071c6e640c580363464062404b893e141426a40478932011c0c1804a85433f0c5f6429996462ed41018bbe84eb184c0274169965e30dc0718b828183287c5118a18816f0b3415b404f8ac2013a054c0c90e59013e054804f02d202dc2b28d570db219c436b82f1022e19640528e63010211344e48a2313720ea44de40a9800203043088175009e126423b849b04ea0c2466380a91d1206e4293809919ba1b6433886b3053219642a280a5071a112c040429985e222442a280a50716265c19b88930756223a13ac04f05e218646ab86dd0dee099c4e489bb0aba2cca0b4c04f0c3104a63058d968183013c05bc2f105ee271a027c04f016e0a141628eb4816f030409482f7009e05d418185611406179467b861115ca02b435482e905d60054150829f053a18a46898005016e0d340a0c31d04fa05a40a085f4818304a402780c10bca05d41818611015a0ba417582a1053a18a468980b7028f0c7462e4141845a0f445c540c182520b2415c82f7009e222c4ff80c11056263413a83fc818311dc78d86db0da210940d18289018235f41f6801482530c0c0ba82f7009e)) (q (ReplayFast.packedGroup 6 0x2f8a0b5c3031df1057e0aa84c3096a154409ac00b002e029c09a41558016005c05380510666130c198821d02aa053617a814d074905562618017043a002c05384b506060554189828503a204d20aac5a3130505362cc859d06250046606801102a2053416a8051098612f425a8329075a34cc2aa83a7026a1c6421483411ec105360a681518f2a04c617887848023002c00c8017002204c40d0819f0ebe00b46e54131826206b40a6c32f0016006400b80110dde1e4c0118dca826304c40db41358986005c10e81c882633034028833309860cc400b84bd096a004406783a5074e0eb4253857915b617740aa8f610c2a1534098842902670874189413186660f2c0e487311c71048e0918c91045232c2097c02d0f2904b60d784a48247088411a8c9c8243048463b822918cd0486112823b1939047e50a82f1123904761138c9481cb0394110851882330464116823b1865046660482351821045611f8cb082232dd41168b6e809f0a94027410f9a0a0f62076c39316e503ae60a8c55047a2e0a05cc505082102d605a80b911a9038e46280e310d503a6407802d1091038e13a885e81c3204c011884a81bf141452240cd81be03840718b608197320c59f81f718c10326289899c818b2c4c58283d11569030e06181ed03ee32142138c6081872cfc5a881e1084e2cda060c1e1166d02f663a8cb903ee2d4205dc8db0076261a050c6170dfa0baa04ec47110ee21e463f8cc08137250c4a0852f078e251204ccbe1197e095c6444085835e0c92041cbc702fa300a040c8050046209203fc2a111f901de5ab8b4f07a22c9a039c0eb11d501ae5e2861f179101864d6802d11cd017e4d6802311cd014e17a81e680970adc02582b4809f0a8c68783e080970a8c0a840238096008c00a841908ee12843718663013e3caa025c04b007600b406b895e8097005420c84770046128436b8b35089e11dc011827f0076011c00a802d12a237c4089804b0752254a025c0db015a254400a83450d360cdc4a740478046011c04f847702d603b2023c00108ee00b4011803b01ae005420c84a10dba1bdc4a886b112bd00f62e1857705920adc3398211051d00ee01e8023002a10640168477058e0bdc023830500763a3c79c85590ae2027c025851513c9012e4a5811d12e900ee01180150076106423b84a10dc6198c000809f1c01011e00a841900460bdc016847712ba128436b8a05140500f601d801519ba1064011803d1116005420c802319ba1b6c36886d7007a011c02582b9009e0c1430b88890e263ac2027c8891d923ac2025c0150832008c24d802d01b606cc66e86d7007a011c44480531e5a2232023cd37140a223201ec6db1ada1b6433886d7166a05ac08b81311c2634ac040403b805a0bdc4ae40238046012c00a8023007a011c4168cdd0db233c436b8b3502d6106423b87250e4e208401d83011f820b9c34c8e79017a02ec30486070ace04d406280771bd9011e0358023105100f60418023804601ac2f28289002a00f466e86db0da2011c76e8d3505720b1c2e98ee911123ac44454047802a00f466e86db0da21b5c59a816b0bca0a2420c804700be0b1c0d4804f063e0be473c812d07ee3694030898f140627542d885070bd9018659a8d4707f21a642b583b113c9017e023803d0bca005466e86d919e2014c4468dad1405014e66e86d71a8e3e4470a888a808f005401e8cdd0dae351c59a816b0bca0a2402982c703520c7c17c804707f227fa029c03d14023854444403d8512005401e86331dba0b1c039403d8bca0a24016803d00a60b1c0d4831f05f2257c016883912b9014e01e8015005a02142d881ff10c900f6016895a8047008c01e882d0097035c17b882a807b000401180150dd2020a011c02300d6005420c805319ba1b5c59a803d009e012c000404f835205ac04c404b858e06a402f8477002a106466e86d919e201fc08880270db6375c030830501ae127418f825f05ee26343d1804f02be279406183ab13a614b4025825d17a501864c7850304da057c4f383ab13aa062c4ef4047860a280201ec00100d6008c029809b002a337436c8cf10db6018406b809d1b5a011c3cf87a10079027606b83c480c3337436d888d0f4a1e9c030409b80d6008c02fca0101ae0bdc4ff40538002026c0d482c700be026c1638015005a11dc04e81a912be24f402983050ab20c7c22b8644813b06a40168f2d12fd026e00a8073805a257c4ad886501ae045c188895c804701cc0114099852a123c08982f9037604bc0c3407380e60052011c06b002a00b423b802303521064000895b0baa1574029893d091e0be46a440538a0609b40af804b12a60eac4a7402380d60054016841908ee128436b8d4710ca07fc36c8cf100a6134c36e86f70ce200044ad87670baa026c2d7855d04ce388c22686090102008c052823f065613fc2c74085805a2572039c6e9000101ae00a8073010a34dc416847708320b240418cdd0db233c403f86d7166a05ac180821b1f821a64059855901d201ac5e8882a810b01cc69b801505121794334898305f2106423b84a10dae2cd46a3808502d635dc44683f911150216016895f005a257420c847709421b6c6b682c9005a21946c6811709161d8c2e983f7029a24f46f3805b129d01ce0398d37002a020c66e86d7013220b2041c02d1029) (q (ReplayFast.packedGroup 6 0x26a42838487058217546b285ad0be101be021816d002a009c00b8289075e017c0238069022e0ed4141856b148626d45318507078e2922034c73b1191011e02f83b5002e0a241d7857d008605b400a81af004e0bdc0348283051214b417b816d035e011c1a28101020e31346228b2d16fe0d9c0528a30808f14b44d98047189901a66998a41118e295452381170295017e1da801705120ebc2be8043050605b40d7805f1a660d14080810700d234cc2968c4d188a2cb45bf8367014a26945194069965e0d146e18c4906ce15742af8a3880bf005c14485530086017c1da801705120ebc2be8283035e041c17b864718a2151451a89a700b62cb202fc01705120ebc2be8043004e01a432385530cf6017a034c2f70085017e39f88b280870ebc02f83b50086005c144828302da00540d7857d00de34cc296815f02022efc665823f0aba01a2037c017051215f41da804302da005435c85530eae01a6489891f125215ac1a8405f8086005c141828911ca15741da88dd02da005446f854506a201a2021c3b502da00540138861083e005c144893b050623ac12f891700b6141449286c70a8a117c1b74017802e23fc02182c9002e05b402182c5057200540d7805f00de1794797807280df005c02182c500be0ae447383b511ba17544728d870da206ac034c3af11c1017e1da83b9002e057c0d78043058a14b41308c30802f01a4130805f010a0be402182b902da005401381af077234cc69c8435058a14b41d7834500d2005c03784ad000200546e889db017207d44b7406f84c201bc45588b1115e164c44f406f80de2874452406f8a8a374445388bb0ab60d4200bc06900be05b40d78d39086a0d141dc8015004e005c08b839d119209dc6174017835e017c699808500d20ebc02182c51a7210d41dc852d07f6121c24982610c9e359400b82ab055a077c079824e80d3017c04282f902da06bc69c8435068a0ebc6998043058a0ee429682b9002a009c04e8117095a07d404d405f85ee017c013888a80bf010c15c82f702da00540d7832505f212b4779895c808f011c53085071481011e28180de808706bc194403788f61882013c02705060b4420d4027858e00dc578802700de261a013c0270086011c03788da808734f401bc0270aa600da013c0270772179403780ba804f0b1c144804300be10cc01381270096173c0e8405f835208bc0a9805f1a4a01a2021c2c703520a241db84330bca1cd4093806902ba39f402183e109be3e3c2aa85370a623b4c70c8bce80bf08bc0578152806f106c08080bd002a0a24141806f035205bc089805f076a00dc0bf88df0d7223741d7816106f223820bfc289050601bc0bf82f7136505fe1da828300de0bdc4d389a10a8a0294134405f85120a0c12f806f00be011c17b89ae80bf005403788e911ca238c20483110aba017c69b88ea82df06a4083815c817b06a40838ac480df05bc03782d5035210fc0ae81dd068202f40bac6770d2d05961fd840702c9030e58c81e1163501be163802702de178403781dd017a074425784e309ba05d46648cb90452030c6838c9a82eb06a40ee806f0bc20b1c0b780bd1a0a009c0e884dd152e057c0808299014a26944ed40a1801602820b7c1070bc1030616d82b2817b077406084f1017a05bc0fc81fb169905be6e38c7282bf077459889370a0a24520aac96305e2234a0a8caed0dea2aba0a7c14f026a088c0a6cbc907ca2eea09acca117ea0f4464c40cb849a3102063c3d70029030606580c703da0302097c12f172608fc63b412f847604ba098cc15044a30b2097c2391789042e00085450a862772053cc95197608ac5da40538b460722028c1c50be500f62578f0c8077002c0e28ea6802f07542db810a8023002c31486a5090e10dc277400b8ea6005c005832f0dfe004401d802d0ed5004601d8011084606ec05287888077005c0a68792802f1e8c17b8752802300443ce400b807601441d7803b00a20eb400584c3096a153c5688c0d002d00ee005801100a200ec01e80530f8a1f043db87b10b6207f43d683a9001600ec02987c500221f043db85b10f62131c25a85d1098615346b587bc80a7002c7d4403d80761d7a00bc4c3002e2f14113821d193900ee3a9800b00760bdc3f5400b802205343a982f100161fa401187c080171d4c178814d025e04c4005875f0eda1f1c36a86d7092228143de81a50079002e3a9814d025e04c4011800b0bca1f9c0088051098612f425a83ab0fae1544799852503e615140528bbc8017002c2618017014e04d4029414d826205340f1812f00a505361d68050825f04bc00b84c30c220532097c12f0e121d7a098c75301ae04c209ac21d0269053610e8303090104d6028833306620532008c017026a130c25a85511e6604cc0088d3702a1004609a801101ee079a09ac1a5002100f639182f10e5900460088150803308ec6384011865e002c2618017096a029c0aa821d00221c0c7ac854d07860c4c147852317c62a9c09a40119a6e055402981e70022002c00c84b50256057c0e882c902de00f42bb819104220c820b7c4b50016057c16481d10022006409580151a6e055402984c3002e087405380510a9e0c4c108839502de069c1d385f915a216b45f487430e820e44704416f82be12d42618017043a002c0538313072a07441088155065e) (ReplayFast.packedGroup 6 0x22a411c868c8387007437841bb95f607bc57141ab835630f20c3c187187906ae11f8b76834330f460e81ed1655061e60e81ef189505ee2038403079e06820b5c4e30d2d04e6080828e825b191432183ff082d043e0038553090e3de46b240e7825a02b204fc6a301462042029ca9504722b5201bc5530a6a1a0c26f8550801f16ac3208557080a05ea003c007006e0ca414480ad001e014c1a985a101d5014e0078007006e0ca402985a106a5014e00380370652003c14480ad07660a142f3835302721374022c5751e3d003e003803706520a24056828507661c2c2f3800f003a07e40298f1e801f001c01b8329051202b438585e7001e014c09740378772011404f80070e160ecc087832505f2039c252803681cf039c6b34037802a0ae42f3803705ee20ec40c88410c9a0b1c3ff4037806e2042087c5a3000e02b404f810f05520a84402410f800e02b407540b58b4618a2022c00715ce005c022409f800e027c06d80459dce0c5c022816b0e9d01161d68044813f0b1c1d680070766036c162807d015a0ae406a810f030e06ac05a809f162d06ae06d80d51649061e06d80ad00aa12341c88b58821f036c06a807d07de027c58b848d16b1039e003870b0556179c0078f7100a6039c74b80ea81cf072407382890159014e0e58f62801f0ee4056800f00a614a2007cd39075a121c0e18a6b1a26188c048833e800f06bc0568007001e043c1558c5c821f06bc0568007001e14a462e830d00d2018c27482c5003a0aa40b080bb8a6e1cda034c42d090a0b14087400f8bce001c0078321035e02b40d684a707660eb40348528813308845d44069815a124c0e18d130e5e0a9c1e48f35153a08cc1c8836b15d5003e0d780ad035a0c34189836d075a003c2d38539094e0ecc10e8d0f000a004c76e8a6b107e04ac25d816100c5003e0d6830d035e02b41b68371107e018c26e8313075a070c19080510926129c03481bb1ee205840078f35006a006c1e782a680d3137410e85750122144405d40078b4a0c7418d8285035e069c0d6830d0332061c0e283ad0356341441f8063000e003c79a82a3006a02e429d82e8800f341441f8d0701aa3a240e285e7092607ec0e885750006001c25c84c11ee2050c25383b30952217404c835f05c22c2403441fb9a0a20fc6838e890bce124c25884b309ce087442e809105c6026458484a708d902665fd85eb013106ae0d780ad035507e627383831ee215d20c3c199063a0c6c14281af015a069c2f3830d03f2341441f806303f6082c0e584e31ec619d40e882a31c6e061a105cba303ff08a45e241fb847e089c2d18c9c83f306bc0568f4683ef3d145d14199890e034e2d18a6a808b06646be804501a5045608a8bae83eb2dc45ac825b16fd059e1808166837712e40dd412785aa049a0b3ca050dae3c6c222844302cd037e31580df0c5106ee26081ba82eb0aa40ba41f3962a1aea0afc2ab02bd074e0f781d2825b04b400b41e7806238620f1c1830c4d07563648000838f275c4938e65121d06fe21b8d5b0c5236ec06fc60d01bd06ee06f809b0c5906ae2d1812e817f165442280bf102d069639c82cb034a10aa0d4cae9044208a4577405981b606741788058834b0aec44d41a1809a006a0cec66b0d9d06565ab861f16a50646056812e8317138c62e4037806e151c4054111831608cc088418b822208e460440379022203c4098037104506260478ec682ff299c534846c82e72e0c62a8237186d058e1fd8162816f170c05b416f938200b447640cb819630b20a9c54902a505b626584eb03e2142a086ca9d04662bda027c4310b8e012c15a82b70a46013a070c1730035034635486c301c102ae04b801d18b9020e055823304422c7200ec0cf010605b427381d1003a2a247c785c3054a0abc0b780d102fe089c5fa82bf192605f4086417f861a2e8c5b68bb5176208a40a48bc5037e18c434782c3053207b41058b9881a32d0c1138b22819f05b415284e7010607440028a891a261af418d8b83047e3152055cb1f044e2d02041c16f02da139c0e8800515123e3c2e685c3054a0abc06b81d703161afc535831302fe121c29c80ab1ef6034446d80230106120c4d540ab82da139c7c7818b14d6121c544831303a200142e685c3054a1afc0bf853902de062419081d70606000c2f285a7019e04e41d48081032208cc05541918322028c04f88f083232c7c5ca8b5d03da3dfa0c5c16d09ce07440028a891a2614a20b6c16d1a0a18a427181d1006a13b40028ab9002a344c0a74187826a2d841298bb682db341431484e303a200d42768ab90c2200540c3816d06363cf20c3c7330c51061600a816182c208cc11a8bb917860f445b5417f8c222b2a0b7c67f055600143148d13053a0aac295416d8d1a089c6128be507a230aa0b0c75d047e09f20afc2af09ce3e3c0ae400b80161ca20a9c00b1ba9052e005871e824f002c28b4117801635a2079c00b0815037e005869c817b002c2e540bb801619e205cc00b0df902760058de08137002c3074085801616ea039c00b0b7101be0058cfa80d3002c2d4405f80161b9a023c00b0991006e005801a8087277417b88f0802f011c02f83af0086005c14481af05ee01a46998a6480d3010c17b816d002a009c00b8289075e017c0238069022e0ed423e828300de28dc52b8a5514a6)))) (q (q (ReplayFast.packedGroup 6 0x9401d816b01562a5411a8a86807710141fd802500e2100c1ba802900f22ba401a83cf039e019c103803b013e02ac06583da815708cc11f8aee80e300a403c8ae9018602aa014c025006a070420183fb005201c40d4890b011603c407d817b06ea08245464029804a100c1fd816b0052084437283748053009420183fb01820dd401480fb12160c1a060c02502d607041cb852104123d3c0f38ae904422bcc56f825b154900962328463004a0a9407183fb0806035c1ba80c101d22a1c03c823f15d2030c57740e9804a035c1fd840306ea139c10885a501d20a4c0848a7b047e034456040e987f6100c06b83750b4a0844074828e81e708a41138a9481d3008c0848ac1047e29ea071cb1105d9035e01280c101ae1b942738403080a3e3c10a820715be1bcc57984fb07b6094457440d781820094273839515de06a411f8b11150d030601282a508ca118c17680c1046600942738403080a2c4411a8a9507b608547c7820701971bcc27d40c18466100c1fd837501822c4406182351529030e2cf8f4e8183118c2328025054a0bb2012c0c3004a03045888ae904422bd2061c0c100e3100c1fd86ad01f20dd2012c0c116220d840618aaf15da07a401286a70cae06a40568ab901b6077403880f114de3e0455240c381822c441108ae88183070420183fb01820dd406180d701c603a454380cb072e167c7a78241153103a611983bd155d038e54d823315e9035e1e480c313ae0fec20180c106ea13742d280d716062a6c1c280d11619035e06183fb080603041ba85a506c2035c06684dd01a1035e1088a791522032c2a9861d196e179c10040cb8792114c00a84630c5e2a5430f892f05e2289a061c3fb080603041ba84dd018605442d280e301960fec20180c106ea137406181510b4a035a071ca9b01af0334068cd09044e2ba2061c25f0185030606686e501820e6c0a880c381a208cc54d40c1819a1b9401180c101a2030c22984630c5503460a882330195033e30f8a9a819b118c229862f019e03441f480cd047e2a6a068c3c9125e0bcc2b740cf88c6114c31783c90182033400a80c2819b0fa411f80cb94f20f4454840c387920bc417b8a2681832acc0be8a9a81572c3c11a8af6813f2a1c541824314e901e61138221150d01d600a889505e2216201bc2330afd008e03a833b018201d418d80370196008c1138f47192e138c00e8079040a327c12c8c7a813308cc299408f8a822474051880c80eb032c0118528806f032c01180370a5101ce29982211739018604c8b9e806f168c01180c1019600dc02ac31b0a5100de01b8e510046032c5d18bc704aa2eda01bc4e30046032c0fb40238182032c29b80230302069c0d1819f006e01cc04785530aaa138c26b818b063a0a1474a845100c2344c38e80e301d2015403a80c31641023e0118303011e0c8406582c5019e3172047c0c100e61a0c22c80d700460c0c0cf81a3034e126418e8f5f0336101c055808f013d02ae7af84150395027e14280cf1a26024e79a82b680e7008c18184990a6e137c2aa86251ebe197c39040378a6e00dc2aa84e30182032c0a38537006e155426f84d709c6030401181a301961a9409b830e806f030401181a30a6e032c01b830f00e63d3c2a884d709be317418e813680e7030401181a3006e0c3c18180cb00e60c7479480aa811f122439040738606067c0d181a709320c847448f5f0c220a142d08e11019e101c09b862502e100de18181f2804714dc0e280c1004606bc0878037061e023c2a98ed7082a154403986a501e60c74055408f8046043c06081af006e0c3c21b8537038a023c0df819900e602ac16985de811f040c2aa4081813e1a8c4914037804600dc243849301962a743904037804614dc06080cb0aaa138c26f84e1159a005401b8141056d00de01185370aaa137c2708acd018206b479a8d12804707bc01b853709c6155406780c1022206cc69e8f2905a20a140e2812701ae032c040830f01a2008c40280a3123a059c469402380461502040c2db1a26024c04781b3175e2a7c54e82a70c4a0ad40ab80cd010107be01b85a3019631720f2ca87045a29fa01bc1110aa6035c20a8f5f006e072e69386aa826f114411c8c7318f217ac63a41118a6e04442a885e50aa9044606084e30196042462e40c1826e14dc060855509c6032c08880c10675040e16486a4817f0c3c05f40c1826e14dc081855109be3d3c06081cb004e0a3c6c841cb820604dc29b855109c2137c7a780cb1a262b940028013002a04ac0e540c1858a03041914103826e14dc065821d0a960014049809103ca0764081821b0c4618940f7846c843704dc29b821d01220794002854b03b2032c10d83171dc23594572829f1672072c00a421b83ca04dc29b821d000a152c0ec80cb0221079609b8537043a024404985e5019629dc1948323019e16840cc82db05be192c0f2810305662b9446d86250046150453d846c817f02fc5ac41d9858a074209bc0cb02630d8c5c140cb819604c455c80ad05061abc194413194da07ac05680fd0261032e53680cb015a0a242df81ea8197032c2df81368197105405685b7062e0c741418a6d03b2032a105c0b908d907ee206826f103107e61b384d900420fc20f0c3f517d1068606c8720830f30f460e81870342078410a8c1083df2adc11c8a7a8397) (q (ReplayFast.packedGroup 6 0x340bc814308b900ee535803b074a0d6c1ae806f041500ee01d8543199a0bdc0ea403b83f6191c5ef4039818223da013c02301a200740e681cf041e008c5358b390041000e1528003004618a2001c003004e23f401689f4804f0a7401c80f305b60c8c0688027021206ca013c29d007203cc16d832301a20a941518027041e056c682804b002a053401d806507a208fc6674065847e331201dc23f1801009e013803901e603446838003053a01e40408bc516462e640f6810b050a263201cc003053a0a8c271803b01b201dc03283231df200e2032c31b00fd00ee14e81268007019414e82a5024e000c03b806b042200ea035c29d054a049c03b8d070006023c10a803b85ee01e4035823f007623ea047c19505ee01e4035823f190e07b446d407789c61bc429b82850ae9019614e80770646049c06c8ef901e6138c01cc08f00ca0a7419182a51a0a00e47508a251df5019637281090b4600841474039853a0c8c15181c11a0a00e41a58ea10172019477d408f89c63be400d85a31a2d01de16d802301e5013e047802d1e41000e152829d054617e426e8215009e04b468281d100063e0c0938755002a2fec03b813705420c8c46d82db03da04d41138b98826f0424147412d854a0a74065812786420b6c294412187ea061a00cc235003103a62f58ca0816307c40fc401f80f2007c14c823f01d22d4a010c1dd04220814106802300f2007e00f8021047e2d4c6628cc9190e00fc0fc80a3016100865dd8bc5177e2c8c5cc84d106ce008401f84eb0679007e00f823f17762efc5918b99007e01a40e9401f96a6007c0a482af180104765dd82271931045664d8227177d035e00d84e30342035a088ccab04423262087c19702dd040e07f84aa81f31c8429440a98152201207ac3b70159014e029823b047e29fa079c0f3193a08fc5d140f3844e07fa00fcb53198a33245e28c870076007a078c10908f103a61018cc881cf30b460a821f186d038e00080e3199633242c38cac81c7162465885850b1632ca014c0290625004e0098e890a7605dc23640d78a6e153a023c1db008d034604c8114819f08cc5df40cd995608cc5dd40cb84220d5a064c2131f1d018603082330a79031653d82331579030617b89f4803f133400f40b180420d9c01f84f9037902ae429802d112d028607e8478813308cc11a8bc4803f0d9c275801f0a1901ce21f82d70191016e04c807280b319b4050405780b206743fb874705e2016c02b40a1900e028c4804095876601f2049c11d08a101e665d823f176901c600281d080d31a2c34986890d420d9c26c854502d9007e1b386eb0dda1a8432a84d90146007a020c041058a01a418b831d025a167409c804100d20c7418b812d004601e403885391e3d01e602082c500d20c7418b870f025901c60208071058a01a418e8317025a0a241d7803d0aea008c0208069063a3c7a034c04100e201a415484e90556008c073818480e3008c03880e706d901c60118041062e0c7409682c500e2072469a85e30b3a2a3c1d7828e80e30104011831d0e2e0e8a026c03103b1010601180410c2e0c140268717001e36bc152812e809b0c1477f804d024101060388d35080a125c03c8617060a3ce4020809303923be42e482b68127185c0078557090a024a03cc1830c2e0c14796804d094e003a026c30506423ce40388d35081e104c573859d05fa0a3c102820f039a01340504071835e3cb201dcccf0bd63322015c1e5046608e456740298a72169a00dc3c9005200540128079005601e401d80710036058a038c079012a03f4038822912162ba2038c079070e1ab4038802900760f240128d0b16022bec5838a7315620d9c0a488a080370a8c00d40958076059403c83c9079e04047df803b00f200c4038802902ca0f2403a8cff03c101e61e480710052275c01283c91a161d62038c5a300e20404148407180e20a4c08484e301a229ea038c6e50382116c2018405080e0fec10281cd052203d47a7809480532b1c01484e3079a07040388531008e166c1ac846508c6114c084829106360f546b24071805202ac00280311a2601e41e480251a1611942318ae905da0a941138a9100e229e2055c0290dca138c0e0846508c6100c20281d10422081427d83db05d60b7404a80fd015901e603c8028812b1194230809480f31014151816b040a0844157846508c6100c22982ed07b613ec2cd862b0de100a601482a300f1025604a817a80f300a41e480251a160a94062407187a22a6a014cb0f0052114c00d8463055e18bc11f83c9004a342c54880cf13ba0cdc4e94029803601c438d802880e3006c01d816308ca118c230845300e201e411f8a79029205fa03cc3c9004a342c428887f0bf602945484071847e2a2a00dc0310382119423183cf0806101c17680711a0e022c258801b072a02c4026403b8076083414e803103a212c4038c46508c63a5c176403b841a119423182a9053a0aac014873305d900a61e480251a160332012c025079213a2012c02505460abc154840307f600ec04f83750dca01c411f802505520abc151803b013e00a403c80f31a0e2ba204fc4dd03c501e601282a9080a0abc20183fb06ea17f41f38b07041e06ec4c54071804a0abc23184530c5e00ec01482a9080a2a6c5458a950c3e042c6f389ff0bd61694549403b8052) (ReplayFast.packedGroup 6 0xbc442d8cdd0dba1bdc6b185591cbe1b02013c8fd05e200e2005c5c3005a02b4016800b1a9a01ba005c02d0c5214a4028800b0bf235341678059004d00b63148003001e00ec29486290a92152c0e08117001617dc21f8de5005900ee6a68ab8805b35342a585490aea344c016807b0c9601fa013c07d00de01dc013804100ae13d201ac0b308e500b626b850f010a045c02340178eb62cba006c403004a0eea001c01705e21d441dc801705e200340018129005a00641438027057a33dc12f80b5032616b42de82f90ada34c42e985ee8033108c20e892c8007005c00683b900060a1c01a808105e2097c01d8197003223fa01dc2fb0c360b3c06c403580061cf400bc00301160ee400680170252007c05c8063016a16b40fe80ee805b01ac2d18ad6802f000c040804b017202ec0528301188203f45db400d9f52012c17b8038800b0bc4016803a800704242d18017020203dc2d1800305560a1c2d28dfb14221084041400380060a1c00284b11f1e05742d28dfb0802104c2ff80df03550016143800509ce0112002c00303820a1c15a800503a213740068034800b001410e8f1e806b027407080eb0802104c2fe82db01be029a001c28702d600d40e884b101ee000c006c00d043a03ca001c13f006a0aa40b58d05038203840758401082604ac0ba883f000601e2085c5a3008503be1db804881db003c588812281d704ec070c13f01c100ae2948f9700561c82074c0a905e22352050c85705e20282001c003021d02ae00180aa80af000c02b40e380061b7a06fc0030349036e001815481b3000c3b040d580061a02063c00301dd030600181b6817f000c0da40bd800606c205dc003139102e600189ba8163000c48140a980062592050c0031121027e00189068133000c480409580062422049c00311a1023e00189688117000c4a6408380060b62040c003061501fe0ef8219004d016e041836700b501de00180a8806f00dc228407388a2089c04980e90229016628e843b0b862b5c67b8dbb02a5008e0018023066e07f42d686290a7e01641c54071859e0d04217406f80060a2a035c74d0006271202ec05d02123c2202ecc3702022e0a02ac0bd01bd013e0018124809b000c0b7404b800623b2008c5c303060042024c8ef000626e2021c0030521010600181b8807f000c06d81b902d100ee00189c08073000c4e3402980060a32013c0030cfa236a011c003120200b408f4021821203b200fc0030d29006600182ff062a08c434a4015807e02c2003c17d14f5000e0038019003e009c001802301a20a2418d8001071e010a001c0190042341400a801f000636bc014832305520aac33380c68053001c08480210046005400c801f00060c9419082ab007500867508006803f0064003801f1f26022c141821d096201342ed401f800e008c0508023024500660118018803b29e411c8aac8033001c0078101025d005e08080ea802b001c0208016801f146c00780191ee9003e00c8cb0800f008c0c8800f0042005468380070592007405d805d0e32341414785a5003d0086007802109ba074400a80051a262a340684021802a001c007802100721ccc014403983860b242fc84e703a2001401c813280530b2401485f90266139c03840398a72038a010c015001e3e4a00ac023000e003c02e80f2800f02b4024800f1a0a20fc00a8007003a008401c8d05062605ac7b7814e8043008402481ad001e341441f8007003a02ec14780151a0a012c0b080351e6a07442588132809700742738f7103a200140994049800e008402480030096003c0e1828f01a1012e02a82e48093003c55c890b024600e6007828f000f008c010800f0072139c544800706260c6c3654007801e00e427381d1000a001c544801d054a008468285750a763dc477881b3157636bc18d80d0807300e4091890b01a100ee6828319055236bc0b083e3002900e600380ad00420c6c18e800f1a0a000c33a82b5013e0b942588d07043a003462f801e800f00840078d05107e06b40038015061e025401180ad0072004c0a680f3063a0a8c683809f003d00e60118d05107e007427382a51ee2074400281330636087417240218072008400782170e1a3c7a01cc00f1a0a00e441f803b05520aac063403b8072003c39980210652341c1478007088e1c441d6828f017e1c643aa859d055e057c0fa823f17d20e4201cc03b00420ca4007801d007100ee0108003001e1ccc68282a9055600ec6d783e3018d00ee18b81728043003c54484b11d2e00840078a8909ce2a3402e8ab90076075c0908353131500ee18b829d05c900860078ab901c9003e056800f0042009c18d8039970608fc1138c5500ee30b2010c02301a1004e04c8bae801f3ca40008013015a000c00781cf058a0c8406c801b004e0b94378832308ce36bc0e681c1004211ac0378189007206cc027810b178900e6190825f0c2601cc01d85590072042c6cf86f88043004c0568003001e0b1419080d9041e084400d802705ca1bc419184671b5e07340e781c102f23bc41748539036602e401d813d009218f41e184e91541003e6d782e50c2e003a009c0ad058a0c8c0d38013039a073c06a8321074e0d2410780208027008c162832100360c8c0d381ad039a073c02080010926070425484a701e63a24009803b0742349c2ab853909e6))) (q (ReplayFast.packedGroup 5 0x14e47b6861102f2006c0298015007a342200ac003092a010c00a86110202005c29c81790036014c7bc862a802f010c07b80150c223a2424a8003074a100c390862c802b010c0808043005200541088020802b3d1c0218107075601240848d0f002d002e0018a6a800b1ccc29440038006025c002812f000a000c243848909d2002c011823f005a042403b806f0082028c1088205028a33246438065002a2d4a016c003047e001462a4023820e083c037400b8006001404b80d0800b000c04b86250016001401186e509c608542948f8f01923d3c28f803700d5008e62e85a30033041c021400b8006025c24484e909ca31747a385a31a1100160018239012e001462e8f47166e3d7c5ed80dd1e7e01da002c003044e08cc31280970c3a002c002859f018610542948ca1084e10a410885e706c205ac1008bf48017047465585a31e9d001600182330c4a025c2438489000a14a465a8b49195a3d3c1b3800b009201ac1db899900ee334c1bf803f07a2056461b400589c6000c31280970b463424002806f002704240984005841a00e2001c003000a121c0264005800a02b4001801301fe337c07d80ed00322c4400740198c4a122473380ad022207ac06a8ab9009e01ac03882cd005e00b461f8fb5165d004e0028013091200cc6aa4013800a337c0568003090e12240078b1102460eac29f8625157203fc1f5806b009e023c1b280db132e02a2002c487003200140608b82800b004c24380048027004c00c807704be000c243848908de11542b78099013e337420c86d90dc61b7435986630dee00d404a803b00460ea40718472807701dc79580928047000c2438019013e12242b78cdd0db21acc0118048806b027c04c807704be160c3838f950ab20de405880351cd1006601d80138026006424384890c4a14a462e80c309d23d3c2718bbf1776002c1db806b009211441b380c91645006623f80768007000c03b80ad04f22ebc001810b003100e6065807300d5006600180ad025e000c03780ad091213a4107820504222c8c03781dd015a2eec5df8bc5173201a42758a84800700640228003001e00e45888625024500e60018489001e18a427480f5009203fc380801f8b3e005a00cc0450006014400c80470c4a034200cc48708de12241788045001601ac00c801f09421b5c35b8487001601ac00182f1091211bc1db83b10092015c01c8931038e15ac493405785e2249408d89188073398c0fe81130b5a00e2023c6290b32052a00fc487003d0116000827b00b900ee12f805c8073122462e84e9029900b66bd84e9002201d401680ab017e0f5a016c011001600040508d7b00ea) (q (ReplayFast.packedGroup 4 0x3400580011e9e0054030400d820a0022003c0070016002405f84990021001e024800b09c6000469e80071a16004c0668367001900560248d0f1e9e016a009c0cf195900365a4823316450026000800901ca0024009800116220462004c01301f6004c0048a6d001a004c00080af0062039a006c00103d6004c00a84150112021c046800309c6031c7a586f30136345419f81030019005600980150dc2007c02440158006004c0008a6d0c22039c0128018802700040b980010006031c10b80c50e4100460008003021a03e2003c06d1f1d0006000800301a500060218001000e03c2000c017000207340144001802e138c2a8801b0006031c68a84b7082a026c00c801300021bec21a801709c607441068211000612dc20a809b0dca3bb403383b5002218ac00a82af11e602f200ac18d031e017a008c0031d8500060e8820d002201ac1088007002a01241df8001021214041aa4013802a0f0400b8003003612dc20a84e3013600640038012803300c406384f6802f001c66f8f46800f001c001861114da18b2003c0030016035c0018611001600647448d1301220cfc29b8f5f008600040148017002a042406381790a4e101c6fd8e731e6a001c05b806b073203a42af8a9904722b62003cf35003a02dc0358007009e024a00bc0030d0e) (ReplayFast.packedGroup 2 0xc0008fa88007012c00082f7004d00060058001015a031c00840018002000c0058007001201440068013001600040048005001d003600480010a5200347a7800a801303fc00440138a92144402a400d8002146c0054007801203fc0008007000600ac0054007800e002c0008529076e3d3a003c0070772))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21617 : (runProg 6 (evenMask 217) (s21617,get4 s21617 0) p21617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h64 h78 h87 h90 h91 h93 h102 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21617 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4750,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R (R Z5706 u27 27) u91 91),Z1008,Z1008⟩,⟨(R u107 Z2230 107),(R (R Z7289 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z194,(R (R Z4995 u27 27) u91 91),Z194,Z194⟩,⟨Z1220,Z6044,Z1220,Z1220⟩,⟨(R u45 Z2338 45),Z7526,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3465⟩,⟨⟨(R u104 Z395 104),(R (R Z5149 u78 78) u102 102),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u23 Z1592 23),Z6638,(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2645,Z3859⟩,⟨⟨Z724,(R (R Z5353 u27 27) u91 91),Z724,Z724⟩,⟨(R u109 Z1931 109),(R Z6930 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2839 u87 87),(R (R Z4474 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4841 u27 27) u91 91) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 (R u22 Z1097 22) 30),Z5773,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u43 Z2247 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z262,Z5023,Z262,Z262⟩,⟨(R u90 Z1337 90),Z6112,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7632 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3633⟩,⟨⟨(R u90 Z495 90),(R (R Z5169 u78 78) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6721,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,Z2673,Z3976⟩,⟨⟨Z810,Z5388,Z810,Z810⟩,⟨(R u104 Z2028 104),Z6967,(R u104 Z2028 104),(R u104 Z2028 104)⟩,Z2879,(R (R Z4507 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4881 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1152 23),Z5812,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 Z2299 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z328,Z5044,Z328,Z328⟩,⟨Z1433,(R Z6278 u16 16),Z1433,Z1433⟩,⟨(R u113 Z2515 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩,⟨⟨(R u107 Z556 107),Z5199,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1772,Z6806,Z1772,Z1772⟩,Z2748,Z4088⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5667 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 (R Z2099 u102 102) 104),Z7031,(R u104 (R Z2099 u102 102) 104),(R u104 (R Z2099 u102 102) 104)⟩,Z2984,Z4580⟩⟩,⟨⟨⟨Z172,(R Z4920 u78 78),Z172,Z172⟩,⟨(R u23 (R u22 Z1202 22) 23),Z5869,(R u23 (R u22 Z1202 22) 23),(R u23 (R u22 Z1202 22) 23)⟩,⟨(R u109 Z2322 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3397⟩,⟨⟨Z359,(R Z5081 u78 78),Z359,Z359⟩,⟨(R u93 Z1509 93),Z6384,(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u113 Z2554 113),Z3763⟩,⟨⟨Z614,Z5268,Z614,Z614⟩,⟨Z1837,(R (R Z6900 u64 64) u128 128),Z1837,Z1837⟩,Z2801,(R Z4176 u78 78)⟩,⟨⟨Z991,(R (R Z5687 u27 27) u91 91),Z991,Z991⟩,⟨Z2205,(R (R Z7172 u64 64) u128 128),Z2205,Z2205⟩,(R u107 Z3037 107),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4759 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z5755,Z1019,Z1019⟩,⟨(R u107 Z2235 107),(R Z7295 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z225 65),(R (R Z4999 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1247,Z6056,Z1247,Z1247⟩,⟨(R u109 Z2361 109),(R (R Z7566 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3500⟩,⟨⟨(R u104 Z399 104),(R Z5153 u78 78),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u93 Z1614 93),(R (R Z6686 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2650,Z3863⟩,⟨⟨(R Z749 u16 16),(R (R Z5359 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1965 u40 40),Z6934,(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2847,(R (R (R Z4484 u27 27) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4846 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z5778,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u43 Z2251 43),(R Z7328 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5028,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1347 90),Z6160,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u104 Z2479 104),Z7669,(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3652⟩,⟨⟨(R u90 Z505 90),(R Z5174 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z6767 u16 16),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,Z2677,(R (R Z4004 u27 27) u91 91)⟩,⟨⟨Z820,Z5399,Z820,Z820⟩,⟨(R u104 Z2081 104),Z6977,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u113 Z2930 113),(R (R Z4512 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4895,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1157 23),(R Z5834 u102 102),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u45 Z2309 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3317⟩,⟨⟨Z335,Z5053,Z335,Z335⟩,⟨(R u90 Z1452 90),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u113 Z2521 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3712⟩,⟨⟨Z579,Z5205,Z579,Z579⟩,⟨(R Z1780 u102 102),(R (R Z6828 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2762,Z4108⟩,⟨⟨Z883,(R (R Z5671 u27 27) u91 91),Z883,Z883⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2989,(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z178,Z4931,Z178,Z178⟩,⟨(R u23 Z1206 23),Z5956,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 Z2326 109),Z7426,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3432⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5086 u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R (R u93 Z1515 93) u94 94),(R (R Z6446 u64 64) u128 128),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,(R u113 Z2558 113),Z3773⟩,⟨⟨Z618,Z5272,Z618,Z618⟩,⟨(R Z1858 u40 40),Z6910,(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u23 Z2806 23),(R (R Z4206 u27 27) u91 91)⟩,⟨⟨Z995,(R (R Z5693 u27 27) u91 91),Z995,Z995⟩,⟨(R u43 Z2213 43),(R Z7184 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3056,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4766 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1028,(R Z5761 u102 102),Z1028,Z1028⟩,⟨(R u107 Z2239 107),(R Z7303 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z237 65),(R Z5013 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1251 u86 86) u87 87),Z6074,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7577 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3586⟩,⟨⟨Z455,(R Z5160 u78 78),Z455,Z455⟩,⟨(R u30 Z1627 30),(R (R Z6700 u64 64) u128 128),(R u30 Z1627 30),(R u30 Z1627 30)⟩,Z2661,Z3875⟩,⟨⟨Z758,Z5373,Z758,Z758⟩,⟨Z1996,Z6944,Z1996,Z1996⟩,(R (R Z2864 u40 40) u64 64),(R (R Z4492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4860 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1108 22),(R Z5792 u102 102),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u107 Z2271 107),(R Z7338 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z5033 u102 102),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R (R u90 Z1354 90) u94 94),Z6218,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u113 Z2507 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3671⟩,⟨⟨(R u43 Z519 43),(R Z5182 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6779,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2708 113),(R Z4020 u102 102)⟩,⟨⟨(R Z824 u78 78),Z5411,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u104 Z2085 104),(R (R Z6991 u64 64) u128 128),(R u104 Z2085 104),(R u104 Z2085 104)⟩,Z2958,(R Z4560 u102 102)⟩⟩,⟨⟨⟨Z146,(R (R (R Z4909 u27 27) u78 78) u91 91),Z146,Z146⟩,⟨(R u23 Z1161 23),Z5842,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z2313 109),(R Z7392 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨Z348,(R Z5063 u78 78),Z348,Z348⟩,⟨Z1456,Z6304,Z1456,Z1456⟩,⟨(R u49 Z2528 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3724⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5250 u27 27) u91 91) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z6877 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2783 u86 86) u102 102),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z932 u86 86),(R (R Z5677 u27 27) u91 91),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2175,(R Z7056 u16 16),Z2175,Z2175⟩,Z2993,Z4616⟩⟩,⟨⟨⟨Z186,Z4943,Z186,Z186⟩,⟨(R u23 Z1210 23),Z6012,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u45 Z2330 45),(R (R Z7433 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3452⟩,⟨⟨(R u104 Z383 104),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u30 (R u22 Z1533 22) 30),Z6480,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,(R u113 Z2605 113),Z3823⟩,⟨⟨(R u109 Z657 109),Z5292,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u104 Z1875 104),(R Z6918 u16 16),(R u104 Z1875 104),(R u104 Z1875 104)⟩,Z2821,(R Z4224 u102 102)⟩,⟨⟨Z999,(R (R Z5697 u27 27) u91 91),Z999,Z999⟩,⟨(R u43 Z2221 43),Z7203,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3076,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R Z5765 u102 102),Z1038,Z1038⟩,⟨(R u43 Z2243 43),(R Z7310 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z249,Z5017,Z249,Z249⟩,⟨(R u93 (R u90 Z1286 90) 93),Z6090,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7617 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3618⟩,⟨⟨Z477,(R (R Z5165 u78 78) u102 102),Z477,Z477⟩,⟨Z1657,Z6716,Z1657,Z1657⟩,Z2669,Z3883⟩,⟨⟨Z775,(R Z5382 u102 102),Z775,Z775⟩,⟨(R Z2020 u40 40),(R (R Z6958 u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u104 Z2869 104),(R (R Z4499 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4870,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z5801,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R u107 Z2275 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u23 Z310 23),Z5038,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1413,(R Z6236 u16 16),Z1413,Z1413⟩,⟨(R u113 Z2511 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3682⟩,⟨⟨(R u107 Z542 107),(R Z5188 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1748,Z6794,Z1748,Z1748⟩,(R u113 Z2720 113),Z4048⟩,⟨⟨(R Z829 u78 78),(R (R Z5663 u27 27) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u104 Z2095 104),Z7018,(R u104 Z2095 104),(R u104 Z2095 104)⟩,Z2973,Z4572⟩⟩,⟨⟨⟨Z160,(R Z4915 u78 78),Z160,Z160⟩,⟨(R u23 Z1166 23),Z5852,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 Z2317 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3392⟩,⟨⟨(R Z352 u87 87),(R Z5068 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1464 u91 91),Z6338,(R Z1464 u91 91),(R Z1464 u91 91)⟩,(R u113 Z2550 113),Z3759⟩,⟨⟨Z603,(R (R Z5254 u27 27) u91 91),Z603,Z603⟩,⟨(R u107 Z1819 107),(R Z6885 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2787,(R (R Z4160 u78 78) u102 102)⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5683 u27 27) u91 91) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2201,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2201,Z2201⟩,(R u43 Z3016 43),(R Z4636 u102 102)⟩⟩,⟨⟨⟨Z190,Z4949,Z190,Z190⟩,⟨(R u22 Z1215 22),Z6034,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u45 Z2334 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩,⟨⟨Z391,(R (R (R Z5134 u27 27) u78 78) u91 91),Z391,Z391⟩,⟨Z1572,(R (R Z6492 u64 64) u128 128),Z1572,Z1572⟩,(R u113 Z2617 113),Z3830⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5301,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u45 Z1892 45),(R Z6925 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2835 u87 87),Z4252⟩,⟨⟨Z1004,(R (R Z5702 u27 27) u91 91),Z1004,Z1004⟩,⟨(R u43 Z2225 43),(R (R Z7237 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3100 u128 128),Z4741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4752 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,(R (R Z5707 u27 27) u91 91),Z1009,Z1009⟩,⟨(R u107 Z2232 107),(R (R Z7291 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3105⟩,⟨⟨(R u1 Z195 1),(R (R Z4996 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1244,Z6046,Z1244,Z1244⟩,⟨(R u45 Z2339 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3467⟩,⟨⟨Z396,(R Z5150 u78 78),Z396,Z396⟩,⟨(R u93 Z1601 93),Z6646,(R u93 Z1601 93),(R u93 Z1601 93)⟩,Z2646,Z3860⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5355 u27 27) u91 91) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1939 u102 102),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2840,(R (R Z4475 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4843 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1098 22),Z5774,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u43 Z2248 43),(R Z7320 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3189⟩,⟨⟨(R u22 Z263 22),Z5024,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 Z1341 90),Z6116,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7647,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3637⟩,⟨⟨(R u90 Z499 90),(R (R Z5170 u78 78) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R Z6730 u64 64) u128 128),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,Z2674,(R Z3980 u78 78)⟩,⟨⟨Z811,Z5389,Z811,Z811⟩,⟨(R u104 Z2032 104),(R (R Z6970 u64 64) u128 128),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u104 Z2882 104),(R (R Z4508 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4882 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1154 23),Z5813,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u45 Z2300 45),(R Z7378 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z330,Z5046,Z330,Z330⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z6280 u16 16),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u113 Z2516 113),Z7827,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3707⟩,⟨⟨(R Z559 u91 91),(R Z5200 u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1777,(R (R Z6817 u64 64) u128 128),Z1777,Z1777⟩,(R u22 Z2749 22),(R Z4092 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5668 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 (R Z2101 u102 102) 104),Z7032,(R u104 (R Z2101 u102 102) 104),(R u104 (R Z2101 u102 102) 104)⟩,(R u90 Z2985 90),Z4582⟩⟩,⟨⟨⟨Z175,Z4921,Z175,Z175⟩,⟨(R u23 (R u22 Z1203 22) 23),Z5870,(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨(R u109 Z2323 109),Z7411,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩,⟨⟨Z365,(R Z5083 u78 78),Z365,Z365⟩,⟨(R u93 Z1510 93),Z6386,(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u113 Z2555 113),Z3764⟩,⟨⟨Z615,(R Z5269 u102 102),Z615,Z615⟩,⟨Z1840,(R Z6901 u16 16),Z1840,Z1840⟩,(R u23 Z2802 23),(R Z4184 u78 78)⟩,⟨⟨Z992,(R (R Z5689 u27 27) u91 91),Z992,Z992⟩,⟨Z2206,(R Z7173 u16 16),Z2206,Z2206⟩,(R u107 Z3042 107),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4760 u78 78) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,Z5756,Z1022,Z1022⟩,⟨(R u107 Z2236 107),(R Z7297 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u65 Z226 65),(R (R Z5000 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1248 u86 86) u87 87),Z6062,(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7571,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3506⟩,⟨⟨Z400,(R (R Z5157 u78 78) u102 102),Z400,Z400⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z6688 u64 64) u128 128),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,Z2651,Z3866⟩,⟨⟨Z750,(R (R Z5360 u27 27) u91 91),Z750,Z750⟩,⟨(R Z1966 u40 40),Z6939,(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2853,(R (R Z4488 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4847 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1105 22),Z5779,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u43 Z2252 43),(R Z7330 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5029 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1348 90),(R (R Z6168 u64 64) u128 128),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2484 u128 128),(R (R Z7672 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3653⟩,⟨⟨(R Z507 u78 78),(R Z5177 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6775 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2678,Z4010⟩,⟨⟨Z821,Z5408,Z821,Z821⟩,⟨(R u104 Z2082 104),Z6978,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2942,Z4554⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4897,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1158 23),(R Z5836 u102 102),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 Z2310 45),(R Z7388 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3325⟩,⟨⟨Z341,Z5055,Z341,Z341⟩,⟨(R u90 Z1453 90),Z6296,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u49 Z2523 49),(R (R Z7847 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3715⟩,⟨⟨(R Z586 u16 16),Z5206,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1781,Z6843,Z1781,Z1781⟩,Z2771,Z4116⟩,⟨⟨(R Z907 u26 26),(R (R Z5673 u27 27) u91 91),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7041,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u90 Z2990 90),Z4600⟩⟩,⟨⟨⟨Z181,Z4934,Z181,Z181⟩,⟨(R u23 Z1207 23),Z5972,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u109 Z2327 109),Z7429,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3433⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5087 u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R (R u93 Z1516 93) u94 94),Z6454,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,(R u49 Z2579 49),Z3794⟩,⟨⟨(R u45 Z622 45),Z5279,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1859 u40 40),Z6913,(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u23 Z2807 23),(R (R Z4208 u27 27) u91 91)⟩,⟨⟨Z996,(R (R Z5694 u27 27) u91 91),Z996,Z996⟩,⟨(R u43 Z2214 43),(R Z7186 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3067,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4767 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,(R Z5762 u102 102),Z1029,Z1029⟩,⟨(R u107 Z2240 107),(R Z7305 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z239 65),Z5014,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1253 u86 86),Z6082,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7587 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3613⟩,⟨⟨Z459,(R Z5161 u78 78),Z459,Z459⟩,⟨(R u30 Z1636 30),(R (R Z6710 u64 64) u128 128),(R u30 Z1636 30),(R u30 Z1636 30)⟩,Z2663,Z3880⟩,⟨⟨Z772,Z5375,Z772,Z772⟩,⟨Z2015,(R (R Z6945 u64 64) u128 128),Z2015,Z2015⟩,(R (R Z2865 u40 40) u64 64),(R (R Z4496 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z5793 u102 102),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨(R u107 Z2272 107),(R Z7339 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3211⟩,⟨⟨Z300,(R Z5034 u102 102),Z300,Z300⟩,⟨(R (R u90 Z1355 90) u94 94),Z6226,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u113 Z2508 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3672⟩,⟨⟨(R u43 Z521 43),(R Z5183 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6781,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2712 113),Z4032⟩,⟨⟨(R Z825 u78 78),Z5413,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u104 Z2092 104),Z6997,(R u104 Z2092 104),(R u104 Z2092 104)⟩,Z2960,Z4562⟩⟩,⟨⟨⟨Z152,(R Z4911 u78 78),Z152,Z152⟩,⟨(R u23 Z1162 23),Z5847,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 Z2314 109),(R Z7393 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R Z349 u87 87),(R (R Z5065 u78 78) u102 102),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1457,Z6332,Z1457,Z1457⟩,(R u49 Z2530 49),Z3735⟩,⟨⟨(R Z591 u16 16),(R (R Z5251 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u43 Z1801 43),(R (R Z6880 u64 64) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R (R Z2784 u86 86) u102 102),(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z960 u27 27),(R (R Z5678 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2176,(R Z7063 u16 16),Z2176,Z2176⟩,Z2999,Z4620⟩⟩,⟨⟨⟨Z187,(R Z4944 u102 102),Z187,Z187⟩,⟨(R u23 Z1211 23),Z6014,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u45 Z2331 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3454⟩,⟨⟨(R u104 Z386 104),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u30 (R u22 Z1534 22) 30),Z6482,(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,(R u113 Z2612 113),Z3826⟩,⟨⟨(R u109 Z659 109),Z5295,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1879,(R Z6919 u16 16),Z1879,Z1879⟩,Z2827,Z4232⟩,⟨⟨Z1001,(R (R Z5698 u27 27) u91 91),Z1001,Z1001⟩,⟨(R u43 Z2222 43),Z7215,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3077 u64 64),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1039,(R Z5767 u102 102),Z1039,Z1039⟩,⟨(R u43 Z2244 43),(R Z7315 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u22 Z255 22),Z5018,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z6094,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2435,(R (R Z7626 u64 64) u128 128),Z2435,Z2435⟩,Z3619⟩,⟨⟨(R Z480 u26 26),(R (R Z5166 u78 78) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1659,Z6717,Z1659,Z1659⟩,Z2670,Z3884⟩,⟨⟨Z776,Z5383,Z776,Z776⟩,⟨(R Z2021 u40 40),Z6959,(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2870,(R (R Z4500 u27 27) u91 91)⟩⟩,⟨⟨⟨Z87,Z4874,Z87,Z87⟩,⟨(R u30 (R u22 Z1113 22) 30),Z5802,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u107 Z2276 107),(R Z7357 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u23 Z314 23),Z5039,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1430,(R Z6244 u16 16),Z1430,Z1430⟩,⟨(R u113 Z2512 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3683⟩,⟨⟨(R u107 Z545 107),(R Z5189 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1749,Z6796,Z1749,Z1749⟩,(R u113 Z2725 113),(R Z4052 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5664 u27 27) u91 91) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 (R Z2096 u102 102) 104),(R (R Z7021 u64 64) u128 128),(R u104 (R Z2096 u102 102) 104),(R u104 (R Z2096 u102 102) 104)⟩,(R u90 Z2976 90),Z4574⟩⟩,⟨⟨⟨Z161,(R Z4916 u78 78),Z161,Z161⟩,⟨(R u23 Z1167 23),Z5853,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 Z2318 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3393⟩,⟨⟨Z353,(R (R (R Z5076 u27 27) u78 78) u91 91),Z353,Z353⟩,⟨(R u93 Z1503 93),Z6340,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2551 113),Z3760⟩,⟨⟨Z609,(R (R Z5255 u27 27) u91 91),Z609,Z609⟩,⟨(R u107 Z1827 107),Z6887,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2795,(R Z4166 u78 78)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R (R Z5684 u27 27) u91 91) u102 102),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2202,(R (R Z7081 u64 64) u128 128),Z2202,Z2202⟩,(R u107 Z3028 107),(R Z4644 u102 102)⟩⟩,⟨⟨⟨Z191,(R (R Z4992 u27 27) u91 91),Z191,Z191⟩,⟨(R u22 Z1216 22),(R Z6038 u16 16),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u45 Z2335 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462⟩,⟨⟨(R u104 Z392 104),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u23 Z1580 23),Z6554,(R u23 Z1580 23),(R u23 Z1580 23)⟩,Z2626,Z3831⟩,⟨⟨(R u30 Z679 30),Z5302,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u45 Z1898 45),(R Z6927 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2836 u87 87),Z4280⟩,⟨⟨Z1005,(R (R Z5703 u27 27) u91 91),Z1005,Z1005⟩,⟨(R u107 Z2226 107),(R (R Z7256 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3101 u128 128),(R Z4743 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,(R Z5753 u102 102),Z1016,Z1016⟩,⟨(R u107 Z2233 107),(R Z7293 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u1 Z205 1),(R (R Z4997 u27 27) u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1245,Z6048,Z1245,Z1245⟩,⟨(R u109 Z2356 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨(R u104 Z397 104),(R Z5151 u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u93 Z1602 93),(R (R Z6650 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,Z2647,Z3861⟩,⟨⟨(R Z747 u16 16),(R (R Z5357 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1962,Z6932,Z1962,Z1962⟩,Z2841,(R (R Z4476 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4844 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 (R u22 Z1100 22) 30),Z5775,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨(R u43 Z2249 43),(R Z7325 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3201⟩,⟨⟨(R u22 Z267 22),Z5025,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u90 Z1342 90),Z6122,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7648,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3639⟩,⟨⟨Z500,(R (R Z5171 u78 78) u102 102),Z500,Z500⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z6747 u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,Z2675,(R (R Z4001 u27 27) u91 91)⟩,⟨⟨Z812,(R Z5393 u102 102),Z812,Z812⟩,⟨Z2048,Z6972,Z2048,Z2048⟩,(R u104 Z2885 104),(R (R Z4509 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1155 23),Z5814,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u45 Z2301 45),(R Z7380 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z331,Z5048,Z331,Z331⟩,⟨(R u90 Z1450 90),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u113 Z2517 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3708⟩,⟨⟨Z565,Z5201,Z565,Z565⟩,⟨(R Z1778 u102 102),Z6819,(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u22 Z2750 22),Z4100⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5669 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u90 Z2987 90),Z4584⟩⟩,⟨⟨⟨Z176,(R (R Z4925 u27 27) u91 91),Z176,Z176⟩,⟨(R u23 (R u22 Z1204 22) 23),Z5871,(R u23 (R u22 Z1204 22) 23),(R u23 (R u22 Z1204 22) 23)⟩,⟨(R u109 Z2324 109),Z7419,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3403⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5084 u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R u93 Z1513 93) u94 94),Z6392,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,(R u113 Z2556 113),Z3765⟩,⟨⟨Z616,Z5270,Z616,Z616⟩,⟨Z1841,Z6902,Z1841,Z1841⟩,(R u23 Z2803 23),(R Z4188 u78 78)⟩,⟨⟨Z993,(R (R Z5691 u27 27) u91 91),Z993,Z993⟩,⟨(R u43 Z2210 43),(R Z7175 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3047 u91 91),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4763 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,Z5757,Z1026,Z1026⟩,⟨(R u107 Z2237 107),(R Z7300 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z227 65),(R (R Z5001 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1249 u86 86) u87 87),Z6070,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7573,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3553⟩,⟨⟨(R u1 Z414 1),(R Z5158 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1625,Z6694,Z1625,Z1625⟩,Z2652,Z3868⟩,⟨⟨Z752,(R (R Z5361 u27 27) u91 91),Z752,Z752⟩,⟨(R Z1967 u40 40),Z6941,(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R (R Z2861 u40 40) u64 64),(R (R Z4489 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4848 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),Z5782,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R u107 Z2269 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z5031 u102 102),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1349 90),Z6174,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u49 Z2505 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3654⟩,⟨⟨Z512,(R Z5178 u78 78),Z512,Z512⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6776 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2679,Z4012⟩,⟨⟨Z822,Z5409,Z822,Z822⟩,⟨(R u104 Z2083 104),Z6980,(R u104 Z2083 104),(R u104 Z2083 104)⟩,Z2946,Z4556⟩⟩,⟨⟨⟨Z139,Z4902,Z139,Z139⟩,⟨(R u23 Z1159 23),Z5839,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u45 Z2311 45),(R Z7389 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3327⟩,⟨⟨Z344,(R Z5057 u78 78),Z344,Z344⟩,⟨(R u90 Z1454 90),Z6300,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u49 Z2525 49),(R (R Z7850 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3716⟩,⟨⟨(R Z587 u16 16),(R (R Z5248 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1782 u102 102),(R (R Z6847 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R Z2781 u102 102),Z4120⟩,⟨⟨(R u90 Z923 90),(R (R Z5674 u27 27) u91 91),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u90 Z2991 90),Z4604⟩⟩,⟨⟨⟨Z184,(R (R Z4940 u27 27) u91 91),Z184,Z184⟩,⟨(R u23 Z1208 23),Z5976,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u109 Z2328 109),Z7430,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3434⟩,⟨⟨Z381,(R (R (R Z5128 u27 27) u78 78) u91 91),Z381,Z381⟩,⟨(R (R u93 Z1517 93) u94 94),Z6466,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,(R u113 Z2602 113),Z3799⟩,⟨⟨(R u45 Z625 45),Z5281,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1862 u40 40),(R (R Z6916 u64 64) u128 128),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2815,Z4216⟩,⟨⟨Z997,(R (R Z5695 u27 27) u91 91),Z997,Z997⟩,⟨(R u43 Z2216 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3073 u64 64),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4772 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R Z5763 u102 102),Z1031,Z1031⟩,⟨(R u107 Z2241 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z244,Z5015,Z244,Z244⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z6086,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7596 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3614⟩,⟨⟨Z466,(R Z5162 u78 78),Z466,Z466⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2664,Z3881⟩,⟨⟨Z773,Z5380,Z773,Z773⟩,⟨(R Z2017 u40 40),Z6947,(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R (R Z2866 u40 40) u64 64),(R (R Z4497 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z5794 u102 102),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R u107 Z2273 107),(R Z7340 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u23 Z308 23),(R Z5035 u102 102),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z6230 u64 64) u128 128),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩,⟨⟨(R u43 Z525 43),(R Z5186 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1731,Z6788,Z1731,Z1731⟩,(R u113 Z2713 113),Z4036⟩,⟨⟨(R Z826 u78 78),Z5414,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u104 Z2093 104),(R (R Z7000 u64 64) u128 128),(R u104 Z2093 104),(R u104 Z2093 104)⟩,Z2963,Z4566⟩⟩,⟨⟨⟨Z158,(R Z4912 u78 78),Z158,Z158⟩,⟨(R u23 Z1163 23),Z5848,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 Z2315 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩,⟨⟨(R Z350 u87 87),(R Z5066 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1458,Z6334,Z1458,Z1458⟩,(R u49 Z2532 49),Z3756⟩,⟨⟨Z597,(R (R Z5252 u27 27) u91 91),Z597,Z597⟩,⟨(R u43 Z1802 43),(R (R Z6882 u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R (R Z2785 u86 86) u102 102),(R Z4152 u78 78)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z5679 u27 27) u91 91),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z2177,(R Z7065 u16 16),Z2177,Z2177⟩,(R u43 Z3005 43),(R Z4628 u102 102)⟩⟩,⟨⟨⟨Z188,Z4946,Z188,Z188⟩,⟨(R u22 Z1213 22),Z6030,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u45 Z2332 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3455⟩,⟨⟨Z387,(R (R (R Z5132 u27 27) u78 78) u91 91),Z387,Z387⟩,⟨(R u30 Z1535 30),Z6486,(R u30 Z1535 30),(R u30 Z1535 30)⟩,(R u113 Z2614 113),Z3828⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5296,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1887,(R Z6920 u16 16),Z1887,Z1887⟩,Z2830,Z4246⟩,⟨⟨Z1002,(R (R Z5700 u27 27) u91 91),Z1002,Z1002⟩,⟨(R u43 Z2223 43),(R (R Z7226 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3093,(R Z4733 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4793,Z35,Z35⟩,⟨(R (R Z1091 u86 86) u87 87),Z5768,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u43 Z2245 43),(R Z7316 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3158⟩,⟨⟨Z258,Z5020,Z258,Z258⟩,⟨(R u90 Z1335 90),(R (R Z6098 u64 64) u128 128),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7629 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3620⟩,⟨⟨(R u90 Z488 90),(R (R Z5167 u78 78) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1668,Z6718,Z1668,Z1668⟩,Z2671,Z3885⟩,⟨⟨Z808,Z5384,Z808,Z808⟩,⟨Z2022,Z6964,Z2022,Z2022⟩,(R u104 Z2876 104),(R (R Z4504 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4878 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1114 22),Z5803,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z2277 107),(R Z7358 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3237⟩,⟨⟨(R u23 Z317 23),Z5042,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1431,(R Z6246 u16 16),Z1431,Z1431⟩,⟨(R u113 Z2513 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩,⟨⟨(R u107 Z547 107),(R (R Z5196 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1754,Z6801,Z1754,Z1754⟩,(R u113 Z2726 113),(R (R Z4076 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5665 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 (R Z2097 u102 102) 104),Z7027,(R u104 (R Z2097 u102 102) 104),(R u104 (R Z2097 u102 102) 104)⟩,(R u90 Z2979 90),Z4576⟩⟩,⟨⟨⟨Z164,(R Z4917 u78 78),Z164,Z164⟩,⟨(R u23 Z1168 23),Z5858,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 Z2320 109),Z7399,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3394⟩,⟨⟨Z354,(R Z5079 u78 78),Z354,Z354⟩,⟨(R u93 Z1506 93),(R (R Z6348 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2552 113),Z3761⟩,⟨⟨Z612,(R (R Z5256 u27 27) u91 91),Z612,Z612⟩,⟨(R u107 Z1828 107),Z6889,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u23 Z2796 23),(R Z4168 u78 78)⟩,⟨⟨Z989,(R (R (R Z5685 u27 27) u91 91) u102 102),Z989,Z989⟩,⟨Z2203,(R (R Z7157 u64 64) u128 128),Z2203,Z2203⟩,(R u107 Z3031 107),(R Z4648 u102 102)⟩⟩,⟨⟨⟨Z192,(R (R Z4993 u27 27) u91 91),Z192,Z192⟩,⟨(R u22 Z1217 22),(R Z6040 u16 16),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u45 Z2336 45),Z7502,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨Z393,(R (R (R Z5136 u27 27) u78 78) u91 91),Z393,Z393⟩,⟨(R u23 Z1581 23),(R (R Z6568 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,Z2628,Z3847⟩,⟨⟨(R u30 Z688 30),Z5307,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u45 Z1899 45),(R Z6928 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2837 u87 87),Z4300⟩,⟨⟨Z1006,(R (R Z5704 u27 27) u91 91),Z1006,Z1006⟩,⟨(R u107 Z2227 107),Z7276,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3102,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4758 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z5754,Z1018,Z1018⟩,⟨(R u107 Z2234 107),(R Z7294 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z221 65),(R (R Z4998 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1246,Z6054,Z1246,Z1246⟩,⟨(R u109 Z2358 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3498⟩,⟨⟨(R u104 Z398 104),(R Z5152 u78 78),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1608,Z6674,Z1608,Z1608⟩,Z2648,Z3862⟩,⟨⟨(R Z748 u16 16),(R (R Z5358 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1964 u40 40),Z6933,(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2844,(R (R Z4480 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4845 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),Z5777,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨(R u43 Z2250 43),(R Z7327 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5026,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u90 Z1343 90),Z6140,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u104 Z2476 104),(R (R Z7651 u64 64) u128 128),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3641⟩,⟨⟨(R u90 Z501 90),(R Z5172 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1676 u128 128),(R (R Z6763 u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,Z2676,(R (R Z4003 u27 27) u91 91)⟩,⟨⟨Z813,(R Z5395 u102 102),Z813,Z813⟩,⟨(R u104 Z2080 104),Z6975,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R Z2888 u128 128),(R (R Z4511 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4887,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1156 23),(R Z5833 u102 102),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u45 Z2307 45),(R Z7381 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3263⟩,⟨⟨Z333,Z5052,Z333,Z333⟩,⟨(R u90 Z1451 90),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u113 Z2518 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3710⟩,⟨⟨Z573,Z5204,Z573,Z573⟩,⟨(R Z1779 u102 102),Z6824,(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u22 Z2754 22),Z4104⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5670 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7035 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u90 Z2988 90),Z4588⟩⟩,⟨⟨⟨Z177,Z4928,Z177,Z177⟩,⟨(R u23 (R u22 Z1205 22) 23),Z5954,(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨(R u109 Z2325 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3412⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5085 u78 78),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R (R u93 Z1514 93) u94 94),Z6404,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,(R u113 Z2557 113),Z3767⟩,⟨⟨Z617,Z5271,Z617,Z617⟩,⟨Z1853,Z6905,Z1853,Z1853⟩,(R u23 Z2805 23),(R (R Z4205 u27 27) u91 91)⟩,⟨⟨Z994,(R (R Z5692 u27 27) u91 91),Z994,Z994⟩,⟨(R u43 Z2212 43),(R Z7181 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3052,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4765 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,Z5760,Z1027,Z1027⟩,⟨(R u107 Z2238 107),(R Z7302 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z232 65),Z5012,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1250 u86 86) u87 87),Z6072,(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7574,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3581⟩,⟨⟨Z429,(R Z5159 u78 78),Z429,Z429⟩,⟨(R u30 Z1626 30),(R (R Z6698 u64 64) u128 128),(R u30 Z1626 30),(R u30 Z1626 30)⟩,Z2659,Z3874⟩,⟨⟨Z753,(R (R Z5362 u27 27) u91 91),Z753,Z753⟩,⟨(R Z1969 u40 40),Z6942,(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R Z2862 u64 64),(R (R Z4491 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1107 22),Z5785,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u107 Z2270 107),(R Z7336 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z5032 u102 102),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1353 90),Z6186,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u113 Z2506 113),Z7683,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3656⟩,⟨⟨(R u43 Z516 43),(R Z5181 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2680,Z4016⟩,⟨⟨Z823,Z5410,Z823,Z823⟩,⟨(R u104 Z2084 104),(R (R Z6981 u64 64) u128 128),(R u104 Z2084 104),(R u104 Z2084 104)⟩,Z2949,(R Z4558 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4905 u78 78),Z141,Z141⟩,⟨(R u23 Z1160 23),Z5841,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u45 Z2312 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3337⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1455 90),Z6302,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2527 49),(R (R Z7851 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3719⟩,⟨⟨(R Z588 u16 16),(R (R Z5249 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1784,(R (R Z6868 u64 64) u128 128),Z1784,Z1784⟩,(R Z2782 u86 86),(R Z4124 u78 78)⟩,⟨⟨(R u90 Z924 90),(R (R Z5676 u27 27) u91 91),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7054 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u90 Z2992 90),Z4608⟩⟩,⟨⟨⟨Z185,Z4942,Z185,Z185⟩,⟨(R u23 Z1209 23),Z5982,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2329,Z7432,Z2329,Z2329⟩,Z3451⟩,⟨⟨Z382,(R (R (R Z5129 u27 27) u78 78) u91 91),Z382,Z382⟩,⟨(R u93 Z1518 93),Z6478,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2603 113),Z3800⟩,⟨⟨(R u45 Z627 45),Z5282,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1863 u40 40),(R Z6917 u16 16),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2818,Z4220⟩,⟨⟨Z998,(R (R Z5696 u27 27) u91 91),Z998,Z998⟩,⟨(R u43 Z2217 43),Z7190,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3075 u64 64),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4781,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1034,(R Z5764 u102 102),Z1034,Z1034⟩,⟨Z2242,(R Z7308 u16 16),Z2242,Z2242⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z247,Z5016,Z247,Z247⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z6088,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7611 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3616⟩,⟨⟨Z472,(R Z5164 u78 78),Z472,Z472⟩,⟨Z1656,(R Z6715 u16 16),Z1656,Z1656⟩,Z2665,Z3882⟩,⟨⟨Z774,Z5381,Z774,Z774⟩,⟨(R Z2018 u40 40),Z6956,(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2867,(R (R Z4498 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4865,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1111 22),Z5798,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u107 Z2274 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z309,Z5036,Z309,Z309⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z6234 u16 16),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3680⟩,⟨⟨(R u43 Z530 43),(R Z5187 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1742,(R (R Z6792 u64 64) u128 128),Z1742,Z1742⟩,(R u113 Z2714 113),Z4044⟩,⟨⟨(R Z827 u78 78),Z5415,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u104 Z2094 104),(R (R Z7015 u64 64) u128 128),(R u104 Z2094 104),(R u104 Z2094 104)⟩,(R Z2972 u26 26),Z4568⟩⟩,⟨⟨⟨Z159,(R (R Z4913 u78 78) u102 102),Z159,Z159⟩,⟨(R u23 Z1165 23),Z5849,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u109 Z2316 109),(R Z7395 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3359⟩,⟨⟨(R Z351 u87 87),(R Z5067 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1459,Z6336,Z1459,Z1459⟩,(R u113 Z2549 113),Z3758⟩,⟨⟨Z602,(R (R Z5253 u27 27) u91 91),Z602,Z602⟩,⟨(R u107 Z1815 107),(R (R Z6883 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2786 u86 86) u102 102),(R Z4156 u78 78)⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R (R Z5681 u27 27) u91 91) u102 102),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2178,(R Z7066 u16 16),Z2178,Z2178⟩,(R u43 Z3011 43),(R Z4632 u102 102)⟩⟩,⟨⟨⟨Z189,Z4948,Z189,Z189⟩,⟨(R u22 Z1214 22),Z6032,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u45 Z2333 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨(R u104 Z389 104),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u30 (R u22 Z1539 22) 30),(R (R Z6490 u64 64) u128 128),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,(R u113 Z2616 113),Z3829⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5299,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1890,(R Z6922 u16 16),Z1890,Z1890⟩,Z2834,Z4248⟩,⟨⟨Z1003,(R (R Z5701 u27 27) u91 91),Z1003,Z1003⟩,⟨(R u43 Z2224 43),Z7234,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3099 u128 128),(R (R Z4739 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4839 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1096 22),Z5771,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u43 Z2246 43),(R Z7317 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u30 Z3176 30)⟩,⟨⟨(R u22 Z261 22),(R Z5021 u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 Z1336 90),(R (R Z6100 u64 64) u128 128),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7631 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3632⟩,⟨⟨Z489,(R (R Z5168 u78 78) u102 102),Z489,Z489⟩,⟨(R Z1672 u94 94),Z6719,(R Z1672 u94 94),(R Z1672 u94 94)⟩,Z2672,Z3886⟩,⟨⟨Z809,Z5386,Z809,Z809⟩,⟨(R u104 Z2026 104),Z6966,(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R u104 Z2878 104),(R (R Z4505 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4880 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 (R u22 Z1115 22) 30),Z5804,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨(R u107 Z2278 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u23 Z320 23),Z5043,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1432,(R Z6248 u16 16),Z1432,Z1432⟩,⟨(R u113 Z2514 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3686⟩,⟨⟨(R u107 Z551 107),Z5198,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1755,(R (R Z6805 u64 64) u128 128),Z1755,Z1755⟩,Z2734,Z4084⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5666 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 (R Z2098 u102 102) 104),(R (R Z7030 u64 64) u128 128),(R u104 (R Z2098 u102 102) 104),(R u104 (R Z2098 u102 102) 104)⟩,Z2983,Z4578⟩⟩,⟨⟨⟨Z165,(R Z4918 u78 78),Z165,Z165⟩,⟨Z1201,Z5859,Z1201,Z1201⟩,⟨(R u109 Z2321 109),Z7406,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3395⟩,⟨⟨Z356,(R (R Z5080 u78 78) u102 102),Z356,Z356⟩,⟨(R u93 Z1507 93),Z6354,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2553 113),Z3762⟩,⟨⟨Z613,(R (R Z5257 u27 27) u91 91),Z613,Z613⟩,⟨Z1833,Z6898,Z1833,Z1833⟩,(R u23 Z2797 23),(R Z4172 u78 78)⟩,⟨⟨Z990,(R (R (R Z5686 u27 27) u91 91) u102 102),Z990,Z990⟩,⟨Z2204,(R (R Z7171 u64 64) u128 128),Z2204,Z2204⟩,(R u107 Z3033 107),Z4676⟩⟩,⟨⟨⟨Z193,(R (R (R Z4994 u27 27) u91 91) u102 102),Z193,Z193⟩,⟨Z1219,Z6042,Z1219,Z1219⟩,⟨(R u45 Z2337 45),Z7507,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩,⟨⟨(R u104 Z394 104),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1582,(R (R Z6628 u64 64) u128 128),Z1582,Z1582⟩,Z2633,Z3858⟩,⟨⟨(R Z693 u16 16),Z5311,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u45 Z1905 45),(R Z6929 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R Z2838 u87 87),(R (R Z4473 u27 27) u91 91)⟩,⟨⟨Z1007,(R (R Z5705 u27 27) u91 91),Z1007,Z1007⟩,⟨(R u107 Z2229 107),(R (R Z7277 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3103 u128 128),Z4749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21617 ok21617)
