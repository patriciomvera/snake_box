import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s32871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 8781695110963702595632) (lf 57349)) (node (lf 8486322024707362447522) (lf 9371657637358869921808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 137451571396778) (lf 864785694508711980) (lf 137451571396778) (lf 137451571396778)) (node (lf 8389369941) (lf 765702099425329164) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432581) (lf 3375473) (lf 8781695118660283990078) (lf 84122371432581)) (node (lf 26941055131685) (lf 7084261376612771282968) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197728441) (lf 7822347328837284118582) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 134155988697100) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473615) (lf 1144021517937393688) (lf 3288473615) (lf 3288473615)) (node (lf 96218744414351) (lf 83571206193176) (lf 96218744414351) (lf 96218744414351)) (node (lf 876619) (lf 139646433460344) (lf 876619) (lf 876619)) (node (lf 1144045712428351662) (lf 1153012775078117412) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 972878684850667656) (lf 1008911880586788928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1387141674337452052) (lf 6715389554328785485864) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 119311307415701) (lf 1153011673687425032) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304358985967) (lf 8560136018197622521894) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335435) (lf 3375425) (lf 8781713126461723738162) (lf 1335435)) (node (lf 26940786647049) (lf 7600833256674315042832) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356146207) (lf 954857687324721196) (lf 35738356146207) (lf 35738356146207)) (node (lf 1013431976714764496) (lf 1062940778772611084) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476787339) (lf 3375485) (lf 8781713136357328388164) (lf 11476787339)) (node (lf 33538124849165) (lf 756688308603781144) (lf 33538124849165) (lf 33538124849165)) (node (lf 97926681115941660810297348) (lf 900825486912454720) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 1153011674090078222) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96766755192968) (lf 1144003926154002462) (lf 96766755192968) (lf 96766755192968)) (node (lf 35737416622121) (lf 7379472335485979164702) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967755) (lf 140752455024682) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 8707664933691781955620) (lf 1990771) (lf 1990771))) (node (node (lf 122058542669966) (lf 1144024267454660680) (lf 122058542669966) (lf 122058542669966)) (node (lf 101717107859607) (lf 7084369471799921393704) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777863) (lf 1098975075228844040) (lf 1777863) (lf 1777863)) (node (lf 3187075) (lf 8707655929791062081578) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 1153035866164822072) (lf 13221568645)) (node (lf 101716168335497) (lf 7822239221555506102288) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691307167) (lf 8265006131814288850990) (lf 106115691307167) (lf 106115691307167)) (node (lf 1990891) (lf 936845484885409804) (lf 1990891) (lf 1990891))) (node (node (lf 81605370723245044590043142) (lf 734173610343907344) (lf 1153051262549065832) (lf 81605370723245044590043142)) (node (lf 1062946280693907620) (lf 783709906099617816) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1646665) (lf 1144019866925105216) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1099005861957533710) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 954870334929666092) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751783081) (lf 7822239229252087496734) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465225) (lf 140753327775852) (lf 5436465225) (lf 5436465225)) (node (lf 8523800631) (lf 1153024869706203172) (lf 8523800631) (lf 8523800631))) (node (node (lf 352291) (lf 123156242071648) (lf 352291) (lf 352291)) (node (lf 66524816023607) (lf 900812292504485928) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 1153024867827154952) (lf 8120967257) (lf 8120967257)) (node (lf 3178765) (lf 140753864310826) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 8781587031169715273788) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 9371846788543219826704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4362592317) (lf 9371954891426951331886) (lf 4362592317) (lf 4362592317)) (node (lf 15638241445) (lf 1044938474622779404) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198697607) (lf 878288798956634136) (lf 113811198697607) (lf 113811198697607)) (node (lf 61027123585067) (lf 7600959361861928157208) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035269) (lf 9371900865823608832078) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735119) (lf 1153024868632461332) (lf 8523735119) (lf 8523735119))) (node (node (lf 6715326495144419672198) (lf 107214061633582) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11289920813158002606098) (lf 900806795214782494) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085524113) (lf 6789041405042750504968) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114816755) (lf 1153051257985663012) (lf 17114816755) (lf 17114816755))) (node (node (lf 1026913085091496068) (lf 7822104113566684741648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115288604825) (lf 8264925065921484406828) (lf 106115288604825) (lf 106115288604825)) (node (lf 104576584825608356753915930) (lf 1099008060578168840) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195173) (lf 1153024870511509552) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3277107) (lf 1099008063262523440) (lf 548875)) (node (lf 1384489) (lf 7084306408210998558736) (lf 1384489) (lf 1384489)) (node (lf 8389140541) (lf 7822320301741961707564) (lf 8389140541) (lf 8389140541)) (node (lf 1810645) (lf 846766893925957644) (lf 1810645) (lf 1810645))) (node (node (lf 110512261177481) (lf 3482023) (lf 1099008064202047550) (lf 110512261177481)) (node (lf 33538124898341) (lf 8264852997332330070040) (lf 33538124898341) (lf 33538124898341)) (node (lf 1153027620231151800) (lf 954863184614424630) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121032807) (lf 140753326931980) (lf 8121032807) (lf 8121032807))) (node (node (lf 26939175837705) (lf 878297595452440606) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971407) (lf 6420223629252828135454) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436383245) (lf 116010825220108) (lf 5436383245) (lf 5436383245)) (node (lf 7449976881) (lf 6936741473815424745508) (lf 7449976881) (lf 7449976881))) (node (node (lf 1802388) (lf 105564056027200) (lf 1802388) (lf 1802388)) (node (lf 31339772796967) (lf 7822194198753371848744) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 8560036922513145774088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304358887615) (lf 1153025969352065062) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 140753864376370) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 774698309066784784) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672815) (lf 9371954890327439704108) (lf 69823216672815) (lf 69823216672815)) (node (lf 843877) (lf 828755793682972684) (lf 843877) (lf 843877))) (node (node (lf 1140957195) (lf 3473789) (lf 140753864523844) (lf 1140957195)) (node (lf 90673421238059478307651596) (lf 7084324427007554584600) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 954873085387358340) (lf 927847084408291392) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449976939) (lf 1153018271159943182) (lf 7449976939) (lf 7449976939))) (node (node (lf 114361021636744) (lf 900827139132686376) (lf 114361021636744) (lf 114361021636744)) (node (lf 3288719377) (lf 774706005379743774) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 140752455090226) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 7674674287159932289060) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509813785) (lf 113262784872526) (lf 6509813785) (lf 6509813785)) (node (lf 135802505322663) (lf 819747499211669544) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 6936804508817045258248) (lf 2023635) (lf 2023635)) (node (lf 3285391) (lf 8560118005998136262698) (lf 3285391) (lf 3285391)))) (node (node (node (lf 882795696851320965) (lf 3457359) (lf 8781713129760258621496) (lf 882795696851320965)) (node (lf 128104984289445) (lf 9371765723749927010320) (lf 128104984289445) (lf 128104984289445)) (node (lf 12819292319) (lf 8265042160611307880494) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 140749299908620) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431691) (lf 864780748316999696) (lf 1153052362329145452) (lf 113809185431691)) (node (lf 1433647) (lf 7822239225953552613400) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 927851482723237960) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389500973) (lf 140753864081422) (lf 8389500973) (lf 8389500973))) (node (node (lf 2080579607) (lf 107213927415852) (lf 2080579607) (lf 2080579607)) (node (lf 97318390276241) (lf 9371765731446508404766) (lf 97318390276241) (lf 97318390276241)) (node (lf 663625) (lf 639585914816921608) (lf 663625) (lf 663625)) (node (lf 17114783927) (lf 7674728330355460833316) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 13087244408) (lf 1400995) (lf 1400995)) (node (lf 4362543129) (lf 954855488033030184) (lf 4362543129) (lf 4362543129)) (node (lf 8120901657) (lf 8707745983091911983112) (lf 8120901657) (lf 8120901657)) (node (lf 3293453) (lf 7010591507102250238000) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 8781695117560772362300) (lf 22541666230281)) (node (lf 10994466657705893576714) (lf 8265096187314162008080) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 35738222010417) (lf 7600923349557583544374) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547845) (lf 936853181466918924) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842263877932630150) (lf 878301993096364056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61027123585039) (lf 900803496679899160) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595131529) (lf 113258020143182) (lf 128106595131529) (lf 128106595131529)) (node (lf 110621361574202983892762670) (lf 8781713109969049321492) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3825410057) (lf 900827140072210486) (lf 3825410057) (lf 3825410057)) (node (lf 1089971177395601554) (lf 927828392979054622) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1008921229322158224) (lf 1098956383530893320) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056427) (lf 6789194543922755797030) (lf 2056427) (lf 2056427))) (node (node (lf 30239724199943) (lf 9371630615761105649680) (lf 30239724199943) (lf 30239724199943)) (node (lf 864792845495894168) (lf 7084369473998944649260) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056413) (lf 738668406630367244) (lf 2056413) (lf 2056413)) (node (lf 3211559) (lf 7674728336952530599984) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 140753864359984) (lf 1204357)) (node (lf 57727112241189) (lf 8264898028930557345808) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559213) (lf 9371846803936382615596) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 1044925280483049484) (lf 778271) (lf 778271))) (node (node (lf 7379454313395251101828) (lf 3408249) (lf 8560226106682844512324) (lf 7379454313395251101828)) (node (lf 59927477723179) (lf 6346436649659320827928) (lf 59927477723179) (lf 59927477723179)) (node (lf 565315) (lf 1008906380411404342) (lf 565315) (lf 565315)) (node (lf 7047028777) (lf 8707529813608332689422) (lf 7047028777) (lf 7047028777))) (node (node (lf 44533509398541) (lf 878307491057238046) (lf 44533509398541) (lf 44533509398541)) (node (lf 131404458745999) (lf 7822176178857304195102) (lf 131404458745999) (lf 131404458745999)) (node (lf 12249124497688330010636) (lf 17181696012) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7315726417) (lf 1153014974101405732) (lf 7315726417) (lf 7315726417))) (node (node (lf 14765490324) (lf 1144019866924638272) (lf 14765490324) (lf 14765490324)) (node (lf 93696104703966975552176150) (lf 9371720700947792756776) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974937) (lf 7674611221371986198536) (lf 974937) (lf 974937)) (node (lf 9408965512754617893054) (lf 1153049059096592422) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 1098981675519934520) (lf 4630585349)) (node (lf 57728185999369) (lf 7822203192758487072784) (lf 57728185999369) (lf 57728185999369)) (node (lf 11732696719070564040734) (lf 7084369475098456277038) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1925349) (lf 1044928579017981964) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3383707) (lf 1153049061915164752) (lf 1171471)) (node (lf 130304007577771) (lf 8264916047727113371672) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 954868682172563520) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 1153022669206519822) (lf 16846266603) (lf 16846266603))) (node (node (lf 945853788350218387) (lf 107213659013160) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3288702993) (lf 7379481342685233922078) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 134152767397944) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443654356) (lf 1098979475154468900) (lf 16443654356) (lf 16443654356))) (node (node (lf 4362280977) (lf 1008922875703066708) (lf 4362280977) (lf 4362280977)) (node (lf 9076626847213796245654) (lf 7822284270745919422504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 8560117987306438590472) (lf 2023575) (lf 2023575)) (node (lf 3514795) (lf 8707709972986590625834) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 1153052358839484472) (lf 2617368583)) (node (lf 101716705222793) (lf 8265006115321614434320) (lf 101716705222793) (lf 101716705222793)) (node (lf 17114325151) (lf 8265069182209072152622) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 846777889042399244) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938927759) (lf 1008913528579162128) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060971) (lf 9371765728147973521432) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877768) (lf 1008916275747618888) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906717868) (lf 1098975076034150420) (lf 15906717868) (lf 15906717868))) (node (node (lf 10671562903) (lf 1144021519279570988) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 8265006123018195828766) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 663569) (lf 828737101985054728) (lf 663569) (lf 663569)) (node (lf 1693419988264484920) (lf 8707800041680603316260) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 6778331173) (lf 5829855753602429288464) (lf 6778331173) (lf 6778331173)) (node (lf 8120639513) (lf 9371954888128416448552) (lf 8120639513) (lf 8120639513)) (node (lf 15101272265) (lf 8707800026287440527368) (lf 15101272265) (lf 15101272265)) (node (lf 3408153) (lf 1098979475959775280) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 1153051259596275772) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 1008885489422041104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 11806208975238779568176) (lf 864791192335286326) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449944167) (lf 1062957271447273484) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187857) (lf 927848735823216664) (lf 1187857) (lf 1187857)) (node (lf 131403519221931) (lf 927825094444171288) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443769540) (lf 1008922873085821012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773452495) (lf 6494001601647080685604) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101715094462613) (lf 1008913531129298998) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094058533) (lf 9371900839435329765406) (lf 4094058533) (lf 4094058533)) (node (lf 1745107) (lf 6493992579054663139336) (lf 1745107) (lf 1745107)) (node (lf 14020088513050138345532) (lf 1098975077242109990) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811120682653817520134) (lf 6715326490739862650896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685041835) (lf 8264961094718503436332) (lf 12685041835) (lf 12685041835)) (node (lf 2056403) (lf 936826793187459084) (lf 2056403) (lf 2056403)) (node (lf 3162411) (lf 1098986073029640240) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1098981675117281330) (lf 1204359)) (node (lf 31338833174537) (lf 6420241635954756255760) (lf 31338833174537) (lf 31338833174537)) (node (lf 1564735) (lf 927836089560449068) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 792724797103849484) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3506553) (lf 8707908145663846449220) (lf 1138699)) (node (lf 59926672416805) (lf 7379454317788934766616) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613893) (lf 7600959383852160712768) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 7010501416418004992014) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015049) (lf 1008913529518686238) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959233624260750) (lf 9371702681051725103134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 140751649669156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385143260479568) (lf 8560081973902582349860) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 4228112399) (lf 1008916280780783688) (lf 4228112399) (lf 4228112399)) (node (lf 101717107957911) (lf 8264925063722461151272) (lf 101717107957911) (lf 101717107957911)) (node (lf 974871) (lf 7231916385199915925512) (lf 974871) (lf 974871)) (node (lf 141304291655872) (lf 140753864278054) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 8707746009480191049784) (lf 2483200005)) (node (lf 128104447402149) (lf 9371729694952907980816) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114341567) (lf 819750798014988334) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 828759092217905164) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 3506559) (lf 1153052360450097232) (lf 43433863667727)) (node (lf 130304007577765) (lf 7084333434206809341976) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503843527) (lf 1008911877969543232) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 1153029266276384782) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876947) (lf 878307491996762156) (lf 10268876947) (lf 10268876947)) (node (lf 91880723694654925561987088) (lf 783713204902936606) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510223439) (lf 134154580164676) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 7674692301558441803812) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471254298640) (lf 116561319788628) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 4362543159) (lf 9371810772940340330536) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 1153022668803866632) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 8707800044979138199594) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 1098986073834946620) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 7822320286348798918672) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200551768223) (lf 954858786567913518) (lf 140200551768223) (lf 140200551768223)) (node (lf 6778560549) (lf 140749836845068) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955787) (lf 107212048400400) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637904994319) (lf 8265006119719660945432) (lf 34637904994319) (lf 34637904994319)) (node (lf 110514274869385) (lf 1144024264971583560) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960527) (lf 8707691946493453205524) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282159251) (lf 900827139535339566) (lf 12282159251) (lf 12282159251)) (node (lf 864788446778294416) (lf 7600959365160463040542) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510223377) (lf 1062924286097981448) (lf 6510223377) (lf 6510223377)) (node (lf 1693419987324829752) (lf 8707908128071660404772) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 125905424130181) (lf 6715299469142098378768) (lf 125905424130181) (lf 125905424130181)) (node (lf 66524279021593) (lf 7084333445201925619756) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007709) (lf 8781695088973470040072) (lf 1007709) (lf 1007709)) (node (lf 3359007) (lf 7674692308155511570480) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454791) (lf 3342691) (lf 1153029269497610302) (lf 92918464454791)) (node (lf 11745452171) (lf 1143993478646005776) (lf 11745452171) (lf 11745452171)) (node (lf 106115691389105) (lf 8265042165009354391606) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577798375) (lf 1062963868517138444) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898509) (lf 107212585238552) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015240155279) (lf 9371900836136794882072) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443769480) (lf 1144030862041382996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712696983758) (lf 7231871364596804927524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 828746454143238280) (lf 900825489529700416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094107669) (lf 86869741076510) (lf 4094107669) (lf 4094107669)) (node (lf 1744981) (lf 7674584199774221926408) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 8560118003799113007142) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100616656707719) (lf 7822131135164449013776) (lf 100616656707719) (lf 100616656707719)) (node (lf 16845791403) (lf 7379562415175108132908) (lf 16845791403) (lf 16845791403)) (node (lf 6510321749) (lf 1062930883167813644) (lf 6510321749) (lf 6510321749)) (node (lf 3326251) (lf 8781587024572645507120) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 1099005864239235120) (lf 90119)) (node (lf 8486285992611741450374) (lf 6346436645261274316816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 137451705614506) (lf 864785694777147436) (lf 137451705614506) (lf 137451705614506)) (node (lf 1024093) (lf 792723697592205324) (lf 1024093) (lf 1024093))) (node (node (lf 92918464454789) (lf 3408241) (lf 1099005865178759230) (lf 92918464454789)) (node (lf 33538393350187) (lf 7379409281792660979736) (lf 33538393350187) (lf 33538393350187)) (node (lf 141300197728433) (lf 8265069186607118663734) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577781927) (lf 140753058463756) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957263) (lf 756694358199435294) (lf 5435957263) (lf 5435957263)) (node (lf 131403384971431) (lf 1143997876692516888) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893197963) (lf 950373879711924232) (lf 13893197963) (lf 13893197963)) (node (lf 9372022478413690945710) (lf 6494019616045590200356) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 972878684850651272) (lf 1008913531800387648) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1387141674337337364) (lf 7084324435803647606824) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 134704738771093) (lf 6494001586253917896712) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304358985919) (lf 8707709970787567370278) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1099008063396741170) (lf 1597579)) (node (lf 57727649128485) (lf 7822194185559232315408) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956079) (lf 9371900847131911159852) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564942040) (lf 140748628738060) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624270987) (lf 3391869) (lf 1099008064604700740) (lf 13624270987)) (node (lf 59927477723173) (lf 9371702677753190219800) (lf 59927477723173) (lf 59927477723173)) (node (lf 117111478853765) (lf 9371846814931498893376) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108541313192) (lf 1098969578073276430) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 114358941237384) (lf 1144021518340046878) (lf 114358941237384) (lf 114358941237384)) (node (lf 26941189333009) (lf 7600833264370896437278) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858300559) (lf 950360688256548912) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 1098976176619536420) (lf 16577896691) (lf 16577896691))) (node (node (lf 999903581552427150) (lf 1144024269602144328) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 135802102669479) (lf 7379517376979811090472) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023641) (lf 6789203534629336137736) (lf 2023641) (lf 2023641)) (node (lf 3195139) (lf 1153018273038991402) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 8707908139066776682552) (lf 11074183301)) (node (lf 128105521160359) (lf 8264961079325340647440) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200686117039) (lf 864786794020339758) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925315) (lf 1062946276330831884) (lf 1925315) (lf 1925315))) (node (node (lf 81605370723245044522893318) (lf 878288798419763216) (lf 1153052362060709992) (lf 81605370723245044522893318)) (node (lf 1062952877965025450) (lf 783709906368053272) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 57729259986953) (lf 7822347338732888768584) (lf 57729259986953) (lf 57729259986953)) (node (lf 1024109) (lf 8781713106670514438158) (lf 1024109) (lf 1024109))) (node (node (lf 14295408773) (lf 1008900885470511148) (lf 14295408773) (lf 14295408773)) (node (lf 97318524493969) (lf 8264961087021922041886) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510223439) (lf 140753327874156) (lf 6510223439) (lf 6510223439)) (node (lf 17114783987) (lf 7674701308757696561188) (lf 17114783987) (lf 17114783987))) (node (node (lf 417827) (lf 123158389555296) (lf 417827) (lf 417827)) (node (lf 66524279136297) (lf 900812292772921384) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288921) (lf 7674701293364533772296) (lf 6510288921) (lf 6510288921)) (node (lf 3195149) (lf 7231925414389403238448) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 1098992670904811580) (lf 7305658333200028598407)) (node (lf 8560118009301034107016) (lf 7822347307946563190800) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738356228145) (lf 95665834098734) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443613413) (lf 1062952873400696844) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198828687) (lf 774708756306296856) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049810447) (lf 7822320290746845429784) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 1008919574282502222) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735087) (lf 1098992668220456980) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 95668451377198) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 9371846796239801221150) (lf 12282388627) (lf 12282388627)) (node (lf 123159329751240) (lf 7010402333927667777544) (lf 123159329751240) (lf 123159329751240)) (node (lf 17114816747) (lf 1099009161968861220) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026915284114751620) (lf 8264825971336519286800) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105565532897448) (lf 783720901215895596) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827037) (lf 1153051256106614792) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 8707718983484380266544) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 1153051258790969392) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 7379454313390888255504) (lf 26940786663461) (lf 26940786663461)) (node (lf 68723839311917) (lf 8265042159511796252716) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 855774093314916364) (lf 794719) (lf 794719))) (node (node (lf 110512261243017) (lf 3506545) (lf 1153051259730493502) (lf 110512261243017)) (node (lf 24741897609229) (lf 711652312061558808) (lf 24741897609229) (lf 24741897609229)) (node (lf 1153027620231151792) (lf 954863184882860086) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121032805) (lf 134156391399436) (lf 8121032805) (lf 8121032805))) (node (node (lf 44531361882121) (lf 819744752982736926) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015105872015) (lf 6715371534432717832222) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315529741) (lf 129756532932620) (lf 7315529741) (lf 7315529741)) (node (lf 7449944145) (lf 7010528450110397169700) (lf 7449944145) (lf 7449944145))) (node (node (lf 14765490324) (lf 107215269625920) (lf 14765490324) (lf 14765490324)) (node (lf 34638441930791) (lf 8264916056523206393896) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 8707610875103090622472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445881521099734106334) (lf 8707745999584586399782) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3178821) (lf 7010609525898806263864) (lf 1089541)) (node (lf 31339370061833) (lf 9371720687753653223440) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216672799) (lf 94566322470956) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 846770192460890124) (lf 876647) (lf 876647))) (node (node (lf 1140957189) (lf 3506557) (lf 8707908152260916215888) (lf 1140957189)) (node (lf 90673421238059478307602444) (lf 7379472332187444281368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026930679425286276) (lf 927847084676726848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 1098976175143141390) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 1008913530189774888) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605737) (lf 774706005648179230) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297862) (lf 1062965522885083192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 8560118002699601379364) (lf 16846315699) (lf 16846315699))) (node (node (lf 4362330129) (lf 113262784905294) (lf 4362330129) (lf 4362330129)) (node (lf 7010591510958326464662) (lf 819747499480105000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728663) (lf 7010591485112017682440) (lf 1728663) (lf 1728663)) (node (lf 3293443) (lf 8707691958588081111082) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3490127) (lf 1099008063799394360) (lf 1105927)) (node (lf 101716168319113) (lf 7379562399781945344016) (lf 101716168319113) (lf 101716168319113)) (node (lf 17114325175) (lf 900815591039369262) (lf 17114325175) (lf 17114325175)) (node (lf 1597603) (lf 1062947375842476044) (lf 1597603) (lf 1597603))) (node (node (lf 87420906365063) (lf 878307490117713936) (lf 140753864851564) (lf 87420906365063)) (node (lf 26941189349415) (lf 8264961083723387158552) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 8265096218100487585864) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906717924) (lf 1098968478964285460) (lf 15906717924) (lf 15906717924))) (node (node (lf 3691192343) (lf 94568939749420) (lf 3691192343) (lf 3691192343)) (node (lf 106114751766673) (lf 7379562407478526738462) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436416017) (lf 738665108095467528) (lf 5436416017) (lf 5436416017)) (node (lf 16577781943) (lf 8707745998485074772004) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 139651063988344) (lf 1466531) (lf 1466531)) (node (lf 8120705081) (lf 954855488301465640) (lf 8120705081) (lf 8120705081)) (node (lf 15101272277) (lf 1098986070345285640) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 7674674293757002055728) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 1153049060572987452) (lf 40133852274697)) (node (lf 10994736874783114616866) (lf 954842293893496848) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 4362575929) (lf 7822284278442500816950) (lf 4362575929) (lf 4362575929)) (node (lf 16443547813) (lf 1062953972912341004) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600842271574581174410) (lf 864780748853870616) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318524510375) (lf 9371846792941266337816) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668971721) (lf 1144027563506466894) (lf 128107668971721) (lf 128107668971721)) (node (lf 140203773485263) (lf 1099008061383475220) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5972893705) (lf 927848737836482614) (lf 5972893705) (lf 5972893705)) (node (lf 4094107699) (lf 8265096195010743402526) (lf 4094107699) (lf 4094107699)) (node (lf 123159329702032) (lf 6493920521460625080328) (lf 123159329702032) (lf 123159329702032)) (node (lf 1711436586065690716) (lf 7010555472807673069606) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88858040197222780681601030) (lf 6198817656675055681552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105565532782744) (lf 7379517379178834346028) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827019) (lf 792711602964119564) (lf 1827019) (lf 1827019)) (node (lf 3227943) (lf 8560172052492199690288) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 8707691962986127622194) (lf 1335429)) (node (lf 31339370061863) (lf 756683910288834576) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581245) (lf 7822347323339725979692) (lf 1581245) (lf 1581245)) (node (lf 1843423) (lf 1062939679260966924) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793297612932) (lf 3424633) (lf 8781587035567761784900) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 6420223625954293252120) (lf 59926403964941) (lf 59926403964941)) (node (lf 1614019) (lf 9371954895824997842998) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 1098959682468478990) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288473609) (lf 927848736225869854) (lf 3288473609) (lf 3288473609)) (node (lf 7010555477762724118670) (lf 8264898036627138740254) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285802479628) (lf 140752454844436) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7315726385) (lf 6936768495413189017636) (lf 7315726385) (lf 7315726385))) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407757334) (lf 6715398561528040243240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974931) (lf 6567833598545164107784) (lf 974931) (lf 974931)) (node (lf 141304358772929) (lf 8781713119864653971494) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1153024871048380472) (lf 1409392645)) (node (lf 97318121824421) (lf 8264925050528321617936) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575607) (lf 7379517380278345973806) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1062942977795899404) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3408255) (lf 8781713142954398154832) (lf 25840603766799)) (node (lf 103915460059301) (lf 774702706844860440) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302198343) (lf 954868682440998976) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 1098981672701362190) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 864785690750451747) (lf 1220629) (lf 1220629)) (node (lf 4362477609) (lf 7822203200455068467230) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092016033906830) (lf 1062965523153518652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 134706416615636) (lf 1153022670682914852) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6509764625) (lf 1008922877850550356) (lf 6509764625) (lf 6509764625)) (node (lf 9076653869361651826838) (lf 8265006128515753967656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002143725928598) (lf 8707691939896383438856) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3547567) (lf 1153024870108856362) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 140753864425528) (lf 9597689991)) (node (lf 128105521225897) (lf 864770301345923088) (lf 128105521225897) (lf 128105521225897)) (node (lf 105015642808479) (lf 927837188803641390) (lf 105015642808479) (lf 105015642808479)) (node (lf 7047258181) (lf 1044936275599491084) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124972175) (lf 89619862323216) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994343) (lf 7379562404179991855128) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485861384) (lf 1008916276016054344) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307833233580) (lf 1153018271562596372) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268893319) (lf 819750800632234030) (lf 10268893319) (lf 10268893319)) (node (lf 797232803100295312) (lf 864777997927317534) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510223433) (lf 855758700151930888) (lf 6510223433) (lf 6510223433)) (node (lf 1693419988264353848) (lf 8781587017975575740452) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 88255274378863047984037892) (lf 6198790635077291409424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953443865) (lf 92367299215400) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 8781587002582412951560) (lf 15101272217) (lf 15101272217)) (node (lf 3473689) (lf 1153022671488221232) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 1153052359107919932) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 1008885489690476560) (lf 11745468587) (lf 11745468587)) (node (lf 106115691421881) (lf 9371810780636921724982) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274535) (lf 134153572483084) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 954870333587488792) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015240155303) (lf 8265096191712208519192) (lf 105015240155303) (lf 105015240155303)) (node (lf 7969930299079227113608) (lf 9371954912317672259668) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773452463) (lf 6789149506826970382372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094446217) (lf 107214598504502) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094058517) (lf 1008893186003435550) (lf 4094058517) (lf 4094058517)) (node (lf 1728707) (lf 6789140484234552836104) (lf 1728707) (lf 1728707)) (node (lf 1711436585126035516) (lf 8707664934791293583398) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 88859811120685952352403462) (lf 7084261372214724771856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16845873323) (lf 819749698234925100) (lf 16845873323) (lf 16845873323)) (node (lf 2056395) (lf 1062927584632881164) (lf 2056395) (lf 2056395)) (node (lf 3195179) (lf 1153029268558086192) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335431) (lf 3162431) (lf 1153024870645727282) (lf 1335431)) (node (lf 57728185999399) (lf 6715389541134645952528) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356211759) (lf 9371873825534146887724) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 846767993437601804) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3539321) (lf 8781695121958818873412) (lf 1006739467)) (node (lf 33538393350157) (lf 7822176175558769311768) (lf 33538393350157) (lf 33538393350157)) (node (lf 5704851525) (lf 7822320312737077985344) (lf 5704851525) (lf 5704851525)) (node (lf 128108541542600) (lf 7231862345302922264590) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697059465) (lf 107212987891742) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450033) (lf 6420241643651337650206) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 140752454975524) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385143260282928) (lf 8707655926492527198244) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 86441664369572064459407374) (lf 109964249989192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 135802102669491) (lf 783718702192640040) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038938879508502) (lf 7674638242969750470664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304291655872) (lf 6789194546121779052586) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 1153029269094957112) (lf 4630814725)) (node (lf 101716705222823) (lf 7084369458605781860368) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691372719) (lf 7379562416274619760686) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990887) (lf 846773490995822604) (lf 1990887) (lf 1990887))) (node (node (lf 81605370651179753903570950) (lf 3539327) (lf 140753864622160) (lf 81605370651179753903570950)) (node (lf 130304812916909) (lf 7379481339386699038744) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893165191) (lf 9371954901322555981888) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 8560226076996030562318) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408787) (lf 900814494413422636) (lf 14295408787) (lf 14295408787)) (node (lf 97318524526761) (lf 7084369466302363254814) (lf 97318524526761) (lf 97318524526761)) (node (lf 663631) (lf 140751649931332) (lf 663631) (lf 663631)) (node (lf 8121147507) (lf 8560136017098110894116) (lf 8121147507) (lf 8121147507))) (node (node (lf 1297089473536000016) (lf 1144030866671910996) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 3825655849) (lf 7600959370658021179432) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 7231970428395444469768) (lf 8120901717) (lf 8120901717)) (node (lf 3260681) (lf 1153035865225297962) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 1153029269363392572) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 8265042144118633463824) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9371810785588483047582) (lf 9371900848231422787630) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906709733) (lf 855787287454646284) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198697611) (lf 1144003925214478352) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637770743847) (lf 864774699392434200) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035271) (lf 1144024264971616328) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960495) (lf 1098979474080727060) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671546503) (lf 927848737299611694) (lf 10671546503) (lf 10671546503)) (node (lf 1466419) (lf 7822320294045380313118) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 140746615259144) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056315) (lf 1153049058962374692) (lf 2056315) (lf 2056315))) (node (node (lf 774711505958748292) (lf 7084234350616960499728) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115288719529) (lf 7379481350381815316524) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007699) (lf 1099005861554880520) (lf 1007699) (lf 1007699)) (node (lf 3473695) (lf 8560136023695180660784) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92919001325703) (lf 3342697) (lf 8707800055974254477374) (lf 92919001325703)) (node (lf 15772016811) (lf 1143993478646038544) (lf 15772016811) (lf 15772016811)) (node (lf 141300197744825) (lf 900819989085880374) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 134154377887756) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973577) (lf 89620399226904) (lf 1140973577) (lf 1140973577)) (node (lf 131404458762415) (lf 1008889887468552216) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443753096) (lf 123153624793184) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1144045712696983726) (lf 7674593222366639472676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 972861642219094152) (lf 900827140743299136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825508373) (lf 1144001175227400222) (lf 3825508373) (lf 3825508373)) (node (lf 12544200349672429731908) (lf 8560027915313891016712) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14093884496544365527102) (lf 8707691956389057855526) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875364007) (lf 8264852992934283558928) (lf 127005875364007) (lf 127005875364007)) (node (lf 104466222563498) (lf 7600923344060025405484) (lf 104466222563498) (lf 104466222563498)) (node (lf 794717) (lf 134150350864396) (lf 794717) (lf 794717)) (node (lf 3457325) (lf 1098992670099505200) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3326257) (lf 1153049059767681072) (lf 155655)) (node (lf 8486322021408760414342) (lf 6420223621556246741008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548349) (lf 9371810775139363586092) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 801730896981164044) (lf 15101305045) (lf 15101305045))) (node (node (lf 92919001391241) (lf 3441009) (lf 1153049060707205182) (lf 92919001391241)) (node (lf 26941055131661) (lf 7600770210677578252312) (lf 26941055131661) (lf 26941055131661)) (node (lf 141300197695665) (lf 927841587118587958) (lf 141300197695665) (lf 141300197695665)) (node (lf 15503777959) (lf 1071986461069115404) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398543) (lf 878296495940796446) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015105904783) (lf 1143997876692549656) (lf 105015105904783) (lf 105015105904783)) (node (lf 1053955576127045770) (lf 1004417075240370184) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449976937) (lf 6567806592340562624548) (lf 7449976937) (lf 7449976937))) (node (node (lf 14832607381) (lf 105564055994432) (lf 14832607381) (lf 14832607381)) (node (lf 1499191) (lf 7379472340983537303592) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 6789149491433807593480) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304358953199) (lf 1153024869840420902) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335443) (lf 3440961) (lf 1153051258925187122) (lf 1335443)) (node (lf 31338833158153) (lf 8264916043329066860560) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823350956063) (lf 1008900882584829996) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564942032) (lf 792726996127137804) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624500363) (lf 3416479) (lf 1153051260133146692) (lf 13624500363)) (node (lf 59926403915789) (lf 6420241640352802766872) (lf 59926403915789) (lf 59926403915789)) (node (lf 125907571875973) (lf 7822347334334842257472) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108407095464) (lf 7674638246268285353998) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 936845489248256136) (lf 774711505823563816) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3288719401) (lf 7822194193255813709854) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967751) (lf 134154580000816) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 1153019372147982372) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080579601) (lf 954876383787122766) (lf 2080579601) (lf 2080579601)) (node (lf 135801968418983) (lf 7822239234749645635624) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777815) (lf 7674647250169005228040) (lf 1777815) (lf 1777815)) (node (lf 3219847) (lf 8707664936990316838954) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 1099005864776106040) (lf 13221666949)) (node (lf 101716705222821) (lf 819734305072136208) (lf 101716705222821) (lf 101716705222821)) (node (lf 140200686117023) (lf 864786794288775214) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 1071953475719790604) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 783715955024183312) (lf 140753864818792) (lf 87420906365067)) (node (lf 1062952877763674276) (lf 7084369463003828371480) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874309) (lf 8265069196502723313736) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389500973) (lf 1099008060980822030) (lf 8389500973) (lf 8389500973))) (node (node (lf 954846693886673028) (lf 1008913530458210348) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106114751783057) (lf 819742001653530654) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465169) (lf 17181868243) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 8707718976887310499876) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 1144037461594194016) (lf 1351843) (lf 1351843)) (node (lf 66524279136281) (lf 927833890268758056) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901705) (lf 1153025967338799112) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 1098976177424842800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1153035866433257532) (lf 1122313)) (node (lf 1400875) (lf 8265069165716397735952) (lf 1400875) (lf 1400875)) (node (lf 4362592313) (lf 1144009971320455214) (lf 4362592313) (lf 4362592313)) (node (lf 15906676933) (lf 1071960072789655564) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 878296495538143256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637770711055) (lf 8265042148516679974936) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906181) (lf 1008919574550937678) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449731119) (lf 1153035863748902932) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677893641) (lf 107214061666350) (lf 1677893641) (lf 1677893641)) (node (lf 16308953267) (lf 7822347315643144585246) (lf 16308953267) (lf 16308953267)) (node (lf 114912791167120) (lf 7674485120582419595272) (lf 114912791167120) (lf 114912791167120)) (node (lf 2089211) (lf 1153052357497307172) (lf 2089211) (lf 2089211))) (node (node (lf 1368103) (lf 684626316250775568) (lf 1368103) (lf 1368103)) (node (lf 105565532897432) (lf 783720901484331052) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810643) (lf 1153052355618258952) (lf 1810643) (lf 1810643)) (node (lf 3309861) (lf 1098982774494707760) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1099009162774167600) (lf 1106053)) (node (lf 31338833174565) (lf 7600815242275805528080) (lf 31338833174565) (lf 31338833174565)) (node (lf 8389107757) (lf 900814491527741484) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 882795691481792524) (lf 778319) (lf 778319))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 1153052359242137662) (lf 6198790635083801870468)) (node (lf 59926403964965) (lf 711652312329994264) (lf 59926403964965) (lf 59926403964965)) (node (lf 1153027620231119024) (lf 9371900852629469298742) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121032777) (lf 140753461166092) (lf 8121032777) (lf 8121032777))) (node (node (lf 3288473613) (lf 878301993499017246) (lf 3288473613) (lf 3288473613)) (node (lf 131404458746023) (lf 7084306415907579953182) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315431437) (lf 16376291340) (lf 7315431437) (lf 7315431437)) (node (lf 7449944113) (lf 8560054952304818077732) (lf 7449944113) (lf 7449944113))) (node (node (lf 1802428) (lf 1144019866924613667) (lf 1802428) (lf 1802428)) (node (lf 34638307680295) (lf 774711502937882664) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 1153012773199069192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445881521099733975230) (lf 8560226090190170095654) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3195205) (lf 8560136028093227171896) (lf 872488965)) (node (lf 57728186064937) (lf 6715398548333900709904) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216607263) (lf 1144008871808794668) (lf 69823216607263) (lf 69823216607263)) (node (lf 106994141370981130044981282) (lf 855777391849848844) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3020038157) (lf 3539325) (lf 8781695128555888640080) (lf 3020038157)) (node (lf 97318390292645) (lf 7600833261072361553944) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 9371873836529263165504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 8707691943194918322190) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 92369916461096) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 9371720695450234617886) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 134152767299640) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 134706416615636) (lf 8707691955289546227748) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6509813777) (lf 1144027565989544014) (lf 6509813777) (lf 6509813777)) (node (lf 9076653869361651925158) (lf 9371765736944066543656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826967) (lf 7231952413996934955016) (lf 1826967) (lf 1826967)) (node (lf 3350935) (lf 1153022671085568042) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 1153051259327840312) (lf 1006706695)) (node (lf 128105521160357) (lf 7600923328666862616592) (lf 128105521160357) (lf 128105521160357)) (node (lf 12819226783) (lf 900815591307804718) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 134152364376076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387271) (lf 900827137522073616) (lf 140753864867950) (lf 96216999387271)) (node (lf 34637904994347) (lf 819738703118647320) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877828) (lf 954873080219074632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130307833233580) (lf 1153011674492731412) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3691241495) (lf 107213927448620) (lf 3691241495) (lf 3691241495)) (node (lf 106114751733905) (lf 7600923336363444011038) (lf 106114751733905) (lf 106114751733905)) (node (lf 794705) (lf 765686706262343688) (lf 794705) (lf 794705)) (node (lf 1144050111280365750) (lf 8781532974780047196196) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351717) (lf 139648916504700) (lf 1351717) (lf 1351717)) (node (lf 3825541145) (lf 1008898683561574440) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 1153029265873731592) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 8560118009296671146032) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 8781713131959281877052) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 954842294161932304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362575921) (lf 8265006136212335362102) (lf 4362575921) (lf 4362575921)) (node (lf 15369543845) (lf 134153169780748) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574581174406) (lf 878307490654584856) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 7822347312344609701912) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311039013001) (lf 1144027563506499662) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773485231) (lf 1153051256911921172) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252196339615170568) (lf 954870335600754742) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825623077) (lf 954849990474891294) (lf 3825623077) (lf 3825623077)) (node (lf 1728595) (lf 7674512142180183867400) (lf 1728595) (lf 1728595)) (node (lf 1711436586065690684) (lf 7674638259462424887334) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88859811120685952419553314) (lf 6346391609265000529936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819341491) (lf 7600878308063751618604) (lf 12819341491) (lf 12819341491)) (node (lf 2056415) (lf 828740400519954444) (lf 2056415) (lf 2056415)) (node (lf 3260711) (lf 8707746005082144538672) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1098979476093993010) (lf 1597573)) (node (lf 26940786663433) (lf 756683910557270032) (lf 26940786663433) (lf 26940786663433)) (node (lf 1548461) (lf 8265069181109560524844) (lf 1548461) (lf 1548461)) (node (lf 1827023) (lf 1071946878649925644) (lf 1827023) (lf 1827023))) (node (node (lf 7379454317793767399558) (lf 3449251) (lf 1098992671441682500) (lf 7379454317793767399558)) (node (lf 33538393350181) (lf 6715371531134182948888) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630403) (lf 100063880609846) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 6125057700878335901710) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957257) (lf 954870333990141982) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 756691606870229022) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285802430476) (lf 1004399484933111844) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7315529777) (lf 7231916400593078714404) (lf 7315529777) (lf 7315529777))) (node (node (lf 2080595983) (lf 927851487487967304) (lf 2080595983) (lf 2080595983)) (node (lf 105015777091763) (lf 7084333443002902364200) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 6789194527430081380360) (lf 974919) (lf 974919)) (node (lf 17249059040) (lf 1099008062591434790) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 8707718987882426777656) (lf 2483134469)) (node (lf 101716168335525) (lf 783705508053106704) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953575599) (lf 7822239238048180518958) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 140748897206284) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3441023) (lf 1099008065410007120) (lf 43432789811215)) (node (lf 130303739125925) (lf 774702707113295896) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893181639) (lf 9371900858127027437632) (lf 13893181639) (lf 13893181639)) (node (lf 15906726059) (lf 1153024868229808142) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704425491) (lf 864785697394393132) (lf 5704425491) (lf 5704425491)) (node (lf 3288670225) (lf 8264925058224903012382) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 140751649865788) (lf 1712209) (lf 1712209)) (node (lf 134706416615636) (lf 7010609514903689986084) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6510092313) (lf 116561319755860) (lf 6510092313) (lf 6510092313)) (node (lf 9076653868811560468630) (lf 864783495485456424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 8781478916191355863048) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 8707718980185845383210) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 1098982775300014140) (lf 11208302727)) (node (lf 128104984289417) (lf 864770301614358544) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200551833775) (lf 927837189072076846) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047258149) (lf 1062950674377408524) (lf 7047258149) (lf 7047258149))) (node (node (lf 113811198713999) (lf 107212048367632) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189316623) (lf 7600923333064909127704) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 9371954905720602493000) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906668716) (lf 1098976175545794580) (lf 15906668716) (lf 15906668716))) (node (node (lf 12282175639) (lf 878301994572759086) (lf 12282175639) (lf 12282175639)) (node (lf 864788446912544912) (lf 864777998195752990) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750363153) (lf 882780298318807048) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872496543862660726840) (lf 1098992669294198820) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 95119098552453) (lf 6346364587667236257808) (lf 95119098552453) (lf 95119098552453)) (node (lf 66524816023593) (lf 1144006672785539112) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564270233) (lf 1098992667415150600) (lf 14564270233) (lf 14564270233)) (node (lf 3490073) (lf 7010609521500759752752) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605869319544422404) (lf 3228003) (lf 140753864458300) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 9371954874934276915216) (lf 11611234443) (lf 11611234443)) (node (lf 106115691421873) (lf 7600959378354602573878) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449927719) (lf 140750642249740) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973581) (lf 1008913529116033048) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 954846691940007960) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 116556555026516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407143362735) (lf 6936723459416915230756) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 119307280490633) (lf 100066497888310) (lf 119307280490633) (lf 119307280490633)) (node (lf 3422855189) (lf 1008893186271871006) (lf 3422855189) (lf 3422855189)) (node (lf 1990867) (lf 6936714436824497684488) (lf 1990867) (lf 1990867)) (node (lf 2089087) (lf 6936804525309719674918) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 7379409277394614468624) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819259563) (lf 819749698503360556) (lf 12819259563) (lf 12819259563)) (node (lf 1126021967398977738) (lf 134149948162060) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3244331) (lf 8560226095687728234544) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3244351) (lf 1098992670233722930) (lf 1597575)) (node (lf 57727112241161) (lf 7084324422609508073488) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356211743) (lf 8265096202707324796972) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 855775192826560524) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885787659) (lf 3187075) (lf 1099005865581412420) (lf 2885787659)) (node (lf 59927477755949) (lf 8264898033328603856920) (lf 59927477755949) (lf 59927477755949)) (node (lf 6778593349) (lf 8265042170506912530496) (lf 6778593349) (lf 6778593349)) (node (lf 128108541542568) (lf 7674584203072756809742) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114910844559503) (lf 89620801880094) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416622125) (lf 6715389548831227346974) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 1062965521677123622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657385142991847472) (lf 1098975077107892260) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 122056462221454) (lf 109962102538312) (lf 122056462221454) (lf 122056462221454)) (node (lf 105015777091751) (lf 783718702461075496) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 8560081958509419560968) (lf 1777875) (lf 1777875)) (node (lf 141304291655872) (lf 6936768498711723900970) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10000343173) (lf 3440973) (lf 8560226100085774745656) (lf 10000343173)) (node (lf 97318121824393) (lf 7379517363785671557136) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691372703) (lf 7600923345159537033262) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 855780690384781324) (lf 1892547) (lf 1892547))) (node (node (lf 81605370723237347941498886) (lf 734170311808974864) (lf 8781713156148537688168) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 7822203197156533583896) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503777927) (lf 105561438748736) (lf 15503777927) (lf 15503777927)) (node (lf 16846250155) (lf 1098992667817803790) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876933) (lf 927848737165393964) (lf 10268876933) (lf 10268876933)) (node (lf 106114751783085) (lf 7379517371482252951582) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465169) (lf 140752455336016) (lf 5436465169) (lf 5436465169)) (node (lf 8523817079) (lf 8707709969688055742500) (lf 8523817079) (lf 8523817079))) (node (node (lf 303139) (lf 123156242038880) (lf 303139) (lf 303139)) (node (lf 3825655833) (lf 7822320299542938452008) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 7674692286165279014920) (lf 5973385241) (lf 5973385241)) (node (lf 3293449) (lf 1153051258388316202) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 8560226102284798001212) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 900799098364952592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1581121) (lf 1008901982096457774) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 882808885621522444) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 1144021517400522768) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841409253391) (lf 864774699660869656) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 954876378753957966) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927759) (lf 1153022669609173012) (lf 7449927759) (lf 7449927759))) (node (node (lf 12282224791) (lf 954870335063883822) (lf 12282224791) (lf 12282224791)) (node (lf 3691405331) (lf 8265042151815214858270) (lf 3691405331) (lf 3691405331)) (node (lf 114912858284177) (lf 6051171642093026263048) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523849851) (lf 8781713118765142343716) (lf 8523849851) (lf 8523849851))) (node (node (lf 1026915284316102818) (lf 7379382255796850196496) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115288719513) (lf 7600842279266732589100) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007691) (lf 1153049057083326472) (lf 1007691) (lf 1007691)) (node (lf 3277089) (lf 8707709976285125509168) (lf 3277089) (lf 3277089)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 1153035866567475262) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 6198817661073102192664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 141300197744817) (lf 900819989354315830) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257831) (lf 140751447654412) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 107212585271320) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403519221903) (lf 1008889887736987672) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 1144037459111116896) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 8560036937906308562980) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 972878684850667668) (lf 927848738507571264) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4093943829) (lf 1144001175227432990) (lf 4093943829) (lf 4093943829)) (node (lf 102762089264516544363790356) (lf 8707601867903835865096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14093884494345342271550) (lf 1098979475288686630) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 127005875298439) (lf 711647914015047696) (lf 127005875298439) (lf 127005875298439)) (node (lf 137451705696434) (lf 7822284272944942678060) (lf 137451705696434) (lf 137451705696434)) (node (lf 8389402717) (lf 140747420631052) (lf 8389402717) (lf 8389402717)) (node (lf 3178801) (lf 1153035865627951152) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548871) (lf 3227955) (lf 8781713125362212110384) (lf 548871)) (node (lf 8486322024707295297670) (lf 6715371526736136437776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362575917) (lf 7600959372857044434988) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 828752495148040204) (lf 1843421) (lf 1843421))) (node (node (lf 110511187435657) (lf 3457393) (lf 8781713133058793504830) (lf 110511187435657)) (node (lf 59926672416811) (lf 7822131139562495524888) (lf 59926672416811) (lf 59926672416811)) (node (lf 869299194305118384) (lf 8265096208204882935862) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 134156257165324) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 783715955963707422) (lf 1140957193) (lf 1140957193)) (node (lf 131404458746027) (lf 6346436652957855711262) (lf 131404458746027) (lf 131404458746027)) (node (lf 7315529797) (lf 116009482878988) (lf 7315529797) (lf 7315529797)) (node (lf 7449976913) (lf 6789167521225479897124) (lf 7449976913) (lf 7449976913))) (node (node (lf 1540244) (lf 107215269593152) (lf 1540244) (lf 1540244)) (node (lf 34638441930803) (lf 7600833269868454576168) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 7674593206973476683784) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358953151) (lf 1098982773823619110) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597587) (lf 3522881) (lf 1153052358436831282) (lf 1597587)) (node (lf 57728185999397) (lf 774698308798349328) (lf 57728185999397) (lf 57728185999397)) (node (lf 34638307647519) (lf 1008900882853265452) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564909264) (lf 801734195516096524) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 111062084075659) (lf 3441021) (lf 1153052359644790852) (lf 111062084075659)) (node (lf 59927477723149) (lf 6715389545532692463640) (lf 59927477723149) (lf 59927477723149)) (node (lf 1026937276696404162) (lf 8265069192104676802624) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 1098975075631497230) (lf 1925227) (lf 1925227))) (node (node (lf 114361021636750) (lf 878296496611885096) (lf 114361021636750) (lf 114361021636750)) (node (lf 4362477615) (lf 8264916051025648255006) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967695) (lf 140751649767472) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662515) (lf 6936804524210208047140) (lf 16443662515) (lf 16443662515))) (node (node (lf 4362330137) (lf 1008919579315667022) (lf 4362330137) (lf 4362330137)) (node (lf 105015642742935) (lf 8264961092519480180776) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 8707664918298619166728) (lf 1728711) (lf 1728711)) (node (lf 3252619) (lf 6936804527508742930474) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 1153049060304551992) (lf 13221798021)) (node (lf 97318121808009) (lf 819734305340571664) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819292335) (lf 9371810776238875213870) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 134152230141964) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 878297594512916496) (lf 1099009166800699500) (lf 96216999387275)) (node (lf 1062952877965025444) (lf 7379517368183718068248) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535120437257) (lf 927851482454802504) (lf 44535120437257) (lf 44535120437257)) (node (lf 892973) (lf 1099009160492466190) (lf 892973) (lf 892973))) (node (node (lf 1237015) (lf 94568939716652) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 819742001921966110) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223433) (lf 17181868255) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 1153025969217847332) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 1144037463741677664) (lf 1368227) (lf 1368227)) (node (lf 4362543145) (lf 8265096200508301541416) (lf 4362543145) (lf 4362543145)) (node (lf 5973286937) (lf 7674728314962298044424) (lf 5973286937) (lf 5973286937)) (node (lf 3260685) (lf 6936804530807277813808) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40133852209157) (lf 3375457) (lf 8707908141265799938108) (lf 40133852209157)) (node (lf 58827026571307) (lf 927820696397660176) (lf 58827026571307) (lf 58827026571307)) (node (lf 4362592305) (lf 7379562420672666271798) (lf 4362592305) (lf 4362592305)) (node (lf 15906676901) (lf 140750105313292) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600770206283894702214) (lf 878297595049787416) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61027123585063) (lf 900803496411463704) (lf 61027123585063) (lf 61027123585063)) (node (lf 119310502109321) (lf 9371954909019137376334) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438094895) (lf 1153049057888632852) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3825410069) (lf 1144009973803499566) (lf 3825410069) (lf 3825410069)) (node (lf 16308920467) (lf 927828392710619166) (lf 16308920467) (lf 16308920467)) (node (lf 123159329751184) (lf 8559928836122088685576) (lf 123159329751184) (lf 123159329751184)) (node (lf 2056435) (lf 140753864261668) (lf 2056435) (lf 2056435))) (node (node (lf 30239724216359) (lf 684626316519211024) (lf 30239724216359) (lf 30239724216359)) (node (lf 101717040758936) (lf 9371729710346070769708) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810635) (lf 140753864032264) (lf 1810635) (lf 1810635)) (node (lf 3162407) (lf 1153025970023153712) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1153052358302613552) (lf 1138821)) (node (lf 22542605918217) (lf 7822176171160722800656) (lf 22542605918217) (lf 22542605918217)) (node (lf 1423205656265465900) (lf 900814491796176940) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1040479) (lf 936838887815544844) (lf 1040479) (lf 1040479))) (node (node (lf 7379382255801213173892) (lf 3375481) (lf 140753864474686) (lf 7379382255801213173892)) (node (lf 33538124898317) (lf 9371657641756916432920) (lf 33538124898317) (lf 33538124898317)) (node (lf 1153027620096901296) (lf 1008906380142968886) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8121032745) (lf 17181868044) (lf 8121032745) (lf 8121032745))) (node (node (lf 5435957261) (lf 864780749256523806) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 7379454321087469649950) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285802479684) (lf 17181597708) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7449747505) (lf 8707628904894762926116) (lf 7449747505) (lf 7449747505))) (node (node (lf 14765490324) (lf 1144019869408149568) (lf 14765490324) (lf 14765490324)) (node (lf 93696104730989123407855638) (lf 774711503206318120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 6789167505832317108232) (lf 729159) (lf 729159)) (node (lf 9445881521099197104318) (lf 1153035864956862502) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 8707709980683172020280) (lf 2483101701)) (node (lf 57727649128457) (lf 7084333429808762830864) (lf 57727649128457) (lf 57727649128457)) (node (lf 11732696719620923899950) (lf 1144008871808827436) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1892581) (lf 936842186350477324) (lf 1892581) (lf 1892581))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 1099005866386718800) (lf 9887652990688889487364)) (node (lf 103915728511147) (lf 7822194189957278826520) (lf 103915728511147) (lf 103915728511147)) (node (lf 1026937276495052932) (lf 8265096213702441074752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 1098979473678073870) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 107213658980392) (lf 12013707411) (lf 12013707411)) (node (lf 4362477613) (lf 7084333437505344225310) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297806) (lf 134154580066360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443654372) (lf 8781478931584518651940) (lf 16443654372) (lf 16443654372))) (node (node (lf 6510092319) (lf 1144027568137027662) (lf 6510092319) (lf 6510092319)) (node (lf 9076653869361651925142) (lf 7379562412976084877352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630359) (lf 7674674271766769500168) (lf 1630359) (lf 1630359)) (node (lf 3482023) (lf 7674692304856976687146) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 1099009163311038520) (lf 2617319431)) (node (lf 128104447385737) (lf 7822284257551779889168) (lf 128104447385737) (lf 128104447385737)) (node (lf 17114325167) (lf 7822347324439237607470) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 140749434142732) (lf 1876069) (lf 1876069))) (node (node (lf 113809185431687) (lf 927848735286345744) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941189349391) (lf 819738703387082776) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135164195684672269221896) (lf 954873080487510088) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307833233580) (lf 1153014973027663892) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268893331) (lf 1144008874291871788) (lf 10268893331) (lf 10268893331)) (node (lf 7084346957107568115856) (lf 7822284265248361283614) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510223377) (lf 792708304429219848) (lf 6510223377) (lf 6510223377)) (node (lf 1693419988264484952) (lf 8560226089090658467876) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3020234789) (lf 139651063988348) (lf 3020234789) (lf 3020234789)) (node (lf 8120639529) (lf 1008898683830009896) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 8560226073697495678984) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 8707691961886615994416) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 1099008064067829820) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 9371900831738748370960) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 4362543153) (lf 864791192066850870) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 140750239547404) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 900827138058944536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 927825094175735832) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035209) (lf 1008922872817385556) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411798191) (lf 140753864130580) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 84122774184073) (lf 1008906383028650038) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825623061) (lf 954849990743326750) (lf 3825623061) (lf 3825623061)) (node (lf 696403) (lf 6125057697579801018376) (lf 696403) (lf 696403)) (node (lf 1711436586065559612) (lf 8560081975002093977638) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 88859811084653856798556166) (lf 6420178585559972954128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819341483) (lf 7822239236948668891180) (lf 12819341483) (lf 12819341483)) (node (lf 1728715) (lf 855761998686830604) (lf 1728715) (lf 1728715)) (node (lf 3309863) (lf 8781532981377116962864) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 1153022671622438962) (lf 1138823)) (node (lf 57727649128487) (lf 9371702673355143708688) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953559213) (lf 927836089292013612) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 140748494503948) (lf 2089183) (lf 2089183))) (node (node (lf 7379454317793767399556) (lf 3473785) (lf 1153035866970128452) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 7084306412609045069848) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 1144014369366966326) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 6936714440123032567822) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398537) (lf 1008895937332641822) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715618958) (lf 756691607138664478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 1062965521542905892) (lf 1695823) (lf 1695823)) (node (lf 7047094321) (lf 7674638258362913259556) (lf 7047094321) (lf 7047094321))) (node (node (lf 4228112411) (lf 954873085252239432) (lf 4228112411) (lf 4228112411)) (node (lf 101717107957927) (lf 7822203205952626606120) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 6936768480020026228744) (lf 581655) (lf 581655)) (node (lf 17249059008) (lf 1153051258119880742) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 1098982775031578680) (lf 4630618117)) (node (lf 92919941079177) (lf 783705508321542160) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575583) (lf 8264961095818015064110) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 801737494051029004) (lf 1876131) (lf 1876131))) (node (node (lf 43433863553039) (lf 3473791) (lf 1153051260938453072) (lf 43433863553039)) (node (lf 103915728511141) (lf 9371720692151699734552) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512007) (lf 1008911877701107776) (lf 13490512007) (lf 13490512007)) (node (lf 16846282987) (lf 8707745986390446866446) (lf 16846282987) (lf 16846282987))) (node (node (lf 5704458261) (lf 864785690951942188) (lf 5704458261) (lf 5704458261)) (node (lf 4362477585) (lf 783713204634501150) (lf 4362477585) (lf 4362477585)) (node (lf 5436465225) (lf 140752455172156) (lf 5436465225) (lf 5436465225)) (node (lf 16443539668) (lf 7231970443788607258660) (lf 16443539668) (lf 16443539668))) (node (node (lf 6510092305) (lf 116559172304980) (lf 6510092305) (lf 6510092305)) (node (lf 1515577) (lf 864783495753891880) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 1098979473275420680) (lf 6510288981) (lf 6510288981)) (node (lf 3211529) (lf 1153029268155433002) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 1153025970828460092) (lf 13355786375)) (node (lf 128105521160329) (lf 9371810759746200797200) (lf 128105521160329) (lf 128105521160329)) (node (lf 140200551833759) (lf 8265096203806836424750) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693605) (lf 134152767078412) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 89619862355984) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060967) (lf 7822284261949826400280) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 109959485259848) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 1153019371074240532) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 878307492130979886) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912512144) (lf 9371810767442782191646) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5436416017) (lf 936823494652559368) (lf 5436416017) (lf 5436416017)) (node (lf 13872496543862660726840) (lf 1153035864822644772) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 125905692598437) (lf 6420151563962208682000) (lf 125905692598437) (lf 125905692598437)) (node (lf 66524816023577) (lf 6715398563727063498796) (lf 66524816023577) (lf 66524816023577)) (node (lf 761931) (lf 1153035862943596552) (lf 761931) (lf 761931)) (node (lf 3522841) (lf 7231970450385677025328) (lf 3522841) (lf 3522841)))) (node (node (node (lf 84122371432583) (lf 3309923) (lf 7674728344649111994430) (lf 84122371432583)) (node (lf 15772000427) (lf 79173159682064) (lf 15772000427) (lf 15772000427)) (node (lf 141300197744829) (lf 7822320307239519846454) (lf 141300197744829) (lf 141300197744829)) (node (lf 16040927463) (lf 1044949469739221004) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854093) (lf 89620399194136) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403519221927) (lf 954846692208443416) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262138234951729288) (lf 1144030862041350228) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773255855) (lf 7010510435711887654948) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 119309428007061) (lf 1144021519950659638) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094107685) (lf 9371954882630858309662) (lf 4094107685) (lf 4094107685)) (node (lf 1728659) (lf 7231862342004387381256) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529118) (lf 7010591501604692099110) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 96218610196615) (lf 7600770206279531741200) (lf 96218610196615) (lf 96218610196615)) (node (lf 16845889707) (lf 9371765739143089799212) (lf 16845889707) (lf 16845889707)) (node (lf 1810525) (lf 140747017928716) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 8707800048277673082928) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1153035865762168882) (lf 1204363)) (node (lf 31339370061861) (lf 7379472327789397770256) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823350956087) (lf 954857687056285740) (lf 69823350956087) (lf 69823350956087)) (node (lf 9445746397716005191888) (lf 1044926379994693644) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2885804043) (lf 3219847) (lf 1153049061109858372) (lf 2885804043)) (node (lf 59926672416781) (lf 756688308335345688) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899512325) (lf 900825486644019264) (lf 4899512325) (lf 4899512325)) (node (lf 1049465172316979368) (lf 8781388847497343172622) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114910844559497) (lf 107212987924510) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288719405) (lf 7084324430306089467934) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 134154579951658) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657384043480219696) (lf 1153018272636338212) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 122058542669974) (lf 109964250021960) (lf 122058542669974) (lf 122058542669974)) (node (lf 135802505339063) (lf 9371729708147047514152) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827033) (lf 8707655911099364409352) (lf 1827033) (lf 1827033)) (node (lf 17248813248) (lf 7674638261661448142890) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 8707800052675719594040) (lf 11074084997)) (node (lf 128104984289447) (lf 7600878292670588829712) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200686117047) (lf 7822284274044454305838) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892515) (lf 882802288551657484) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723245044590043146) (lf 878285499884830736) (lf 1099008067020619880) (lf 81605370723245044590043146)) (node (lf 846773498580123812) (lf 8264925054926368129048) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8486430125394151096454) (lf 1144019866925072448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 1153035863346249742) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295441557) (lf 954857689941966892) (lf 14295441557) (lf 14295441557)) (node (lf 97318524526737) (lf 7600878300367170224158) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412361) (lf 134156258009196) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 1098981674177757220) (lf 8121147447) (lf 8121147447))) (node (node (lf 319523) (lf 123158389522528) (lf 319523) (lf 319523)) (node (lf 8120639543) (lf 8265042157312772997160) (lf 8120639543) (lf 8120639543)) (node (lf 6510288969) (lf 8560136001704948105224) (lf 6510288969) (lf 6510288969)) (node (lf 3326217) (lf 1153052357899960362) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8707800054874742849596) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 900799098633388048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356260913) (lf 1008901982364893230) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241477) (lf 936852081955274764) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 734173610880778264) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026049810471) (lf 9371810764144247308312) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013061) (lf 954876379022393422) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927727) (lf 1098981673104015380) (lf 7449927727) (lf 7449927727))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 12282159239) (lf 12282159239)) (node (lf 7717969971) (lf 900806794946347038) (lf 7717969971) (lf 7717969971)) (node (lf 123709085573265) (lf 6493893499862860808200) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389615731) (lf 1099008062457217060) (lf 8389615731) (lf 8389615731))) (node (node (lf 8412490009117514285188) (lf 7600743184681767469072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 101717107875993) (lf 7822203208151649861676) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007643) (lf 8781713103371979554824) (lf 1007643) (lf 1007643)) (node (lf 3178789) (lf 8781496952580097933360) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261111943) (lf 3342703) (lf 8707908142365311565886) (lf 110512261111943)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 106115557171377) (lf 9371846809433940754486) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 1062977062656868364) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 1144003925751349272) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015105904807) (lf 9371954879332323426328) (lf 105015105904807) (lf 105015105904807)) (node (lf 647243) (lf 1144037459111149664) (lf 647243) (lf 647243)) (node (lf 1144045712696787118) (lf 8707610890496253411364) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7969822186296669536392) (lf 954868685058244672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674337452068) (lf 6420241649148895789096) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 12544200349672429731860) (lf 8781388844198808289288) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 141304358985975) (lf 1153022670817132582) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 6715398561535624495238) (lf 711647914283483152) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 137451705696426) (lf 8265006130714777223212) (lf 137451705696426) (lf 137451705696426)) (node (lf 761941) (lf 747687700647411724) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 8707908134668730171440) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p32871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7660028007800e3752095c1c5008e19b40f04007a25e19ac6e88d9b0e2643646e786770d3900168998da503c6001c6d7836b22f646046de8dd51b22075c15e91751ba21fcc3fa87a50f4e1fa44038209225e366c3898dcf04721cbc6c3872107120d8400281ea800f44bc6cd824d1b9e076400382b52259001e095824d1b9e08d46c3867303c644cc6d282091b22451c8ba835f0fe61e943f481ef000e1eb46e886510d551eb611a8d87049a373c339820903c607646c891750fe61e943f481ef000e1fd43d38875226636948a3835f03aa075c15e8dbd06e635b46ea87ad2206371a3d6c6530c5a1a9c36541d9849a373c11a8d870ce6078c8998da5225e366c8a7804703b2355c6e384910ca61eb46c89157227a0d7c3fa850d0f4e374443a862d0d4e1b4a3d6c7ad10f31ad436947ad8f5a371a3f6c7a70fd51eb66e8850d1aad1aae8bf86ab0ff21ea631687ad10f104ae8978d9b025645b46c8412b84fe071489b824d1b9e08d46c3867303c644cc6d28209225e366c0ec80431aae35b414d812b1b7a37541f78dc3071a1cbc0f687210fda1ea41b05181838a0dbc89cd1391ad9078e8998da5225e366c0e29181222e08d411c8daf1b9e0dac1b78dbd1ada3754021866b03c60af48965181859244bc6cd81c522f636bc11a824d1b0e0b5c16a8dd31aca1aec050827d056a373c8968d9a8fbb21f43ee517b838a0dac1b78dbd1ada375415980430cd6078a899d12f1b3607148998d6d008645ec0f186610cce44b46e7513ba27636428bfc6ab04d545ee8998d6d038a45ec8bec74b21a145ee0eb83650e5e37528bcc6cb22ef1ac435985f4a2eb44bc8a18d9aa2e706142fa5147a28e36423a5c7271ba912f63f3889d0ff907f60e290d11b8604bc0218d031a0a12f40fe84970bea161439a41fd8c9a00a40fe874aa2e3355c6e8849322891d2e32680290e96057c1d944bd838a43440978043225e366c6818d05046a0f6c1cc839b07be361c0a282d30b06255c2d9864d097a00a2899d1331b2244d689a813307e23754895d12b0c12063a8b6c2851aad44ce899838522da37548b7c1c50cd61c9c0f1801106d144ce899916d83ae45ae6ea915f8e4e1cba899d1571b5e0de46de91331ba9455e1329147841244bc6cd8235049a361c88b8dcf0ce607b43f487a50fe6450e6ab913d813a0a141345133841244bc6cd81c50cd61c9c0f18015008e355c6e383ed013a0a146e182cd04d21fcc3d287e92266361c11c8dcf0e26457a899c1ed0cde19d43268dd30a1a1abc6e8512f838a451c8a18daf22ae35b41b7913306f244f46d28d911b7a3754104823304921c9c0e0866b1b0e373c0f1867300220da46ab83ed070a370c40481ed225e45a63f49167913e1fca8acc233038a0bac8b381df0c5e18c48ac5167801a003c101863904f944f68a3913ca25f027413886a70d561b346e8480985b644bc6c847a98f522022897c2c905ce0b948975165838a078a8b1c493008e19b425551618f121e72256c493008e19b4256515f8da237428aec1c50cc207728adc89d0fe14566101801704f9455e0219147229f071489b51498b4a0eca8a3c1c505720adc6e88d57228e45246e3866d03c209148a78d6d22a645562c38dd4a2a7124c2575151803212dc0a285d509f1453e6d783791b79453643287c8a29718242c651499aae0ae42868dd0a28f011c8a2c50d1b8d450e122913d838a44f20edc1c503b545060e280470cda077a89fc88d0fc544ce89c8d6d226636bc122913da26a077289dc3f11b7944ce1bc836f226544e6021913783c644d63358dd4a26736f41f88da4a2631c346e947a18f421fc4134512f9aca374c05086bb04f944b63898dd08dab18142e586208da31b4431886d48fb3070402882dd03dd03b645887d881d703ac00b80eca2571c9c39951299af236f41be8d6ca243448486251278a921a348555125809e19cc0f75123971a1a446065121a1961c14866511f993e0f24573511d814a17d2587c0a30be91ec6449889510491ebe09b8bde8d4b1a94587868f16bd165e44b88990f5e1ec441a87d509a2165c0b6511b912e44664448834a22f361c6cd82cb1b21445630985d10ac21882889ca830d1a2a2a888c0cb03391a96348868d16291a8e352862f0d45443e10b820b1af544360a28188a1eb185487a510b8606442226bc4e509ae16ca884c6bb0df91af635e827ca20f441c38b87152085441e7e687111f9d441620084fb8ed21d9c32644f589f6168427a51038926161c33484ae8d73071433681e28d6f1ae435b85f4a20317540bf50ff8baa060287ec86921f7229442850f98a0614ca3bfc6170b661dfc2fa50f78a32212e3d8884aa1eb12d429850f38eca1e3a878c3e1162943be30b87490eca1e4418483fe8e03360c6ca821b1b391bfe38086390dfd060e13e86bd0d7e17d20bcc1830b4a05e2876c157034543ae1878206a1d3197434d50e78b920f143a950e58e161c1c83350e382f605f404283e2a1bf437c8708b73035629c2870c1af036e27f286fcb53196e06b452950dba1b62d4c65b81a915b5436e86d8b73034e2bea86ed0dd07920ef463750dd95b60ee456650db836a06bc54550d99ba637443848d9aa1af191431890d58086078a869c1c105c209aa868c12f06d1433e0de81d29c1b383401a802f1aa93836706802d1aed) (ReplayFast.packedGroup 6 0x44ec6e188091b7a09e45ec840917c909e60028d79007619640de82f105de374c6b2867500a207cc3f3889d0fbe074c104812306b107f63a28dbd00720e5c6c383951b860d8c1c28009039600146bc81bd1ba20a8c40d87df113a1f9c3f8842f1aae36440fe914510120e14249804522aa45b40a2827901420f7c091834e83fb00146bc81cb00720e641ca8363072e361c3a28dd110361f7c44e87e71aae06f41c28dbd05461fc46e1842f1b220e6c6818d0504ea455c1728d65095e14346e38493008a16040fe8028895f00146bc81bd00720e143a28dbd0546206c3ef889d0fe20e5c6c383951b861f9c2178d9104ea072c1b18d570a1a371c2498045095e12a4014865f22a1455e0028d79037a00e41c287451b7a3744151881b0fbe22743f883971b0e0e546e187e7085e364413a81cb06c6355c8b89157228a45b60028d79037a0114014804b095e07cc32f86731b9d455e6e8850d22aa371a40dc0051af2206c3a28dbd000a35e4151865700720d940de8d031a0a074c39082091b9e375432e84d70e671ccc34e86a30b0619ec27947c98daa1cc23a2c039072e361c1ca8dc30012072c1f88d9105b644ec3e48dd11aae00146bc81bd1b86361c16d917f0fe222743a247c988fe00146bc81bd0576355c01a917504d21fdc43287c922da455a89dd13b1aad46060e5872706d145ee0e5872b06d144ee0028d7905160a8489d51758132027404d8d911aca0ac435a913785de09f201cc039039644da8b6c0f1015d45ae32d86caa2bf070c3ef474b8e96355a390c0051af219540de8720a2af00146bc81bd06b20d5410482530592373c13486550fea44fc0e951338bce06323d0c1cb0c660da2390c1d321aa44c201cc0051af200e43908dbd07e236441458d56807300140979129000a35e40978d6d00720d9c00c8009039606f489983f107da11fc6c88dc30f4237548968dd122fe1fd444687e303a608241f151318422361a896c6630e5d1e8616482db1b0e08ec0ff474b813a02ba390c0051af20a846ab442f85b609ac134862b000607ca11ac4b7005100266cd80051af200241058d8704120e5c0e582231b9e19f4102805f00c200646818d0506d218cc39485b307ce175435040099b36072c0028d79037a10bc1cb9131059208d46c882810e96455c10282432266373c3d08721229e1f7c44e87f110e644b4004809f1ba60c3c6b2514f800a35e40de914e8f4300146bc82810592072c0de90d122be35b46e98039061e074c6b287df013e1e828abc0051af218ec340867d1ba6373c32a915e8e971d2c8ab42359b3610bc89883031ba643643868dcf0cb6090c11a5131872e072c3a5915703fe081c12186812262373a8afc1cb000a35e40de828105a21ab413587f5111a1f8c0e9803921a235b28abc397228f072c00c8368a22f027c89640098d5a19c400450d38d5a434a217cd9b1b0e10bc88b82d307ea370a217cd9b000a35e40de842f113a1f7c8a39133229f206c0e9512f800a35e440dc0351aad10be6c38d9b085e44ba3d2c09b01ee02ba217c81b0fe21f9c0028d79037a0e143d2839503d619bc31586751b86000c0288dd31aca451c1368d910d760c241f88dbd08be10bc3ba86faa28f00146bc9139852e355a897c1cb225e44de3a58368a26b1fc43f3826b04d218ac00181eea25f1fc46cd812f226a00146bc912f052a0a0489d512f800a35e40de826b225d44d60028d79025e1fc43f38d871b3606f431581ef000644b4897cd9107e244a2896c1bd050209a23d2c0051af206f41c283971b0e082c0f641e3813a00146bc81bd04d244b46c387f30f4a1fa43ef8265000a35e401a8dc303c6374416082c50cae433c1068daf0e8b11fc3a28dd489af197c1f183eb07320e6c0bb84d70b6619ec35047459b0e00146bc87df006a195c86782111b9e08346d782090cba0f8c1f58155225e36941da83750e8a35b428687330b0e371a897c65d22bd078e0028d79037a3754331912f219e18a40f6838d03c544be33180051af2340c6828209041608341088d9b1b5e373c15d8dbd22521a7435183710c7618fc33d86791b4a434439983990b9a16ca896d12d1b9e44bc6d291351b8e14346e88dd50cb6457a89acdd50cbe457a899c64f22d544be8968dcf0cfa20ac0028d7906da0dd46d78d6d1baa090c32e86a1098244bc6e385870e6d44be0028d79006a124432c84a10af21cda896c1c70fbe00146bc80350caa433c1048223044e366c6d790d5057637443828dd30d020bdc10083971b4a14346e380051af20dd46b68dd52207011488150d5838e00146bc8dbd22520dc46d28dd5072e1c9c868400984da00243164875821a355a3e1c89f0f85201e458888e8ffb1fd43f687d88faf1ab46e947b38c821bea3d6c0f70671077633b81dc8f4f1f9c44e87fd06711e8e3d1800a8d57071486a46518f661f5a0f0c1c50cc207821fcc66706c307140f042358cfa1a720fec05d0b6507763c486fa83b3016c10141d78cd6001e0e281dc800b001c00241c3913a1f9a003d12f1b3606fc0e081c31b0e36446d28007046a36bc0ec81d7056636f41bc84691ada3754393827504ee09cc1fa83f903f907660e18da5038236440e291352271001e0e08d91038a001c33382b503b9001600281c503b2199c0ee81e1057a010c6de8d6d06e637540f1d15f1b49)) (q (ReplayFast.packedGroup 6 0x20a440a481d88120e8a337c66f10a1206e4338809916222ba3fec60f0e82107c3bc47f38c32067c1fe815702ba0da23f8c13f03151fae307874108561de23f3c741083e1a123f1c13d027200a23ebc8a511451f56429876f112a229a3e4c4d30e972144399c8a510611c8644a88528dab1124354c15d033d1a16307875d07461de4338c8a30cdf229445946298bbe1dba25ec86f10e22262240c8b110410ebe0aa8749075d0e8e3ae876e871b05440cf43878c261b520e9c03b03a50d3e2e686090b150aee03987e7113a1ed2138c6850d0616ca121c6bb0df5087e3b287490f1907b60e383e3074616cc342834e800300146bc81ed1b3644e400041fb9132074643887d4800300040f688751b3500060f68d9b043e370c23381ed1b36087c6e182c9001236940028d79037a07ec6b280011b0e0c3c1808dd31b221ab413587f3113e1ffc19c820904460e1a000c38d04160ce4400888d03a200020fdc1ed1b36087c6e182c9001236940028d79037a07ec6c3838d0416014419c84bd03d507ee13882791b5e07b46cd80091b4a00146bc81bd090222343f183751ada37548818dc70cb200ec0e9820904460f8c6e781fb04860aea240c1ed1b360b240028d790fea200488b83391b2208241118303070f373c86c867d059b196c34e427980123694002836d1af109c60048da5000a35e41b8836d1b7a36bc2408dd683db09c46ea41d18c5206f43f581d103d909c6138821f1b860b240048da5000a35e40de86a70c5609e46c3838d070e374c17882fd059a36446b28dd100a2027c33181f30fd2227c3f98269086309fc36643878d4e1ab43548d911ba20ac41b2c6630d9909e617582f70fae3642138c21f1b8600246d282790cde09c41c683871b0e36bc17b823b1ba619c415d8dce84e319bc16480051af206f41b28dd305e20bdc17e8d911b0e35943398051013e373c138865d0fea22343f581eb04121a721b2c66f0cea19c46c38dcf047e0aee32e869c84f30aec6e882cd04f2374a166c21f1b860b240048da5000a35e40de82f105ee0bf46c88d871aca0d941c680510fea1fb40f942798576374410f8dc3059200246d280051af206f413c889f0fe60d946c882ef05d635946c38051071a07cc3f5888d103a375c0048da5043e370c1758d87071a0bbc6b282c9000a35e468283711b7a0b343ba819908610d960de828d22fd09e63f4821f1b8600146bc83651b9e19743908daf04f221e46c347218cba094c34e84738c761cba1b2c2bb0e0a3742166c4830f320b3431987c8859b1b5439b42bb85760b346de42bb8cc60aec17fc6cd055f1904397421f859200146bc81bd05fe08241578d91043e0a041448d9b1b7a0bcc17c82fb08ea361c6b28dd3041a014404f86ad0cea36bc13887f5111a1fac1b281f2843f0bfc0028d79037a087c44687f50e96366c1058d87061a0c2c40d421f85fe082416480051af206f43f5821f05e60be417d8d871aca374c10680510cea36bc0f9847906cb0e141f1421f85fe08240028d791b36087c1058daf1b0e0e7486a847307c50bfe0048da5000a35e40de83651b0e0bcc17f830d0616366c6c88dd31aca0a0440c87f5111a1f8c1ba8d6d1baa355c8a74001837a1f8c3f581d3000207aa1b2c2af1b220b240028d79037a0d941408d9b05f20bec6b28dd3013e1ab433a87fd04e10d961578d91059200246d280051af206f489a8375113a35b46ea87df22510b360048da5000a0dc46bc42af801236940028d7906e20fbc6de4009801236bc0028d79055e0d946c84279871619d413c42af8e42370c1578d9b059a0abc6cd80051af20a040048daf043e06f41bd8d6d1baa44bc39981d30fbe22743f891428e6700146ab8d78855f00246d780051af20abc1bb87328e970bec3eb80051af206f416482f904da027c6b242afa27600246d780051af20abc1bb84131b790abe3a58dc3055e00246d7846517060f3c600474b9b860abc0048daf039600146bc81bd0412340c6c8874b1b0e202489a889d0fbe0dec6b68dd5225344bc0e98d578cb2440c6e3474b841200246d781cb000a35e411f874b03ea0dec8be8d6c8e9700146bc8dcf0caa340c6c882af037a44bc0e987e3111a1f141aa80f10e95340e0048daf000a35e41b2c3f106c92f6632086cc90fb196c43cc67d047e1a7240dcdd31aca206635682e3013e09b23a2c2f50cfa08fc0ec47218e421cce1f68dbc8e4300246d7800506ee35e22c0c0590b65135e43e8818895f027c16e826c855f00246d780051af20abc6e882bb06c90abe00282af0d821054162442f8c0a1632157c0091b5e00146bc82af06cb0ddc6de434f80c2080a13cc1bd041a0b9c0f641fd828a00e6304818c8013002401c84851bad078e050913680731d1401c8005225100e601c83971b0e0e546e18385001200146bc81bd03fa09e413f82b11b22355c16d842f113a078a13cc1fd0e8a36f40028d7904f2371c1a78d910512341468180090e8a07f413c8dc7069e364401c83971b0e0e546e18385000a35e40de842f113a1f7c89787211b9e094c26b434f8cca21e213cc1fd0e8a36f401c83971b0e0e546e18365070a00146bc81bd0932196401d82791b220a241a787df113a10be3f387f1085d0d3e0028d79037a074c39082091b9e375432d873284f3072c01c83971b0e0e543a283850012) (ReplayFast.packedGroup 6 0xf0c39f8752a3530eb43b751a78c261e5c31151a58e7a1d742dd88a38e9e224445288a30d861daa8d1cb8f0edd1ec63d88470a343154c38e4481890211c2419c8951065467e0a8808702f522c63ab888f115f22c430788af0ef1370e30c84b50aba370a8cec3c323371cfc3ab457d8ade15f28ccc6130c45465e24d909ea32b12cc26851938e3e1eae44988951109002e00588650f55087e30b821ea32308c46c0518f8e721cfc2d9815517d146360bc918b82f605541f151898b5e05ea3e9d1190fa543de87b889690af21c442b51858c26174c31148439162210a8a8c429172144d64048880a1ef1c74443c889110d0e3622886170719355e30c838c9a0718640cf47019ede08c43804b9183ce0e4a5c7c753075b0eb445148238fae208a5c6d1870ea52e2e30c815d03452e263008b88875b229444843ab875616c41d64b898eba1cf42b785bb23152e1e89a874e970b04fc0aa85cf02f92c1e2f483fc952315bc2bf421f8896087a354c5e30d51280e04390fe8adb2e346818b070ada2a440d485c917162e1c2e58b890ade2e3c3008a03114a2e0e42881370afd280e5c68d03160e15b454881a91716355c0d28a03222a2e140d38b830d1a184c2e4889110621d3c3ac85950e7a05a45c884d10f2614d43124b879a062c1c2b68a9103522e2c6ab81a5140644545c28613034e2e0c30886230c421e4c29a855f171e2e445c3915109fe12cc37090f7111515b66ab8d03160e18442b68b8d02aa46145c586130ba6188c8c48b8307ba1e4c0be8b8f172204cc09f873d0eba2e242b785bb0c02462e2bf885110ae22944388891116622ac3a787770e0a1daa8c4d1851716355c6818b07171a06ac5019115170a17143468189171a04cc09f8b89079615bc2ff87590afe461e87d8890a30b340c58381af1706355c897c4130319355e6818b070c222e342fb86070c122e2c5c485c1035215bc5488d570baa2e1424d85470af643f430e4d579a062c1c3038b8b035e2e0c2b681a915220f740aa81ad14062e342e085f70c2205f40c08d57010e21445c288a50a8e21a430e4d038ada1b5630c86d4970318640ce8875018a046c3f1817a8fe31cf4342456d8ada104c8978b8b0c0e184c6818b07171e15b45c68b810e7e1fc454885c9034a280c88a8b8521ce223c44888b1114a22bc428917f17221e4c31185cb1712180c8c1c56f093615ea8bfc75d0fd51fc68978b8b0ada184c30385d30c461e4c5c88d03160e2e045c7875d0fd622bc458884f171a062c3f881331712455e2b785bb0c0215fa8aac807071d203e458880ea25f340c5838b8f0bfa2e342e08b810c221cfc1df875311262254435854d0c39340e2b686191a062e446e985a5225e2e2c30387930c4544be2b68d031722374c0a88a910c3211140d080b10b6206cc50180d3170e104c3059155031a22c42f488430f221b5c29c84ff0a39340e6818b8b0ada44445488b8f0eba2e345c0873f21ce223c45888af225d4446303861902a2174c0cf862308ee0632681cb8f0eba183c5c68b810e7e340c54881b3140644443bc9157115d444630c9110a2ab2e345c0873f22a9340e5c785fd171a17043ae860f0c322e0439f8151033e10643bc88af1162213c43388a10c3a340c202876e9a07340c5c4917d8c121fc2681cb8f0bfa340a376c6ed16fd45d63a98807900e203a8a5c809111d216e458885b0b352dfe3a187470c99249e30b8dd3088a16c43c648298ae2452a413c829104d249620288358266062a2b6cb81171a2e0c1e0873f124a2c1c308814d034e06ac0d78a9114062e2c2e986130c0e188488a85350abe2e145c385c50d1a12cc3ab888f112e22c4444885b106a166c266856f0ada12645c4813f0b1524965c08b8d17060f044928b8b124e2dfc50181b1152245c60a8914f0f2d45b645b8849911221225bfc6070c322e345c0873f222a2e142e28b7f070e18845c485a50ba615bc0ce8a9101a6052c5c3860d0966166c42d91579162455644790e696ff2e342e286190a6a157c5c3868d0c1a12cc27f8757111e22c4421851b0a3202c437286e1034245545bf4927924a2e2c303861917022e345c183c10c4618942d285d3033a2a441f481b11406034408e8b7f064e3f4a492c61917022e345c183c10e7e2494493860b0b8206d40db8a911406054443a819d018a034c5c391570b9e17545c48b850bf214fc30e886f10e222643a951578fc60f8c0be515588b22e428a8cb8d0a6a15842af8b85170e1b0c34686e10e31453e30c8451033d45162e2868d0ead3416307842d1a09450e2198413090d44ee2df85530c3944e633e869ea26f035c01451358b2a1342897c6190c1e1d043bc8777083210a43708b7f170e038c0d051298c3210dc0cf442f8ae210ba88bc11b0301444620c8429034203445bf50d9871e204e44a8812a1ab1b0c8654dd5914a228c3b84481890222ba6e9c617088a067a6e8c7630ec219326e3c6170eca11443c84dc381a614b26c8c4b10b6516362b8858c9b0f196c3664d6d8d861dca2c4c5710b113596438886e812f12dc2d94095812a003404b4d57826604fc5c4856f0b6e15fa379c6ed0de61932682c6e30ef5340e2db856f0afe15ec0998d02887b186421e86a89a0714d430c818b0bce153c24d853914062e145c380d3096a14b243ac15b2221214e062819c902b))) (q (q (ReplayFast.packedGroup 6 0x19e24e80670a922fe436cc607222905660af81588d531d743b5457fa1fa15ea24ecbff0a9a019e35489350ac22fe4600855f17f62aa4078857f041224dc4998c030e760f442e384ff0c061b0c34684b3126e24cc3ac888f1122225c2cb884310761f5c44380670a32146c28785130ed61c7c3d286dd0db212743af862d0f811cee36186030d1a13fc25985c702ce0594268882f106220cc88c88431076221444b85190a1e1c7c3ab86e50dba1b6424e873b0f520ce25c1c49b0afa143c49cc83f10a924d65548bff03522c7c8f28c011806170c49a89390bfa477c3058bfd10d61f448ec886502762e0c8fad0e717d114863c585210be9479e8f3857ca36317fc24d91b10af947ce28c87191097212c4454733899a1ccc28751f18c0e06228f7c157005147b639e91eb8eba1de28f4c6c30e352e0e43a815d1705478e2d2819ca3bb229c3b747378cd212aa354caa90d520f4460046a995521aa460087370d522aa41c391dca24b461c2bd473798060e1c5fe85bd0c022a4487d88910c0e44548928bf88e631cdc3198730a3b7181c31046a98afe2aa449a893917fe300435491e523b62c7c43a91e917fa47643e891e3027636bc0148089018a2fe409382550d1a40f28f4c5c323bd479e87d88690c154796554813323b2477609b8bfc8d532aa45ff85c323ba2ff48ed8b1f17fe17ec43a8039080a1f4430485710c1621a43eb86a8a3c721d40a1813b00520f940ae8852a3c3195486751dd97fe2aa42e191dd23bf17e430590fd152147760b28aa8a3b706a455451d98c120622098c1570261218634082068d532ffc60185fd0da21b0c85b87710d521e6a005c00b10c1475e3a4878ca347197c25551518e0a146289ec1f50765201689e874e8f531ea440246b9808e1ae289ec595099944963468758a21f13fc28c50ef8bba1dc2875c0450955229637184290ef9227e0fa83aa913b1b8428c48958eba3412449c03d0082162a0acc1590051223629d86c30a1e14644218838911317f48d145978b8e165a0c1c1c9030521fe3a0915090f7111c87741d38cb2074a257c1bf095d21de10a910e90e708748924871838244f20f5c1bf03d518760e390ea83df06fc0f741f3837e07ca136c1c104d909a60e0826884df0704137426b838209aa250c4910941146e306851a8af715bc2bd460b8c1618723bcc60f0ef1066e308819a8ef7183c3bd47778c1e1dda28fc60d0a3d146630685188a3b183428e483790e220da3dcc88d0f711e8e44f87a2905b227c4164817913e205a3f0c89f0fc120fe444883e8ff722243fd485f912a217a432c8951125203644a880c8bc322942f0483b914a20ea405c8a51015207e40f887e90c7207c43d47cf90ca1f3a3dec8650f7918b644e862c8f9722743e5462d90e618b2430c8770c59178643185e08b3721842cd485f90be166a42ec85d0b3507c60df81f0a277182c89d477d8c1e1df2873c73f21cd467e2ea919e869f15c41a74819838220620f1c1c903c507660e381d890eb186443a510b8d02442a35ec1c90d7943ce30b90f2a1f3185487c44a78926129a098c5770261077e0e281de840b071c1024207838e081a312c6130c49188630986208c3f184c30f4203838e080a100c1c7040107fe0e381fe8b1715c42c54505892e1412254c493095112ae24984aa8a5b185429646278c26189a25fc495097d09f60e4827c8a5f1854297452b8c2a14aa298c6150a6114ce30a85328f23185c3c8478b8c2e1e2a3c7c6170f1d35e60028d789b4b00246d2436983960da2868c1cb21a1067630c819c8f1b185c3c651d588922e2a3a2c1c70e8945661569158a1db186487651d180521f8c0a7817a8aff47442bf51d38c0e188e30985d10c454746600856d0d1e2aa41ec91d1143a0d64034833523a602543518d9ca3a7172430386130ba21d644498895110a188429a871f0d86300a8e8caa90ada181c88a86a318021a3c1ec8c030da21b0c1f59042a39f10140c651cd826606220d1c6190345472e20c8d02a393153436190b6a38f12d42ae84f8a38b00640a24b8390a600a2437c0d110a311340d0c619034115fe1f5857e8eab452c3a9419f8c2e067a2bfc56d155230041ec8bff0eaa471460187990bfa185c2bf8bfd0ae218240d481b3163e287443a80390fa21014354885123451aa630b893512721d6c2fa914f08a2055c0d080a3005115fe30b85fd07b2170c305856f035206cc2bf8b1f143a2e0c30e886f10e222643a9873f17d2115c35451c58ada30041ec85c30c16300c2fe868f208e414c3ac865d11261a7444a86390cee21ac36690510c3a1c1c82651c38cba1cb48e0c63b0d3946fe2fe875d0e7a468a5c1c5e71b8614e45fd457f83522c7c2fe85c30afe30145c188a511221d4c428c73f17d2067e0ae8457033d15fe2fe875d0e7a468c3a984051122062c452813310a215fa3aac56d155230041ec8bff17f201bc3aa8bfd035206cc58f8a1d0c3221d43e880930f3e36e23e8c609028606223aacaa90ada2fe40378c010d260f642e1856f0bf204dc2bf8851114a22443e887550b3205b28dec615096a16ca429c61910a546ee24c84f2a37322ac420c871108146de42b88aa8e671ccc41d51b58cc21a7a8d9c1e71f0946c63a584cca35f21442cc88a50fa205b28d6d1870ea9032e06280cb0051468e2e091a2a357) (ReplayFast.packedGroup 6 0x17a40c652b7852e3d9a95ad13f0f894ace3648770992f1cfc39e8c96a55b4ab495a92b31f3a0a8471252b585020a5c14a8e2aa5670a241458e3aa55b4ab47898e03051e3c0a956d2ad1c020a6c78452b185020a6414a8fb0a55f0a241468fdca55b0a141418e0882c304b40b051c5801a4712955c043255319ac8b252a795fe2ddc0d28a74a54b003c00f8144a53b170494e4815902a4a6a951c04522a54a863be929f9036182a94ec5bb0b922bca94dc5ff1521136e27584db0b6519e633d86790b654a662fc8a90a52f16dc2de85b915c94a562ff9187a30e2a42949c1a915654a4614482951f4549be7b3926f20e922be457860aa51f1a1c12e528d95962d0c0d28a42902b205442c528b8e7a1cfc52452818bf22aa293dd28124f54a260978144a50740440808ec8a4ff16ec909c5ff155132362dd85ff24fd27de24d857c8fd727dc1f0841302660f6c1db818d0bd217dc30387eb160e0ffc868812f0c8205140078c8d068e0d0413e4c8d876e0f6c1f0813313ee104c0c685f70c0e1fac945848a8fd7106421b87eb191a4a0c67d8afb191e33f45b985bd24254a0e2db928316022c0c5668a8b2427484c8bf52838b6e06a45bd8b4516f21d743a092090cde1de2646caf519de06a45b647eba50632343f585c125111fae5798cf319e2321c5b5875d0fd54a269448af703522dba944d28903521d5457c528996e21d563ae87550ef1323639e873f19194a0e2dd928915521cf439f928303522d22944c5bb25114a2e209818d0c0e27dc3ca5289a4fa2aa2943c753250b12f430552838e7a1cfc568527d8e7a1cfc64949f787c2104c09983db076e10e43b2925507fe434409787290c6619040a2878d0f22003c01e8043090a1e4c0c685f70d960b1c13e86f7061204840d089f724fa4a069408a8b035a2bea940c1b3034a2dca93ed27d0b9206cc0d28b4316d649fe39f8aa8a4fb49f457e8ab1081a1b140568e62a4fb17040d68a870ab2477a4fbc73124f649f44fb85c113c249fc4ef49f78b9206a44fb89f924ff14ec8ef527d8ace29cc5128a65081a14ec831527b93ca27f40d48a70a4f31ca486852778e4e434235ec3fd0d7a0fea93ac00f04f949ce04f82cf04d149c658081a916f149be1b89028a4db09cc1ff526b84ee1932934c5bb24cf180455452198936486286cc74121b222d28b3d1670ffd49962f481888947022c1ef815521fd0d3e2518143069d498e8ad826c915f22bc433408f801e023a930c5b91705497e371877ca4bb0ca4371871ca4b7028401452598d760c0c13e47db8fb6147a92bc4970be91a6639e87528d2f1a5c34c864ca4ab1d941fe5253861e1bf2928c75d0e7a1dac3a787050eed493e1ec868f0eb109ee13d83fea49b174c5fe46eb8de21bac3264a1d8cca12aa033c067143a04fc926524381b20672601c68d0b8a1cf430784ff09661b8428c88471092490c45b85db0eed12fe25f85b297fb181c8cc4a1d98062ff49268133143930065488b830e421774453876a943b17fc50e8a910b76300250ec6c30e42229c50e8607239e1dca926d1f1143924e62bd89390a29492e2bd91870e9d490e432883310be1d5c2688147076e490a874c0f50a3511ce32e847321d11c96392872e943b28740339249827e4762923c3bf0ea549163b28790a48701940c05241896a14aa91fc155030148f634783cf0eb148ee2ee8512a47321944198804a41b1b0c906850ea46f0c248845235810e05e2919c5a30b6205ea918c4b3221d4676067802897ff17e42db8a9121f621a406ec5470c15035e06b80dd0051187602d861c97f31a4c8ce4a1d943a2fe45ff8bfd245f17e42db857f8a8e126c2bf860aa45b02140bc485382a2214c43a87e2a4571d048f552298cda454a913c151033948962f2818aa44716c40c051a5909221b28c7c499224928765fe8bff231e28742ac85f90b6e300c305886921f61f5c8d286c324431dcc90fc405030d48760a991d0a31f019c2ea80870a9a463c6004b8182a22e028c7c5f90b6e019c30591df10d604cc432817b02f216ac2d685af076e463c3a951a582662a426b6c3d10ea5301642488b70ef92c7e01e81888f93126c2ff87c90af92aa65c68a9080cf2aa458f85bd00cd2c7e58f806780ce2ff239dc14b077a05b2033c067143a2aa40d98bff0c0e172c8cc8c030c061b0c60087970e7622443eb87731ada10140a1813b03f92fa639590d0963f2aa4601860117d22fe4600868d234a2c7c602521ba36e1daa90cd0fb239a15f25f4caa900ce28740d98bff0c0e300c2e8919918021e5c58fc73b112243ec904473b9552019c50e81a5163e1cec8738d0308ae2fa28fad1f5116d45b628c916d0eed485e06f819c9adb18240c584051ad94856303818ca42722cc908d0fb1521483e289920d8bba1daa905c0450311482630081371521481e029808ea40b1d748fcc73d23f1480e22892018eca1e32290c7650a4147fe2bc849b093a42923edc8490fb5025e02c8096a3fb1b8c3bd51fb8eba1dda8fcc6e10eed47de2ee8776a3eb212428e51e58eba46ee39e87768fd71fac8a590e690bb15bc27c84f50962126442e90fb0af5466e01e808e97f71d942fa493789a61d2e3a5857a926b1aec13e46b7a37615ea294c6b70a521412499c3c523351ea625a852c8e7705748fa46dd8966146a24ec0410951)) (q (ReplayFast.packedGroup 6 0x4f1446689c9133e26e4346849b213925a609992c0919b124c9e293cb0d8623344cd89b50936428a477c5d10ab6476a466c6350c7a1a6c361860309264f1431393cb0c22432c85f90a30f261a3434793a3119a4f24494875d034a04cc961876b11de4cec4508155101245fc4b44627a796189c3c989a327a2465c31e86430df218d434d84930d86265498393c5136a265c4dd89a50d1a42629e2c5cb0c0a162284cc6e12179265632386350af21cb44ca49a3892e190c24a863d0abe4f1429649958d8618d431e869b0926190c37c899509364264850868d13961b844d44995934626549ebc6e1218d465e9e893d5232e26e29eac49327a7191c31a85cb0c0a4f329e8c493092a18f431a85d10ac213c427980890d39465e4e789c90926190c31e86350d36267c2a4849b0d1a42442af89ab0df21b8484d46278926191c31e8635261a189c396869b21aa27244dc899f0d1a465a9e7c0ad12714f363978588a79718d432186caa793265c4d18b8913354f1e04593b8a15b42ac7fa870921594f1606a86fb0a554f0e1b99030a7831bec29953bf848e077a9ded3bd11a2069447a53bd835206b445f53bb8e7e0efc7b7c5fb262521de6c18f6f10ee3bf41108d88a773124c24a85d509ed4ede97190fea76b0d2c24753b3839a3c841519314a76314e42a38994a63f173c98f53af8926125404385d509e54eb671c8e55050e38a27b7cd831b3a3c641078f6ea75718242c553a9835223e29d3c1ad11951b3e15886cea74b10d424553a39346126c4dd53a18192140c2964b83a362213c4218b82a73f16dc305521b8c02486c54851e98aa247a29cec6050b151dce22792008edb0cc49ce45d98eda17643b9539d8d8a1c6a8efc5c123bd4d1e05086bb268d4e6e0d481ad13a94e660d989ec8723172439f814b12660f14447880f07214e5e0d689daa72b258c4b2864ca72732e45aa81a915b94e460d48a9690e7072c0e48400837f06fc439538f836a29f29c6c1b514fd3486690828b1a214e2e33e82009a870a946a1538980e64e1e3de87e4a70b18e436745ed8bda49b29c1c43b090d4e065a7849b16954dfe02a8204a6fb06bc59c537b997206b45aa4c558dc231529bcc6810401498e35682df24c54dde02d81fea6eb00f4048537380aa080a9b8c05503fd4dbe33e8202a6db4db458c842717594db6216842916154dae2608562a56b4ad40575369a29a02ba9b0c04f26c14d9e3408202a6cb028418480eea6c71ab413653618cea07ba9afc67303dd4d769ad8b1314fa06cc4f5535ba6b606a40d689d2a6b72a740d28a10a2cf027c167916706714d6634081d8a6af016c077535586f20dec79f53539e6241141118fd0a6a3088c1148d94a69f0284180827ca69b00bc867534b8d6a0ac40f152538d5e1a042939252a69300d48675167a2ce09b29a3c30904f94d1604e82cb04d94d0e22092cea6831b9c3bd533f896614fc28d533d835206bc56b533b8ba605f299cc6af0d954cde08d856a927316e449c53358b7e14fc30553338bfa182a998c5430dc24cbc3bb85910b2a182c8d28518a65f22dc45c88491aca14642c7860a82831b8444e8741180902062e78081028205ea996ce3b1e260a947ee44e98082197c27484aa9f9740fc7e5871320794cae35a8667056a1b3a994c68f0d1a2efa993c3bb077a2a7a992c3cf077e0f4454a5323a6462bec1de8c8ea6470efc1e88acaa6430bc413e531f827e162a98ed31d1e563bf410c8d7aa63b4c7410682251b114c766d8820f1ef14c6e443886c9c97130434d4d839b06088c10b822f1add360e72582290422360a725ce4b1ae14c6678f82a11c91448e2b6868f22454c5e01e80929e434c5c7908e2b051a3822790c2931e414c5e7318f3d05163ec298ad315051e0a8478753159c660a2470953138b8215349435311a50e246a7d2cf391cbe0a5c7ec4f21854a3c22782c7eb07cd3bc678f8e17053e3d82725c21d1de1389e12381da9c0b389c702828d0516392a702cf2105263812713cfa51e0a0a94713530f8cce001a30ec6810c394c3630285cb23314c2e2fd860aa61318dc324872ea60f18d4323872ea60b111406553038bf64c062a6860a81bb17ec06e52ff81be036401452fd838e071412e52fb8086011c2c552f98c621bf297bc6090b114bd629a8128a5e7182496052f18932134a977c727225944de96f91d91a0606840a1815b226d4bb639786690b154bae2f483fea5d31d743a9914b0eed4b9e2818028832318240a181909ba321943ab40cba5be032a5f4c3ff17d20fea3c7c65b04b9032e06581a08f1b031c06680288ddb37443c686ed0f1d48ee3b580ad24754b96209848aa5c716942d784f6a2bf1954867915f03dd4b8639e9280a5bf055c68152dd8d924b5a3f5c7eb25b7104c0c352d982ae44a296bc753075a1dca96ac5270acd4b4e421853925a313fc28e51ef8dc21df28a8c15b23dd22762a484ff096622725c1c54909fe45445c152cf81a20682966c6d121954b2e2af86249ba716ec2e28ae2924f1e4c4934ce1868e1b4262dcce10dca316a493c927233216946e952c98ba2158427c49278bd2249a313c5d10ac2189a8d6c5bb235a2a42963c0e303412e365c6857aa58b14142fa47db8fb6066a961c7eb0c0e4b06209818a927317fc24d8938a57f2a3495ec1b313fd4aee39f9268a573) (q (ReplayFast.packedGroup 6 0x14e498554b98cce4592a5bd29d15222bcaa5ad44b0ea552ce1e794b1881a52c4a56519d81924672a58c1cf114e20341c154af84ea0ffaa56c6c9081a1762335c66b06c11d5639e8754a957198c39654a99f663e8c14a8f10a94f18242fa54a5834a29caa51c3d127e14bb69768828a9431a4c2ff849b2249527e1be8f56a93b105c0c3549b8b8217ec2bf531f882e4c7aa4cc41923d945262d19148a92f10e424446a98d921aa2a4ac6c92801524e21c9200a9231b240568512a33f214c8cf548f81a60672222c445291b034c0d0548b8946462aa44c5a32401491e39f85c1248d521e33292a2a90b51cc9345483896a4e82a40c73f248d51fe02a8090a8fb1824a34547b8a5e14cc25a856aa8f3073c79e54778c2e1d9488e83fea8eb109c1c7523b8fae20ec30186c9247551ce0998186a8e3173ca03546f87b60d348a1546d827e50c4449817aa8d70c9c1978337146e51145145469882a0632a33c40928a251961d68750a8c72ba45708abb0d8602e4a2f4a0b8d1a1a3c505546188121dba411c47110461762a2fc6e528b6212c38d545d8aa21b94a2d884b23d1516e37292d0a8b3003400780e4a8af464c3ab545586660cbc2b654538276050c01454518d861762a27c50d1fd1228e39e86030eba228aa26c74f28970eb43b5544994962b4c0d28b4aa88f3c6c9578fa0a88b113c3b29440a8872d5456e81a514a9510620a926ca87f2d3c05a8a4ea87b2b540d28b4ca87712542b985b2a58b007c2bb92c4a87329544ed81d3149d50de363871aa86b18dc31f869b25f944962dd9124a8670b3432d9384a86323742e78737280d48762d2921ca85f33cc3aa8cf0809309342708048a85b40ec826850d1cb150ae2d185b10e92438aa14c15300c5462e2ea8087231648d2983c69d25c546265df8bd10e7a4fca7eac155260e06027e9c5a1231111be7e9846b08de3f827e9cfd308da40ca7e4cfc908d611942378fd49f9350a47e4846d205550a623384611f8d4ee625b80629d8f021c76393b8a84f13e427994258cbe454a4d8c13f136226cc3f147738f3e1dcaa11c5d502f605f404583e2a84306bc0db89fea83f507c0d581b716d5507e4fc81af14d1484e2dd875294cb175446e813f09c605ea3a5c5510a9a14ec53244cd8e96133235bc5bb24261d4c099889102f643ec2d786b68ea31d442c88758a83b152434687c8a8371cf430184090d09504e2ff85bb2825506639f83c11249505e2dd83330d1e43de87b923ca82b10249f654138d1a126c892d1250eb1020646e940701021cdaa08c155010a503e1ef8180a27b16ec90d490d88aa1d240aa83df2279242e485890d0051503648e891f0051502e0a9807d02f5502609f8188a7e717142ff93f2a80f04fc4145405889a340a2bec5490af9500e39e84250d09500630185c10c1621a43eb91df0266268a9ffc0d50f5315743d4457d8bfe126c2e491450d1a224444b90fb223215f40b284d2a7fb14ec27f86c30d1a4fba9fdc7490e860da29f6c6c327da17629fcc6c30d1a152427f84b323e524962dd92d7124a49a29fbc5d10ab618829fac60327e7126c5c653f18b9204dc90953ed8b8a152445388a910ca221c9f653ef8b8a180c24d9239107a143a9f6c6c30d1a1d64237871ea7d72a340d589e6a7d3157c9f485a10c414fa606a86f70a61446e9ce84990eb2446c266445382ba114c68153e78dc214ec38d53e593aa06ac53f51e38abe478c31053e38bfe27da9f0c63f038e072432286f906292a66347868d15314f7e9ef81ab035e278a9efca89036e2742883c343019a01e40904fcba20e3f2a974c73d25d14b862e092e0a49f172492745298bce14a23e4c5b90f9146c62dc91b08d9f1ad43675345850a4d129a8c22726a122963a088a4a7bb055c0ce52af85024aba499c5c912654b2e30392caa73f17e49cf53db8eba1ff2990c6770599482635d93209c4f00fc7134dd38b92374a0e9c5bd241106f60de81d2a7b31ca4320863b0dfa1cac3c84b898c1e2e229ebc15122514e762e5939ca6770f740aa933a8ef31cf43bc52e78a6214bc25d92e6a79b44ec2a9886d110e1c7a9e5c53f096614629e4c5f50a53028c2944b8f8e7a2e3c1d1488d89fe180c44653b58926191c31a860927994cfe27f933ea7470d2c20b82c2824f049c09080890ac54c7e1a582c6a133426496186470c86009c011931f068a09f420993a306d24ae420053a3a132104c9a9c43309114c7e84c8413091d4c1e2d183b0a587105c9da5099a132105c1a58487087206343038794a13318d400a863d003a459484c8085069a09648a18413040e10d424350998c6a00548b286430da6124c46e86470e6a3b1c84c8949139224bc0e786c91ebd426631a801522ca190c36986470e6a4264241919724431b0c363894ca32f412c7af837720dd426631a86430da642642b68931081a1b24209906ea13318d400a9165079e4d4a763c63d0c6a1a723eac7d51521268e3019220932f104c21c9254932b22cc3eb876a91bb182498f46278c8e18d43978626919b1f5c1d14627932a189c9e586430c7a181c4cb88cd0d86188c3c986f91346233c9eb88dc9347008c0c9801d01ce3b140cc8101211211f480449978046189c0c9801d132a039c321863d11b226ac0d280b511fa49343c989cf0df21b8476349958c6a18f4477869b0926) (ReplayFast.packedGroup 6 0x54f636b910ea7e3174430391a68a07101420a80672a460f442e4953d0e7a1d4c44890fb0a064fc2a9eccc10a0646dca56553b949e504c5254dd189fe3742a9cc7c30f6d54de4328758aa6b1d2422a8790aa671a3438f55318d1a519aa97c551015a1b1c289461f907a229c90645038c062e3c65a9183194505663a486070c2646f425a855b02b2187c28185f50f0214aaa24c68d289154b62af8386aa5744b42c488292a53011450e5527826e1f52a92c2811e814fc666095230e7a4fc465955238f2e4c3288ed11d0305548639f83c10ea5547e3469456aa3b196c34d551b884a10746495519837e013c15d5517864e0cbc5f05515884a108463054fda9fa00a2a89c1f704b9542e29d910ea9ab1d1c3c85323a9aa542c565851515b2107499183e515fa1024a888ab10d920cbc4115511882a51a481886090e61543e364831d1045542ea6a9323034e542aa86c421083a30daa85c5c90a2a31b465c873f27e21d4c65788910c121f5ca569507a8d2019a314c3730c51535628a94d52a0d5426413840708e1541e56c8afd0c061024a018aff2a0b1e7c10f54d5834e5352a7bc7490ee5535628a94f70b9232e43cf86030d86087ca6a8cbaaa07157487a55018d1a152438e54ff8a7602e4a2d54fd82b207e403c80cf0976018a6e8c71923e622142ca8dd08f571d443d58718a51f073494754f787960f4456c54e1a0620df47984515a09e14529e0c6c3217d4d9610384b90d0214ca979c62f29c11d3631e86470e9a50ea8e3c4970a061f8a670c63d092a190c24b93c084b718dc31f81c7038a1a6c12d4515a38e104c97985150e62338467892db0b7604cc94d90fb112248f45e783e126ca123a670c7310d86338486594c729ee0f740c3813d21a20fe493754f7a19641d4247905329a253daa7dc5bb155153de1bb8f66a38f4bcc8e38cf10b76104c28a873125b604cc94d90fb112248f45e783e126b64d961a3834d0da2309c53986c7265302b474351c788264bcc28a819329ee0f841ee848508f61cc43ca86c30c2e1d9492a83ff030e04f40bb817321a218cc31d8575298e1ca41b0869d211240246f087911ebe42fc0cc811304424ca47628a11238e025c9b254f982aa0ecaa7bc41325e61cc43ca86c326b610e43b283ff29ea42240cc8ec529ea061c8cb82ad21ae078aa7ac2b10da153a602980e4a5e71454694c13f25e5344e68d8d1306ea34a2a0ec7eb29d114568278514a53b138c27082632453011c9145295895201140c3487b82ce05a4a0e451590f6145457e439183ce0e4228ad4bd0a2a1fac94e887b19e22f3c09b929524794b3631886390d394b0e0218360a38713bc3514ead808652e228ac87b15fa5294a5e887b19e22bf428a929d1d5a0d2c1a686d1184e2f3c363868f07b2412c8e190429d5b17fc96692c319221cfc1e28ead02662aa228ac4170a2a2bf43988c2707a21b1c82554f3852e398aa78c41326b53ab6a4e86d1184e061c3638eaca587123c9618515184e1b1c1e8904ca9df12ec2d9405f83fe080402f8270a347468c23993c4a9db172c21787372739539e2418186a9c71b1c19880ad1c85420e447880911493b0684181991d81533e0e281c9057d145620b86d08a2314442eb85149d5b11dc75654898f2610e4a449198a98b1e4ca4b4bbd8d1e2ef29adc48f090e10e43ca52cd891e121c21f8794a34713848d1487b90f6413e303912e9f2b0d0424349358b762a4243dd4bd25b61b0c09986031f2a53b482794c50eb64b3420990cb0f2a121423d908924aa0ffc0cc812f1d8a05149528f0500861d2443d82c7126a4912966c60325b604cca5e8f950d8653143ad904f076e1b44a638417259a10e4a2283ff24aa0ac415a86b5025e1b2c0a291c506d218bc32d803d04061d2443b9245178e4424a09935b177e157409454c5a27a1dac5798bc7114e219492752cd8f2a4b3420c8433299249f49348cf2a59b1b4420b848b031a0ac4975504fa9da3e54361904f299e412a827d4ed1f2a1b0c30186d1259a538c21f94c520a61e2423e904f1fa21c3482282cd8cb6538416654e38c061b0c36892cd082e121c15894b78eca0ffa966c1930f2a4b0ca734f95a97a4b6c36181330c061faca768ce10f2a4b34368904b296e10e43f5904b0326121c844834d06820664762876507fe028490480e50f22016c3a48f9507164a32a5bc4050bb222ac42b83d1296d4b363ca87eb29c533863f592cd091e338486554eda97a1cc2a73d4e7254d2a8e50b81a515452eee36c855f1775148e29185f4a9d71994a7586cb0d6217d2757d03703323abaa75c6650d661b2aa74c347091d539ea648419082612225c3c5c50d1a15245c354e3882e0d1ca7154e58d6a1b2aa71c439090d538631c86caa9bf010c0a25383867a4e0aa6ec4b700fe13da157c631055d536e30394d9882e0632896d4c72259535e029808ca9ab1cf43ae94b4a9931d74a6451d78f2610fc8eb54d38e7e1cf45d654d185721b42a67c3d1079e2a72966c41725995336a6394aaa9971cc486554c9932a47b22cfc59f0be95316a628acb07862a72a63c6330c821b2aa62c3c507b22e9aa61c5c525ad51963469464a4cb1d2481ad2650f213ab676c903502ca06646d98ead023639547e5903f09d2142481c54c18b76171466554bf89fe14e4373932f0ef952f62098038a977))))) (q (q (q (ReplayFast.packedGroup 6 0x79494750e38812514282cc61f114604fc398813d02660f2c28a84a921c649fc39c873f0ee654148f78c9118f21054204849b20b1438e30f88a3027e0f2c6788ccb21c62f1c3499466a1c7187c451813f19e2102430194c10796438c643873f0d864b5a871ccf108120f7c486951123b9228e1e5861f0a2a50ac45185d5010e48d4924918b2916438c398879f0ee64624a86951723ba47d480885bb0bfe1cfc1298753231e4b8a451c5150c3e50ac1e5924929821dcc8c491dd23de228c8928cd31892468c60551258bfe126c2bd91250e421a4c4538bcf295a15b28f7c3cb2a1a47d439f93f319a631248f78c0aa3eb2fc46488c3723df102ca8751dd99e2315c60e91a388121084a8749358a2a32e4301861f0d6e468c099813f027a32bc49a884f0e42210c45394ad00ce511462091dd0baa021c89e94ff194d47766578731193a12a424d879f2151468e65c8603234648d4924948b076e32bc63681870b761cfc361840525ad468e3018c9d0b8a4924657849b0af61c8445394ad00ce462620a8186a27b12d42ae9426a24f111ca204fb982aa022c1ef910095db101423848a387be48b235bc61f15da446c1e58fb9114617540439249224e33fc678873d084a17fc90986b7111e157440491ef19c9449e1e586030812500c67986c328ce16ec34792d717a2128c93e511b8a2a1e6430f8cb91976180c924873d0eba1b0c6578731219644f4368841520e941fe301840b2565228e53988a314e93ee666988a319a92bb628a87990c3e171457683cb1f72546c93e93f3249250ba7dcc3cb0b8a13040aa8fb90e62414c1ef911b19e241fc679511b898217fc24d91890d26449283fc60308122e3a7dcc6090b9e51b2576c4c10a2a1e6430f8a5119761cf49248caf0e624fcc24d90a9076e0f3c2548bb3027a48b2570c4ff016a5132563c5bb2495187e28a861f264520de3f687c48c3f05640c988370c3e2b1c9f548058af6215487d911911222012563c61f02b21b6457485490d1a171441b86070796504c3a88af7111e172ca91952d070e210ca958af129fe12cc561910f22361b5c0a191a3158e106420e8acf0e924912563d4ed089e2ad4363907e957b542c238461f906e06ac30f4a998d1e1d42477c76528ee0ffc282c6bf0a09187e30f86d9106e056455e89e10b7623bc4ef86030d862a644f487650a760f2c20485d925ae22842ca873f1086443c4ec94ff0dae54d44eb4abd8c3e1b6441b815911de277c30385710db213fc30986c3114627a43b285f50a7622fc45e85d10c060f2c20494670bb21a1c34788a11156229c4e9884310822034a7f850f13ae1264227939d29ba04cca298381014a0d6c20148ef91de187e41b81ab0c3d2aee39f83c127e92a6621294c88c3f20dc0ac86c3158e187c55d8abd15c214eca7686d115560cbca31873107964024a33834315312af66e986c30c061a342a494ed157a4ff424d93ef155a48e42ee840b23b92af66e986c30d1a2bb4557953f0816514230fcdd30c0627844ee849b0d1a152491c861e95772b1c41b81590c0e4b2c2af87970c424fa42d093a1157a2aeca7684211556102c1e5950e957b181c310859d0d86180c309868d0a9247d455e832729da1d9438f85f50da22abc0c1888309fa3fdc8938fb91076144c1a8828b04923d428fad41308d64fb2563c6c3106e0564303952323ea54b41c3853529da1d940c6840527da2b8455583cb065e51444119463114210740cc8843158e4b4436b9534a3eb50544ee48a3884a506a41bc83702b22b74361921913b6154445180672a822b5427f80b513ee2ae4a228adf240a1b848fa554191de20da451c5510c06056491d88830eda1b5c4518937aa5e20fc45494ac914713f427f8ad50ab6490241bc15915ba1b0c90c89db0aa2180c56985c50d1a20dc56b849b126e041c49c483782b22b7490c89db15a61a34aa080670b8a1b0c2a886030c0e184c2b888a315be1d94a2285f5157213f4194871f1106222c442883b106e21942898107170d55063618551066248ec441871ea27b16ec89e83792969513629e851aa433056456e86030c0e1b6456985c50d861a34a26921915724fa456a953f29da52b4033553f896613fc2a488a1115622a44218837110e146c8ca871f01620194a85c31b024148660ac86d915a615243468add0d861714301860729da019c18f871f1102220c42194ff15aa157c1c3921915ad513636c8ad30b8a2b7456f873d0eba5132499c68d126553b63039468a8930e642d94dd18d861b1c5144cdf9842337c66786c70d1a15246e8442f8b9610baa1cc595221d08d624a823482b3069c0ac520f90761f5c9074835906a30fa9f8d44500cd27de2a8832928bd20d62ff88351551140e2ff868d13ee46c487d8595112245120acd21507a2140c36c81932886172420a80670d8e140c9f884050c06514445088ab25ae210c42b87390b2a1cfc0d287650ba21b6446488cb287228ec2b8834f089605643c88a4d0dae542a405c0ad1d11140e1e88503082a1014405819328861724a2888a710ca51243ac480b8da2019c363953f19421a342a494130ea232cc44888970fa20e1c405888729da468c38f81331cfe0a5c1c1553f8eca1724301945125ae228445588a70e72165439f884310ae21940e987590d1a326c6338387089614d42af87911932) (ReplayFast.packedGroup 6 0x157c5368a0b28cd1ade314861f03ca49342e986070c4214543cb815528da066c29a86b68eb31a345de46b78e92112ca7692450dae515435b86c30e36220c392c7d721c51ade66785c519bd18a61e5861f03ca174c303862102aa29942519115033606ac5078a6d0d1e519a0cdc19b0c3e079492685150f2d163e24d8628871f319c1e18bae83370e3c0cd81e50c3e174c30386210a6a14542c786b7126a1c8c2b083bf18cd1c8e1df8a3a8d6f0edc2ff85bb02aa1c922c7c51503ca187c1c7819b0bfe174c30386210a6a163c3918561126a328435b8c668e4717fc52a8a3b0d6f1b0c39f89248b1f14542bc81e50c3e0e3c398819b0ba6181c31085350b1e1584a0886a3126a32845d7868f278253b4368458f8e9215e42e986210a6a2954361953b0946282434787ab0dae1ada1c7c3cb0af2079430f87310ba6181c3108535126a1c8c0cd85ff071e1b0c3ac889b0abe16ec361858f126a17fc30394ed28321b445f58ba318ea0cbc205900915760d0c3728c329137506451e4759871e1c8c0cd81e50c3e174c30386210a6a44549fb86c30bfe50644928a3f0e721024a338abb0dae1c34922841910450e3e30f81e50ba6181c3108535126a1c8c0cd85ff0b760e3c2b08c7d0e7e1074a768753181e226c1979508871f16ec523873f083a05345548753111e226c4078827071e0dcca3584708e47079430f8155033617fc2dd85d30c0e1c8c3618a0d076e05f40998a910e42229c3ac4a0d941a187c0f2860703361c8c2bc87310e92174c31086130eca112c92286d717760f7c69793c91d5d2eee29a86c30f5616ec2c789350c0e282c5e18bba941b187c0f285d30c0e188429a819b0e46445425193f71419163e199868f0b1d283636187490896491436b87ab0d1e28345e1c409157717fc49285d90b2a2284421910e8e4715e439885d30c4214d449a872314be157ca088cc90d462f0c199868f282e400c372811d189a115476047238e92174c3108535222a128c9fb8a1514ce505c36b86e5146e1154922419b8c3e07942e986070c4214d428a81ab03362aec49a8ae10d861c8c42283bf076e319c1e78c3b174124d62ff893498771d942e986210a6a4fdc0458c6921fe02d427f89f70a3a16c461886d7170f113c3c84ae1877e31c255dc19b03562aeca0986c30bfe187c0f285d30c0e188429a85150e46249442285950e7e319c9fb8ae118d12aee0cd81ab03ca187c2ff85bb0ba6181c31085350a2a31c4a09873f19421d4c9fb888f112232ac421883b016a13fca2d952f27e231120cdc1ab03ca187c2ff85bb0ba6181c28a815503360edc392c17d030204cc0328a9110aa43ec39091191122229c39288ef8d861d668e785d88e4b0f3c5c38bb7094632820cdc51503ca187c0d585d30c0e188429a819b28261d243b2844b0e461e4444888830dae1d448f4876d0d1e0ca403394451876128c5ca47238b7643ec91d929b00ce04cc82c419b8e9205542dd85d30c4214d430994131942128c9fb8bb71956066c91e80b509fe1b9436b888f188a54d442185f11b22146a0f2c1e5035603b2314c5bb0bfe15ea2c7d1930eb10e4e47785f4869f126c643419b8d1e0cd487b40ed8a2a163c636814d0e7e0e4c65c8603130626040f2861f077e446c1a78caf242649fc447889101da203c3eb94ad00ce511462080b3084e066c314838e869f1d9430b85d50ae22374304813f280e0d3c33482af0e5e2dfc393877320b2019c8b286d3223a02b43648e051bf20dd4709458f8a2a541428a858f195e16ec39883930c3e32e43018cbb0f321cf43ae84a317660f3c5c694b50a1a3a3a2c7c51503ca0e4c30f85d502aa32e42b888dd027e501c3348fb90e4a1cbc5d987270e460f3c8de8ca7016a163c65d861708961dcc1d781ed0769163e29e84ff0c061cf43ae8abb0b1e146c8b688450dce48ec620912700cd2aee3aa8b8f083210141fe439383ca145464e854b0b8a32e430f8abb17660e4c636873f077e1d4c9fa8891195e48ec304813f00ce416620a818e9577152c2e283cf00da1a4ca508759195e225c46e911925e10e4e28a8cb903ca32742a586030c3e0e4c657893589361a3440248a38e921ade2259244872718242e7813f2862224c45141e58a2a079452886b714e6180c49a8a690b762aec50883d520b2290c39f841d029a46ac447880f0726079c5199445144a102c96e50598a2a541435b4abb83ca29cc49a8a690b7615bc301861f1576175428a8a510c22022c2518a430e7e0f040a68753171a223c24c885b096213dc34394669907199425348058b8a201255dc1e514b61454528861f14e62aec50883d50d26320ca508a689907296c2e28609027e1d6444887d7031e101420a85d90d92289255dc1e514e6296c2e2851514a21adc30f893514d2320c55d8a42990724341ef844b14661cc421083cb206d24d6924861e914705541ef817e83cb1adc0f2893487071cfc96b41e58c3e14541e588a3026604fc09e90590baa021c89e81e50b7617fc548927f109e1ce42cc873f01da1dcca828c911906543461b84090faa02e42ef819a83cb187c4518133027e416439883cb0a2a33c420481e5178e52c460e9445082a544462b83e30842112c82a41e58812187c04383cb0946321c39f841d029a1b0c2ec88231142229c18d880f101a21941c983830ea2)) (q (ReplayFast.packedGroup 6 0x50662e094c0a7c716e49f1540b8baa502a601c53b1805148630a8520a3ff13048ff52818b764a023f9cac70fe5314e05a80b318a550561ff83b3014230caa09c3c9077a31c2a08c44f24894f3634893cca80f0b0c1fc82bea8070a7c70448cd919a21a2a00c027002a05129fec12f29bd4fd61f683b29d4b09cc19f82c29be31d743b847db9be20424752477d8aee15d41b4477ba93e41922efc77b0efa177c2cc85950fb54fc62e09298a7df14e4a1c417f811605fa9f6c3d1077e2b129f4c55d290505fe2ea92e302fd4f0621691eca743510403352578d92144a2b9c57324ad4c8e1478fa287ab0f5454c52f18d1a1c62968cf111ec20a4c70b52c98bfa0e8a959c5f90af54a6e1e58752a51f1b14198871ea50f01ac0005285a34a4cd293ecdcf1e9e083c7c6524b86861e34090523d8d1a4f3291cc693079e1d5a602c6e1180a443a918c5fb297d461e2e085f9230e1452911c4ff234d486609f8178a423168c911487b885a31022bec87b0af9217e2a4889d0dc213fc259884722da176c42f520d8dca30fa8fac66522a547be1e883cf152d477624d8af283f3174ca08406383f2018a8d0c535070d1cde34691a08b17162c39b858c91631cf445851cf8086076a8dec121025215740774ca7867e329a8d3c121025202c429a851aa3474c6c38e5195842a4d8288cc68f06661c72563c1cb03920fea42ec0430cd5184636b943681db187c076885d1966446430f80ed158e31c442e8cb30eb22b748ca91150bee18428cac61f01da2b1c638873f19722b847b74ac781da187c42e8cb30eb22b742ff8ac7223314946504ac782aa32cc2dd80870baa128c501817b176e0edc099868f230e1d4242ec7590c3e03b49248adc8c23021c2b085bb0ade174c308814d0e7e217488c8687158d463e8c78514a3271d242259245076a442c201518f91221f5ca285119810e1d4c3a783b70d0e280c2d792c8a17f12cc29b84ce81db03b47cdc61b03352b1e563888f0932216c25884f2972305342138b909c0b199433185888fa705b43e991948eb306a40cd40ed8c3e03b48c58e050eb2446492484130bfa17042a6860b10d221ac3eb8865295a3e6ca408a0302aa42fa7cdc5c10c1621ac43283b707ba0f8444b873f0a2a2e923acce0522323e6c3ac4bbba50a2eea891c73f29093e6e92487310bfa17042bf918f1f36153430591df292a21ac0998865293a52045f54f9ba8de450c1a58f9b0d46448c36893c0a31f17f42e0857f076e0f742a691df292a225c099873f293a2faa3acce0524921cc488c84130bfa17048c787590a9a182c434886b0fae2194a569481217f2fbc1a5935a8eb351bc8a1834b0d461b443618759217d463e2fe85c1076e0f741f0854d0c16225c435873f10ca31dc5dd8ba4a31715343619400a2371cfc7b751199c0a187c88c8133027e04f488d91278a9a477a88dc5fd0b82446c64d85d5010e44f465285390c1621ac432948118d6128c892c5151761446e2fe85c10a8e182c433886910d620243eb8865290231aca82925119692eee1e78bbaa233381430f918900ce4924398879f0da243de36290ca9f371534a4a4e058c3e03b40d48e051f3617f42e086c30a9a182ca00886b10ca48f4a408a9b28de2b227cdd4bd1c090e061ad83808cdf47b433791569c0b06a430f8e0502663e6c2a691df15ad3e6e09988ed11d617f42e086090fa204eca348067295a22ac4538d6510ca182ca4085350a8e14e45628ad315aa12d49d094fd29662a5a702c5fd0b8246240338e0529591b0636093ad05260a7c7cd4fb98c02549a757c419080a121a702c8ab1aca4c022c0c05d0b0134be39e875d1a5d37e60cc8ec49b231e542444d2f971a225c28394b48a0715242814cdf8c064832667c5c527e92fe62e28bf8994f09cc15f4c7d864e0cdc51b49a38fae268a61dc13324d130ce02d80e4978714dc9184bbd866e0c9c4eb4bbb8d261d425d7c7b10ea12aee04384f4941b15841c349378bfa225e2e092868a1f180c3b885dd0a1d20d620e88228c531a342e295368c3f06bc31445258a9224d20f2c845026648420cdc61f03ca28fc0cd4515879e2a620cdc5150c52066c30f81e50ba6181c3108731196614942b0855f29da326c65280670b8a1a34361953f295914963148515033632cc30f81e50ba6181c3108535249a064c527852518d61cfc1df8937193617143a98891112e1f5c91d88870f2e5144033868d0d861014a22871f065220d249bca4f1966180c30393f7234e3294361943f09fe27dc61f9445126e019a292c62903361454659861f03ca174c3038621249a184c0aa8a0d19361e5c2b2874908961a3436192450a4a149c37885b31d82547469f4a0d82aa293c2e986070c42184c25191a717620d643a483350d1e349426d90028c530f2c0f286070c3e502450686290336187c0f285d30c0e188429a9469175e0cbc36384071576519c3468823083a31da55dcccf1576322a5d7cc092a62308255dc73f15531714a8f4a0d8c3e07945068a3f827e47c2506c19b0c520794303861f222a145492687970d6e06ac5208a6d083a2496361889b8812208a35bc337064e0cbc518944514450d661ab944506b118a61e581e50c0e187c2e981550c5251b40cd81ab0d6e5044536953114b11ade0d581e50c0e187c2e981550c5251b40cd86210d6e) (ReplayFast.packedGroup 6 0x19448278bcc828319445e685e1153e05045da81a7162a1b6442f8bc1178a065429b84ff096622745e1851b17aa1b940588b9b08b206820cac651179a178454f8141176a1b640d38b1510ea181c497892d03124c5c099818d080a2f04422884d21f6209c9f18bc90286514c06580c50792106455e41418ca22f340ca8ba902822c542c98bd282831b645e0885f124e4d0c5e28bd5173610a40a045938ca22f34361819517521b645e085490e762f24a9694bf178a2f540cbc42b028106563288bcd0db22f042a4843d162a2f4c361873b179254b4a5f8bc517aa1d74370889d0b2621240ca8197116e177a39dc5e1153e171c3288bcd0c0e04dc9cb85dd243519462f08a9f036a2ed420985e1153e06d45da81a9162a10f41f38ba9264e2f4c0d98a130b8600e45e48731026e074c42c90fb20621944434840d0e764e7c2b680650a6a0d2c09445e18bc22f3441e8b1524922f240d78bb50826405e2a689f7a73e21a40c390fb02664a6241ec5e1179a20f450981b713ed20f62f08bcd107a27de9eb8bb4907b4cfc80b8bc48bc32f4c30391850bc22c544fb8a1303562ed43c98bd50eba49245e486010ba6188429a86c322da2f149fb8bc1093616e441e8511015a15b420b81870266486a41ec839107a2024390917f27c62ea4099933aa72f18044b49260a2db1b0c05a84ff0dc2147c41c88810a2604348f449f78c0e174c310853517a644542af8bc1178a180c27f86c324922f24930813323e117860a88d03230a178423d8797033e0f8a307d0fb280517860a8819d0162340c8c285d30c422f4c0c0817d0bc2014c509937527ee2f1436189f71736110422c87968bc305440c0811b0339164e37084b30c1e13fc44e916d108a164c2f0860317a54cfe497892d036a2a7c9248151233e2f240ce8bc10bf202c4942d285267d405e80b93a31426217c5e681b5272d217e2af885ea74706c49cbd227153d405e497892d01a6037c06c8a13036e06c45e68a9f0c0e3b763f181889daf4f940d881a713d90dee76b837b06ea405a76bcedd06da3b5a98fc067036206d45125307a7be2a049cb8ad8a37b46f49838ecd06e63c92983c37d06e23b5a8decf411dc20dd480d45619b82132482d42358e1a1c4c864414f810e17541a592492a2215841f093d70822053c245843502424c1c8de800d00ba054c11a82cd23ea13da983c00f263d053e0a784110ac211ec5839468829f10442b083e107ba4924043834b0baa547ca05817b029e0da4319863b260e04ac8a98ca7001e4e8aa8fc087249254442b083e11d8e0f742ea90d10c6618ec34e92a309ee12dca8f4c058a763012a45c43529151586043834b02521584a84551f86960484a4e8417027a4c7c8e8551d827a52729d1c08727ae46f298fc0a1280d08d604385d502f60d2c98f93a302720484a8580a10469545e3618b16aa230d2c0e281c9082e0afa983c087260d4e1e9c381bcaa1f1cfc49b550b82560d8433084f6aa1310449ad546b80aa081a7f3c3f90586076a6e2cdc508fe415a7b5c3251ed53d1e2e0946a9b8b3f9c7c48217042a082c8428dc51e8e53f601f81e0a80747349f1532d809a00b4079807297cf4cb4a0147af924e2f9ca7e8bdf0f5e2e245f254fda61a1dd48278796a02b53f4791901906ee4052a7ed4fd1e7e0db481854fd86d60dc479854f3969206b452454dd830216ac2d685f4a99318642b954c1827a061a28fc8431012147aa5fc793261952d61ee8b84a7df202442186e727de1ddaa59c68106960d3490494b1802e080a9a4c2232691528602882d503dd527e1e683cf15654cb6a4f932d052a53ca996d49f1c860a84996549f85460a9414c8e3aa807527ca018e03054e4cb2a01c29d2805527e78d8e1305363cf225fc271097d525622e83cb21b9522e19e8411090d15d62b885750e69520e211925ea8db117407651e38e7e0f0c5c851718e921e4228fc51f0a3a16548fb4c0386c60e5c01481d504b9217e06991e30bce14b42d7819c8f470f74501478b8eca1e2a054c4910fd21fbc3d187bd015201ca134c09f04d10ad615a94b88fab016402e85b302ee0f922bec1b100cd052630387d517ce1cf488a8bdb18062a940a48bdd0abe0e1c2be8bde829317142a4873d0c1e12cc42f8c05028e052420c8d031635300e88a8bdb0ba6300c310855f17b91f565f286c30faa2f7c1c3930d0a6a15843c98bdb00ce45c42e2868d154a0f5ca9b8885114e1c7c23685d88fab149436c8bda8d0b1f542c886848d7f1afc13e5055a0aa06a45525055a8da41545eb873f082645f45ef9483026652161df9280a9074b6ca36c1af00cd518e0c0848700aa08f4101505582c641545f3873d07ba2e145ef85bb287e2f842fc946317b651ae89d868d10d621943a7546382aa280ca2dc1ad1431513609992daa0ab2a941ee8749087e1d948eb879117c251346ab8b1b170a1cc420983ff20aa4d1c0cc8eb2a89b101421f83dd1aae061c58d8b8502662f7c8c381ad0ada51bc50c514ba2964f6a8b8c0670c3e2c6c30186c322e22f7ca2688910fae1dac3ae838d17cd45c6a2d8bd70e7e019c1e0861f16363dbc5f091712619516e033861f0daa2c6aa26c5bb2a4214941ea8bd717b6128c2b6543f97c6186c0cd9111163550e600d802101c93c1678283e4a85f14eca2d52998b6e4a62959c5b72565))) (q (q (ReplayFast.packedGroup 6 0x29dc6e88822812f0ba430b80eb0146005c04b84b703ee1e1c3c283150a0a1dfa051cb0f01cd024602b924d0f26174c3038bd50c2e355c0a8819d0312067c22c87870f060604a1d80910db2156c17487d50bea028c074409182a20674a1a8b8105d2148c2b2405780ae49343c983170ba60f8c0c08151231a04fc398813d1c8e3f44048812b07f23fc428690088123391c6d081070c36119478e86d9044a024225fc0fb01ea353a18bc5d3249a1e4c02b918d027a0c5ca7681da862f174c926879300ae463409f8731062e067c232c6a31c8e400c78e8da10d4a041c114814101da282a18bc6d90e9205542e9924d0f26015c8c6813f0e622f5430d8617033e0ba426d8e4720063c746d08229020e0242174c7311a49015e30391cd00ad05be3488a5c812305040cd89ea80af28fc39882e9157e29ac5ea924d23861e4c2e986171a4a400c768813d02de05cc0ce8fd10d4a06647f287870b66015c04880ed0abe050425f821b1ee10ba62e98bd509c6237426e8abf14d649343c9860703121cc40b78173071a185c6928fd10efe16cc2f987870e921e147f28317201a066423282e9165d2afe5ea924d0ba6181c029811b157e1374271855b11ba1cc40c4816f071a039c0518d250efd2afe0299375031129be1498f028d0718bc9c243178f220c5c341937e94db357c0838dea94d7181c0c4813f0e623a9a03dc173011601ec12d91c70ac929a630f89ec8f5f0f2c5d7414997c229a45528be3029228640d881a500ce1ebc58d4a6997c6181c2e99199287e019c3cb861f071a2c6a52cca5921ca4174382905e94b34184834871120d9293e52792b1255e3e72527cf131e7a0a1c7844a31a36e455a507ca0f18b9288e8198f41041a3e12507ca0f08723182507c73d141e2afc2e48a3108321d4c447880923da317a507ca0f08ea45f43984a0f88ea11e45118a0f149e2964531d4e11db529665278a23141e317423a847d08f20efc1e89355079e30dc55f8b99094605e462482550d1a3b9a527ca23141e317423c8a4f07a20f3c55f8b99048e05e2527c47908fa414a511cc5d08fa11e45118a4f157e0f448294a4fa0a60efc1e78c37173208cc1238fd4944711d423c9014941f288c5074a4184924572511ca4f17c229045114a4f98ba18ec319847d08f20d1c5cc869d0d1e0f3c8234a41881a317a511cc5d144628c621983bf186d288e18d847d08ea10645e44a0f886643424fcd4af005127861f9911c907b091441e48b1856e389a0f6c05f074207b23acc6e10a8a1d748f488810eaf210c404910f0b2a1dda35bc73d1e8d130e35b8a4f14d6130c3ab8a6f0872087c5208a6d0e620efc84790530eb23c1420693d7144627e4a22842714611d6653586b7149e1d5c53784c3043e29041df873120a641d43f5847f0822283c808832d14451d5e35b8a4f082606343ab860714d11d5e53585c109861adc5278a6d0e6241d42068a230eae27849eb89f9283a283c1e7875520a610ac1ee8a408eaf29ac26186b7149e058c1e8905320323c12261c6b7149e130c8278a6889871d5c2618a6b0eb21a3c50747598eae29ac2e0875914821cfc35b8a4f0fd622c444787529163203c40488b08eaf29ac3ac83bf1481130e53585c10d6e293c26193d713f21d64520873f0eae223c448880f10121f5c45887eb141e46145188a6d22fe29bca228f2291631adc52784c327ae27e43ac8a41116229bc8bf8a6c91631adc52784130eb2290426193d713f20534535873f0872495498a835b28ea28c2261ca6b0eb2290439f89e10b920f1453684c30eae22c444c8a691aca17f498044c394da47f45358759148227841e2814b0b921cfc35b8a4f0d0e3c143988d6d1a6234b4447889910b60744258841302da01942618a59242a29a40d4893713f214d421b8d030b4a13e2458c6b7149e1e4c537875d14d61d6452083c50b921cfc3ab88b1111e10ac214880913f228c4902844114c547f609986b725b6293a3acc6d513f229ac8fe875913c14c5635b8a4f0826522c5118a6d081a1cc481851fd94d61adc52783dd14da1cc48fe8413258e522c1a08a23141e10341e79030a58f0f748a151fd94d61cc435b8a4f27ae27e40aa83dd0866104c24391fd14de1d944518749282a0ecc34094630baa29643468ec1047e1a8a8fed1fd0eea1e528fec6b7149e4f5c4fc8f9b14d5476e21b8488a30b0eec5c8516d847e4dba80cc1a9087a27e279fc75d23f92f268198fe108f2415a496c6e709fe4cbc9a046b78d6e29bc3118a69283e1b545e446b78d6e27e43118a69071a24b2791d4ad1445188e31189f90d6f187c53546238c461adc52c46238c0e184c311845d0f2e453c22887651e4316ac76ac5b103424f243c846b794d61b5452083c10e7e451444788091daa29bc2e2868d0a9229b436186b728ad3b5620f922b14d90186030820297ab174c8ed4bc98c3629b45348a41083e48ac45a886514d61704a90451f8a3e219a5e2c4491aad2f060ae8d02957b054c03e90fe925b06d44f049279126162a41ec2b7000d20164fa89f90936201239dc173030d0dce1b9873b107a0dc476a43739d963cfc1b98f22907b3b7c39dc37d06ea4062328cf21262a0a9c1488e008bc300c49c380728bbf027c40c80bd0f9e1fda2c9c1ef000609b2220c441258d05062f08a9f0282284c0d88195976a) (ReplayFast.packedGroup 6 0xcb626d83c106590e060aa874907be060411e83b107660fb40c6432d8e7e49a42048b330d86106c41140a38e62180c29a8091121a136c36183c10e7e028c099926916b61024a6140a386761b4437b904b04a248cc0518fd30a6617cc5c340a38dee0be4051431797aa07942ad924d0c36066c2e98607062e037c1964317933a14944db41e5a49a186c0cd808100f6015c3c98bd50aca0c5c0f2838507821cfc1c0942308aa0e345b74455826649fa1eacaed03190e0603d81e50e7e0f0418a8bd500ae01ec040861b0336079429a86230c061b0c1e0831b070212dc5b243819aae106444d41e580ae01ec040831717aa159430d819b06360794311838107aa2d042518b110812463a1eac091033a067c61a80b128ba32021c0cb6f033e322a0f2c5d3249a1e4c02b807b01020c5c5ea85650c36066c2dd85ff07020f54048819d033e30e40588c8528460794a1743d58b7614d430b8b470e92128c1ab8b1708aa505c1ea86d711221e4487d85f1152216cc09984dc8703015c03d8bd5063614d41c044dd89ba3f4a1c0c6c30796438c2048315115622a4411873910ae221c20c91570e3604cc36b9034862f2f5430d819b0a6a05440aa8381062e2cfc5a08b4709fe16ec2ff86c30796438c20488a111564b5c42188410b2a43a42894381878205445ea861b03360c6c29a86070702188c5b78b650d86180c25bc4ff08120b048c78823164a2c4420d833b16650e0639f83c1239a49fa18ac5ff0b760e02040c07b00ae0c6c5ea8535249a1e4c2e9811d023e1b642af922701020554924831501da136c1e0873f096d136e5a08935167912de07684b716de2d6c3618aa8896f03b42dd85ff126a2d841c0c6c324d24b5c099921e862b174c92687932492181c5ea853500ae01ec08f86d90abe0474913808102aa0c541db817902660ee463d8c89192a1b0c25b431582aa16c418d818902660c54361838116da33746668c89083a10242388821108653fc5e18c590dae50421c0c4b716be31ec2048834862b33a466b8cf516f213fc25993e3031a101426d4081810205ec0c08133062a0e046748cd719ea12cc2dc85ff17064f8a1c0c3b706361b0c2878b5f0812176441188a7083a1d944068c7b0702464a287c6c3076e0c6c25b8b6d19ba1024287884d1086209c44084710e36107436b88a31911143ea7f8bc318b21b5c1a188a307c5136e42788591086209c28d819908e112de30193e324c21c842ee88a708121dc218ac0ed062a0cb65b0852516dd0c5618d86c30e4a220c38f871b0d1a1a945ac83430dca2cc203dc05717aa14d492687930c0e01ec08e86d90abe489c18a832c80f701ec30d924d17aa181c3c980570ab647c418d8535026604fc25b819b09b62d54659819f18e22b8464644db8336143c34b84ff09b51a5e1c68b4c8a1f0e344f944db8c060c6c47788ab114e22a4420885710ca221ca48915700ce44948f4833b241912de5298cbd1952180c27f82c100ce0e34a228b5318a6517462142c1a95a02b48dc925680f7174c926879317aa181c2b282c101be181c926879317aa14d4196861b096e28fc49a807a896f066c5a5432d997a327c361832d08ca502465844658c0616e424d857b10aa1c840c3883f114e1014287432d8c0604cc09f8cb10b723002174d46906a9031e02a937480af0ba419680c700ae2f5492687930c36136c23284b689b7355c0a8819f08b2508c53281330e46136c34b873f077e49a461f832909850ba619680c700ae49343c9860705d11c8e529832918851a5e52a83291889136e51d832918610ba625b84db2a0e0c7c1748331121a28ba26dd46900ce0cc452a8a4b0e465194a5644b794a60cc41948067288a310a232c19b13e60cc41948067288a2cba06fc6171aae05440ce80d90f0e037ca1d8edc865b031c02b924d0f26174c3038bd50db20b0423286d917aa157c29a8315197a327c65486c30c0613fc2599249196216e424d87330e1a223218ac0ed169a2d545a584ff09661b0c30185250b8a1a345a7873309322372160c01312f22614a18852512fd031e5ea8535065a031c31b81c503921914324872f28e20c5436c86cb0582251c49d8935127d0c560638057066e0c9c46988c50c3e024446040c7871a015c0638337065a0c545348a26862b0cdc1938315288a187c4f743178c3e27c218ac327066e511451a40c78c36174c303924d00ae0cb45ea8465096e53b418a9455010a441c09080c7062e474225bd469064e0522232c6171aae2e043c18572865b0cbc02b4317827a062218ac9490c3e2412174c32d06622822048c4591aad01ee0cd8b4e80af015c04891f1147e1cc4042860717aa185c03d8d2517f5024630394090c0e024439894691c8e1b44804850d1fe206ee90584a88373066c4f940a3a46640d204bce43020e367a048c09100ae08245ea81630c36130436c855b094606e45358097003a008c07340978c36058c02b82090122130436c8bd50ab6128c0dc8a6b05d2181c051809683731cc425f83151c8e368499687bb0fba06e40dd819b07722912051c1530c2e039c051802103121d8c3b081710d2e4a749db40978ba6015c36c8bd50ab613040488209249a181c0b1861b03020edc18a8a6b0eca025a18ac731097e391c6d0809b005a4cb43db87bb0f861f7405781b90376066c13f84070332)) (q (ReplayFast.packedGroup 6 0x10644ad89af0eaa11ac182495b929625f430f84511225252e4a589aa929b17f42e08d2e929725344a589a7092623749da88f10b4a06a48948912929b104ca3989a9134a252c89389a6929726a424986470c6a181ca4492c1135e04cc39793c5171226924a3c24f29f924ce29a93af276124b67038e29051a395245dccad0dca311a42dc2b703ad212617a81d8899f059426748398966126c446436ba09a0dac812482f8a1a399a374c6ad0dd11eee0d984c28c1b16eca40459b8b721a343a7456f8c1a12cc2b7849b10b6166c41788490f75209e2e9911717a91ff60a8948e8a7f256429f895a8d7b16dc45745db8d7a09f432083688a3f150c370851e862b0c545fa85db0daa2caa2edc8270bb62ad218ac827156a0c5459585db8352066c61543159072309c615873f062a17144138ab5029625344a588bb00ce06c4514885f18321834259892d111e202442d856f0bb630843fe87d1185e1144065492d904e2ad44998c2a917720e48278c269073209c55a894d129606d40d98067145220e461793050fa2308409b8aec90734d0c5f2874108524d0c5f284370342034c9188c18904f24b459588bb107228a441381b7184d24b64138c27128e20e6615892d181e20e40338827184e526c6948c20925b24b4099883900ce17540438a3f17ea209c613924918422bb66158a6b8e7e521251fc3dd247d24b641c92db00cd22ee9eb80669073209c6138839185e22ec595815110de2f14a478be517ea3064477c7410e6522ee41381af184d20e64138c27071a24b2413c6971856186c51f472b896614dc19386e52a020f56425910e862b1cac18a861b1072019c57681ab00ae181c9fb833707aa306c596922710a202c40a4945d185d0f5641c806715da181c9fb83d50daa23ba1eac067066e015c477885107aa29ac5fa43d58e82019c20f86070c360524a4188bb104e0ee41ea4aed9072019c02b86070db24fdc5158a211452180c2048ae18a761b0c3ae8df10dc21d5c4504839a7ae2b8441c86d913d920e630393f710712b8630d86070db24fdc41c89698336289a41cc61b107225a43ac8c2b147f44440cd8b2a92d3015c30d8c2d2222066c59647598eba1d6241cc61b182e44440cd8b228eb3180c361855109fe1b843ac8757021a20e428948ef866e06ac5958759164521460a894048e57303418a80570c0e30443958067181e28fc604896917111cae22e8697062b0c5482780670c36303c361885111de2c8442f8c070a762b840a486e5064e1cac38d888110862024887859523f606842288c1095c30c544778b2110de214255fc459259d23be18a8aab209e23ba428c3151556413c03381b1143d15f60718850862b413c2be8314870716ec1c1472b8a7602c4068945f02910c5647188e500ce181c36c93f713aa2ab419b86d1156a1b0c3ac8ab7156629a40cf8aa707821cfc18a8aaf07ca10247e788230e560d522bed04f0af92aa617e82fb034115f62e886070c4214d49fb86d900ce15f45148dd11442180c5548a2b0eba1b843ab888111424f9c2368df09553019c76b8a290c0637440cf8a2714360f5c2e4873f08124b5a535cbed0eb22fda534c61f14fd1eee85f80650f75299697d92a8945f2ca43468b20899b16e424d85370966133249ac54f0a8e287a246c601126910ee21d848c93df026c26d49b783522aba4ced39b273229fa4bcc5790e61251e0d68a28927704a4090852701dd24d62dc8a90925b06bc595430d861a4de2486c03d028924160bb81710b6523be0d3806691a706cc51348c58c0e1892456c5370a72302a44dc2f726cd216690894f890ab173c2c441f1809e19cc10e81f0847f08fc89c484d807e4efa41fc041143920d632086630e6a18248bb48058d8a208a3f8d43109511f7617a8c328fb3466c0c447638ec64f8a3ead1510b650ece1ee874907651eee25992228f5f0d3404281208f2713fca48451f8a3e4e7a3c3c19d0c320074011874d08a603a23c2d3350dce219c42188090eff47dc9e54763909e210c5e14761a29e11443b28ed48e67108c918472b883244da391c73120a51a5e926862380ae1e5a2c9c5fb0a7224b2291d21d0301146e975818c8a1f28145cc81ad03662c246ab8a9289bb1d9422883fe89b7041c05744b78cea1ab416f8592895f070c8ad87d90c5612ba22ac4551df6087493e4455839a08a493e4381806238321acc20126f25352196d0731f660b7c7c2431788b2038c3c885f30a6616bc0d143058c021fc2174c77d21a21cac2fa41e581ae0c1496f40a380b60c040ff408182a6485a03dc3d129f5015e051808100f6015c303831705d2102418d838d13fa1b0c30185d9115622a44568841110e209c8f486d711462d141dc847108362cdca2281e5165213f4a9742e980f60c5c051808100ae49343c9860706b20ba42279445121a1b4492487310356289c52286c9083a422218bc0a3010201ec18b838d16f10c5e0d58a7683cb185c3b285f5089e1d942d4877d248a0bc420140dfa1f6455a051ca3f249a186c0cd808100f6015c5ea85350f26174c30381e50ab60c5c301873101460d5c35180910dee1a9440280df079641140b98ddb020e3a0206fc31b079610243d79045083249941f140a381460d5482c8731063614d430b813307020cb46ab815101be06743c185230c6e191436586c31a7d) (q (ReplayFast.packedGroup 6 0x3de2109c2130f0a085410b8db08f0b084c6ca821d1f99084e109821b04323672381c6190bea16ac68146a98a9a15444f1465781420682313cf611dda0dd481245b58cae4d3229ec53d0f2514fe3e587c0899b18cc8e043a3886e523218bc4231e7d07e637b8316817342c485b8705217102d605a80b90826005401381fd030d02e629f80b9074634a40fc90990fd63b1c2da89c3136624ac4cc86030d2613322dacd29017214fc0fc90990fd63b1ca0c83b712664c2c435886512521d420fccd290a7e104c0fc80b9074615cc46886a9098515ce0d6819a816b07e40c980b90746191c0118635003a16d431389830ae64f543b2872d01da039c46580b50f2e3b22313c1f90c3e02e22dac0b903f203b40d793a68a7f189c0fcc5b50a7e07e405c870311ea270c3c2843d225225c42d2873f078a4ed44d98c3b03f21e1420984370c8e4b042f487f28f0b1c0c29f81f9138602e42da88f50b92260c1eb878512e21cfc47489b3026e499a474c9c30c1253243b295212296271a3c2c6d503f11c0e2da93d5002a009c303910c8b6b07e430c81510f0a16d42e987028b6b1e140fc93d702a214fc30c80b91306271c36a8d5712e21d3420c83c10b6a1d544e14785871a07e229fc1f90a7e4f5c89485a5276a02e41d184130f0a1aa44794785887a02e41d1878512da26e439f83c5117f17f429c88968f0b02e420983a30d5317e42e09473152243ec4d4453f83f202e41d189110d5214fc4c9873d131617f49da85a50b9a25ec3c2940512ad1c0e36a874c8a7f1aa424988dd0a7e1134967896a8a7f1aa49da85cd0b4a2444304849311ba2404a64875b017217041d1873d127a17f4399853f239622ba354c9110c360e8c32186470c7a18d435494c90f321d6c47489150e0623f49ca842313491c0e32386350e5a17f438181b7036a1b5445f860f12a922fe22692cf10a222fa48ac8e90c8e18d4396861b12221e643818957089a4b3c6ab88ce91d31aa44888993137617e44e794c90eb602e42e083a312b652ea354c91111d202e41d1873d0d52262c39988fd12c91aa61d180b90b8252ec43388090d5216948e591ec91fb11349678d5712d51c0e1d186430c7a0b24373870321991aa648886a911d3264c1d180b90b8252ec43588652a421b544bb46a98bee17a448880b90b820e8c39e88e9131614e4a5d875d10ce21a445793ef0fae10644ab86a9274123a605c873d0bee17a42e083a311d226e43ae853929761ccc457886912ba10643eb944120fe2502474c0b90daa18643a68151036a23f447483c11299244630d88d5a29e16c43cf9202903b20746e34831a40620762d8914e899f133c48841f983f2238441883a3103a24642a180b90b8200540138023003a247c2fe860b10ce20249028923043e235448541f99062124c32186470c6a237436581f911f31cb486548318746207448c85430172124c41888dd122a1e7c477d44d23bd20c61d1881d1232150c05c88e110621e5400a802700460074451890b123e235639f83c512f920c61d1881d1232150c05c86d7123e15fc1e8897c903b247c9ea80b91062244448a86010ae61d94491873d0796484c44887d7103920c605c93d50c0e24549609489123e04cc5c489228eff1804307c4090fcd15fe29c85fb0b22165430591a5221d133e0da88e083f31b0c48f41978bf613fc3ae933081df1d04370877e8173235426780b901de26fc428891b032e266c76381af130e0f8484c4197899e03bc4df85bf0bf6124c46e857f136903be05c84cf11aa0e8c31e863527a221444cd891b00ae272c077897303f2111c49786a113960e8c321863d0df21b8434890810c4e10944c340efa7a2065c4cd40b9899e02e44df86130ba603bc48d81510daa0e343a640ef8c4e1a5a05cc3a311aa133c4b080b900460074307891b01de124c46e89610c8e18f431a801d035e261c84c87eb07ba1cb4497820312e6079c751460fa7ae0e344c389cb0daa23bc4b940b9816202e4913891a899f0e8c46a84cf137e23e40d481b51236261c21b843d1a0616949da86470c6a1cb44da897311f23c14a008137077a3b6a267c8f909fe181ca7686d913924f544a4899b0c0626d436484b30a6e171c24d860f24c220c426748d591aa413c51448d5935e23e446a81b1130d28a64d788f911aa06cc4df49af91aa26bc48d8a29035a26fa514c8d5135e246c0d58627130d26be011801d244e214407449ab9aca4c0a4d4c869297524a6346868f1251269e0d98918934b270c2c989ce92fb17042fe931092d706d40db88be8f0f1e1c47a495b90d21f5ca30494b9ec23a241458fbc927b06d447e4901836a2402489c0d1244d23c620c8d56919f233c46548eda73a4aac9e2445788ae2e2a467c1b311d910ee1a2843a8ca34ecc3284827836e130a3c3c1b111a10e8e1d189af104e1d942b9c6130c0e15ca1d1c9ab0f0e23c44a5897d122626941d188a710ca233c4d443a3929625f441383a3081653b449e43a39226269430083a29227124c9e988278f0e23c44a5882712f9233e1eb873d2425209e0da89a68f0f252c4be8787122626a407681ab119d1e1e514895b134e174c309815128762ad44b58bc1033a1e1c1cf8826956b256c4d386130ba6054451483850e9928a64ad8057134d256e4d589a9092623744d285b7129625f430f89131aae) (ReplayFast.packedGroup 6 0xa144b64c2b850e3ec414d8e32850f0a7414f82871c55309e06b81a08cbb257c32e49618b82182a360c6c112c12f9614082971c6929be78f8fa30516392232ecbe50cba0a94537465d9c060a34712437b86f619747664c199c2e3c7c1428f1097330a7c6914b97847245725c9c03f03b52e261428dfc963313fc4654b0996120a6414f8d4a961335f414b8d5895470c6c08b80fd0fb52a6e18d8ef105320a5c7444a938a1e121a33ec67d26e62a4a1d9c43f07652a4e0aa90ff0d4528162f891709037156438f457396322c5c5c48b108a1f0cf41a5834706362a4c5cb84330872143c9ae8d290ae628145038a170986284445285b70a9a206c98545738ae62c240d68b988ae74d74694857316262c2c58c8b110ab216dc985881b114915ce0d68aa317a21b8c0d688a5116e221c8f48bce8a1f2a4c21c8433172e11f420c850f067a0d2c1a38141261a30642b98b11034a493454d45738282534c5c9857323d6497c5ce4573a61a2eb43988572972716ec45a8865290249345c94c19940a281c50b84c32106183260bc0d921f12e5e21b8a928f6718ec3d94a93972e2a4c241850f067a0d2c1a38c17142a30649ae8a111a5215344fb84c2982f305c60c935d1a5230840d6854d13ee2c42610cb9f16253066301861b298a05040cd8b092a2e2c643ae86e3132a46ea60bcb17035a2e7e0cd8140972f2a4c241850f06960d1c96f8d570daa2e5c5cd82b1055a465c0c68607173e1b0c5e781b315412e7e3618a1497370fec8bd83fe972f1b5496f918105b72c1c0c641eb85b609a48b481ea9547281c0d68ba69527143c20b84888ae7414c1df81408a1f1214287930d0ae611fc1db833d06960d1c9268f05182e2a4c5cb86d515452e5e2168b9b172e1b545884b97828216ec5cb4b9b8daa2c5a5cbc6e325d12a4e5498b9b173e2e745cb81371711305e95c91d68a1f15cc23c8485067a0d2c1a3850f18320edc0a083e71aae298ca4987391842305c4f58427140d30865898427174d305e0d68c169837156449b4c1987ba1b549ae457386960d1c2b983dd183210f49ae4c19890a11e49868731211d2a8e5518b188ae711e41a385731aae0f9a607c6e3114a44d48f44573876e0d2c1a38573161627ac6008a7d21e21cfc6078b13182f156449b8b16981f15cc1a38c0114fa12149264573868e05042b98485068e0d2c1f3924d02820edc508911b140d30060b183e69727281c54a81a51615298e9b68a63172518963cb862497ff1f440654bfb826e29aa5fbc15102f52fd63b2840297cb257c78d8fa10516390a1ebc6010eba0f5c39e91a924252f861b68f6697174c1c5c58be1036606945a84be1a60e06c45c54bc997922f8478582931c152f86152828d1c592f267358f4505163ed25d7c92d05260a947834b8da8ee09f2190c3c7064211c2217d3c521d610ba5c5d307171606d40d389fa971729440d489f2970f114492a4b838caa08a48674923813a083c14589229703185c30a86fe96cb00b4a8c469f8cc2092434f46fd8cc2092434e46f99cfa041c6eb46ed816a1bf437686f8968308e418742bd8cce0af43554b3f8602048232ecf3306de3c922c4c65f0cba1622595c5c10b6e33d2587c559148d1e8e0aa87a295db173c976478f8cce1e3a55ac4812455298e5cf842b161126ce10b89b2906f085c41b89b294b70b543d3462b8c564d1226dd14d09b528a616889c7a6d21fda168c2d126c50b5e4c382d7042a1e9a4ddc24d03c126ce33994a0935f01048fa49a5898202524ccc0731327000c057498785ae46524bec5710e62347a4bdc6af0df925de2f2818892e7013407e807292e317940c641eb80a20b940f5459f8b3a167a3f7c7ef0f9e02f24b6c2831cc525964b2896d1c4a0a4471d496d854e0a4c7ce49659c863e841478fdc8d831b049d682851f5525863608fce92bf257c14b829f050a3c3a4afc95f1c260a04719495f850e0a64700495d8b7a486a2bac6630ae9256e31786310df525662b894a692af3e64862821d1bcd255600e802301c925362dc9182929315442a68a5a925f24bc73a90970a164292499c5ef0a5524be49790b70a123a22497c5070a1a39f2494ca6312524d5476f492b8032007c072492994c64d541bb8eca85bf130450e426b8d5a0b7c135407180ea155c03849238d5a0b7c9b0916904d90fde1fb85f486eb08f41ba491f866e0c9c51948e78bfa170494f91e4918f231c05a89610c0e4f549fb895d0a4a2562463c95f118e247c4738956921304cc5ff48e7816a06d40d788e70ffa242248fc8c712be02d448f8909124615749d781a911cd248e4ac891f1212257c24981a911ce2374917895c923f231c1d180b4918f257c463891f036606b447393d71211247e4af88c7036e255a2efc4c909410b8e17185de922b41540a440b7865202da47ac60111e914f6301853c922310dc97243b382aa0eca480c41323b523f61a294b28fa70a5c9a4438180ca0e0235fcce1016914a62f785288a0b029428245c7814a1afa0ecc30103b218e49a745038b8e1f4a12bc5bb0a0502de05b945c8093095c02448f58b762e32479c5c5247123a62e48d6c919717fc9304793879647ba3c2c3dd090d1c06304915286eb015444d430f861e4d62116cf2b043a3bca115c3751ecd084e10987850e0208b41158d888f0b084c6c28f69045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd43fa87f71f0a1fb43e7805101860b8c1c281eb03e619cc83586a302aa34d469b84b50baa16cc34e839b0cc2288a171d51b197610ac636407d9e8e09cc7d990350a2e09fc17c82fb05e63ad4839947b1f0a17cc028887305c6179c81a818b01f6471c6e0807d217d0b9e3a182e71fc2247c528832918811f7682b87dd1256087c716887b197524aea868f228fbb2cd45a88e2d0836087c5a142e78e860d5c5c590351e8e45f45078bd11d6a516449590bf096a1754251808b1ef2509c5cd905725aa09d483987dd05ce3e127bccbd11d6a1d0c1ab845b1ef22e2c8be89fb16862d445b5855120ca15ac96a808b0f1648cc39c90df02660ee493f4bd18e860d5c5c58bd11b8b3f3c4fd4bd1820603ec5cfd0651b82022c2b54a0f966a28cc0d58c408e873d1c3a18a0f1fc23cfc7ce4a0f868e143c5079057173e3ad4a2c94d71b823cfc4fd806915112e7e0cc908113f5283e21c8433141e4a9c94686e303ce41cc1868f848e873d1c694941d0e863f847ce8fcf066a2e7a3a1cf471a5250743a1850f1f9a3ad45e89099217d2f464958d29283a12241ee937717363e1413a8bd129d2399c6e281071b814266219847926ee40cc7c28a230432086c91482b91b8241ac277892e9f9b42647e690bf8ad6339c8325099a0ae12240cc83dd166a2d0c2148b769f9b10cc5078479157a0d4c84c81ff0a1e3f347c281e716851d0ea49821f132e1d0c868818698af0f2c1e38bcc9893312424d8c56a133290c50881ff2365420e75a908181ea399a82ac82f20b514fe29d8549198902ee057853f0175339e2a4894898c315445284a658dfe41cc63086e314c9318667386e518c140d62b3874b20c940660cd8ae68a97152c541500da3ba2b927eec19b19f93f4e7e9929520b53f5624d8b329fa733bc24d8cd09f9f066c5384fcd8332415c08080b3141e3f827e3c19b15b53ee60cd89e49f6b27d434689fc9f630f948194ac183362b027d0c28b1ccd3e7659a832913f53da618d8f689f2b48a482d8f87806e143451490709ef3066c86f4f698e3e1a3c2874f478da220348384f3f833649ea792c56b20c920be41790709e47066c65b4f21834e06ac78ececb13c93c6e8388c8320b53c3e3018df09e171b0c5aa4a298da209fc99586671f664ce404e8a2920e53c26389906a9de73bcc5bd4bd98c662f62782ccbd01da2d52735c0ed150139467288f27054a40ba702ce051cd531463ae85bc94cb1b8462848559726076c02181788ce319c491542ff9cae0bfc72a45cf8b9e1ae453288549e0710a4915458fa36e163a576c6c9127116362e78aed0b1930f637186e118793b7627d8edc902722d4409887e9b8b0d2c2878485148628cc2148dc48eaf14ec3ab4ef38a4a2d8a773c47b08fa3f1a76fc2a5201538b6a8a8e2d16ed1afe05a80d30d7d15062a095328f630f043d895209dbb49ac1ff4ae18c062b8276dc96d25cd2a7e22e8a9e8bbf194c2ef4ed5823a4b525c1c5bb0ea9100e3b284028fa700bc5c145eb8caa1f4a294c5eb0a51300e97e8c02815300b40544dc584123712160c60305810e0e300838293c310544f0415982c6056217fc66305fd1156032845483cb07240f245bd8b7a3ee203dc13700f53b2e30f89d095db1c9c57648ed8d7223b20fac1f50686097236ec4ff0db93b265b384b316bd3b1e24a849719c13a8e98684c29bab0d2409045558aaa4a1a36ec5370db9209638c91f3110617746ea480d8d8e1b0c18a46e7901a20922bfc6e70afe1cca740c5711c0a45e273fc52d016935f63618d7c9cd745dc3664e6387922a2a723c6e10ec538ce24d905a9c5b108c2128b349c570ee41e38ba692cf259c463802897a3324c5e881e718c138962118327114a0ee424040618b6609c40304e0d889a49b2705c04d0bc1134e34884d2984f12cc29b91b088c7415c23190328e8f480c6e88747221107e622c81a325be02d461341a388b207e407181a29c07301c7f04dd188a243ca6e3d20308a2068e2d881a2880711442014d9f87722b2a379c6f7016a1bca075c6eb01d5362619b8333142135f62a6871a9adb0f94360451d8e36220444188430fae43bc28e4d318baa021c89e4d2f83ce3e1a62dc6c70629313e62d86e10dc6313a696d47b0acd0e4634783909a471c2c7ed4d1f983e0efc5f74ced86f21a62670c533016933363f58f94991b06b42614c8ba1764194820837706f23d5c42e8ee4990b11443b286190c0e3c846814c6598ca321479d82a71c21321615182a51cc1319673f8f590542419a2c4c2111b0911ce30285cb08e6162421747578dc21d7430186c30eae22843b54c5598aa33b43728c6498ab1b8c62a45058a0a17d2640c5cb225a38142174c53914e514261fc6e527f10dce0e581c506e530ee6e08f41045241aa61cce6720e20a4c7d94c37881a51e261ac03d024530ce1498db2975f36dc10e8f7c953f1e4c1e483c7153d24b65d78fab125a0a2c7964c2f8f2643725f0cbe1205130b61f0922c97c32f848294c2ba6ee4dc40904c07980e3ecc14d8e34980f0a141418e66949f52a452795251fc1293e94882831e3d25b624a84970a5602d24a6ca4f129a25b4141829d1e1d25b678d82911e05253652792b10546511a2ffc5ff129922b64568c150a8e301a4b2c96526320a5414d8e1692cb399c7a082971fc10a1e4b282871856) (ReplayFast.packedGroup 6 0x7a47f08109044216d43f2914d0f7a26620f4cf41054a3704016802b0c36142c83284e120d61f4c3f2914d13de036e75a8ed504d101f604c8e6701b601f401f81eb20e208fc04c80db00fa07a47338fe103d641c416e84ef20d600ac30d932b1f6608f401b87a50f82456c93942dd9cce142483241e983d201f2138c66705722132136c27f1c4d01f606d8e67006e0264015861b1e8201f47f089650a124194277906b0bd61f948a687a5047b1c3475a907302364b5203ece670132036c0f590711e8201f414594f51f6501f6733809901b607ac838807d1e8200dc015861b0a12419427784ed20d653d47d982dd20e608f475a9083138e206211ecd351a6e014c11e8209044e08448198f8510920bd40ff83a104e108f63568d351a6e06f43ef81c322b612dc1368f8505920b8411e884926ee415c1d3827085bb3b541ba8eb51f0a084425782cf8fbe06f2134c70520e508ee11787b90e1a01cc4b99073009e3ad49298f8481b7399c04c80db1fc213046e0823b02123e1a11dce671fc2042401b8f4112ca08840de85e10fca000c9b440db81b607a6a68882e81c3010c0c340db9b82399c01b8f410cb21434838850920ca064403e80db20d61f4c26d87e481b701f4015861b0cb61b3c7d980db015e1f1489f934d041e21f47c240db81e203cc2b38eb50a4e1d140f440999cce036c7f0809901c2416c8b1849d008213a47a08965286241ac01a85eb0fca45343d2823b1d6a419408d9206847f09fca5c4183813626cc02887ee81c320bc73380370132036c7f0802b0c36038411d90650ad603c451440e19cce00dc7f0802b0c363d044b280e10fca45343d28eb504764cdc83240e1837a17ac104820b20d63e1432d9138817b19dc12791b4813302f482d82f71b82036c7f080bd20b6458c7a0822112ca124c0708e67005a042469a8d3720e20b1c2da87e5229a1e940578eb5013202747d98187252a0724022860902761e340c140bd9cce036c7f08dc1047e14348389065005a0424015861b0ac6145c134932b1f66301c04e80af0f82456c3e582d120e6149c75a804d059e02f2134c4991cce37040168fe102123d044b282210cb2433c3f2914d0f7a02bc001809d00e63ecc2b086b522d641aa11fc0e101b64bd2070c0db0056186c0708f251cce142482d9163190619944b2860921d6416449a40e19cce00ac134907081b7036c015861b01c2153483240e1823e15aa06dcdc11cce00ac30d82e7047e41ac07090650ad6047407881871d6a013406d952920b5036ea688dc1099237047a080db0bc2064613f86d081c3399c173850901c2064482d407d813a026c03e8fb2847f3704016802b0c36196c367823f1f663e1404e804f05fa41942b58563023a03c428b8eb505ba02f43e687c313de09fc14586830d3e3d0217ec54d00550bde641819183222872173ce6720e2143482d803925290b8e388906a84d7142c83842698c3615ac28590648477142c2849071107e416a0f5c50b0a1a4194271905a83d341cc4918f8481b737047a08c3b041e196c11f8f8481771d941c940758796398a015d215005501c680c8a8280670eb4a30402b80561b547a3827f0056064c03880f110ea20c4a34886f1cce29942f386090a2e034c6e192951d6a4d9482d809b1f0a3124019803703d202ea038cf47206a01c422680e304e643b45cd407184d23d1c13f80db04d6247c7f081eb02c601c481983b90796323a038c20904a20914129823b1b823d048358f85009e00bc3e987e50f7a01d403884c11e4907ae0f58fb084d709a45288c6d18823184194906504d632ec37188a5116e221c8f48cb884d7374496a8dc681b70d5c06d8fe084d33d1c21e890112220d1c9eb83e683d70f246cf40fd8b7215ba070c50b0a123c6a061d1cf030d01f69a58eb480670d3c63c402b9a6e3d1c13f807d01e2399c0618fe101c20b241398ea5194e3ecc333809d10e21fdc8a680af005600cc01680371dc2370482d90eb290e139c3808e8081c3030c7f0807d01c203f47f080e1033607ac62e41f38a4e48da0f5c3271e4503f659a832716a103867f08f471cce03c4a4e848b031a10e4219860914ca50746158f8501c23e548328f41058e15741058c83178e38cc5df40c380fa3d1c73380c3023a06348c490650c120386284850b20b6521c83840c380fa3d1c19f834b0fba030c070821f14ca03f40c685e70c121ea494a905b201a069c657849b193903f68be818d01da179c3d48fd281c33d1c19f834b0fba030c1a483e3206638ac79140c388320cfc1a4834b06362cd45a88b130186087c5bb86e320e6256c3d980e115120f4c238882110120c5c5ba40e1a4921cd483a40c396262cd469a8d3708b62d0c0f38f85061a017c2d1878a80fb3d1c173944500fa3f840618b8b01b6038407e905705c60f7c2318f2281fb3f8406d8f4704e63ecc13f80fd1d6a0c4418590731f0a09ac3fa87ed130e1c3c5cf40fd9fc2036c7e7810501fa2e7a070c9fb066e2d4206dc0db066e0cd45d940db9b122942061c07d274a0b9a03ecf4705ce09cc7d982c9206a145c13f833d171601f482b8ac725d6030c06d80e105fa0bd48398f850cea434c3fc881f0dd207ac2128f2283d724643f1818e81873d1c03e94410be609cc1fd9057067a0cec7d99445059240d428b827f1d6a51ec04f826905ee)) (q (ReplayFast.packedGroup 6 0x510c36287650c0e184c07285710b960e1c2de89590a6a025c0fa84fd06aa0f94227874911461b5c37b82f10eda2fd4a1e88810732210c2d984b10a3103963038189039a104c20a80670a96015ca2186c5080a1a7c95291c50bb222a444386a101ce039437b86d108e62122350c6a110960f9445186d702061db2438c1a50371212e3988d69020e37d2424c731034a3c2c825469f8c361ee225fc6e10d3d0cc66288ca48227044c25f8a6c8227044c080810d1a91025e19880968ff730f445d47e581420c049ab459f94ae167c52a40fb81f6354c07a8d6281f7041c07d8dee8ec331445a746a18ec21a823e9c7e5021a044c6a8459f8eba167a0dcc1b914a51d8608380fb1bd91a866a880f51ac11a7e56a8ca518a232aa302c41511da15c430386132a5a0b0449645bd8ae238122cfc4c30b7a276a2a5c4130f2d150630285710c2603b45068761169618a46294505a68e0682239c8a307c907360e6845d190a1e5a0facdb3020e39520e6c45d0d2e150422e81cd0f2e141436c83d50d8610540fa82aa87ab01d4545911328cd07d620a86d10db2186c80c854903ea0e1c39890b483eb1174076861b0db240642a4832f0abe2bbc25981f507aa52520fac45d01da2bbc27f861b0db2406420a86d10c0e184c0c4813311962bd42b888ed08e60b0449683e507d6112c0fa8bc908422b02282c3c90db2181c20a86d1034e14443628505070e1cc40dd8de1295a42d485188ab098e215c0e98b5a8a0b1b6429a855f082a181c0c481330a0914465948a2f28cd14161e48405065e1b14301850516be2d642e490e325ae208c45087390b2a1064421953d2489141619786c508ba54c43098ec916ce13fc4658b6d0ae223b4160892d07ca0f5645186d707aa50da160c3f30a0907362a0845d0f2e186c154869d0a8211743cb82a9082a0aac3b28607039a18842e8859f09fa3c842a582c0839b150422e87970552105415585351e420b042ee84ff039a2a12155ca6915650aa61e4861b080a10543b281b105520cbc36286a10fa651444118739115622a420c879110ae221c36b81d3286e468426142a992d227b20e6c1b11dae1b141978607080a4fdc83f86d1150622ac45480ad10821fec44382ab0552144494781cd04ca132434f48478d863c3a232c13308c91fe62278bf48a83150422e86968a83181c2a085290ff1150642385410d7120fe363883e908f1504580483f913a212c9f3482f8daa0f92381c6d90c3620bc40f454188ba1e5c30385410a531d94228881d0e0614a40d04541879611743e786d901da2d842928b6f2a5a18a45b48847110a1cac27f84b31672469c18d833f18b615023a1c1b10e8520be42f8abf15d22bc43958ac2903f066c54647f988ba1e5a3aac42b077e1d523fac19b16a9163e0768f0516962d3c3ae858e8f7b1b3c3de46858eba1a12019c75d0e7a00cc94d47ef89fe0b023f2cd95020e38e23eecae927e62bda2c7c58f0de91f560aa940e8fa7187c1e58ecb13da172430192dc8f9f1e2c3a14111820a04446a4410b821637aa3e6c42d0ea91b3e39e86cf23d91ef656f8add060a2b5a3dccfc715011e363c68d508d73069c5bc46a18d721a823c6cc331b1d1e2e0d893ea8e8b181c68185a50c411d0e4ff81a713cd1bd6300876e8dd3294c5a981a515b51b3e45a886511d11ab635686b9836206ac54546ad93ca1a860d389fc87af069c50083d713fd1a7e6a58d59051a353234ecfb913a11a0e26490948ceb18042dd8b8e8cd700bc11484cb27121f4a17ec6b505620bac17e86cc8bbf00c42ef45f38cce1b2a29fc54d0a7d17ae01f83608b730a1472f4495892a125c73f408f802e023a2dac013004a051217bc03d05ed15be340830304850b9e1738f131b2e08a47ed45658d0252c492c42fd8c5e18c417e82028ac316d4027938889db13042b544db8cee149c88444b7807e19aa039c04f00e50f4e2e386ff04864d1c1e94007800e076c3189274895f19dc88444ab867a0d0406142dd8c8e125c37982dc893b3e0c106902e88c7131c4a4445b9f4e40bc1468f2687a719fc29643a18aae25221c9c393074240b41068f3a87430e841c943cd9e7635d41188f26874f1e4c54f83cd15b50e8610d82111e4d0e4e7c08ef5044e3dd21a7d05f1e720a9472f43118c321f52186d15103390c2e5d981ad16190bf600b827c85ef47140464073805a01ca17ad15b096d0a6614c906685cf0b9c6ba822f1e750b9e11182211b7d0b8e260856485c30e5c8c042dd892a338215ac4c1095509ae07880e484d31304350423d854a399a05ec4ef017908ee01792b50fa50266270916280fb4c6c981402b80fa416c04c802b007226ba04cc07d20b600ac11e804704d23f8415a8c071cce0264015807d20b608f402382b51f6602746e082691fc2042401684c105fa4194270906b015e08ec3e2426980fa416c11e802b05721ae211ec07d20b600ac3329075220644ac8de41eb93de54e44b9402b80fa416c04c90710056138c27482e320c907a6123812a805741c403e905b013200ac7f081e920ca138478441e984d6399a015c09900fa416c73381e90056036e13f86b8805701f482d8e67013207a46e0802b0c3607ac83284e120d6036c03e905b0cda011c733802d013213044f787c50f724cb4104836083d7142c73341e99b8200b42608f41054a) (ReplayFast.packedGroup 6 0x343a0b2cdcd1ab614346f141578a1a3fca072c2111b19023e03a840501ca023c98692cb0db2231429a924d02ae2c0c6808cf70a2233620abc16502ae33d45708cdc82cb49345808ae115dd055e628813719d2391c66b408f880a01d404780e514f229dc92689e518a23a8a072c41300ea4c340728075249a023c30d81570c0a066c50086d91de5055e0728075249a023c30d840502ca1b642c78dd3082a055c301803282af055c18a41658d3a130c1eb859e81cb181c03a8bfd0b4a067407281890266034496585d10b9606ec202873102d6059466083cb03a1059637f90a9219a3a3c627850d02c9074667c825719b505ae303807517fa1694072818902664b2c68184190ba2172c926840502d61ef42a2416b80ea2ff42d280e51a061064a0d8075118a2ff42d2819d023a340c92683cb082a1b541f783150da235b2072c07517fa169468184190ba2181c2e581bb011e101426187312152126c0724157a5961b6430d80ed0fea13f45be408f882601d4926807502d64c340478415118a474c65e80670a6a327c36480ad03a1023e03a930d02d6105446291d300ce14d40478add15ae2b4c0568aec811f01d430388c50a6a05ac9868731082a019c8e981bb01e2069404780ad0d92055c36a93ed07ca0bfa047c0f1196632845aa806b0936023c6e541d1927232c20b5c0f100ea06c4986816b0d5a2c0c57a86d516021dfc566416b80ea4c3420a91d30e6205ac36890d482d70f2c582873d0fb9039652f8a5d060a298204bd30d00eb05ac04b841300ea039431186d915a6186c3dc8adb04f2217c20c8ad50966074455f8add187e2ae20e8c85f15aa2b7c39e8c0482d7039403a86070826025c30d854b00ae2b743dc88eb13b6023c9fb8ad5016e2ae458f81f882af27cc5a593cf169d039603a86070826025c20280e502d61b640ab80ed0d86327c2a481b903a232c20abc16b0db2181c04b815703a354b41c38c81023e07420abc41300ea152c0b586d902c6181c04b8613097e09e442f819f0f060e641f2818902ae046412d41d180ea181c20984150582019a0b5c0750826186c0b5819310e105ae072816300ea181c209809702d627cc04793f7149a1d5c6428a5682d7039403a8413012e019420282ab0b96152c642816b16a63c2ca2885c90c0622ac45392d703a218a42cc8b4b02da04cc1c384e327550aae07280750826025c03282ab190a05ac5a9814b169d0aae072816300ea181c2098097080a0aac047862527ee14d4198841500cd0cc60b183310fde32b2155c76116ad052e2e486010d3d039603a86070826025c03280e50db232842a4814b0b9654b444983870b1632ac08d8133197a3c1434683d1033a051c281414b8db2328465985251979039603a841302c6181c04b80650c3632f43cb85d7033e023c63885d1078a1cfc31084e3294632cc9d58133029501d620a8607012e039436c840500ea11cc20986970d420f54a36861b20321b0c2a48465070e047c640952d05820aaa232c46515e911ce20980e500ea11cc34b853c88e701d4072809708e6152c2cbc703160114f6546946d1601144636181b9826e06e20abc157033901d630380e50a7a025c36c8387023e165c640952d02c61a840d38075082a0b04288453d82c61a840d380750826165c3cb80e50db2025c39891f1007a47149448145262e04b420a86d10d86412c1f282410e92112c1da425b90ea4c5c12d803d016a4a940a2830d0aee4b1408d86310c7245dc34d8fca8297052c2e4853c8b2f069c0b180e5012e1a8403a86d90c0e01945bc8b610d1a14942a48b6f0b9654b44938b690266140c2cb859922891a86072809704f2104c22887968a7b05b40fdc1fb290103962a5805701ca14f478e854b00ae039415487428a7b186c2a5805701ca06c43508607080a3c841ea945127ee22ac54288410a7a105476b46a1903e2c02232c46503711a7e09b81d3235e01ea302caf916e2056467b42c18c2615c447682c10cb913f65b08b69065e20fa239cbd50236489a0abc18902ae2432047c08f003a1f62047c7d9011e003400d8053061909e60d0811b0e8907361e884728373180c9f188cb0e4217744538770812f13f436c8413012e073434b87970732067c0dc83d1223e1524302855f02d209e2302c6970732067c36c81b907a2447c2a48f050c061b0c2028ca90966105445180670da21b5c5e18839111a20944218cb1099222044768b090e3515166608cb31942391c65544bf96962d4c2928b4e83eb07d44ed4331897e151419845d78fea32f22ded41315b914662a08ade897f1d7436284bf0eda2204441884310121f5c3bb8df10b2a175c3008519194915061de8c7289fb073420984fd012e1a5c1cc86d507a21a7a27ec413012e073452986970f2e0e6456d819f034a05aa239c3bf159d0e669f690dc83eb0f44529416b87a22d4a0b2ca310bb1025e04b854b0826181c0e681650a520e1c29a86d92a5a15c402b86070c26101478286c30c06320420a82c10a82019c4768b53195218144af83e51146112c36b8bc9033214720b2c54b0c0e14a42a581cd0826025c39886d900ae181c30d84051e0a06e436186030bb222ac42b841503761b448518de1270205ac0b2819b152232c20dcce6b15b5025e04b80e5990a152a04bc1cd0826186c0dc81cd08261054033854b00ae))) (q (q (ReplayFast.packedGroup 6 0x14140cd8b3513f62dd45a18b6b06461cfc2dd868f0d861544a2b40df9842300406f8a89166a27ec5bb8b431a5211ea06fc133076e1a6406f869902660edc1f38d290dd2324467d8cf1029a21fc2dd88148dd31a6431c819b191d037e67f8aff192633f4694873f172233cc06f88108d73023c356c1631e7d1a660cd8c5c840308040ff863b228d18c6a528b748ac72dd4294c19b19f5145623d8b42811f1044302808f097b09cc19e843525d64164a038043057d023e166808e86c727644f489d7098610a45c142cd887a4f5c166408f876e023c25e85c306c6158c59c8b790a2a2df439e949d28d204cc304927f16dd14565bc86050a2a2c5a1b1c4bd0822023c219856306c618c41ee927b03660edc500873d1edd0d8e04783dd0866181420883b70eca265c10f88a3295e0d8c24286d70a524d7493d868f0a9a1b0c3d54563835212f604783dd0c0a0edc25e8ac315422c042b18b050e7a5274a3481330c1249fc57b45638b82145645186d7064a1a3c981854d234512f604784bd07ba2a2c2e0860514fa14544d58898897b1044047843307ba0edc25e81ad0ac618c61a587950915158e4f489e50c62275a25ec411011e10cc1ee86050eca265c10f88a3295e0d8c24284bd0a5352740fe800d007a24ea25ec6d726ba1aa40d689e513ae1704294930a811f023c0b182cd8c0a0f9a0fcc1a92579023e047860503f22eac64a85fb076e153425e41f9811e0edc1668563293a51a4099860903f22df45b792e116f107e6a348609293a04cc30281f917a629ac5e541f98c0a0f9ca348609165617dc2f285e306961044a67949d0c0a0edca60814f02e205cc0bb9407025204843a682750a6a1f8c305805d10ce21ac2d9880f10ca1ce45c881f918c5158e04782cd076e158c4ff8a8d16fa34a43a08b7916de17e434d45638c0a1a641db83e71a522cac2b181ad0d4329dc64b917523c50b363028411132e0b341a5949d21a218cc96185ca8d3f06b454642cd88721d943028359059a27fc59c8a8d162e079c694869f0e6212147cc42cd8c0a0b3434cc1ad14290b3621c876506b20f9c69482cd0ac706b451b42cd8e62109c697408f811e181402fc3e70a1e121423c8605082234a4398949d02e605dc09c8d47031a1794583805f06d213344ab408f8c0a0b341f394690c1217942f1949d0822533c30283b72982053c0b8817302ee04e4a038129024209d429a85630e9a1f8c8ce805d0b661ce40478937191248bc63d408f811e24dc0a0408faa1e023c34c8b6d245e2d7a34cc75d0bfa10ac31c88af0b6e3162047ccd916f633dc0478cea8ac7265c9fd856328764672166c2cd0eea18141db83e71a521a8453186ad0d322ea2356d22b116a21949238b15035a284a350c3b70d421a645a281ad14891a662fe85c10e7a1a6444b888f101247b42a78a2d085a27c2350c3b70d421ae4356847b8e6210a41918fe508f6404235cca350c7227f2350c7410bfa18a434dc54f112d18a63a085fd0986188e47a869b0a0e225a166c605076e0f9c69482cd0bfa05042e0854d0c1621ac4329481161606b450342cd859a53cc30986a1035a2dea309ca0114f228e426191e3100e1832166c5fd082210e43b283590c260b342ac84bd035a2d1225ec5c10d1e182c25e8750859b188c3988a45145a18a436182cd2011184e30986a10d3e1ab60d68b368d431cfc60d469f8e62079c1918f708c27130c8918a350c2627f234dc73d0eba512c909467d829a10ac86c917e8c730534409917e8c6317043e64505979a2dcc647850518b918a634783252005141621381e70a0a184a311c325066a28b2309c42703ce3daa302d47d0fd5176e39f9481084e4552030c1550c2e1d2403083b28baf2b1c4fc45cb857e0b1c13b86ca85bb02d406a82dc8b3f0a7c7ec45998e7e166a2cbc3c324250b7631a82dc82ff1a1c0bf447788ee40ca2c7d2d310cd162e37191fa8aeb1e7485c44d380da134a2b2c6e3254105be505816e8a971c147fc454584ea2e6a29ec5db173514a64368325110e35f2288c45109f914162428f888a0741041c5907c89fb207428284dc82970f440a543a781e21e2a0c1c209074d03de07b8182873352541cc43a181e20e8226dc30909b5057e01689ee80c7057c031447788ee3b9a25fc0750f3d12ce181856488e719f49c544658aea20d21ebc21d16c9035e07180b501ad09ee3b4827a87ab0ca440d4331835e4e3217fc1b714c10b0654d8ef11dbe3922155ca6f17ca306212bce35054a3c420dcc1b9036a095a0dcc1b915b90aa606a950284f306b4464425b839607242014257836629520fccb9d17f231320e8c1b5151906ee0d88afc837306dc4f340fd95fa06c4539409799722d540d68a54811f053407e4075882601d49268405012e07e436c88c50a6a095c0478cb1197a2b6c2888c9e811f023c03a924d012e07e40e882570376231429a86d9080a06e457386c308c906e604b807503f2074412b808f249a06ec4628535080a1b640d386c316be06e45b6425783a2025c0fc86d904ae03b425f425780ea025c398924d011e0f2c829821f07c907e603a924d03a207e437481d103f201d492686ac83f3074430d81f904ae066c25f425780ea493404787cf0c3e0aa41ea41f980ea474a0e8c6070a52023a0ddc6b90b2d055e7248157201505ae69d8d410a1a) (ReplayFast.packedGroup 6 0x10ac2168bef17be0d1496389b6868f03b461185c1068e2fbc3aa8314868f308c0d48aaf0e7a170430d87a3068e17ec456834a868f0f741a3434b984622bc3ae8314868f307c4a0893f06960d1c49f894106b2302434985c502f201948f88c1d0a8e4c2c4358865106613442ca88f2868f24fc4a083591812214c592819b0a8e0d1a1accabd246a4fa43f14347928224fc1a3834b8ada30b409e8139233a1eba1a3c5bf0bf62eea152c31b054a0b3219ecddd041e3e42191c2f71fea3ffc383900085ef0bdc388870b200d0bde2a58ff6859b42b4387871521790a9638687172165089622a927d226235e210bcd5b1c2e08a4741420b9a42346a100cd431a21079e7008e29044e38c20e6c2a7201505be1498fa2829b0bc41778ec682973d9c86582a51d1d03ae7be8fd10416085410b8f311b6e251c82240c790ca1832004c417001102ce2e1933280bf02d42ae896c801300241a5805f29da4d6a03dc55325e101b66d183711ae501a64aa8ec680c317e403d401fa87225540754009882e485400f8069001210f45b989fd0ab249ec21e8b73082e52d44fb8b6c803f05bc0d2816f029601a4004841700be2bec9c18c5d0166007c004841700be4e0c0348749087e0ecc0c38785029a0d1c3b28061018e11cc3c88cd1061e01b43488d6682df052c0348a70829705bc0a5401f8866007a0b7c1a900d206b420b8009087e1d2402f89e5296a0ecc3c29383029a1cc43b283470f220184239830f02de3b02034c06902971e54208800880d3002421e806906c6105c02f843f090e05341a3868f029615ac2a686a3079e40f20a5c417001210fc02f8487068e10f40348363270601841664069801210f420b805f00d215ac0e68795091e052c1a3868f0d4642c41d0854d07590736034856b0012105c02f843f090e05341a3868f0d46079c04a81cd07b240f46d8806f1291079e35180090ad654743f894b507661cc4a3f90af213a118c6ed4069801201a43ca841080d3002420b805f270610f421f8487029a0d1c03081cd0072079c0d986ad00d1079e2e4924f1132359498183ac839b105c004843f00be121c21e83230d521704999886d110e1b0c7b44009a9b600220bac3290dc635f209bc13712b9053e2ac8564829b017c549414b80be143c247408f9efe36341128f008013002430494d8803f017c6c84009803e105c02f800902960cf43ca84891202023a0a5c009082e017c3ca848e811f1064047847b029a49ea047c08f24e207340a581ad07ce2d1c5fd8b6e8297053c0d489fe811f052c0474009882e017ca4b84bd08fa0d1c19e801f082e061c8e281ff05ee5004952850f00be265c3b28ac7296e0d6c868812f00520ab4266872927b201143c881750342453c29392e3001215341d0839082eb1cc493d9325175e41120a6c14d06c5007e20b805f003e0d1c9ad414da3da22d4432819b168618345b5414b8bf606b40a5875d029a2d145b687410a9e1af20a6c75d0b821cf42a788ae82972dec5a4873f077e1a6a047c4c30bf61cc404789f113fa28041df8628811f16dc047875d09f622cc45c90fb0fae3594959876b0a0e182a047c5b7149229e451c814d14d60efc9e185da803f017ca4593d71a52105c25e850f003e1e542448419011e05d40d6814b0ac505d63989053079e0eec5a2408f9b8a023c1ac401f8a1e017ca4593d72a3a105c30b89970eca10e40e5877d04020ffca4e82ad027243449fd86330c76191c2669245003e151455e81750ad600242a685b303ce043c08a8d50801311540044359942a29dc53989ff148e28dc1e185c10d41023e30184c3011e1d7427d88b3117243ec3eb8d6525661dac283939e829730842d9835902961a622d9c3cf0776323a27dd22b23da2912047c08f142d0de61bc8eee803f007c1b3c4fb00520ff41b38edc8a8b0ffc1fe8ac71dba44241b385d702a653ba1c8c3911485079e4fd81e714e114a61068d808a2b3d6c82382251bb9104602f841126a5141689a91fa897b017ca84439194e228cc1c889e280c30ecc55e85d526ce281403041e7948628cc1e181e7084e3dda245c5a10b5e060223dcfdd16ed0f9e5458a8f13a21cf42a783db8bf6225a1d6c19b13f50d8e0cd8b7483f30d8c0fc863086c7279c34f8afc859b4afc0d681f913cd09de13b83db07c22b2a13bca9d07ba2e9a121c3ad153105de296852f0972090a02fd4db00bd053e4f3836313c9037e5bf9200803f007c2a2408f8c26292202fc2cd0c0a104425e808f0c0a104402f834b293a51a406f843307ba2c1c975812f072e09dc0fe8c21007a010c163916b10ed037e302808f00be104406f8c2128d218242fb85e50bc65274099834b299e0edc1f394c1029e04e40b8817302ee501c090874d04ea00a402e85b30e7249e4583841906b21a640a58cfb19e2334c34991ac81bf5274208834b0c0a265c86883e70c6653041b085ca80bf017c23c84330872023c302841101be061a1accb7316ee2dd45c18b6a82973f7431c835880bf181402f83dd26ba017c1ee94d90c12023c19186b900d32dcc4fd8b7516d601a40a5432395f6066c544405f811e18146108605011e53642088b0706b60c8c23d805f091511ee30483b7090a11ec59a89fb0a2a2dda23dc6090d323f7421685290cfa0d666478b83190d0c8ea6c86090bd2023c3028359076e)) (q (ReplayFast.packedGroup 6 0x1d941ff83591a520d1c51383b31146061c2598133094624d48ef417b965205ec58e873f077e031407789ed18360c520bdc0c501de27b40db806716520d64a5a83470ab223ba077c0ef249203140bd81fb0662019a0fdd4bd01dd05ee077860902f644bc033417b81de025406281b5156e2394471845117fd03be06283470b6e07ec03381b5035e0d8c0778a7f018a114440e81a10dae02c40698aad0b1e52ea077c3c3062a07ec03380c5068e0f640d785b701de04cc09e92991a6243ec4d48b2281df03140d785fd07b2021c2ea85b702f605541f3860b10d6219407743e78a9a03121ecc0c5036a06bc1c6836287870d1c06281fb00ce06d40d7836307862c841c68aaa87870d1c91780c486c702540628951129e2adc596919f245e30420fdc3470826405c0624197818a491c44c8d65032d074e2098510828f0f444444095828e019c04a8362828f02541a380c5036a06bc0fd814703a507ee0fd86d514fd07ee04a9249068d074e9248aa6828f031418a85fd0c1d0256062809500ce07ec0a386d5036a074c553414783f6051c04a8067271a03120fdc31503f6051c594809500ce0314182c5b70bf200ca154c30508d62e0a0fdc31503f61b5404a8067018a1dfc0db8a1a83f7355c20c88510daa025403383150eba1dfc91380d3018a2f5c2c98bec8293019c06281b5036e27520a3c09500ce06bc06240ef963a1834594409582920aa404a80c501de06b450f40ef829202540778147155503be04a8149018a17e40778133185a15b460683cf0e7a4c4a077c149012a303407780c5230e51bc2b64149855203bc062814907ba055425185d50f4605f42b68133035a289c39e83cf250105260fd873d055203bc06285f90af2104c219831507464f040a48ccd0ada527c31143a38eba16dc2fc88b3116a43ec3eb886527e233b43b74147828e0aa20fdc1fb055303bc21e809516422ca415489ed018a0e8c43490fb07ce03141ee81550baa05f409993f0874710f44f680c50a9e4e7a154c3150eba03bc21e809516421e8c53f86c3026d03be0778741032e219c40482a907860c548bf8f0323f61b5c1d186e116464d0c5ee43a38746540c06a8b1a8787065c433880901de0f0c1ec819710d62194433880901de1d042098579062a48ac7818419163633342b6859716510f9e0d98a7e87b30c549eb819710ce202407787411e0647ec1ec8aa508821b8455643d981de065c435886521ce234c06242a9812a03141548a1f035a2c849eb81b315550aa60cb8867101203bc04a82a916420f0e8bf831485534d0c18a8f0317b5065e062854d273d03be0778a1b018a065c55393d70875065e07783c3143505b6435886510d21f5c433880924a103be077809517d603142db930310ce202418a80c5032e47ec2c58bed0dae0aa45eb40ef8e7a2fca04ac16d07b203142fc913b10ce202442184c10af2186c2098315082e0f9c2158ccd0ada10b48bf80ef08224f5c22080950ad22ab42aa8a20885b03140b683d9143610b421dc1ad163910b606285f92276219c40483d902da0c541f3842b082e068422080b10a3e2fb21f3c0c5114a0f9c50d93d703662a9a215c0c517ae28648bf8b1b27ae06cc5524417883210dc21a922b07ce2f5a0b6c315082e10cc20980c50bf244ec215831b0f0a05b40fd442b885615b406285f90d864f32215c417018a17e489d83d910ce15e43f591430682516c40488950629105e06285f9227610f41ec886d110e154c260857913da10442b687eb22860d0458d8a2f24b910464f680c50bf244ec43588330aa616dc24d84d287cf22544528b1c87b30c541ec80c50bf244ec433880907ce2fcc452917f17c64d0c59443e7818a186c3ba8795062a0f642fc913b10ce202421e8b2903f622541ee843b17c50f6606285f9227621ac432873d0b3505b639e886710d221ac40487d710ca05b41db9212878706cc0624359933a03120fdd293018905b63ae91ed1d5e1bd20a4c91517c5051e0d480c48197102481940c586963094062819b164d03161e1835915620f441f380c500ca04cc2e4814702ba05b40fd8bf0818b0f0c1ac8ab102ba2fc439f80c500720f62062c15d17e20d6455883d107ce04cc062834725760c52062c40502ba2fc44a18945029228941ac8ab107ce21d42e487d128a6032c062841902420c6c23a87b100cd0f9e1ac8ab1078605745f891d90e7e0f66a51834687870c54681841906b22ac4367914f18510d660a48a25128625141ac919f244e492460580b101a60d1c60a86dd108a0e4687d85fe83a71dfc18a414983a62ac41c8814887430ecc3ca4391a7ae0d66593819b18490526033835903a62ac4428814906520e346148d5708322f145f8806707720c542048ab483a703c498f841303a630a421c81a509fa2c9a0e9c0f1263e309439e8315184a23a444890fb03a60d8ea5e834686b306ac5934347868e30741a5c60700ea06321a3c34700ce0d641a58347868e2c949eb8aaf0f760d1c59284370342104c96c843d10de031429e4359836a2aba1a5c067104e0d1c59292270162250449f919f01a630242fd928518250d1e60f834b068e2fbc68f911a868f1cc418a8359068e106420994b711461b4436193471bf10d661a58315068e1cc421c86c30da242221a5c1930c36019c076941e868f323461180ed068e) (q (ReplayFast.packedGroup 6 0xc4e033809524122f9a16ec2a3054e381a161d06306ee3d520a9c929202a04bc0fe8929202a4344a638015002624a480a812f02a600a48cb809504ea2032143c793153e2ed2140c79b17c109e64be8d27050a343a12dcf6705163a3a017c02f041e1582047c08f04b60864294425b9b72083c799423d847a0a247d0423d9e820a3c70b41fb83f63d0470b82a71ec107ee0fd823d20e107ee15182a11d11071e7a882a11cf105ee26483d6816b412c775836f204501f68ec873080433eb482682931cb1004e05a801300422612019d39f21fa4a62012c6712591008605a8013004223ac1e8817b0c3607140e58989261206a4487825b0f32263c9378405237d008605a801302f6192431b80210e5e355c20c947112fe2624012825b131d00961d191ec804302d4009890f02f603b413c401b8bfa1704019401382f606bc0fd807d0812072401280130042072c00d81c708060b0c5fa8907082a1064225832700ce242c36283b91045071e0bd81b7036a02d40fd807d081217f430d8645039200940098021038e18fc00d879b0df60a0449088ff11b6259c91387fd064e0cb405889ad082a150c37280670d8a1472140c17b03f601f420485fd05020a1c48386d50fce254a143c3270846120418b407d82f601f416e81b711b606bc437892080fb02d40bd861b05ba1e6c0fd81af050e10242fe80250026008400d81b7118201f422387e7121501f616e86450392071431b81cb07f6105403e80670d9a0d0c3628903039e3d82143c44d1aae4b3c0da8286850319240e2863703960edc1e483cb17c20dec39a858711ba23da0fdc17b016a07ec14042dd8392072c3fc41fb8c36192432281c9038a18fc31b81cb080607ec3cd82dd272a1bec21186e3204e3d948468371089238944ba42dd889a355c96788fb0366235a162c15507690a1e0db88bc850306bc48e41fb8392072c20189cc82f707240e5817b050e07ec1408403122d0a0630f89bc83f705ec03a8057050e02d40e281cb26120a0480a83e500ae0b140d381fa858b015c31b819f11be06c44608a0d085d0b0e3b28872850f02d41a589808503192431b87350b6a0dca0fdc61f11ed05ee1a580b51302271414089c503f60c6c05a898102f62704204875d08e22084404877913790a06212841f122e1b544b741fb81de007405a81fb039207143cc82aa845708ac77741fb80ea03ba0bdc3cb137903be0e481c5299e4ab4033407d8392071c03e40b5882607240e583fb016a03ba0a6d2ad032d02d60a68009032e19240e28637039611f423c80b5202a103439a89c11a52240447d81a91239053632481c50c6e072c0778479202a1cd423e930c81df00240cb86450392071431b86cd129902d60048197039207140e58f4120363ecc527836d050211e423b407da7c2035418940698c5e4be202fd44500cd008e00a81c924b5007e98780c4803b10540334015803e007400a849311ba4f5401187871305008e00a849311ba007c4b580150926237400f801d119d007e00e8015016a124c46e93b527aa1694a4782c2803b52f400ac34b003e005402f898a802b007c3cf86350c861b2c0fd8015118e053400f86350c8626e4365879f004600742498315067e055a011c9c902f602d424b864b066e236416e93ff068e273a00ac023002a1b5c0a680690b820c9c013c07d1af9008e00a86d7029a01a42e093030a9a0c9c436888722321c7439b89310d0e267c9e3893c802b0534034801f1d8e03bc00a801d836e236200ac0b5002a009c011801d01a603b4a0641fb8c8e1cb486a40698592053400f80b50926190c31a89b5139216dc365879f23924c0c361832710ce21b48528809110e126c18b8d7d1336272c36b855d1ba201a20bdc5f90bfa26e20a6c9c301df007c02fc6470c6a1cb432186cb0f3e435200fc0b5003e017c1439343088a1afa02fc01f11a2017c00481970c8e18d439686430da64ca202fc9c300121b140cb401f80be1b0c00f80090c8618d436680150c96008c162879505ba09f40a6834d090607ea00fc0090c8618d4366805f003e1e5436182c4803f002432186350d9a017c323864b0d860b14077849512da1bcc00f93470f12053424184fc81df002401186430c6a1b3432380b5004e03bc0a6827d0dee265c451836881df15ac00486430c6a1b3400a805f0d860b14249863d08fa120c07781df0dfa213497193c71a0605ea162c6470c6a23e202fc05f137200240cb879506620b121a3c6b7133d0c5632186350d9a02d42499221214a153424d8315216d0cc632186350d9a02d42499221214a02b4497849b11b20c562ae899e80bf26e42fc8b2b0012065c02f88d9015a0b1202fc9c90c960b744639221063e48f4981854d133e21b402f88870c210b1600486430c6a1b34323872d24423a1a161c287058603b426742c3a752246a0a4c1491c050a1e4df819b123107ee0ef80ee81bb16fc06e41d3886e4baa0bdd3bd1186269c470414d8012065c00a863522ca19720a4cc0726463922077c0670c86008c04a8be7029a09f2062c2870586019a04ac2c50ca2019e062819700ce06dc077817b012a28ac1c68148832f05ec0778095018a065c51581b327ae2ada0cbc1d302f703bc062835902f606bc0d68067144e34a41a381fb032e286a0fdc0ef012a03140bd81ad145606bc03384390826) (ReplayFast.packedGroup 6 0x8a002c0f3000a044407c8d5e8217075416340f381e6042a14ece79053a3902088c11115460012157c37b00f909f6157827c877b10141de8075089e0ee42de851915ae0f2456c444f80ea10145648ad115962b3c1e4c5f9119a4e7a1dec3bd0792504c2a08c5118d5105e6848b991a5504465518110862319dc18842878496105a0c1c183050d11260fa83cb13c9057e3db87c302bd111e10f8b3a8127130404941179e9a13246bf41058b061cc207fc109015d03e608280f91a9d03ce07f80f282171f6c08b810a886710cc4f544458a8e14e45ac4441a56a433a219c155141110962a48c9c883b05549c8422b845640a206bc0d705190fb62a68c60876b01d4589815517650dfe03a89fb02aa29421adc2ef05da06821a3cad313ba06dc572432b950e06d45b543219f52410c1498e52843329140db8c8e82ab01d40d7834718ae0ed40d78347003a086422e8075080a187c5e681cf065633f422594f702aa31741ad842106421b9c1bf432b803a06bc03a83470c3e2f341958cfb080a1094402415591461d240aa8bf4868f0ed410c845d00ea0f7ca8281af04320ed422e8075080a1e645c287310e460f2c67d8cfd19de10941a3908f06de0fb481443b1a7ea0ec210cc21900ea06bc30f8c8e876b01d40d781a70c3e2bea191d1770cca10c210cc01d035e1174191861f032601d410c8cfd0efe436c9248cee84331174191861f077210741c2819300ea436c86f821918ba0c7420288048433004c924873100ea1dcc227942b206e04e409e83e302e608621d7c08504310c8e03a81ab14e651b467d415582aa0ebc1da83df086503ce55187db01e63902166c3fd03110a9619182a50e260b32010c399004109fe071874a80cf09fc2884015802a019a17ec2fd00cd10fe13f885480130024033443b84fe14f21e9c27f07a510ce13f84b2800f09fc003442f84fe2f62216c27f0b9d10ae6ea806688473834033441784fe2e4a20ac27f172d104613f8b8c880709fc6c343fd84fe473a1f3c27f22b90f8613f8a4083af09fc0eb423d847a019a1eec27f0b8d0f6613f92a886cb09fc1b243cfa0b2019a1e6d4ed00cd0f0e13f8eac876717b403343a384fe48221c1c27f268d0dee13f92aa86e709fc35541e384fe078a1b3c27f22810d8e13f916e86b309fc86b42b98572019a0eac1d500cd0d5613f9164856f0adc03342b38566019a156c2ad00cd0ac6158806683bf09fc0ef435184fe0d421a9c27f06a50d3e13f8354867f0cfc033427d84fe09f2163c2c700cd0afe15f806686930d24033433b8676019a139c27300cd09d613a8066869b085c41443478c02109434243158026065a17ac1c305e90c4635d814c802b00541b3430d802a4bfa17ec0150bad0a6600a8310851b00541864277802a148a12bc01522a1079600a81e4847b00546014219802a492a10bc01528a5079e00a913683b7005442941d9802a1baa0cbc0150fc505f600a8b7e82ef0054882414d802a1932014c0150051051e4a592d1051a095a05dc73d0eba10340a3401f803e0f8405d401f829a007c0a0414d803e058c00481972492053405d83b707ba2e945d585bb081a52b430086751156229c5d68d6510ae219402b857b0ea209dc24c86870d1a4e7c5d1853515750536004819702fa05dc03a85d30db22ff488894c101761a8c35286d1090a076c0a64177803e49249dd800902ee065a0bed3bb033505de5e383bf179e103436283828177104c694834b29e21cc4004834d10aa1b440cb86c7232d007e209801f02fa02ec242802a817705f40bb8413003e0d141048009032e21540ec80bb039e0f320bec21902fa05dc209801f0012065c11e8217090a11f490881cf2492146c0c6834b0da21e5439885e90f22465c47e82dd054e079a11ec2090187002406142178412085c11e81fb05423604788821d05fa3c0210cc413003e0824004819714824b3405d8d8703f502ee10486a30f461b6496684cd003e0024520817708260d140cb848508fa05e450190d10b5616b410c865103c6171c3d48b0701761e5210cc0091b0d05f60bb8413003e082400481970532121442a8c6502fa0a3c1508f0d1af63cac17e82191df90a6600481971d060a9c15090c1261e3d6a0bbc4130e760024368817683cf086c6ff417d841239847088e53051208340f382fd1c3d05de00f811f17aa00240cb8413003e047c18a81c7068a19442e3829908fa046404382090a7e05dc297852d11fa1e042d085af07421a8c0be8c6507fa49dc3889196838f071c1a74315803e0ba60048e268533007c2098009032e0c4c71381fa838f071c15182a71c1d0766104808f08e6058628a8161044e08a46dc4161a3223cca00fc4130412002400f94330412007c004915d02c1007e104800905d2007a0a6c14d1e760a647ed414d829a0a541518ffe829b3d6414e8f18803f007c18a820900121cec43b81d90241007e1048009003e053218ac2090012215418a43318f12256a18ac4130012065c5f3831380121b42174d4c103b505865f3819682a70eec1e78c6e81bf24a480a85ad22660ba430390151252054c04a83f5001a434432080df0626058418a80090f360cb61cc9052862b02540338be703c60682189c929027a054a06fc0151252054c04a800f202a43443b385b107ea1e44189800900261904319879f01bd))))) (q (q (q (ReplayFast.packedGroup 6 0x1534981886910761f5c66f40258c121e7c5288a55018605fc0fa8a3b043e00940c541f58e7e0f142a6893682ff050c09d8b8b106200940fe416d82da130ca3881f482db1e7c5288a550bfa17041628133260621a4435816d21f6219452b857b043e126451d873f21ce46ac2cc87530e9e030c5048a4b076e05fa162d12714a107d63cf81f520a620bc5c54279827e1cc2133caeb034e2d8a121cd51051e363a118d04d054e396210dc1b7036a06020f3c2290422362a0e9c1ab036e2c4a0a9c153078e0f2c1dc8ba882a7054c5da83bf1741070659d81ad18d906fe7ad8f01043a36020c7c18f0b4646341f54025804a295a0c7c3e3058a0faa09acd5705f2489a054c21b046235ba005c3210d8e1b044968fab1caa0704147809d205e22c40a2878d2072132401684910ca6412c42d837b041208cc76c8f7b009e002c3f480a9105a04d42ef400b809e19cc0e081f1037e0e14133836320260d741af800a82d7069c061c18f13b6279c4f2816b13d2030c45e8f1d033e11644ec81e71a060f0439f84c30b621804a7d813323e21dca0c7c00913ce10340b589e90186110c00489e7082627940c786c5076e00e466689d3048617620b5c16b13b600244f3840d02d6276c00489e70d8a074c4ef89e504f2030c2be869c84f3030c0b589db086a279c01282cc83a7074c450880904f10b368df83b7031d09e64f3875d23f227920e9c5d913cd05ae4f381810812211c450880927b6276436a869c8187279c4eb80c313d2074c4ed818113c6181c5de86e3062e22dc44386c302d61c6a0e9c1d3209e278a10cc6c920e1074e00489e7081a279406189e913ae279c0e988a110123c0c9e089d9087a27420e9d2c913cd030e061821913b6104c0e942198186275c22889e513ce11742048449033e27641f2841b205601d400e89e3063a17043d840c38186002478e89da8187275c18f821904f2276c20989e7081a09e406189da84f311741a7421993a2275c4f387651e3a276c21c89e50432109c4ec91d722e2278c36b85c1004d086621c89e70d8a06447f1418f8912007c24341818302006c4f2418183022f140d7801b13f90606012917d0986186c00d877f043102ee1e08b82804b104c0c08025031e276c00e8a550176294a0c7c181004a06d40c74025880a09e401282cd13fe2f140a88a47280a389451b42cd804a09e40c0801b059a2f144fe42cd8302101401285fd0fce006c522402584f2104c0c0840513e629545e28d5714761064012427988260604202815514aa4b244558d650302104c0aa8a5500ea294c2e083ed2665063e4f3818113ca006c4ed41818302130c03a8a73082629441bf877f0daa290a0c0c07514e649244f1841314a20dfc36a8a43083e1b3c538416b8a6a1892024c5ab0b3a063c02481810bca06242b8857729bd0126174834b04f21e7c0248571095a05aa13cc97707860ae20c7c971048a0adc2f282cc828b036c15b4049809215c4914404985ba012401f834107b208fc69f83451a1901262ce85a709ee1984279814505ba16a42d585e5031e0d041aa83e7082a0124880841304f2105c1d8839884f3104c99584bf04f10d1614f8d24868317941e781458be217bc2b885770b4e17942ce8043028a0d0427b89bb29b90d062bb85710086051404584b707f234e4686850d1a7d0b762f282dd1162063216ec2dd0086169c2ce84f70492542a16ec5a70b3a0b7427b83e1056e489216ec5e51162063a13fcd191a3617d2138cfd905423c5a0fcd2b71d1d03e67d785b91fb1030e015801f803e11f424284830791007e00f80f9090609c43b2800907ba185c0c889590d8e1cc4238401fa9ce030c119824708fa1214004837b0086007c1d59149025e28fc06d92f70289007e00f847d0906002421d83fa803f11f4241827f003e07e213fd15901f211f4242848300120d4c123818704fe07e409c83730f420b6a0fcc18703f20b6a13fc3ab229228fc0fcc043025e07f20efc5350e9643d467340f983be11f423d80f9068a09fc0d041df81f211ec29a847d0e8903e61a5847b06820d1407c854d0aa2284207cc48103be11ec23c834508fa1214241800903f20e8416e87070d8a100c0e783bb01f20bc479742dd85ba3cb47a28eff07260e2c201cb0f19210b7624e82a108ea0b721c9c40d1e7907e60fc86c5186d077e0ef839308fa120c00484030d6a123a1c9c34508f21214241800908ee0e4a23dc31308f5123e35883fe885f1ad42184271890611f428d41df801212141a081df0906061c09f834b08f210bc1d094ab21a240520efc27103be05e223dc47b09030d04061c483018511ee1a5847b09060bbc17883450012071c8998d2c88f7120c04a44798626120c17584ab0129077e333804303bd11de20681f885bb0b7472844759c26083471044739d0a41b41508f5c88e33d7c74382a120dd118e6998d0b0542345a1fbc3dd07ed116e35a866708610b7616e8e5505423cb2148c2911d1110ee1b9863321a107367f081cd1c9110de00483c3030d074e96c843d001244bc21b81d30cae10ea22acfe7057d113e29b8b1881ef0b5407b431183920c421b2c36500390afe95682be83970e6c93c414d83961c9c0a643c986963642163cbe7058d07562f484008223004c91392a5051903e622d80f91e0e0a8c7d540f985120a4479640f380a6) (ReplayFast.packedGroup 6 0x747e44323803a0eca18ec01d17d10ba600e92ea85bb007493742cb803a1fca0fec01d03f905de00e8176858f007470d42c5803a3bd2160c01d20c50afe00e8e5a857b007472e42b7803a416a159c01d1b750abe00e8fd68557007483042a3803a41a214ec01d1cc90a5e00e8f40852b00747044293803a3cda148c01d1e69025600e8094831b00740c6428f803a4172145c01d1fb50a1e00e903084ff007472f427d803a3ce213cc01d1b7909c600e8e3a84b700746cb4251803a3aca11fc01d1d2d08d600e8400846300746d4422d803a399a115c01d20c9086600e9074839b007400481cd0417007421b41cd86be0732100c01d0402167c72f4201854e0a720fdcff7053639e207fc01d01fe30e20fcc01d07fd075e00e82be8057007401540ad803a2592018c031001207e415381d7219500c60048209049208cc1228313046207e41538de3214a43047cb90cb06f63bb4056836f006240941c2836283f31b1c74441f79cea0a3c7db4187803a061c0c685e5120907be00e81cc83c70d7c3cb418f8696063a062c01d0189077e00e947283bb1304351415f82be4cb20e7c01d058d06e618381dc831f05e400e90708317007452c4185807248a2033c01d00cd02fe0cc80be82db00747d2801d02da0a5414d8e0e82ff00740fd417986be1e7a0b8c01d08dd055600e840d043100e600e80388297007423182a3054e341a0a3c01d2029051600e818a81fb06e407e8cb881ff03fc7de82a71c69038600e80e081ff0a3c14840a9803a061a03ac0a9263a01d42c48d7280eb08a4116403f809e0b2c31581ee8043027407f401d80ea0b1400e803f028e0084331817e8043008400e82c500ea00fc2188146804300fc1628075003a00841058147030a1ac4359917704fe25f41458d0e804300fc010801d00ea0b147678ecd051637f201fc021003a01d4162803f1d9e37f414981911dd900fe01f801d058a0dec15e90cb028a0b14747403f803a063c01f82bd029500fe010801d00ea0b147678b891da500860b887310042064400e4021826600fc00e8413058a008487b815480430074099803f082601d416286d507ca00820b8c609239900fe00e8075058a00fc39885710c122374216858d1a260c8c0a3403f80ea0b147e0801d007e05e40bf8e8f050a0a4c80890cb0cce20f20a2c14500ea0b1415b82930a1a3eda03ecdc70c3a374201fc03f02e201f41628e5900ea385c1b68e8f1c9e4bbc0a3801c80fb05c40e782c500fa3a3a0c7c075058a063a0e7c075058a05cc0e783eb001211fc14382aa839f01d416282510496063e155801c82e305c400e417f80ea0b140bf4171858a00fc03a8147041609c40b8828b1ecd05c603a82c51f8100fe458803f003a08fc0a5416f849617aa0a5c075058a0ba4805816f1c9101d603a801c820f026c05240b5846a430c86087092009029601a844080eb104c03a86b506ca029203ac0b502e2041c0a5841300ea0d6c0c7827902aa2e2c36283430639063e0b883f1071505c616283ef020e052c17890f305de104c1f8807501b6216c1bd82470686091444f81df23b205e41de942c8297052c1ec800f04f9052e1f983dd058a1cc4304895904020e4a083c0b5055e0b141d882c0816b104c052c0a505660fc422d810702e2052c21f8179048e02d20a5c0a507e2041c1f782c5029645641d5832c82e3041c05282b308b605c40a582b301b60fc41f782c522b20eac1cc942c82e3004c05282b306b2041c1f982c502960124458915903c6122ca1481971a8e0dfa0a5c0a50566116c162814a820f0294159845b058a041c195814b85d24042083c0a50566116c1628e8f014a0acc14383f107de0b1416e901122b209140c740a5803a0b14052821f07e208ac0998be10daa052c1ef81732492379c7478f67020e073c219814101da15ca0a5c0a507e20b1411586d5030a351c5f0807507d62e2c7478f671a8a0a5c4f08343202102961f783f1058a2f841f2822b1aae05c40b983e303f200746a28d4707e6004c0c29173027a04e44f080a5075e00a474790c51bce052ca8981f7020e4d2c12d93b91f6907e6162801d07c6094c0fc9010846b08d480587050e26403a1dacfd91a463f7a003c245000d0ec6331842e839b0ba40e643a186064d9a18ec2c5063a3d821c9c01d058a346c68c89e1028d0e2e16286c70c4d0dfe052917286e74294389909e81830d7c3cc40bf817e000c060435f858a0c4c00f82c706be00241fe82c5030d0d7e162835f00721faa1afc2c5003e0d2c9ad41dd8d7607721aec7890dfd0d567cf828f1c81055603a939302aa07460e88b7483db178c2f281ec86a706cc0db8a9681534c7411380a8868b06dc5ba40979e0a025a1a0c54d08490cae12283fc85770bac59f4031806213240f8c04f057607c2190c32b169d0c760e783b5083a4e3c5864317862e1c443858f5c862f3d443828f52859b115c43042c5882612fa14fc1cb246503fe01680fe816b02d4162829f059a3f42162c2c51bf50be663e832712c60cbc1e68c5f05f22b0c0c381db26f90be6193832f079a06d462f42e995360b741578e8e85bb0a7c15790ca859b3b441b78fc4858b39341b78e5684e311941b2425b82aa00920f2c1e527b907d600185e082ff096c7e0416d84e23902012c34b14a605b43988a5114aa170401288dd0932)) (q (ReplayFast.packedGroup 6 0x9e41e0928b2576333c09984410035086e0b580fd0436107c1c6924901861b3c13c438d8efe130a10dc34b14e905ae07e86d5086605ac0da821b01860e34524416b8daa117207ec0fd086227fc0b583b281fb03f446b8471146e11bc53d843108b629cc2bf8a670102489c06c8197015111c642880fd869603f2237c43108cb0eec13c4463896a006a1ddc463018606d41a5861f077627ea231d24908b60e3439883b3081205e410c445d8696290a21ac5d1003505ae22d816a84f30d2c13c8a71086a43840da838d018509e6538843514f2086c53b420da07a08347c641ed9af209e41b88da4801300240f6435380120d4a190c0090641025e004809682a700240a9430b80120c2a22dc0090d2d070600481c0804b002401244478012111a0c1c00903050a06004828088af00243fd445580121ee2227c0091e1511260048c3c888b00243124443801245820acc00902b111060049422887f002499e443d80122eca21dc009132110e6004898c86a300241a8435780120d5a1a7c009069d10de0048c70886b00245294433801228ea218c00914a910be0048ca8885b00246524427801232b2212c00915a9108e0048b4c883b0024634441b801232d220bc00918d510560048cae882700246584411801232e2205c009196510160048cbc88070024586440180122ec21ffc009176d0ff60048bb887f7002456d43f980122b721f9c00915b10fc60048ac487df002456f43eb80120faa1f6c00919810fa600490da87cf002462243e580122e521f1c00918810f860048c3087bf002455c43dd8012310a1edc00916a50f660048b50879f00245a743cd80122cba1e4c00916a90f160048b568787002454043bf80120fa21dcc009197d0e5e0048cb6871f00246234347801232ea1a0c00918d90c1600483e485ff0e5c9bc42679d1e0a9c86540fd801203f2053c02904ea029a043c087003507be2db91e68293113c3b18705184d03b627a801a817700243cf80ad829207bc99580ac8117022c00d40718e8e0d6a033c0090dfe15d2030d2410035015e06285f303ad006e030801b06960f3200dc34b0012019c02b801b08a2355c1a3405780ce006c038806113ea2a0c02b80ec80cf006c033805f017601c4030816716620c9c20d8b6107722492033c06700c201c45b081e58d8a102c0c8818e80cf019c00d40bb80e2006c0f28b3d0176059e55f876508a20d8ca4693d9059502ee0f28a3d0696059a038c061035e006c05d805700c2064c0d3807080370e3c00d806105fe006c4d08061060a2d8c05481db0785079636a806103ca006c13383cf0175099e004806103ca006c34b86d504cd059e0b380ba855300243cd802a83cb01840f2861f033e0aa45418341071f0d2c05d42a980ae0f120f2c1e5033e2d7a0f2c1e500ae0aa20f2c3c900c1006e1a580610176006c0f242a985522b9a1a0c1b500c10c160d780608553069c0304167836e0182076c1b701750186004834b0176327c0308b4b035a03b452540618012018401c8c9a80c3002464f816719461cf41a580bb060a0aa40308ad2860b00241a58340855300241a580bb0bf21704305886b178a21943068c6682cf00241a580bb02ce292c0d9838d15a5059e004834b0682067c00480391936327c633873f069602ec8ef83db02660edc0b3838f245a2b4a0f2c1af077e2d7a00dc0bb036e006c10d8a5e803702ec0d783050552244c0a8948f03ca006c2bf8c4c860b02ec0da803915c60c1457443cf835e2d8a1e6c1b501750f260d780ba85530aa45b043bf836e06d436a8a5d15ce31ec48987fd0e82312c39981e48177002464e80bb077e2d7205dc3bb01750f160049504817702ec36a8c788177002466a8c9d083e334c66a80bb078a334205dc00919a2327466983c916ba2f149248d5718f20e34665841901750f260048c9d077f187c668401b8696006c5ae85fd077e2cf41e0873f088a225a1dfc00900360d2c5ae82a92a0a2d8a154c30516b606d49248a8280370d2c0f283bf0552006c66a83c50832107c5e08c78878b1b3c572401b877e07941a582a900360f0e0da8aea85532f146ab841924920aa463c8ccb017702ec66a42a99aae106492482a90e7e0f0445f42a998fe0aa463b43bf86960eea1dec0090f3e00aa1ddc00911a907960f2834b198907960048cc9193207945ac8cc700721b546618c7507820ed60ef92ba83cb00240d78c9881af079406b435f86be3d9a102c397228e08121d9d42114e50de61bc905287630d9407081d683c303840f0435f86fa3bba189c009185d0a1e00483e284032eac100834b174d08060048ba107c61024100815324921cc4143420180122e840da8a9483f708040fd818e84db17a40c6420b80122e2a0e6c00926f500c60049392803f442404a400986be007c004831302fd007e0e6801f001209b401580db041600c21d7c1d50319007600e83b48757007482a42f9803a0be2065c01d019503e600e80f887330074239410b803a042a1c9c01d0e75075600e81d485b7007416d438b803a108a0e3c01d038d037e00e80de8587007416140ef803a03ba1bfc01d2265005600e801485fb007417e427b803a09ea173c01d05cd052600e814886df0074645436d803a10421b2c01d08a90d8e00e8b8686b7007426e4359803a1dea1a1c01d158d0cb600e88728657) (q (ReplayFast.packedGroup 6 0x56c0ae812d1aae023c01180e304da0b6c082804500860b2c93b81790c6616bc2d28345298e0e1415b825301bd0aae0bc82dc84b3340c0ae831c8347068c060408d9a06056c0968d57011e02340d080e9001e07f2046c08f06960bac2a882591a06056c6ab808d0696023c0bc86f884b309640eb80431a0604b46ab81fc84b3340c0ad815d025a355c04781a10142008c08280e90086086c177800d060a0962046c03d011a091c19d81c78322071a147c01d051e1c34155405980b209aa0dac1b500510d263f28112868f377c3888dd8868b030c2ab82ed01fd0d0e33f80c2867f0224012433d85f60cc2196c607086a1882190c12f02e607f2102c6330c5e081218ac60702fd06262f381888627069415441d983b214aa185c041052d0206040831485c7118c29640f181e20b8a176c0f109d90236078808c85d703c42b340e781e2039a074c0f101d10aee07889a4856f03c41ab412981e20d3a012c1290049048e091802485030a04012408981120092043c08700490ace19f80248553157c012411d823a009208dc11b0049047e08f80248107020c01240d581aa009210ec349004901e603c8024819f033c01240c98192009208cc1190049023e0478024842b180c907412182420aca005c00b018901de30b807680db01b411841f783ee0ada01fc215007d07c610e81f08487090c070429f86d6063a142c45b1361086e175821a83df17e40f74021850a0082003c007055901f610f807c853713042534297898212a200dc4f900350a2e278801a850f138400d428389c6006a140c55d003509de272801a84cf136400d422189aa006a044c0890035084e252801a841b13ac00d420189de006a0f0c4df0035076e273801a838b173400d41bf802609da07fc0ff1bad03960df833d045203920cec6890dbe1c620bfc01b222a00920b5c30d033902160428024803f25ec00f4167a2060512002c005024b0494012414b87365122093c20d1e9d03e607c835505360a0c71740eb89ea006c093814b01d6366a0a5c4c509963662093c4f500363fd46ce84c71fd50446190843f15e6069c20a40ffa162132484b40d3a182378c26490a4809301240a540d18ab6006a053ce111bd226cc6ff408f82ce21bc1a5808f031a182406980d10e621bfc06084572199023e0c6860901520444136832d034210640ce815d244e4f741a580c101a202a4099818d0c1217dc1bf887501e205fc0538213007a011429a811308560a1c0ff83bf0982023c20081e107fd03460c6860906960dfc068948f01a652342d7815d02a214cc06080ff12b61ecc99c812702d605fc04a834907ea1cd41df828082d70344069818d0c1202a4088c0430221049e006811302e2092c1c240ff860e1bbc554805681a305ac96780d106960304093833f05da064407f41278696049c006416b838a080409486d5069603040b58170838b0d2c05480c1044253440e282ad06f6099c1de41c58152063430481c503b64ff41d74221869603040bf83490dfe02a413686d5065a076c15483bf062641442048c5484274f7461a80a684030634304834b015209b41bf887501e2080400d80c10426047c08e819d27ba4754913832d044205fc0538349008a0a1e1df801b25c645b404783131d6236e47998e0b207505fe0c8817e8443010c91480a725c609241a842138152080400d800d0112084c021834b018205c407789bb03b6063430493fd0dfe0ebc99580b48427003443a81cf070a4bcc3c786d5040d08061a5936a83c3006c94b848d109e43ec40488690c160d1c9158340839b07340d5834483a70d7c10c4195836610920c3c5d5003505ae1438085060900561a1801482a719ec33b8530828f10fc1e741219aaa0a9c6e44105815200f40fe40eb9fd213247fa40e186960ef2061c4f7003502ee12d816b0515002e04a8245001501de1fb836c801b0ec4054800d007a0d2c077837f02f202ec0618139027e03cc3989283004a01dc05340c38186060c01c8722819b073c33183848187003402ec39307d5003600680c3022602a409c813d0762008c02e818d0bc6061c14f81d305b5030e1f5800c8147030c018400d876200340c683f50c121cc405181e1028d028e0c68609001a0ec41fa8113069602a409980ef019a03841b1844b0146084c6108201028206bc5358b1081c303040b840cd8e62028409980cd0426016c05181970896060c0609052819b10641ff843d08020654535866f0402112c1fe400d801a044c066805b02a621640c140cd82260ec4050800d01de02a40cb8182801b0034195811301de02a401c80e1019a065c050836481c31f4c01281290a6a0d2c054813301c21cc46db8fd11e62088421e840123be0652066c0a903fa04bc16d400d8152003400c81fd0fa6009408980cd00b6005c006832b01de02a413b81051efa3f44075903705a60f92089c121022509e614b846d1e3d086e15d83010227044c012420b8ce608448af41d3873e0a1a0e8c6c307f106061a9843d03622a720b5c4c9055d03f60e9830a818707440d38afd035e0742012c02502c605ac1a5820a804b00940b580fd04f2060410d80c2830306040d78a0084f309e41dd8024870b073ca7281d6843709e40b5845b075901fe03f801a82d705ac01241b58aee0a620b5c46502d603f410d81b5018649242618151070a) (ReplayFast.packedGroup 6 0x3f4200cc00f03220ac475381910562046c7fd400f8e2e0474007819105621ad499581831e2a005e15783711fe24bbc7e1400f8e2e0474388800f025a3fb2007c00f023a1c440e482ad005a0bc435d80190aae043c15b8115020639c47448d591be6010403f826703b6028413580170296340c19e80748033047400782ad005a1c4400c8e711e961954023811906ea3adc7c5809b04220292023c7110a6a1a1c0e68dc88033003c10e811d055a00b438880191c26011c6ac866b0096013c1d08e20808f003c156811d005a0bc429a8041023206341bf86090e020a5c17180688033003c10e811d055a00b41788b810e22063c023809b0092195411d80a50d220844113837100ee0dd413381db010e34747bd80191ee501de11381e71b660bfc6d340498152003c156871122063d7a023c00f055a1c4402381311ec1011e007821d023a0ab40168711031e19541be804702320c3c0f380a50152000c881866b1bc1011e74891031d8900b638587110a6a428418b818f06fa3ba488190c6801f06fc3858711036a1c44385811d037e003c01683830732036c850400f801e0e8c1cc8047214100b60df811d0e161c44343804907323b0c8508e8503d219b41b38233048a0d1c15a8f9320920f5c01682e503e2421c1c483f5204101260df8711031e012408e85350d0e0bc435d835107a601dc0e58e7105423d2c1238121039b132c07641cb86a214d409180890c120c2a0dfc11d0e2e1c4429a82f71fda0e0c0e78e430cda011c1b38005021e0ad404441b58252043c1788e84823b047429a84c50e221424744832d02f1047638b870b03220ac42848e4503220ac434384990a6a131438b92f304e625ec231811d02f2142472441838cca1b2a000c001056e366a0a8c46305d502060a892430101060601e80a882db009404280a282d710340c74167867e00320b0c14d07b10576067821681c3101c070414d83360e5a07cc0f902da4cac0fd414b836a09aa0a2c2c31e5104fe0d681b3078504c61a58178823b10d4145410186f2086207ec24f04aa073a07ac0fd1d5203d472440fd821a04046fb40fb8cf209a2072c4c91ab5037e0e6845b00d9036684d8fef0e2e424a031c4bb019e14b202cc013042d00be158821b02f900660a5830480130d2c004401784ae0162004c039003218cc0c6815d0012005c0c28231039e0adc109809504420a0c2f285e9015200bc06c82db025e0bf403190d081b3061411880950e620fd406c402f82ba002417586150e6200bc00b8287050607840c280a104d6016c2c0825f039603660c282aa80870e54868402f80120bac00c815d0c6e084c01785ab0aee05aa017c17902ba084c33482830462005c0048287044207840c2802f0086371c4ad4043830a05740f0828304420a1c0048017046205e43348213005e18dc60b828c805f18dc3198527061a036405a8299056e00bc0e990d105b900be021825f07520e94017404387360e7c017c0230261006695180a8802f09cc0c28017005e075c17d800901be057414180fa802f005c00480430676039400c80fc81cb0574110800900860bac29985e7002e0cec08e80e502ce053208ec11d063205740048043002e0cec14386650cd24484060845901f904760ae8043005e0a1c179811d0cca05e4842908d0e0a422a08ec15d0442002402182eb0a66005c19d80e524920602072c5e725460512021c18503ad00be20c81f90be20ba4191818529d6025200bc0170151006607182ea802f005c104815d050e0a0c0c2817907d6058200bc13f002e08240ae82870506061488192a302f2058410282dc802f05741438283030a05e4072400982ba0a0414181e1030a023c0548045220600bc004821d0692075a004c00d0566002400b923f030605e48294017815207fc00b8019037e07f2004c009031900be0ae80a9050e0884141818502fa087408e8179046202541218235030641340218f33005e3dfa121c1c9285209d40cb423582ba0a1c0c2828302fa08741f54231815201143328701031905f612e800c82bb02a4022818d02b7182414b414da8e20602096c185039d014e050805301d10076147801d0e2e1c3c15140df8a4e0baa036c3a700d9027e1b4823481330314050800480eb05f40f1406d87f206941e44043808602646ca404380ea010c6c78231055a0ac46d9809f0f8e135c03683f51b561184361840e813f35440218d8f00ea0ab46b98035056236cc057809b1ac2142c08e8dae81331c243898db5025a36c203acd510086363c11882a1054e35cc9958db280870994121826500ea010c0eb80c50cce4ce203ac075043a099404a80a910ba36da03ac21d00861abc15c8d511ae6027401a80af0f8a44fc6db8663264236c48f080750d02037a021cdb5008636bc04c87070e1636cc6d882b9029902660218daf1b6a1c3c6ca40439b6a010c6ca82651aa2075c04e82d10fee453405780371b5a02643868db0808736d4132811d1ac2010c6a8809f0fee45340578035006e35cc6d682b9013236cc3828db0829b05341188d73051209940ad8d51012a027432d80af10f21f049318d8482b709940eb414d9ae600d46a8412d9b2a35440828db3039e04b438a8dae825b02642868dac820b196c99c40df9b6e0534036408d806e1e92021cd611b1e20646da4023834209641a5808d1a06)))) (q (q (ReplayFast.packedGroup 6 0x712008c6c3007e432c10c92f3298e45ac32d86b50d62004c0bb81f9072a43441b4835f002209341b0404981b21c34848404385d2010c0ea40478502018201fc0a90e6216140c6403b8cc653342b89178806f05cc1f54035818a073c0c28157125e00d41b990a50e12429c26d80bd022500d60e78185125e055c06280ef006a3a2438987091d063a343308677006e392c14040378cee1aec25783070dd900d6006850d015a073c0c2892f0756055c062803b02ca00dc126904d08d200d201bc1cf030a24bc01b803b8a6a005c1258170806f14348608653016a02b40e78209006e061449783ab02ae03140b280d30502442c7cb826107ae19cc0f88073076e0c9c3db87bf102e20b4431803b0d2a0ed4207403b815a00240b281cf018a177c860800d006b19841268239053e3e5c16b90cb21921c9c1884029802e049473e80f91ffa00a401a81d700061ad48b590b0806b375c0c2932b1f76027401087c50f821fb48ad803f05a23e3c85c8b4101fe03b2014c1cf003306144974017803200a485b86c7002e08ac10e80a9007a00d41568f5706e20dbc190901e806b025442e90ba8053006473e819100520ac415c81191f763d5c75f809d006a02bc3e0915b103242ec85c8663267100a600681910032087400b4019811e047c08d800d015208240448085010604cc1a5818d02b6182400c80290076126c0a3403b83de0442014c065082a1f2424d88cb23fe000c7f98eb903ee14048b38fb68033074422781a90d86104200bce7d002e073c85b81850a1a425a00bcd3d011e059c1bf800d04da2314042808305be256400c9096801f02c40018191056203d2001c191001e000c38680170caa088c014810704e6011c0248e7d1d1a002473a81bd0fbe1f840e187ff136600ec7118e6f221615bc340844b050251ac07240498052005c001819126560ac4066804b009a0024024404d801e0644158932b0006005c01480cd0caa088c0838e7a8097064432a8223020e1c34745404983220ac499580cd008e09cc00b86550006088c01481070d6a012473981bd0fbe1f840e187ff136600ec0278e1c80930644158932b019a011c00b86550006088c01481070ade1e2473986550446041c0de87e10ffe00ec73640478322005c32a8003044600a4083870d001e0a7413f822d00120af40de87df03861f2c4d982c7221615bc28b8789057e0b6405f403b88be0b6419c4029808e0644158803b002e0034041807902364cac0e48275005201240668250809303341be83711d2604bc755404783220ac4089819105621a1c006819126560ac412e821b00b6098c05092f3040e0e7411e82da80771ad4343804700760644158932b001e0124066868303d9012635a8182808f064499582b1001e0124041804701e6005c0c8932b0562003c02580cd0581012e0c8932b05620df41b880cd203a04bc7714047819a3af200bc017008e0224024c19105620032023c6b5002e060c001870d03224cac00780471ea6383c7a4804b1df601340248e9c809b003c99580470006005c3488f570e1a3d4c0258efb0d6a060c7a481911c1e00dc13e830908da01341698f43009f0cc4365404ba656064415880cd00aa0e841208144808f000c386819126560ac402380cd1ec5011e00b811b0d221ad40c1800326560644025804705263be474d846d05aa1e9c4d940478d22012c023801702361a34001804f0832119c0cc81a107b5013e023800303224cac158804f08da09e41488295058a0c1c1ae851701ed013e02380170236000c0c8932b0d0e013c6ff8a5b014d013e02380032656064404687c5229a1fb440189b30f5a3c0477b82c9009e0d72023d32b0322005c08d80031d4208fc6f48e9508da00dc02682d3008e3a64027c2a90885013619c88010ffe1fb43e1899326bd012e00b81910562003403c808502361a34885856f06060aa416683e8802f000c386819126560ac434380170096002408b811324a605f2025c01726561ad40078d790992060c7a440178d6a1a1c00b803b830603b200bc00303224cac158868700120a0401680172216360c01d8d5d1aee352c6b78049806e20dc3d2403b8d0e0e0401d8ea11bd23a54023817b1d35011e16482d306ba3a6201dc9730f6a1edc0e187c30f4a029a00bc70d1e9a35fc74f8e15006e08bc0f5400383224cac158800f0d0e000c78b80091e2a005c6b884c90502044c016c19126560ac4024401783220ac4001932b001e3c5c0048f151a2a005c0068085011e09b41bf834b12b2006624d8110802f022400640038322000c158800f1c82005c6a7811b1bd6002471f803b04e2003400c82411c32014410582e51c7a0fd41b88e36803309c41bb8e38802f06441588003001e39040048e3f099208a414085e1009e013470c80471bd5000e0c886b505621a1c00c8003030603aa001c0190caa4cac0c882b10d0e002401680030caa1a1c11d80a510ee4d441be83711ad6364c6d0812f05c1000e0c882b10032002404d804b0006005a025d32b03220ac4343820904521a4443b8d5f05020c049bb86d50fc9000e04d80030d0e0644158932b0032012c26480cd1b41012e0c8932b05620a042f08d5f0093003412e8047811e1f92016c2e704b602ec15781f5014900660c8932b0562033432a81910562006404d80a504121a44113808707d6) (ReplayFast.packedGroup 6 0x373a036c1a71601019e0a98e4a80cb008c0078549039e075c35a800303220e148b5864f00c23d3c7fa8e77020e0be406a8eba80c3003c2a483330d223fd202fc15304d101760118055032600341a5816c80af169c49940558356003a010c0211c81014683b907b0a1a39a2027c1a7001d0136235800e8077003c0db803a809711840074017802e0bb4009403b835606c45444029836e003a013c1910252538a010d44f1fed003e013800f1f3600840078193002300440514021801e064c22d8020804f012c30d800f0326116c22a81a5001e186c0c9845b08aa009c18a82a9070e101401480a90c36003c0c9845b08aa152436181331196177409b400f869600441e48011001e05e441883ec804f0d2c013808f0041009e00884110aa200442fd803b004e06cc02683f9080a489c048896101620f9c4338843285d0136008800f07d9009e2fd8551004e04fc0e081ad07b62584924886b018e0f3a01dc5510bf610bc4b0886b10ca009c20e8195249218342164027804e003c01d8427033e108a01dc0110a760f24047819f08a60bac22b80668063077c0a440278326008200bc2ed02a1004e0c3808b002d003e007845b0046004c4288096801f003c1fc802386960042009c013011e0d2c010401380261524007802308b60fe41ef81d10eba1b8c194871b009a22043a0880907e2341436a83c2802700ec01880130047009c0118011178a025a01dc08f062a0082018c00f0062116c1fc83df016e1092018c775018200c2011c027004600ec20840238bf6008c1f384370e8210a40a792490b6e102a011c5fb0d861d7401183e1132a1d048bf91eb11e20f32026c50523d1009e00783f907be0fcc011c6e3065205d401388810b2220248fd40018aa2082419a82bb0001005e00d80090185003e1a5800f0daa003c0118017001e023c0d9803b86820f8c1948c0e806315443ba82eb08921bfc85c4023889a008c0544017801e023c0d98410801f1dd400781e3002e00860088096802f181c0ac930d23320f3c2928434801f00ec007804b0c0e0c5400b80310042108a018c7590629005e0b1806c801f00ec0b187750a92005c02680c126d600c46eb8169001e4102026c03b0eea152420281e3085e1b0c054930d09fe04cc4658412802f152401d877503c6012c46280f1002d00ee01d83da80970044202403b82c60fa43ba860706261112014c41302b20f3a009c0d106590046008800f02f21b0c0148161072e023c2a88013209a00eca65401382c2023c1cb8179002600eca6690bb05d60f44080808107e500ee92483d107e5004e0c88161011e18640bc90410012012c304803b0025012e0bc94cd20a500a6007802902f20f2c065402982f2003c0b8801100522dcc04781b115f604d462e80b719c600ce04080a8805305e40a681e5035605c430f821d02820f1c06540118c061534025896110d621942e08029002205e40d48033231652041f89249082d00ce10f86030a9a2584435886510d21f5c43388090b8200cc928841b24920fba025c029002215340bc81ad002e00440c9800f07d248640198412805306bc008c00f02f200a4008804b011e180c2a6896110d21f5c361876b0eb6219c40485c110d62194928923b0716438c1c78dd100e2371c03e821f08a20d6c37881f31f1e140c1f0404b8c061534008896110d6219443487d710ce20242e08029009648ec0db8603079a017c92883c48097180c2a6801112c2219c404802902f2012c1e6804d03220552026c27300be0acc02b83c5293209ea025c6030a9a012c008c04d005201440db854d0c061b0c1ee801100ba21a43eb838b0eb61daa014c54d02f200a40278051036e015402ec0b3273e0fec924841280ab06dc194854d0d8621b4443871b02ea1b5c6e883b880a306dc1ed404f8052013604783e9011e49240198b6c80531b0c2a6860312c221b44438051033a21a40bc8029011e0ca48f483d502ea48f436b86db0d1637440db87d71076180c361843b0872013410a8cdf0ed602ac3af862d105625e4250404d887210ec3eb883b0c061b0c91d8cdf0ed64044865875f057218b41678f6680531534301896110da221c4358179005205d40db83c510ca17040274029809a1534301896110d621942e0817900521b5c47383c5009f5204223402982f21534361860312c221b44438051009e00a2028c3250d1e1c7a027c191063e42dc864923d0dca0a0421140298806153400b860312c221b444386c3043a00a401a804f0a4a01ec9b583cf0dc618542b886091d020f142d18520809f21a441d886710860a0421184ff0dca50bc289815f1bc90136301854d009725843928868805f073c01781d6801f04c400740338d8615349cf803310d204cc4d14045808a0a5a010c1a502fd003e361800f002306440b5400f8d8600fc00790cb298e0ac405480430319003e361803f21960084008803f03ae003c00190c4801f00fc0089011001e012c38b90ba80973a0c08790b0801f00fc0089011001e0434741400f8042075c01f901125e61c340258e8d001e07cc6fb404b807e04348084021802200fc862803f0d86012c0268667265617cc99c816f0d4e40443868e8d1f7e379404e80210f82456c137404d9d1e012c808804f04960132027ce8f20220174026cde7021200d2025c2b92195004e97b93c505da)) (q (ReplayFast.packedGroup 5 0x5601180de8017000c1a58007801e008c0db81ba800b003c2a8833703221b1c0948ff68007008c0018315011e006c48e805100e6000e0038025000e006c047834b000600d40e78005054a01840078023162e110c125832a8007001400d808f000e002c00a8039053600dc00e80cd00050076030854901f24cac00e8ff91c823fa47cf849f0936027458880af046e1f0417a8f6c803b003c236801c806f003c2a4801b024a03ac06a83271faa012200ac00700164ce2001c0050a92001c0eb8003215d002e3338064800b001c00580372672152400380f9006e19dc0ee800b018a073c07e8035021606e40028099019e005201bc007006e00e607791d90276050c76d80c902b900de0078037064e001c1a5800b011e006c7258067097203542958b35166624240c44037800e0d2c2a4800b01de3ff40608e4b0c7612e41bf81d88017196c33081ce800f1524005800f000e038410e40078046001c047801b06fe018c44d803703220ae458b85490d22089409383930302024a01bc00706fe018c44d8549006e1a448558e770a1a42440c28225024e01041c98092806f008c047801b162d001e003837f0a5d001e02b85490036185408c80d50192033c1bf852b097200dc003800b83ba087412481c6800f003c2a48119031611ac01c821d00161b1c0e38007207d00e601180a9011e247458b819700de2a3201bc0230a92023c0c882b9043a080c01b8225162d00de2d785a10cb603ea00dc05500ba006c01b8191043a4c8401c40378046006c343805d063601540c980450a9200e436b871d1116359406e819b008e270401b80518192033c05481970145011e011800f08b601b201bc023001e015402e801b006e00e402286870636152436b871d1116359406e80c108861bdc62f842120f61b1c10e80510cbe017a01cc045001e15240d381af00361a1c02a819301520dfc09980630a5614bc2d084b1019246c414280230072181c57e40398c4200e4088404580aa0c540bc803780aa00dc2a4801b008a0dfc0828046808b003c0708055006e152403a801b00ba087409180a9125e04ac06480cf0cbe09dc88192a3012a07241a640378036017402a8e7d008a425c497819105720ac432d821d1eae3eec43c8659013a3e3c052820f06b20dbc0f680371dc9011600d865f09d2015409180a90192033c02c92a28037003c022801a80ef008c2b1401b804601540c9831508c601d400d8187014501d602e8055023201ce1bf82e2808b008c022861b08b6066c0364045801e017402a81af034e008c2a48afd249233c424d8071043a02a45e780450d224242038c0e1001d01be2a4869100de) (q (ReplayFast.packedGroup 4 0x2200fc00b00d24a8c99c8361012a007c2578342801301c40548021027a49240058013004a47d4a12800901710096010802b00e24924054800d043a012c026818d004a00dca16803f005a0ab41fa82dc805b0254021863325850096a6382b12956010c8294021811e0042006c00b005a023c00880250042002c01680c5001a531c0b3811b04da02a40c387d50272027a016c0130059009600681130112022c00340218016004c012932b030a00840bc8034804301641758020804b00940e7402d80b20bac013c1791ff9009605080ef00e2002c35a916b01520034012808900fe014c01e80d701cd0096050817d005e00b402d80e88027153429d8022800b023c2a8819100ae1b1c1758ff7004a0012005c0030502002c0688013004e068c019400f8e56003a02cc337001d015e197800e8047008c6724055804633c2028c023179d01260118b00808f008c57e4045835e003a020c02318bd00e60118b6e803b008c5ba401b80462de200bc02316d1004e005801301c6489c00e40138006006c14080d10026001c00b800c8027000c00d828101a2118c15b8013000d00de8458e6f0a1a41e2019c1910d8e202a012c135000d007600180d1000e0a0200dc00305020344100820d0016001c0408bf68017008c00180df0501000e001800b0066) (ReplayFast.packedGroup 3 0x1a5800b02c6008400581b300120bb4001800b02c600ec002806b0002016400385490082014419d80268017002c023800f00ed002e014808f008a0032003c00b0696003c003808e801f023c004924908b60bb40018029004600c402a400b801601dc022800b001b00742fd8009227621a40089249072200e2005c015001a002c00b82a90005002e006800b0011003622d861b0336013c024400b801e006a004c34b02f2002c00482eb001a004c00c801f06b242ec8818ee4803f002c00482eb0026007c89690ba803f002c00482eb125d0066a688018801301c4006821d056602a40108187010e492409e801f02f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32871 : (runProg 6 (evenMask 217) (s32871,get4 s32871 0) p32871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h38 h56 h58 h64 h70 h78 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u102 := (R u38 Z1943 38)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7679,(R u1 Z3 1)⟩,⟨Z984,Z4783,Z984,Z984⟩,⟨(R u93 (R Z1517 u77 77) 93),(R Z5470 u124 124),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 Z2335 45),(R Z6933 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z178,Z3826,Z7809,Z178⟩,⟨Z1096,Z4927,Z1096,Z1096⟩,⟨Z1664,Z5687,Z1664,Z1664⟩,⟨(R u113 Z2614 113),(R (R Z7029 u58 58) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z361 16),Z4120,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1186,(R (R Z5054 u124 124) u126 126),Z1186,Z1186⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z5872 u124 124) u126 126),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R Z2838 u120 120),(R Z7410 u64 64),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4570,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u26 Z1330 26) u58 58),Z5315,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2196,(R Z6792 u64 64),Z2196,Z2196⟩,⟨Z3239,Z7534,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7727,(R u65 Z29 65)⟩,⟨Z1001,Z4806,Z1001,Z1001⟩,⟨Z1580,(R Z5497 u126 126),Z1580,Z1580⟩,⟨(R Z2483 u80 80),(R Z6955 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,Z7827,(R u65 Z232 65)⟩,⟨Z1112,(R Z4950 u126 126),Z1112,Z1112⟩,⟨Z1755,(R Z5759 u126 126),Z1755,Z1755⟩,⟨(R Z2678 u124 124),(R Z7081 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4250,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1206,Z5213,Z1206,Z1206⟩,⟨Z2025,(R Z6448 u64 64),Z2025,Z2025⟩,⟨Z2893,Z7440,Z2893,Z2893⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4618,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1394,Z5353,Z1394,Z1394⟩,⟨(R u107 Z2228 107),(R Z6827 u58 58),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,Z7574,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R Z7758 u64 64),(R u65 Z65 65)⟩,⟨Z1023,Z4843,Z1023,Z1023⟩,⟨Z1606,Z5546,Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z6976 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z325,Z3982,(R Z7845 u64 64),Z325⟩,⟨(R Z1144 u70 70),(R Z4976 u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1837,(R Z5788 u126 126),Z1837,Z1837⟩,⟨Z2734,(R Z7165 u58 58),Z2734,Z2734⟩⟩,⟨⟨Z500,Z4348,Z500,Z500⟩,⟨Z1232,Z5252,Z1232,Z1232⟩,⟨(R u56 Z2055 56),(R Z6698 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u43 Z3018 43),(R Z7460 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4702 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1420,(R Z5387 u124 124),Z1420,Z1420⟩,⟨(R u43 Z2248 43),(R Z6855 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3372,(R (R Z7632 u58 58) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,Z7784,(R u65 Z130 65)⟩,⟨Z1040,Z4875,Z1040,Z1040⟩,⟨(R u16 Z1628 16),Z5580,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2552 113),(R Z7004 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z345,Z4056,Z345,Z345⟩,⟨Z1163,Z5022,Z1163,Z1163⟩,⟨Z1875,Z5842,Z1875,Z1875⟩,⟨(R u56 Z2795 56),(R Z7264 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z559,(R Z4412 u124 124),Z559,Z559⟩,⟨(R Z1280 u29 29),(R Z5283 u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2093,Z6738,Z2093,Z2093⟩,⟨(R u109 Z3143 109),(R Z7485 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z933 u90 90),Z4745,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1456,Z5426,Z1456,Z1456⟩,⟨(R u45 Z2312 45),(R Z6879 u58 58),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3489,(R Z7659 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3559,(R Z7683 u58 58),(R u1 Z14 1)⟩,⟨Z989,Z4789,Z989,Z989⟩,⟨(R u26 Z1532 26),Z5475,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6937 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z186,Z3830,(R Z7813 u58 58),Z186⟩,⟨Z1100,Z4932,Z1100,Z1100⟩,⟨(R Z1674 u80 80),(R Z5695 u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u56 Z2633 56),(R (R Z7033 u64 64) u70 70),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z365,Z4200,Z365,Z365⟩,⟨Z1190,Z5194,Z1190,Z1190⟩,⟨(R u38 Z1956 38),(R Z6062 u70 70),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2844 56),Z7414,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R Z4582 u126 126),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1362,Z5321,Z1362,Z1362⟩,⟨Z2202,Z6801,Z2202,Z2202⟩,⟨Z3246,(R Z7545 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7732 u58 58) u64 64),(R u65 Z34 65)⟩,⟨Z1005,(R Z4811 u126 126),Z1005,Z1005⟩,⟨Z1590,Z5502,Z1590,Z1590⟩,⟨(R u49 Z2490 49),(R Z6961 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3877,(R (R Z7832 u58 58) u64 64),(R u38 Z251 38)⟩,⟨Z1119,Z4956,Z1119,Z1119⟩,⟨(R Z1779 u102 102),(R Z5771 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2682 49),(R Z7117 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4280,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u56 Z1211 56),(R Z5219 u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2038,(R Z6532 u64 64),Z2038,Z2038⟩,⟨(R u113 Z2934 113),Z7447,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4664 u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1404,(R Z5360 u124 124),Z1404,Z1404⟩,⟨(R u107 Z2233 107),Z6839,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3324,Z7592,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3684,Z7763,(R Z87 u70 70)⟩,⟨Z1028,Z4848,Z1028,Z1028⟩,⟨(R u93 Z1610 93),Z5554,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2519 113),(R (R Z6981 u64 64) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z330,Z4010,(R Z7850 u64 64),Z330⟩,⟨Z1148,Z4996,Z1148,Z1148⟩,⟨Z1853,(R Z5800 u126 126),Z1853,Z1853⟩,⟨(R u38 Z2754 38),(R (R Z7172 u58 58) u64 64),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4360 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1239,Z5257,Z1239,Z1239⟩,⟨(R u56 (R u38 Z2061 38) 56),(R Z6713 u70 70),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R u107 Z3044 107),Z7468,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4724 u124 124) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1425 26),(R Z5405 u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2252 43),Z6865,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3378,Z7644,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z158,Z3759,Z7788,Z158⟩,⟨(R Z1063 u29 29),Z4889,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1636,Z5665,Z1636,Z1636⟩,⟨(R u113 Z2556 113),(R Z7010 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z349,Z4076,Z349,Z349⟩,⟨Z1168,(R Z5027 u126 126),Z1168,Z1168⟩,⟨Z1879,(R (R Z5850 u124 124) u126 126),Z1879,Z1879⟩,⟨Z2813,Z7287,Z2813,Z2813⟩⟩,⟨⟨(R u16 Z582 16),Z4480,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1304 u90 90),(R Z5296 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2100 u120 120),(R Z6746 u58 58),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7502,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z953,Z4750,Z953,Z953⟩,⟨(R Z1464 u124 124),Z5444,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2316 109),(R Z6886 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3500,Z7667,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R Z7687 u58 58) u64 64),(R u65 Z21 65)⟩,⟨Z993,Z4794,Z993,Z993⟩,⟨(R u93 Z1547 93),Z5480,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6941 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z190,Z3859,Z7818,Z190⟩,⟨Z1104,Z4937,Z1104,Z1104⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5700 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2647 56),Z7049,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z369,Z4216,Z369,Z369⟩,⟨Z1194,Z5202,Z1194,Z1194⟩,⟨(R u38 Z1966 38),(R (R Z6100 u64 64) u70 70),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u56 Z2852 56),(R Z7422 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4587,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1384,Z5326,Z1384,Z1384⟩,⟨(R u43 Z2213 43),Z6812,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3263,(R Z7560 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R Z7739 u58 58),(R u1 Z39 1)⟩,⟨Z1009,Z4820,Z1009,Z1009⟩,⟨(R Z1598 u29 29),Z5522,(R Z1598 u29 29),(R Z1598 u29 29)⟩,⟨(R u113 Z2507 113),(R Z6966 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3881,(R Z7836 u64 64),Z300⟩,⟨Z1125,Z4961,Z1125,Z1125⟩,⟨Z1784,(R Z5776 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2712 113),(R Z7136 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4308 u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u56 Z1217 56),Z5226,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2047,(R Z6563 u58 58),Z2047,Z2047⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7451 u58 58),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z794 16),Z4674,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1410,Z5376,Z1410,Z1410⟩,⟨(R u107 Z2240 107),Z6843,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3337,Z7601,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R Z7767 u64 64),(R u1 Z100 1)⟩,⟨Z1032,Z4863,Z1032,Z1032⟩,⟨(R u93 Z1614 93),Z5567,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2523 49),(R Z6992 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,⟨Z1152,Z5001,Z1152,Z1152⟩,⟨Z1862,(R Z5808 u124 124),Z1862,Z1862⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7236 u58 58),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4368,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1249 u120 120),Z5272,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 (R u38 Z2065 38) 56),(R Z6721 u70 70),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨(R (R Z3074 u58 58) u64 64),Z7475,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z898 26),Z4734,(R u26 Z898 26),(R u26 Z898 26)⟩,⟨(R u26 Z1429 26),Z5411,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2273 107),Z6870,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3433,(R Z7650 u58 58),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z162,Z3763,(R Z7793 u64 64),Z162⟩,⟨(R Z1068 u29 29),(R Z4895 u124 124),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R Z1647 u64 64),(R Z5670 u126 126),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2576 49),(R Z7018 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z353,Z4096,Z353,Z353⟩,⟨Z1178,(R Z5040 u126 126),Z1178,Z1178⟩,⟨Z1884,(R Z5855 u126 126),Z1884,Z1884⟩,⟨Z2830,Z7399,Z2830,Z2830⟩⟩,⟨⟨Z594,Z4496,Z594,Z594⟩,⟨(R u26 Z1312 26),Z5302,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6781,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3182 u64 64),(R Z7510 u58 58),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z960,Z4772,Z960,Z960⟩,⟨(R u93 Z1497 93),Z5449,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z6895 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3517,(R Z7671 u58 58),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R Z7703 u58 58),(R u65 Z25 65)⟩,⟨Z997,Z4799,Z997,Z997⟩,⟨Z1572,(R Z5492 u126 126),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6947 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z194,Z3863,Z7823,Z194⟩,⟨Z1108,Z4943,Z1108,Z1108⟩,⟨Z1731,Z5754,Z1731,Z1731⟩,⟨Z2670,Z7074,Z2670,Z2670⟩⟩,⟨⟨Z385,Z4236,Z385,Z385⟩,⟨Z1200,Z5207,Z1200,Z1200⟩,⟨Z2017,(R Z6346 u64 64),Z2017,Z2017⟩,⟨(R (R u56 Z2861 56) u64 64),Z7429,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 Z732 16),Z4604,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1389,Z5335,Z1389,Z1389⟩,⟨(R u43 Z2224 43),Z6822,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7566 u58 58) u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,Z7750,(R u1 Z43 1)⟩,⟨Z1019,Z4825,Z1019,Z1019⟩,⟨(R u93 Z1602 93),(R Z5530 u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2511 113),(R Z6972 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z3885,(R Z7841 u64 64),Z320⟩,⟨Z1134,Z4969,Z1134,Z1134⟩,⟨(R u107 Z1827 107),(R Z5781 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),(R Z7157 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4332,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1222,(R Z5233 u126 126),Z1222,Z1222⟩,⟨(R u38 Z2051 38),(R Z6646 u58 58),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2999,Z7455,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z4688 u126 126),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u26 Z1414 26),Z5381,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2244 43),(R Z6847 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3353,Z7619,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R Z7780 u58 58),(R u65 Z125 65)⟩,⟨Z1036,Z4870,Z1036,Z1036⟩,⟨Z1618,(R Z5574 u124 124),Z1618,Z1618⟩,⟨(R u49 Z2532 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z341,(R Z4044 u126 126),Z341,Z341⟩,⟨Z1156,Z5016,Z1156,Z1156⟩,⟨Z1867,(R Z5815 u124 124),Z1867,Z1867⟩,⟨(R u56 Z2790 56),Z7253,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4388,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1253 u120 120),Z5278,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2069 56),(R Z6727 u70 70),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R Z3078 u58 58) u64 64),Z7479,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z925,Z4739,Z925,Z925⟩,⟨Z1433,Z5421,Z1433,Z1433⟩,⟨(R u45 Z2300 45),Z6875,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3460,Z7654,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z173,Z3774,(R Z7802 u64 64),Z173⟩,⟨(R u93 Z1082 93),(R Z4902 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1656,Z5675,Z1656,Z1656⟩,⟨(R u113 Z2603 113),(R Z7023 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z357,(R Z4112 u124 124),Z357,Z357⟩,⟨Z1182,Z5046,Z1182,Z1182⟩,⟨Z1888,(R Z5862 u126 126),Z1888,Z1888⟩,⟨(R Z2834 u120 120),Z7404,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4554,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1319 26),(R (R Z5310 u124 124) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2155,Z6787,Z2155,Z2155⟩,⟨(R Z3234 u64 64),Z7526,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,Z4778,Z970,Z970⟩,⟨(R u93 Z1510 93),Z5464,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2330 45),(R Z6913 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3525,Z7675,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R Z7680 u58 58),(R u1 Z8 1)⟩,⟨Z985,Z4784,Z985,Z985⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5471 u126 126),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z6934 u70 70),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩⟩,⟨⟨Z179,Z3827,(R Z7810 u58 58),Z179⟩,⟨Z1097,Z4928,Z1097,Z1097⟩,⟨Z1666,Z5688,Z1666,Z1666⟩,⟨(R u113 Z2616 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4190,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1187,(R Z5055 u124 124),Z1187,Z1187⟩,⟨(R u109 Z1931 109),Z6006,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2839,Z7411,Z2839,Z2839⟩⟩,⟨⟨(R Z617 u80 80),Z4572,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u26 Z1333 26) u58 58),Z5317,(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨Z2197,Z6794,Z2197,Z2197⟩,⟨Z3241,Z7535,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7728 u58 58),(R u65 Z30 65)⟩,⟨Z1002,Z4807,Z1002,Z1002⟩,⟨Z1581,Z5498,Z1581,Z1581⟩,⟨(R Z2484 u80 80),(R (R Z6958 u64 64) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7828 u58 58),(R u65 Z233 65)⟩,⟨Z1113,Z4951,Z1113,Z1113⟩,⟨Z1772,Z5760,Z1772,Z1772⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7093 u58 58),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4252,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1207,Z5215,Z1207,Z1207⟩,⟨Z2026,Z6454,Z2026,Z2026⟩,⟨(R u113 Z2921 113),(R Z7442 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z776 u77 77),Z4620,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1395,Z5354,Z1395,Z1395⟩,⟨(R u107 Z2229 107),Z6829,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3319,(R Z7577 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,Z7759,(R u65 Z69 65)⟩,⟨Z1024,Z4844,Z1024,Z1024⟩,⟨Z1607,(R Z5548 u124 124),Z1607,Z1607⟩,⟨(R u113 Z2516 113),(R Z6978 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z326,Z3984,(R Z7847 u64 64),Z326⟩,⟨(R Z1145 u70 70),(R Z4977 u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1847,Z5796,Z1847,Z1847⟩,⟨(R u56 (R u38 Z2748 38) 56),Z7167,(R u56 (R u38 Z2748 38) 56),(R u56 (R u38 Z2748 38) 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4350,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1233,Z5253,Z1233,Z1233⟩,⟨(R u56 Z2057 56),(R Z6700 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u107 Z3037 107),Z7462,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4704 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1422,(R Z5388 u126 126),Z1422,Z1422⟩,⟨(R u43 Z2249 43),Z6857,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3373,Z7636,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R Z7785 u58 58),Z139⟩,⟨Z1041,Z4883,Z1041,Z1041⟩,⟨Z1630,(R (R Z5584 u124 124) u126 126),Z1630,Z1630⟩,⟨(R u113 Z2553 113),(R Z7005 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z346,Z4062,Z346,Z346⟩,⟨Z1164,Z5023,Z1164,Z1164⟩,⟨Z1876,(R Z5844 u124 124),Z1876,Z1876⟩,⟨(R u56 Z2796 56),(R Z7281 u58 58),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z565,(R Z4414 u126 126),Z565,Z565⟩,⟨(R u93 Z1292 93),Z5284,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2096 u102 102) u120 120),Z6740,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u109 Z3145 109),(R Z7486 u58 58),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z934 u90 90),Z4746,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5428 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2313 109),(R Z6880 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3491,Z7663,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R Z7684 u64 64),(R u1 Z18 1)⟩,⟨Z990,Z4790,Z990,Z990⟩,⟨Z1534,Z5476,Z1534,Z1534⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6938 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z187,Z3831,(R Z7814 u64 64),Z187⟩,⟨Z1101,(R Z4934 u124 124),Z1101,Z1101⟩,⟨(R Z1675 u80 80),(R Z5696 u126 126),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u56 Z2639 56),(R (R Z7034 u58 58) u70 70),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z366,Z4206,Z366,Z366⟩,⟨Z1191,Z5196,Z1191,Z1191⟩,⟨(R u38 Z1959 38),(R Z6086 u70 70),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u56 Z2846 56),Z7415,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4584 u126 126),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1365,Z5322,Z1365,Z1365⟩,⟨Z2203,Z6802,Z2203,Z2203⟩,⟨Z3258,Z7548,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7733,Z35⟩,⟨Z1006,Z4812,Z1006,Z1006⟩,⟨Z1591,(R (R Z5506 u124 124) u126 126),Z1591,Z1591⟩,⟨(R u49 Z2495 49),(R Z6962 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3878,Z7833,(R u38 Z260 38)⟩,⟨Z1121,Z4957,Z1121,Z1121⟩,⟨(R Z1780 u102 102),(R Z5772 u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2688 49),(R Z7126 u58 58),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4296,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1212,(R Z5220 u126 126),Z1212,Z1212⟩,⟨Z2043,Z6554,Z2043,Z2043⟩,⟨(R u113 Z2937 113),Z7448,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4668 u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1407,(R Z5361 u126 126),Z1407,Z1407⟩,⟨(R u107 Z2234 107),Z6840,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3325,Z7593,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R Z7764 u58 58),Z88⟩,⟨Z1029,Z4859,Z1029,Z1029⟩,⟨(R u93 Z1611 93),(R Z5556 u124 124),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2520 113),(R Z6988 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z331,Z4012,(R (R Z7851 u58 58) u64 64),Z331⟩,⟨Z1149,Z4997,Z1149,Z1149⟩,⟨Z1856,Z5802,Z1856,Z1856⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7200 u58 58),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4362 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1241,Z5268,Z1241,Z1241⟩,⟨(R u38 Z2062 38),(R Z6716 u70 70),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R u107 Z3045 107),Z7470,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4728 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1426 26),(R Z5406 u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2269 107),(R Z6867 u58 58),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3382,Z7646,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z7790 u64 64),Z159⟩,⟨(R Z1064 u29 29),(R Z4891 u124 124),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u16 Z1637 16),Z5666,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2557 113),(R Z7012 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z350,Z4082,Z350,Z350⟩,⟨Z1175,Z5028,Z1175,Z1175⟩,⟨Z1880,(R Z5851 u124 124),Z1880,Z1880⟩,⟨Z2827,(R Z7288 u58 58),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z583 16),Z4488,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u26 Z1308 26),Z5298,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2101 u102 102) u120 120),Z6752,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R (R Z3179 u58 58) u64 64),Z7504,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z957,Z4768,Z957,Z957⟩,⟨(R (R Z1465 u90 90) u124 124),Z5445,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6889 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3501,Z7668,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7693,(R u65 Z22 65)⟩,⟨Z994,(R Z4796 u124 124),Z994,Z994⟩,⟨(R u93 (R u78 Z1548 78) 93),Z5488,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6942 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z191,Z3860,Z7820,Z191⟩,⟨Z1105,Z4938,Z1105,Z1105⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5701,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,(R Z7051 u58 58),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z370 16),Z4228,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1195,Z5203,Z1195,Z1195⟩,⟨(R u38 Z1967 38),(R Z6232 u64 64),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u56 Z2853 56),Z7425,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z724,Z4588,Z724,Z724⟩,⟨Z1385,Z5328,Z1385,Z1385⟩,⟨(R u43 Z2217 43),Z6818,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3300,Z7561,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7740 u64 64),(R u1 Z40 1)⟩,⟨Z1016,Z4821,Z1016,Z1016⟩,⟨(R u93 Z1599 93),Z5523,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2508 113),(R Z6967 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3882,Z7837,Z308⟩,⟨Z1126,(R Z4963 u124 124),Z1126,Z1126⟩,⟨(R u43 Z1789 43),(R Z5777 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2713 113),(R Z7143 u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4329,Z459,Z459⟩,⟨(R u56 Z1219 56),Z5229,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2048,Z6586,Z2048,Z2048⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7452 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z795 16),Z4676,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1411,Z5377,Z1411,Z1411⟩,⟨(R u107 Z2241 107),Z6844,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3339,(R Z7604 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R (R Z7768 u58 58) u64 64),(R u65 Z115 65)⟩,⟨Z1033,(R Z4865 u124 124),Z1033,Z1033⟩,⟨Z1615,(R Z5569 u124 124),Z1615,Z1615⟩,⟨(R u49 Z2525 49),(R Z6996 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z335,(R Z4038 u124 124),Z335,Z335⟩,⟨Z1153,Z5012,Z1153,Z1153⟩,⟨Z1863,(R Z5809 u126 126),Z1863,Z1863⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7237 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4374,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1250 u120 120),(R Z5274 u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u56 Z2066 56),(R Z6723 u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z3075 u58 58) u64 64),Z7476,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z906,Z4735,Z906,Z906⟩,⟨Z1430,(R (R Z5415 u124 124) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2275 107),Z6871,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3436,(R Z7651 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z164,Z3765,(R Z7795 u64 64),Z164⟩,⟨(R u93 Z1070 93),(R Z4896 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1652,Z5671,Z1652,Z1652⟩,⟨(R u49 Z2579 49),(R (R Z7020 u58 58) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z4100,Z354,Z354⟩,⟨Z1179,Z5042,Z1179,Z1179⟩,⟨Z1885,Z5856,Z1885,Z1885⟩,⟨Z2831,Z7401,Z2831,Z2831⟩⟩,⟨⟨Z605,(R Z4504 u124 124),Z605,Z605⟩,⟨(R u26 Z1313 26),(R Z5304 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6783,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3184 u58 58) u64 64),Z7518,(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨Z962,Z4774,Z962,Z962⟩,⟨(R u93 Z1501 93),(R Z5451 u124 124),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2325 109),(R Z6897 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3519,(R Z7672 u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3606,(R Z7704 u64 64),(R u65 Z26 65)⟩,⟨Z998,Z4801,Z998,Z998⟩,⟨Z1577,Z5493,Z1577,Z1577⟩,⟨Z2435,(R Z6950 u70 70),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3864,Z7824,(R u1 Z195 1)⟩,⟨Z1109,Z4946,Z1109,Z1109⟩,⟨(R u38 Z1742 38),Z5755,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7075,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z386,(R Z4244 u124 124),Z386,Z386⟩,⟨Z1201,Z5208,Z1201,Z1201⟩,⟨Z2018,(R Z6348 u64 64),Z2018,Z2018⟩,⟨(R (R u56 Z2864 56) u64 64),Z7430,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z750,(R Z4612 u124 124),Z750,Z750⟩,⟨Z1390,(R Z5337 u124 124),Z1390,Z1390⟩,⟨(R u43 Z2225 43),Z6823,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7568,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R Z7753 u64 64),(R u1 Z45 1)⟩,⟨Z1020,Z4839,Z1020,Z1020⟩,⟨Z1603,Z5542,Z1603,Z1603⟩,⟨(R u113 Z2512 113),(R Z6973 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z322,Z3886,(R (R Z7842 u58 58) u64 64),Z322⟩,⟨Z1136,Z4970,Z1136,Z1136⟩,⟨(R u107 Z1828 107),Z5782,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2720 113),Z7158,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4334,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1228,Z5248,Z1228,Z1228⟩,⟨(R u56 (R u38 Z2052 38) 56),(R Z6650 u64 64),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨(R u43 Z3002 43),Z7456,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4692,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u26 Z1415 26),Z5383,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2245 43),Z6849,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3355,(R Z7622 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7781 u64 64),(R u65 Z126 65)⟩,⟨Z1037,Z4871,Z1037,Z1037⟩,⟨Z1623,Z5576,Z1623,Z1623⟩,⟨(R u113 Z2549 113),(R Z7001 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z342,Z4046,Z342,Z342⟩,⟨Z1159,(R Z5018 u124 124),Z1159,Z1159⟩,⟨Z1869,(R Z5816 u126 126),Z1869,Z1869⟩,⟨(R u56 Z2791 56),(R Z7255 u58 58),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4396,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1254,Z5279,Z1254,Z1254⟩,⟨Z2080,(R (R Z6730 u64 64) u70 70),Z2080,Z2080⟩,⟨Z3105,(R Z7482 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z930 u90 90),Z4741,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1444,Z5422,Z1444,Z1444⟩,⟨(R u45 Z2307 45),(R Z6876 u58 58),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3464,Z7655,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z175,Z3800,Z7804,Z175⟩,⟨(R u93 Z1083 93),(R Z4903 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1658,(R Z5677 u124 124),Z1658,Z1658⟩,⟨(R u113 Z2604 113),(R (R Z7025 u58 58) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4114 u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1183,(R Z5048 u124 124),Z1183,Z1183⟩,⟨Z1889,(R (R Z5866 u124 124) u126 126),Z1889,Z1889⟩,⟨(R Z2835 u120 120),Z7405,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4556,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1321 26),(R Z5311 u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2176 u58 58),Z6788,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z3235 u64 64),Z7527,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z980,Z4779,Z980,Z980⟩,⟨(R u93 (R Z1513 u77 77) 93),Z5466,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z6915 u58 58) u70 70),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3531,(R Z7676 u58 58),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R Z7681 u64 64),(R u1 Z9 1)⟩,⟨Z986,Z4785,Z986,Z986⟩,⟨Z1519,Z5472,Z1519,Z1519⟩,⟨(R u109 Z2356 109),(R Z6935 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z184,Z3828,(R Z7811 u64 64),Z184⟩,⟨Z1098,Z4930,Z1098,Z1098⟩,⟨Z1669,(R Z5691 u126 126),Z1669,Z1669⟩,⟨(R u113 Z2617 113),(R Z7031 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z363,Z4196,Z363,Z363⟩,⟨Z1188,(R Z5056 u126 126),Z1188,Z1188⟩,⟨(R Z1939 u102 102),Z6008,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2841 56),Z7412,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4578 u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1360,Z5318,Z1360,Z1360⟩,⟨Z2200,Z6796,Z2200,Z2200⟩,⟨Z3242,(R Z7538 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7729 u64 64),(R u65 Z31 65)⟩,⟨Z1003,Z4808,Z1003,Z1003⟩,⟨Z1582,(R Z5500 u124 124),Z1582,Z1582⟩,⟨(R Z2485 u80 80),(R Z6959 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R Z7829 u64 64),(R u65 Z239 65)⟩,⟨Z1114,Z4952,Z1114,Z1114⟩,⟨Z1773,Z5768,Z1773,Z1773⟩,⟨(R (R Z2680 u120 120) u124 124),Z7112,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z402 u70 70),Z4254,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u56 Z1208 56),Z5216,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2028,(R Z6486 u58 58),Z2028,Z2028⟩,⟨(R u113 Z2924 113),(R Z7443 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z782 16),Z4652,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1401,Z5357,Z1401,Z1401⟩,⟨(R u107 Z2230 107),Z6833,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3320,Z7584,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,(R Z7761 u58 58),(R u65 Z70 65)⟩,⟨Z1026,(R Z4846 u124 124),Z1026,Z1026⟩,⟨Z1608,(R Z5549 u126 126),Z1608,Z1608⟩,⟨(R u113 Z2517 113),(R Z6979 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3994,(R (R Z7848 u58 58) u64 64),Z328⟩,⟨(R Z1146 u70 70),Z4992,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1849,Z5797,Z1849,Z1849⟩,⟨(R u56 Z2749 56),(R Z7168 u58 58),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z509 u90 90),Z4352,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1235,(R Z5255 u124 124),Z1235,Z1235⟩,⟨(R u56 Z2059 56),(R (R Z6710 u58 58) u64 64),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u107 Z3041 107),Z7464,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4706,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1423,(R Z5400 u124 124),Z1423,Z1423⟩,⟨(R u43 Z2250 43),(R Z6862 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3375,(R Z7641 u58 58),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7786 u64 64),Z141⟩,⟨Z1042,Z4884,Z1042,Z1042⟩,⟨(R u16 Z1631 16),(R Z5586 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2554 113),(R Z7006 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z347,Z4064,Z347,Z347⟩,⟨Z1165,Z5024,Z1165,Z1165⟩,⟨Z1877,(R Z5845 u126 126),Z1877,Z1877⟩,⟨(R u56 Z2797 56),(R Z7282 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4416 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1293 93),Z5292,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2098 u102 102) u120 120),Z6742,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7487 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z936,(R Z4748 u124 124),Z936,Z936⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5429 u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2314 109),(R Z6882 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3495,(R Z7665 u58 58),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z7685 u58 58),(R u65 Z19 65)⟩,⟨Z991,Z4792,Z991,Z991⟩,⟨(R u26 Z1537 26),(R Z5478 u124 124),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6939 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z188,Z3854,(R Z7816 u64 64),Z188⟩,⟨Z1102,(R Z4935 u126 126),Z1102,Z1102⟩,⟨(R Z1676 u80 80),Z5697,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u56 Z2645 56),(R (R Z7035 u64 64) u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u16 Z367 16),Z4208,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1192,Z5198,Z1192,Z1192⟩,⟨(R u38 Z1962 38),(R (R Z6094 u58 58) u70 70),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u56 Z2847 56),Z7418,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),Z4585,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨Z1371,(R Z5324 u124 124),Z1371,Z1371⟩,⟨Z2204,(R Z6805 u64 64),Z2204,Z2204⟩,⟨Z3260,Z7552,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7736,(R u1 Z36 1)⟩,⟨Z1007,Z4814,Z1007,Z1007⟩,⟨Z1592,(R Z5507 u124 124),Z1592,Z1592⟩,⟨(R u49 Z2505 49),(R Z6963 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3879,Z7834,(R u38 Z263 38)⟩,⟨Z1122,Z4959,Z1122,Z1122⟩,⟨Z1781,Z5773,Z1781,Z1781⟩,⟨(R u49 Z2694 49),Z7133,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4302 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1214 56),Z5221,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2044,(R Z6561 u58 58),Z2044,Z2044⟩,⟨(R (R Z2993 u124 124) u126 126),Z7449,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z786 16),Z4670,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1408,Z5362,Z1408,Z1408⟩,⟨(R u107 Z2237 107),Z6841,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3328,(R Z7596 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R Z7765 u64 64),(R u1 Z89 1)⟩,⟨Z1030,Z4861,Z1030,Z1030⟩,⟨(R u93 Z1612 93),(R Z5557 u126 126),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2521 113),(R (R Z6990 u58 58) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z332,Z4016,(R (R Z7852 u58 58) u64 64),Z332⟩,⟨Z1150,(R Z4999 u124 124),Z1150,Z1150⟩,⟨Z1858,(R Z5804 u124 124),Z1858,Z1858⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7201 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4364 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1244,Z5270,Z1244,Z1244⟩,⟨(R u56 (R u38 Z2063 38) 56),(R Z6718 u70 70),(R u56 (R u38 Z2063 38) 56),(R u56 (R u38 Z2063 38) 56)⟩,⟨(R Z3047 u124 124),Z7471,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z883,(R Z4730 u126 126),Z883,Z883⟩,⟨(R u26 Z1427 26),(R Z5409 u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2270 107),(R Z6868 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3384,Z7647,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z160,Z3761,Z7791,Z160⟩,⟨Z1065,(R Z4892 u126 126),Z1065,Z1065⟩,⟨(R u16 Z1639 16),Z5667,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2558 113),(R (R Z7014 u58 58) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z351,Z4084,Z351,Z351⟩,⟨Z1176,Z5036,Z1176,Z1176⟩,⟨Z1881,(R Z5852 u126 126),Z1881,Z1881⟩,⟨Z2828,(R Z7289 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z589,Z4492,Z589,Z589⟩,⟨(R u26 Z1309 26),(R Z5300 u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2102,Z6758,Z2102,Z2102⟩,⟨(R (R Z3180 u58 58) u64 64),Z7506,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z958,Z4769,Z958,Z958⟩,⟨(R u93 Z1493 93),Z5447,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R Z6891 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3503,Z7669,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R Z7695 u58 58),(R u65 Z23 65)⟩,⟨Z995,(R Z4797 u126 126),Z995,Z995⟩,⟨(R u93 (R u78 Z1553 78) 93),Z5489,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6943 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z192,Z3861,(R Z7821 u58 58),Z192⟩,⟨Z1106,Z4940,Z1106,Z1106⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5705 u124 124) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2652,Z7068,Z2652,Z2652⟩⟩,⟨⟨(R u16 Z371 16),Z4232,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1196,(R Z5205 u124 124),Z1196,Z1196⟩,⟨(R u38 Z1969 38),Z6304,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u56 Z2856 56),Z7427,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z726 16),Z4596,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1387,Z5330,Z1387,Z1387⟩,⟨(R u43 Z2222 43),Z6819,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7562 u58 58),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7744,(R u1 Z41 1)⟩,⟨Z1017,(R Z4823 u124 124),Z1017,Z1017⟩,⟨(R u93 Z1600 93),Z5526,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u113 Z2509 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3883,(R Z7838 u58 58),Z309⟩,⟨Z1128,(R Z4964 u126 126),Z1128,Z1128⟩,⟨(R u107 Z1815 107),Z5778,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2714 113),(R Z7144 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u26 Z469 26),Z4330,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u56 Z1220 56),Z5230,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2049,(R Z6598 u64 64),Z2049,Z2049⟩,⟨(R (R Z2997 u90 90) u126 126),Z7453,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4684 u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1412,(R Z5379 u124 124),Z1412,Z1412⟩,⟨Z2242,Z6845,Z2242,Z2242⟩,⟨Z3351,Z7608,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R Z7774 u58 58),(R u65 Z117 65)⟩,⟨Z1034,(R Z4866 u126 126),Z1034,Z1034⟩,⟨Z1616,(R Z5570 u126 126),Z1616,Z1616⟩,⟨(R u49 Z2526 49),(R Z6997 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z336,(R Z4040 u124 124),Z336,Z336⟩,⟨Z1154,Z5014,Z1154,Z1154⟩,⟨Z1864,Z5810,Z1864,Z1864⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7246 u58 58),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4376,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1251 u120 120),(R Z5275 u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2067,(R Z6724 u70 70),Z2067,Z2067⟩,⟨(R Z3076 u58 58),(R Z7477 u58 58),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z921,Z4736,Z921,Z921⟩,⟨Z1431,(R Z5416 u124 124),Z1431,Z1431⟩,⟨(R u107 Z2277 107),(R Z6872 u58 58),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z165,Z3769,(R (R Z7796 u58 58) u64 64),Z165⟩,⟨(R u93 Z1076 93),Z4897,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1653,Z5673,Z1653,Z1653⟩,⟨(R u49 Z2588 49),(R (R Z7021 u64 64) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z355 16),Z4104,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1180,(R Z5044 u124 124),Z1180,Z1180⟩,⟨Z1886,(R (R Z5860 u124 124) u126 126),Z1886,Z1886⟩,⟨Z2832,Z7402,Z2832,Z2832⟩⟩,⟨⟨Z606,(R Z4506 u126 126),Z606,Z606⟩,⟨(R u26 Z1315 26),(R Z5305 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6784,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3211,Z7522,Z3211,Z3211⟩⟩,⟨⟨Z967,Z4775,Z967,Z967⟩,⟨(R u93 Z1503 93),(R Z5452 u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6899 u58 58) u70 70),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3521,Z7673,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3609,(R Z7721 u58 58),(R u65 Z27 65)⟩,⟨Z999,Z4803,Z999,Z999⟩,⟨Z1578,Z5494,Z1578,Z1578⟩,⟨(R Z2456 u64 64),(R Z6951 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R Z7825 u58 58),(R u1 Z200 1)⟩,⟨Z1110,Z4947,Z1110,Z1110⟩,⟨(R u38 Z1743 38),Z5756,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7076,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z389,(R Z4246 u126 126),Z389,Z389⟩,⟨Z1203,Z5210,Z1203,Z1203⟩,⟨Z2020,Z6386,Z2020,Z2020⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7432 u58 58),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4614 u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1391,(R Z5338 u126 126),Z1391,Z1391⟩,⟨(R u107 Z2226 107),Z6824,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7569,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,Z7754,(R u65 Z63 65)⟩,⟨Z1021,Z4840,Z1021,Z1021⟩,⟨Z1604,Z5544,Z1604,Z1604⟩,⟨(R u113 Z2513 113),(R Z6974 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z323,Z3974,Z7843,Z323⟩,⟨Z1139,Z4973,Z1139,Z1139⟩,⟨(R u107 Z1830 107),(R (R Z5786 u124 124) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2725 113),(R Z7161 u58 58),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4344,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1229,Z5249,Z1229,Z1229⟩,⟨(R u38 Z2053 38),(R Z6672 u64 64),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R u43 Z3005 43),Z7457,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4698 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1416 26),Z5384,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2246 43),Z6850,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3357,(R Z7629 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7782,(R u65 Z127 65)⟩,⟨Z1038,(R Z4873 u124 124),Z1038,Z1038⟩,⟨Z1625,(R Z5578 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R Z7002 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,⟨Z1160,(R Z5019 u126 126),Z1160,Z1160⟩,⟨Z1870,(R Z5840 u124 124),Z1870,Z1870⟩,⟨(R u56 Z2793 56),(R Z7256 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4400,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1257 26),Z5280,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2082,Z6733,Z2082,Z2082⟩,⟨(R u45 Z3108 45),Z7483,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z931 u90 90),Z4742,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1445,Z5424,Z1445,Z1445⟩,⟨(R u45 Z2309 45),(R Z6877 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3472,Z7656,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z176,Z3823,(R Z7807 u64 64),Z176⟩,⟨Z1091,Z4921,Z1091,Z1091⟩,⟨Z1660,(R Z5678 u126 126),Z1660,Z1660⟩,⟨(R u113 Z2605 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,(R Z4116 u126 126),Z359,Z359⟩,⟨Z1184,(R Z5049 u126 126),Z1184,Z1184⟩,⟨Z1890,(R Z5867 u124 124),Z1890,Z1890⟩,⟨(R Z2836 u120 120),Z7406,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4564,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1324 26),(R Z5312 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2177,Z6789,Z2177,Z2177⟩,⟨(R Z3236 u64 64),(R Z7529 u58 58),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z982,(R Z4781 u124 124),Z982,Z982⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5467,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 Z2332 45),(R (R Z6916 u64 64) u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3545,(R Z7677 u64 64),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3557,Z7682,(R u1 Z11 1)⟩,⟨Z988,Z4787,Z988,Z988⟩,⟨(R u26 Z1530 26),Z5474,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6936 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z185,Z3829,Z7812,Z185⟩,⟨Z1099,Z4931,Z1099,Z1099⟩,⟨(R Z1672 u80 80),Z5693,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2628,(R (R Z7032 u58 58) u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z364 16),Z4198,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1189,Z5193,Z1189,Z1189⟩,⟨(R u38 Z1955 38),(R Z6042 u70 70),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2843 56),Z7413,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R Z4580 u124 124),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1361,Z5320,Z1361,Z1361⟩,⟨Z2201,Z6800,Z2201,Z2201⟩,⟨Z3244,(R Z7544 u58 58),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7731 u64 64),(R u65 Z32 65)⟩,⟨Z1004,(R Z4810 u124 124),Z1004,Z1004⟩,⟨Z1589,(R Z5501 u126 126),Z1589,Z1589⟩,⟨(R Z2486 u80 80),(R Z6960 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3876,(R Z7831 u64 64),(R (R Z244 u70 70) u77 77)⟩,⟨Z1115,Z4954,Z1115,Z1115⟩,⟨(R Z1778 u102 102),Z5769,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2681,(R Z7116 u58 58),Z2681,Z2681⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4256,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u56 Z1210 56),Z5217,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2032,(R Z6490 u64 64),Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z7444,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z783 16),Z4656,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1403,Z5358,Z1403,Z1403⟩,⟨(R u107 Z2232 107),Z6835,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3322,Z7588,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,(R Z7762 u64 64),(R u65 Z71 65)⟩,⟨Z1027,(R Z4847 u126 126),Z1027,Z1027⟩,⟨(R u93 Z1609 93),Z5550,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2518 113),(R (R Z6980 u58 58) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z3996,(R Z7849 u58 58),Z329⟩,⟨(R Z1147 u70 70),Z4993,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1850,(R Z5799 u124 124),Z1850,Z1850⟩,⟨(R u56 (R u38 Z2750 38) 56),(R Z7170 u58 58),(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z512,(R Z4358 u124 124),Z512,Z512⟩,⟨Z1238,(R Z5256 u126 126),Z1238,Z1238⟩,⟨(R u38 Z2060 38),(R (R Z6712 u58 58) u64 64),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R u107 Z3042 107),(R Z7467 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4708,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1424 26),Z5403,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2251 43),Z6863,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3376,Z7643,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z156,Z3758,Z7787,Z156⟩,⟨Z1046,(R Z4887 u126 126),Z1046,Z1046⟩,⟨(R u16 Z1633 16),Z5663,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2555 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z348,Z4068,Z348,Z348⟩,⟨Z1166,(R Z5026 u124 124),Z1166,Z1166⟩,⟨Z1878,Z5846,Z1878,Z1878⟩,⟨Z2807,(R Z7286 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z577 16),Z4418,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1299 93),(R Z5295 u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2099 u102 102) u120 120),Z6743,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7488 u58 58) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z941,(R Z4749 u126 126),Z941,Z941⟩,⟨(R (R Z1463 u90 90) u124 124),Z5430,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6883 u58 58) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3498,(R Z7666 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7686 u64 64),(R u65 Z20 65)⟩,⟨Z992,Z4793,Z992,Z992⟩,⟨(R (R Z1543 u14 14) u29 29),(R Z5479 u126 126),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6940 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z189,Z3858,(R (R Z7817 u58 58) u64 64),Z189⟩,⟨Z1103,Z4936,Z1103,Z1103⟩,⟨(R Z1677 u80 80),(R Z5699 u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u56 Z2646 56),(R (R (R Z7036 u58 58) u64 64) u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u16 Z368 16),Z4214,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1193,Z5199,Z1193,Z1193⟩,⟨(R u38 Z1964 38),(R (R Z6098 u64 64) u70 70),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u56 Z2850 56),Z7419,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4586,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1383,(R Z5325 u126 126),Z1383,Z1383⟩,⟨(R u43 Z2212 43),Z6808,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3261,(R Z7556 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,Z7737,(R u1 Z38 1)⟩,⟨Z1008,Z4816,Z1008,Z1008⟩,⟨(R Z1594 u29 29),(R Z5508 u126 126),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u113 Z2506 113),(R Z6965 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3880,(R Z7835 u58 58),(R Z268 u14 14)⟩,⟨Z1123,Z4960,Z1123,Z1123⟩,⟨(R Z1782 u102 102),Z5774,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2708 113),(R Z7135 u58 58),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4304 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1216 56),Z5225,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2046,(R Z6562 u58 58),Z2046,Z2046⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7450,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z787 16),Z4672,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1409,Z5373,Z1409,Z1409⟩,⟨(R u107 Z2239 107),Z6842,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3335,Z7599,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z7766 u58 58),(R u1 Z91 1)⟩,⟨Z1031,Z4862,Z1031,Z1031⟩,⟨(R u93 Z1613 93),Z5566,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨Z2522,(R (R Z6991 u64 64) u70 70),Z2522,Z2522⟩⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,⟨Z1151,(R Z5000 u126 126),Z1151,Z1151⟩,⟨Z1859,(R Z5805 u126 126),Z1859,Z1859⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7226 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4366,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1248,Z5271,Z1248,Z1248⟩,⟨(R u38 Z2064 38),(R Z6719 u70 70),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R (R Z3073 u58 58) u64 64),Z7474,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4732 u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u26 Z1428 26),(R Z5410 u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2272 107),Z6869,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3388,Z7648,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z161,Z3762,(R Z7792 u58 58),Z161⟩,⟨(R Z1067 u29 29),Z4893,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u16 Z1642 16),(R Z5669 u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2575,(R (R Z7015 u64 64) u70 70),Z2575,Z2575⟩⟩,⟨⟨Z352,Z4088,Z352,Z352⟩,⟨Z1177,(R Z5039 u124 124),Z1177,Z1177⟩,⟨Z1882,(R Z5854 u124 124),Z1882,Z1882⟩,⟨Z2829,(R (R Z7292 u58 58) u64 64),Z2829,Z2829⟩⟩,⟨⟨Z593,Z4494,Z593,Z593⟩,⟨(R u26 Z1310 26),(R Z5301 u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6779,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3181 u58 58) u64 64),Z7507,(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨Z959,Z4770,Z959,Z959⟩,⟨(R u93 Z1494 93),Z5448,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R Z6893 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3505,Z7670,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,(R Z7696 u64 64),(R u65 Z24 65)⟩,⟨Z996,Z4798,Z996,Z996⟩,⟨(R u78 Z1559 78),(R Z5491 u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6945 u64 64) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z193,Z3862,(R Z7822 u64 64),Z193⟩,⟨Z1107,Z4942,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5707 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2664,Z7073,Z2664,Z2664⟩⟩,⟨⟨Z372,Z4234,Z372,Z372⟩,⟨Z1199,(R Z5206 u126 126),Z1199,Z1199⟩,⟨Z1996,Z6334,Z1996,Z1996⟩,⟨(R u56 Z2859 56),Z7428,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z727 16),Z4600,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1388,Z5334,Z1388,Z1388⟩,⟨(R u43 Z2223 43),Z6820,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7563 u64 64),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R Z7746 u58 58),(R u1 Z42 1)⟩,⟨Z1018,(R Z4824 u126 126),Z1018,Z1018⟩,⟨(R u93 Z1601 93),Z5527,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2510 113),(R Z6971 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z310,Z3884,(R Z7839 u64 64),Z310⟩,⟨Z1132,Z4965,Z1132,Z1132⟩,⟨(R u107 Z1819 107),(R Z5780 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2718 113),Z7154,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4331,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u56 Z1221 56),(R Z5232 u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u38 Z2050 38),(R Z6600 u64 64),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7454,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4686 u126 126),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1413,(R Z5380 u126 126),Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R Z6846 u58 58),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3352,(R Z7617 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R Z7775 u64 64),(R u65 Z118 65)⟩,⟨Z1035,Z4867,Z1035,Z1035⟩,⟨Z1617,Z5572,Z1617,Z1617⟩,⟨(R u49 Z2529 49),(R (R Z6999 u58 58) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,(R Z4042 u126 126),Z340,Z340⟩,⟨Z1155,Z5015,Z1155,Z1155⟩,⟨Z1866,(R (R Z5814 u124 124) u126 126),Z1866,Z1866⟩,⟨Z2787,(R Z7247 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),Z4384,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1252 u120 120),Z5276,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2068 56),(R Z6725 u70 70),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3077 u64 64),(R Z7478 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z922,Z4737,Z922,Z922⟩,⟨Z1432,Z5419,Z1432,Z1432⟩,⟨(R u45 Z2299 45),(R Z6873 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3439,Z7653,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z172,Z3773,Z7797,Z172⟩,⟨(R u93 Z1077 93),(R (R Z4901 u124 124) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1655,Z5674,Z1655,Z1655⟩,⟨(R u113 Z2602 113),(R Z7022 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z356,(R Z4110 u124 124),Z356,Z356⟩,⟨Z1181,(R Z5045 u126 126),Z1181,Z1181⟩,⟨Z1887,(R Z5861 u124 124),Z1887,Z1887⟩,⟨Z2833,Z7403,Z2833,Z2833⟩⟩,⟨⟨Z607,Z4512,Z607,Z607⟩,⟨(R u26 Z1318 26),Z5306,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6786,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3232 u64 64),Z7523,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z968,Z4777,Z968,Z968⟩,⟨(R u93 Z1507 93),Z5453,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,(R (R Z6900 u64 64) u70 70),Z2329,Z2329⟩,⟨Z3524,Z7674,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7722 u64 64),(R u65 Z28 65)⟩,⟨Z1000,Z4804,Z1000,Z1000⟩,⟨Z1579,(R Z5496 u124 124),Z1579,Z1579⟩,⟨Z2482,(R Z6954 u70 70),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R Z7826 u64 64),(R u1 Z206 1)⟩,⟨Z1111,(R Z4949 u124 124),Z1111,Z1111⟩,⟨(R u38 Z1744 38),(R Z5758 u124 124),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R Z2677 u120 120),Z7079,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z398,(R Z4248 u126 126),Z398,Z398⟩,⟨(R u56 Z1205 56),Z5212,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2021,(R Z6442 u58 58),Z2021,Z2021⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7433 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4616 u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1393,Z5339,Z1393,Z1393⟩,⟨(R u107 Z2227 107),Z6825,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7572,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7755,(R u65 Z64 65)⟩,⟨Z1022,Z4842,Z1022,Z1022⟩,⟨Z1605,Z5545,Z1605,Z1605⟩,⟨(R u113 Z2514 113),(R Z6975 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z324,Z3976,(R Z7844 u58 58),Z324⟩,⟨(R Z1142 u70 70),Z4974,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1833,(R Z5787 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2726 113),(R Z7162 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4346,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1230,Z5251,Z1230,Z1230⟩,⟨Z2054,(R Z6694 u58 58),Z2054,Z2054⟩,⟨(R u43 Z3009 43),(R Z7459 u58 58),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4700 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1417 26),Z5385,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2247 43),Z6851,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3359,(R Z7631 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7783,(R u65 Z128 65)⟩,⟨Z1039,(R Z4874 u126 126),Z1039,Z1039⟩,⟨Z1627,(R Z5579 u126 126),Z1627,Z1627⟩,⟨(R u113 Z2551 113),(R Z7003 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z4054,Z344,Z344⟩,⟨Z1161,Z5020,Z1161,Z1161⟩,⟨Z1874,(R Z5841 u126 126),Z1874,Z1874⟩,⟨(R u56 Z2794 56),(R Z7263 u58 58),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4404,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1258 26),(R Z5282 u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2084,Z6736,Z2084,Z2084⟩,⟨(R u45 Z3111 45),(R Z7484 u58 58),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z932,Z4744,Z932,Z932⟩,⟨Z1447,Z5425,Z1447,Z1447⟩,⟨(R u45 Z2311 45),Z6878,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3488,Z7657,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z177,Z3825,Z7808,Z177⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨Z1662,Z5679,Z1662,Z1662⟩,⟨(R u113 Z2613 113),(R Z7027 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z4118,Z360,Z360⟩,⟨Z1185,Z5050,Z1185,Z1185⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z5868 u126 126),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R Z2837 u120 120),Z7407,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z615,Z4566,Z615,Z615⟩,⟨(R (R u26 Z1329 26) u58 58),Z5313,(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R Z2178 u58 58),Z6790,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3238,(R Z7530 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z983,(R Z4782 u126 126),Z983,Z983⟩,⟨(R u93 (R Z1516 u77 77) 93),Z5468,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6932 u70 70),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3546,Z7678,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32871 ok32871)
