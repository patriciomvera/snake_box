import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s12241 : Store4 := (node (node (node (node (node (lf 57349) (lf 837769598330101906) (lf 15638241477) (lf 139650057355316)) (node (lf 9731940485) (lf 102816283967642) (lf 13577312605488510992464) (lf 828737103596027912)) (node (lf 12282159239) (lf 44535388872717) (lf 3244301) (lf 17180524592)) (node (lf 1324114369164140550) (lf 14564368585) (lf 3490145) (lf 1324114369164140550))) (node (node (lf 4630814725) (lf 7852171301) (lf 16040911047) (lf 1638472)) (node (lf 13892837519) (lf 34638576148511) (lf 7852433461) (lf 747674508118507532)) (node (lf 3959676955) (lf 1071978770998051014) (lf 3195173) (lf 3959676955)) (node (lf 127555698213028) (lf 2056395) (lf 3187075) (lf 127555698213028))) (node (node (lf 11208302727) (lf 34638307680295) (lf 16846266603) (lf 9371810767442782191646)) (node (lf 12013707411) (lf 117111747322053) (lf 8523833403) (lf 828743699055116308)) (node (lf 999887088878010510) (lf 1990867) (lf 3195187) (lf 999887088878010510)) (node (lf 15906201741) (lf 1843423) (lf 102264245534736) (lf 15906201741))) (node (node (lf 7379382255801213173892) (lf 35737953542169) (lf 16175194347) (lf 9002641686692668473352)) (node (lf 810731505810817156) (lf 44535120437257) (lf 1153061708850118878) (lf 10738073662)) (node (lf 1008911880453030032) (lf 974871) (lf 3490125) (lf 1008911880453030032)) (node (lf 167130062790672) (lf 942183) (lf 131951596797976) (lf 167130062790672)))) (node (node (node (lf 155659) (lf 1089973376620322962) (lf 15906676901) (lf 123157516910646)) (node (lf 1171471) (lf 1126002723126591642) (lf 141303419347177) (lf 1062924286098391048)) (node (lf 84628054252196339615170568) (lf 130306960629957) (lf 3178773) (lf 140749837041720)) (node (lf 15503646887) (lf 14564270233) (lf 3342691) (lf 15503646887))) (node (node (lf 10000375941) (lf 101716973740181) (lf 132506789404873) (lf 1687630)) (node (lf 26939175854089) (lf 1581121) (lf 134706416615604) (lf 76971183161356)) (node (lf 12550627475) (lf 62127843434573) (lf 3326245) (lf 12550627475)) (node (lf 163831125205002) (lf 6510321749) (lf 3441021) (lf 163831125205002))) (node (node (lf 7305658333200028598407) (lf 101717107957927) (lf 1941613) (lf 105565196386356)) (node (lf 1220629) (lf 1026932878649892996) (lf 16846315707) (lf 828743700665794580)) (node (lf 123705863954585) (lf 102762974726248130400632900) (lf 3522871) (lf 123705863954585)) (node (lf 15839084684) (lf 12986944728738600517712) (lf 1179664) (lf 15839084684))) (node (node (lf 9597722763) (lf 12953526455) (lf 17114734831) (lf 87970057535496)) (node (lf 954862087250813060) (lf 1044953874296258756) (lf 141304358772929) (lf 6789203550022498926628)) (node (lf 1315106070263537668) (lf 1777815) (lf 3375445) (lf 1315106070263537668)) (node (lf 63225610018867) (lf 1990885) (lf 105563317338136) (lf 63225610018867)))) (node (node (node (lf 1204357) (lf 3557187605) (lf 7047274535) (lf 112162668904506)) (node (lf 87420906365063) (lf 532533) (lf 140753663525096) (lf 882780299124572168)) (node (lf 101715631349909) (lf 1062970472097464460) (lf 3424537) (lf 130849266335806)) (node (lf 12416508069) (lf 614427) (lf 3244397) (lf 12416508069))) (node (node (lf 13221666949) (lf 134702322458773) (lf 16175145189) (lf 1966192)) (node (lf 44533509398537) (lf 1441187619047669808) (lf 17114783987) (lf 140746884104204)) (node (lf 10551960982613777399830) (lf 62127843434513) (lf 3162411) (lf 10551960982613777399830)) (node (lf 1400971) (lf 761933) (lf 3408255) (lf 1400971))) (node (node (lf 10268778631) (lf 1107986675685277862) (lf 15906726093) (lf 9371810780636921724982)) (node (lf 10182836929063844724740) (lf 5302198343) (lf 2089087) (lf 90170691289124)) (node (lf 106113677861009) (lf 8117540287063797563540) (lf 3244349) (lf 106113677861009)) (node (lf 16040419495) (lf 141302345474209) (lf 7084360451406527102992) (lf 16040419495))) (node (node (lf 13624500363) (lf 12416622745) (lf 17114718415) (lf 747672309095251976)) (node (lf 10268893331) (lf 1044953874296242312) (lf 141304291655872) (lf 882796790993633318)) (node (lf 12148056197) (lf 2023575) (lf 3539285) (lf 12148056197)) (node (lf 102816619602099) (lf 7315726437) (lf 112160789856286) (lf 102816619602099)))) (node (node (node (lf 1089541) (lf 7852204085) (lf 16577798375) (lf 109964048269376)) (node (lf 10671480971) (lf 69823350956091) (lf 16577880243) (lf 1098953083654373384)) (node (lf 7969822190145161576584) (lf 100949364644900102929432590) (lf 3473695) (lf 7969822190145161576584)) (node (lf 15637880997) (lf 1810635) (lf 3457393) (lf 15637880997))) (node (node (lf 2617368583) (lf 1098979476296204436) (lf 1925227) (lf 100066161770526)) (node (lf 79724123619464) (lf 140750441873568) (lf 16577781943) (lf 1098966279941685268)) (node (lf 88521357582479) (lf 53331750363153) (lf 3178801) (lf 88521357582479)) (node (lf 12550758539) (lf 794719) (lf 3539327) (lf 12550758539))) (node (node (lf 10268778629) (lf 1515577) (lf 1080994218402152652) (lf 122604673957896)) (node (lf 99516071190661) (lf 15503843527) (lf 115457101795695841518534718) (lf 107762877497392)) (node (lf 864779649745617040) (lf 680007) (lf 3547567) (lf 864779649745617040)) (node (lf 15973302438) (lf 1153045214564941984) (lf 116557896908816) (lf 15973302438))) (node (node (lf 1207006482449645572) (lf 4228341811) (lf 62129856946225) (lf 74772159791112)) (node (lf 10671546515) (lf 13893197963) (lf 3252619) (lf 134148203724848)) (node (lf 1368103) (lf 5973385241) (lf 3375457) (lf 1368103)) (node (lf 102816619585683) (lf 7852564517) (lf 102266661453876) (lf 102816619585683))))) (node (node (node (node (lf 90117) (lf 1089973376620331187) (lf 15638241445) (lf 102266795671606)) (node (lf 13758505101) (lf 137451504287914) (lf 13577312604388730732592) (lf 9002839845076273135624)) (node (lf 1253401) (lf 59928551661581) (lf 3293453) (lf 9002839868166017318962)) (node (lf 1499303) (lf 14564368537) (lf 3514795) (lf 1499303))) (node (node (lf 9463472261) (lf 7852171285) (lf 9076870068535266164902) (lf 116561923440716)) (node (lf 7600770206283894702214) (lf 69823216705591) (lf 134706483601589) (lf 76969975087116)) (node (lf 10671579283) (lf 999912930287337614) (lf 3227941) (lf 10671579283)) (node (lf 127554490237064) (lf 1663131) (lf 3219847) (lf 127554490237064))) (node (node (lf 13355786375) (lf 93696104730989123407855638) (lf 15906726091) (lf 100067638165556)) (node (lf 12013723795) (lf 125908377247941) (lf 17114816755) (lf 1098959680723877908)) (node (lf 999886538786652302) (lf 1728659) (lf 3359031) (lf 999886538786652302)) (node (lf 15906152589) (lf 1827023) (lf 109960827043856) (lf 15906152589))) (node (node (lf 1006739467) (lf 1405158271937331252) (lf 132507192058063) (lf 639585919246123016)) (node (lf 954846693886673028) (lf 57729796874249) (lf 1148555360443678942) (lf 127554087092286)) (node (lf 160532187619332) (lf 103367511432038938879508502) (lf 3359055) (lf 160532187619332)) (node (lf 167133284139057) (lf 942187) (lf 1245208) (lf 167133284139057)))) (node (node (node (lf 1161938600137375748) (lf 1482805) (lf 16443547845) (lf 1490998)) (node (lf 43432789811215) (lf 4362559541) (lf 132507124990184) (lf 1071931485487349768)) (node (lf 10330573028832560988168) (lf 130305886822541) (lf 3277077) (lf 1071964470836232254)) (node (lf 12282290311) (lf 761931) (lf 3178857) (lf 12282290311))) (node (node (lf 11074117765) (lf 134702591025331) (lf 16175145191) (lf 1736788)) (node (lf 26939175837705) (lf 4362592305) (lf 134706416484532) (lf 1062926485121646604)) (node (lf 12550627467) (lf 44535523155985) (lf 3162407) (lf 12550627467)) (node (lf 163834346553387) (lf 794717) (lf 3506557) (lf 163834346553387))) (node (node (lf 1122313) (lf 101717107957911) (lf 7584194637) (lf 7084387493895012302902)) (node (lf 46730922074131) (lf 1026937276696404100) (lf 16846250171) (lf 9002893894868871446548)) (node (lf 106113677910161) (lf 102762974726248130400632852) (lf 3178809) (lf 106113677910161)) (node (lf 129753781928076) (lf 1585320401457348696) (lf 139647641436176) (lf 129753781928076))) (node (node (lf 10403029131) (lf 12416639129) (lf 16175194319) (lf 87970057682952)) (node (lf 2080579607) (lf 972888033719779464) (lf 141303419248833) (lf 9002812838871671652388)) (node (lf 1482917) (lf 1728663) (lf 3391829) (lf 1482917)) (node (lf 11289668611578937106450) (lf 1990887) (lf 98966650126366) (lf 11289668611578937106450)))) (node (node (node (lf 1138823) (lf 7852171315) (lf 7449927719) (lf 123157785346106)) (node (lf 9731956871) (lf 173727132631092) (lf 7852679219) (lf 1044909887320621064)) (node (lf 101715631349897) (lf 1695823) (lf 3522841) (lf 134148203872318)) (node (lf 15637733541) (lf 1007643) (lf 3162479) (lf 15637733541))) (node (node (lf 13221798021) (lf 828761849185206420) (lf 15638241481) (lf 2080894)) (node (lf 10035389073414974177288) (lf 141300197695649) (lf 16577880247) (lf 1098955282677628940)) (node (lf 10551960982613777399822) (lf 44535388905489) (lf 3195179) (lf 10551960982613777399822)) (node (lf 1925291) (lf 15101305045) (lf 3441023) (lf 1925291))) (node (node (lf 110511187370119) (lf 1107986675685277846) (lf 16175177957) (lf 9371810782835944980538)) (node (lf 10182981059645083369476) (lf 13893181639) (lf 14093884496544902529118) (lf 90170691403812)) (node (lf 123705863905425) (lf 9003002018649834406036) (lf 3350935) (lf 123705863905425)) (node (lf 16040419471) (lf 141302345441441) (lf 8855247882485865283600) (lf 16040419471))) (node (node (lf 1155085) (lf 12953526425) (lf 9372026984762366017742) (lf 747672310303211528)) (node (lf 10671562903) (lf 5302231115) (lf 141303352131776) (lf 91264834322470)) (node (lf 12148056197) (lf 9076798002143725928598) (lf 3424599) (lf 12148056197)) (node (lf 133602945179827) (lf 7047258181) (lf 123155906297886) (lf 133602945179827)))) (node (node (node (lf 1409392645) (lf 31339638464533) (lf 15638257863) (lf 116561118134336)) (node (lf 13892706443) (lf 35738356211743) (lf 16846315699) (lf 140746615816200)) (node (lf 7969822190145161560200) (lf 100949364644899552838074382) (lf 3490079) (lf 7969822190145161560200)) (node (lf 15637717129) (lf 2056413) (lf 3482023) (lf 15637717129))) (node (node (lf 4765048839) (lf 1499191) (lf 7449976939) (lf 9371765731446508404766)) (node (lf 87970662170760) (lf 46734412161093) (lf 1144050111280365750) (lf 6567779561946705330196)) (node (lf 8191075032088930599054) (lf 62128917192721) (lf 3211569) (lf 8191075032088930599054)) (node (lf 15772115115) (lf 778319) (lf 83572547584016) (lf 15772115115))) (node (node (lf 13490004101) (lf 35737953558581) (lf 1957999) (lf 6789032397843495747592)) (node (lf 117108257235077) (lf 13893165191) (lf 9445881521099734106334) (lf 10738073648)) (node (lf 1008894837821472912) (lf 679959) (lf 3178821) (lf 1008894837821472912)) (node (lf 130853293572238) (lf 1153045214564909216) (lf 98966247473176) (lf 130853293572238))) (node (node (lf 1207006482650996740) (lf 4228341803) (lf 62129856913457) (lf 140746615554056)) (node (lf 12282159251) (lf 15772246155) (lf 3293443) (lf 17180377136)) (node (lf 161631833481222) (lf 6510288921) (lf 3408225) (lf 161631833481222)) (node (lf 133603213631667) (lf 6778560549) (lf 105565196386356) (lf 133603213631667))))) (node (node (node (node (lf 90119) (lf 1089971177462849682) (lf 16443613413) (lf 105565330604086)) (node (lf 13758472325) (lf 137451504287898) (lf 141303419363565) (lf 882780298319216648)) (node (lf 10330573011789929414664) (lf 100344827939109294114947084) (lf 3375377) (lf 882806686598283320)) (node (lf 1368199) (lf 15101272265) (lf 3539297) (lf 1368199))) (node (node (lf 10000343173) (lf 64324987297813) (lf 1908841) (lf 1671244)) (node (lf 1187857) (lf 69823216705567) (lf 134705544077493) (lf 140746883989516)) (node (lf 10671579275) (lf 1071978770998050958) (lf 3260709) (lf 10671579275)) (node (lf 127555698213000) (lf 2056347) (lf 3391869) (lf 127555698213000))) (node (node (lf 10134610055) (lf 93696104730989123407757334) (lf 15906726059) (lf 8855274923874838855732)) (node (lf 12013756563) (lf 117111747289221) (lf 17114816747) (lf 6789203541226405904404)) (node (lf 88521357598865) (lf 1744981) (lf 3424567) (lf 88521357598865)) (node (lf 11409850508) (lf 2089183) (lf 116557896908816) (lf 11409850508))) (node (node (lf 2885787659) (lf 12416639157) (lf 16175194343) (lf 6789068426640514777096)) (node (lf 954862087250813074) (lf 128106595147973) (lf 141304358904033) (lf 17181179966)) (node (lf 160535408967717) (lf 1777863) (lf 3457359) (lf 160535408967717)) (node (lf 1466419) (lf 1594336947366314084) (lf 98966247473176) (lf 1466419)))) (node (node (node (lf 1106053) (lf 3825639475) (lf 16443547813) (lf 139650191573046)) (node (lf 87420906365067) (lf 532539) (lf 140753663541484) (lf 1098953083654225928)) (node (lf 101715631349911) (lf 1062970472097464516) (lf 3375385) (lf 1098986069003108414)) (node (lf 15503646887) (lf 1007709) (lf 3211625) (lf 15503646887))) (node (node (lf 13221601413) (lf 134702322573477) (lf 15638257865) (lf 1835104)) (node (lf 44531361882121) (lf 35738356228145) (lf 134705476960436) (lf 1071933684510605324)) (node (lf 1302559) (lf 62128917192783) (lf 3211559) (lf 1302559)) (node (lf 163834346430474) (lf 6241820749) (lf 3359103) (lf 163834346430474))) (node (node (lf 40133852274697) (lf 135802102669491) (lf 13429734148749317144652) (lf 9371783759039157452854)) (node (lf 46730922074117) (lf 1026937276964839556) (lf 958573) (lf 1098959680724140052)) (node (lf 123705863954577) (lf 134704470204565) (lf 3211577) (lf 123705863954577)) (node (lf 15839035532) (lf 1585320401457348688) (lf 7084261372214724771856) (lf 15839035532))) (node (node (lf 11476770955) (lf 12953526453) (lf 17114718443) (lf 738665109840494600)) (node (lf 3691192343) (lf 1044945627757707400) (lf 141304291786976) (lf 9002839860469435924516)) (node (lf 1351813) (lf 2023623) (lf 3424597) (lf 1351813)) (node (lf 11289920815357227335731) (lf 1990891) (lf 102265185058846) (lf 11289920815357227335731)))) (node (node (node (lf 1204363) (lf 3825639461) (lf 6912794663) (lf 1523770)) (node (lf 10671497359) (lf 35738356244535) (lf 16577896691) (lf 1062924286098538504)) (node (lf 6789122479188201341064) (lf 100948774286038799349235726) (lf 3359007) (lf 17180524606)) (node (lf 15637880999) (lf 104576584825608356753915930) (lf 3285391) (lf 15637880999))) (node (node (lf 1105927) (lf 1098979476296319140) (lf 16175145161) (lf 6863008537417445982238)) (node (lf 10035389090457605734408) (lf 12953518240) (lf 17114783975) (lf 140746884251660)) (node (lf 10551960982613777367054) (lf 62128917192781) (lf 3244331) (lf 10551960982613777367054)) (node (lf 12550758539) (lf 15101305037) (lf 3473791) (lf 12550758539))) (node (node (lf 13490004103) (lf 1107986675685179542) (lf 16175177933) (lf 116561118134336)) (node (lf 99516071190675) (lf 15503794375) (lf 14093884496544902398014) (lf 91270203031590)) (node (lf 123708011454617) (lf 974937) (lf 3375425) (lf 123708011454617)) (node (lf 16040386703) (lf 1153045214564942040) (lf 98965710602256) (lf 16040386703))) (node (node (lf 1206973497100812292) (lf 864792845495992472) (lf 1974385) (lf 765686708812726280)) (node (lf 10268893319) (lf 13893214411) (lf 3187075) (lf 107756703432752)) (node (lf 15369412773) (lf 6510288981) (lf 3391835) (lf 15369412773)) (node (lf 102816485367955) (lf 7047258149) (lf 1294366) (lf 102816485367955)))) (node (node (node (lf 2483134469) (lf 64325255864357) (lf 15638257831) (lf 1572928)) (node (lf 10671480967) (lf 69823350956087) (lf 9224480056519836713138) (lf 87970325856268)) (node (lf 1269787) (lf 113813078204559) (lf 3522847) (lf 1269787)) (node (lf 15637880969) (lf 1810587) (lf 3252619) (lf 15637880969))) (node (node (lf 9597689991) (lf 34638441930803) (lf 7315742763) (lf 7084387480700872769566)) (node (lf 1204243) (lf 11953940561512800755716) (lf 1040507) (lf 6789140490831622602772)) (node (lf 999887088878043286) (lf 696403) (lf 3244337) (lf 999887088878043286)) (node (lf 11476967565) (lf 1040479) (lf 7084234350616960499728) (lf 11476967565))) (node (node (lf 10268844169) (lf 31339772813337) (lf 69826572574799) (lf 630578718783406088)) (node (lf 117110136316053) (lf 1035941177416278150) (lf 1153061709118619870) (lf 127554087092272)) (node (lf 1008911880453079192) (lf 974919) (lf 3342661) (lf 1008911880453079192)) (node (lf 15973302414) (lf 942181) (lf 102264782405656) (lf 15973302414))) (node (node (lf 9731940491) (lf 102816351084699) (lf 62129722695729) (lf 801715505831755784)) (node (lf 10671546503) (lf 1053955576194228362) (lf 3350935) (lf 1098986069003108400)) (node (lf 161635054829607) (lf 5973286937) (lf 3440993) (lf 161635054829607)) (node (lf 133602945163411) (lf 15906709733) (lf 123157382692916) (lf 133602945163411))))) (node (node (node (node (lf 155655) (lf 1089973376486105234) (lf 15906676933) (lf 112162400469046)) (node (lf 918813498284261508) (lf 137451504222362) (lf 141303419363561) (lf 74772159905800)) (node (lf 10330573028832560988180) (lf 130305886871749) (lf 3522833) (lf 101160438972472)) (node (lf 1892519) (lf 15101272217) (lf 3228003) (lf 1892519))) (node (node (lf 13221568645) (lf 101716973740197) (lf 13282160193960349040712) (lf 139651667968076)) (node (lf 26939175854093) (lf 69823216672799) (lf 134706416615636) (lf 828739301411323916)) (node (lf 12550660251) (lf 1071978770998018190) (lf 3309861) (lf 12550660251)) (node (lf 127555698196616) (lf 9224371956932425629850) (lf 3416479) (lf 127555698196616))) (node (node (lf 13355835527) (lf 93696104730988573316399126) (lf 15772246187) (lf 8855301945472603127860)) (node (lf 7748434236364146507923) (lf 1026937276964864197) (lf 17114816699) (lf 9002812830075578630164)) (node (lf 106113677910169) (lf 64327135043605) (lf 3506487) (lf 106113677910169)) (node (lf 15839084708) (lf 1826975) (lf 123154966773776) (lf 15839084708))) (node (node (lf 2885804043) (lf 101717107974297) (lf 140203907735759) (lf 666607517010395144)) (node (lf 954862087049461892) (lf 128107668906181) (lf 141304358904001) (lf 134151156957264)) (node (lf 160535408844804) (lf 2023641) (lf 3539279) (lf 160535408844804)) (node (lf 32439284441139) (lf 1892581) (lf 100065759117336) (lf 32439284441139)))) (node (node (node (lf 1138821) (lf 3557187621) (lf 15369543845) (lf 105565599039546)) (node (lf 9731956875) (lf 483381) (lf 140753663541480) (lf 140746615668744)) (node (lf 88520954912905) (lf 990904631520952460) (lf 3408153) (lf 140750642249790)) (node (lf 127005875298439) (lf 761883) (lf 3178861) (lf 127005875298439))) (node (node (lf 11074183301) (lf 134702322573461) (lf 132506789388489) (lf 139653010145376)) (node (lf 44533509398541) (lf 4362543153) (lf 8523800631) (lf 1098955282677481484)) (node (lf 10551960965571011592206) (lf 53331750412305) (lf 3309863) (lf 10551960965571011592206)) (node (lf 1532075) (lf 761941) (lf 3383707) (lf 1532075))) (node (node (lf 9731907719) (lf 828762948696850582) (lf 16175177963) (lf 105565330604086)) (node (lf 46732801155093) (lf 1630279) (lf 1711434936395595868) (lf 9003056024455457079316)) (node (lf 123708011454623) (lf 9003002018649834406084) (lf 3178813) (lf 123708011454623)) (node (lf 11476983951) (lf 1585320401457315920) (lf 6862999522521609830416) (lf 11476983951))) (node (node (lf 11476787339) (lf 106115288703129) (lf 17114718439) (lf 738665111048454152)) (node (lf 3691241495) (lf 1044953874296258696) (lf 141304291786944) (lf 1098968476817014820)) (node (lf 1876133) (lf 1630359) (lf 3490133) (lf 1876133)) (node (lf 11289920815357093109778) (lf 133056612319460) (lf 105563719991326) (lf 11289920815357093109778)))) (node (node (node (lf 80273610948740) (lf 3825639445) (lf 16040927463) (lf 139650460008506)) (node (lf 13892722831) (lf 35738356244511) (lf 16443662515) (lf 1071931485487497224)) (node (lf 7969822186296669536392) (lf 100949364644900102929465358) (lf 3408159) (lf 140750642348100)) (node (lf 15637733513) (lf 1810643) (lf 3375473) (lf 15637733513))) (node (node (lf 2617319431) (lf 1098977826827436180) (lf 1080992019110461640) (lf 7084369466302363254814)) (node (lf 720655664502898824) (lf 17181450424) (lf 17114783927) (lf 140747018469390)) (node (lf 88521357615247) (lf 62127843418129) (lf 3326251) (lf 88521357615247)) (node (lf 15772115115) (lf 14832804045) (lf 3506559) (lf 15772115115))) (node (node (lf 9731907717) (lf 1107986125593821334) (lf 15906676941) (lf 116007604191240)) (node (lf 117108257235091) (lf 13490512007) (lf 14093884496544365527102) (lf 10737926192)) (node (lf 123708011454609) (lf 729111) (lf 3506497) (lf 123708011454609)) (node (lf 11409866894) (lf 1013431976714764448) (lf 7527172381168909221904) (lf 11409866894))) (node (node (lf 1207006482650996746) (lf 1531963) (lf 62129856946257) (lf 828737101985349640)) (node (lf 12282175639) (lf 13758980235) (lf 3219847) (lf 5369217072)) (node (lf 15369281669) (lf 5973385289) (lf 3318163) (lf 15369281669)) (node (lf 133603213615283) (lf 7315693605) (lf 100067638165556) (lf 133603213615283)))) (node (node (node (lf 2483200005) (lf 3557072917) (lf 16577847527) (lf 139650862661696)) (node (lf 13892706439) (lf 69823350956063) (lf 2007157) (lf 1098966279404814348)) (node (lf 2080595979) (lf 131405532684431) (lf 3178789) (lf 2080595979)) (node (lf 101166211170440) (lf 1728715) (lf 3449251) (lf 101166211170440))) (node (node (lf 10134560903) (lf 34638441930791) (lf 7449960491) (lf 9371783745845017919518)) (node (lf 3422724115) (lf 11953940565911115702276) (lf 1007675) (lf 9002749779680795328532)) (node (lf 999887088878043278) (lf 1745107) (lf 3162419) (lf 999887088878043278)) (node (lf 15906201765) (lf 778271) (lf 86871082516496) (lf 15906201765))) (node (node (lf 13490135177) (lf 35737953558553) (lf 13503584177088541573222) (lf 630578719991365640)) (node (lf 117110136283269) (lf 57729796874309) (lf 1153061709118554334) (lf 107762877497406)) (node (lf 1008911880453079184) (lf 581655) (lf 3391821) (lf 1008911880453079184)) (node (lf 62126769446929) (lf 876647) (lf 105563317338136) (lf 62126769446929))) (node (node (lf 13758472331) (lf 138001260109995) (lf 62129722499121) (lf 828737102388068360)) (node (lf 12282224791) (lf 1679437) (lf 3547567) (lf 134148203872304)) (node (lf 161635054706694) (lf 15101272277) (lf 3473761) (lf 161635054706694)) (node (lf 133603213598867) (lf 16443580645) (lf 1474612) (lf 133603213598867))))))
set_option maxRecDepth 524288 in
private def p12241 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7e24b827b0456006c33786570cb2101400e816302ce17641fd83f50e361a44349824d00620d3417282ca803b101400d866f0032008400f801d0d22199c32f834d061100e61fc822102c90016339852b007202f410582290456199c34c80050cea089c06940058302006c3378679003e058c291859d0a0214842d1853b00ea197c0318663039a074c34386970556104c0f1817f08f6001434983fd00f101d60e080d080c7018c0538074807314c4295823b049205ec1ef8413000a00e434b8663035a074c33a40bd8ce602f4100827701a605a60d7867481a714c429581ab03520f7c002817e817b19e400d866f002202f406280c10cce007c149820307d2126c24b869907f208940b485250b2a142c068801b0cde089400f86570cb2034c1a283470d220c1c166429384ee006c3378667003e1a1c2ec82ab02c6148c2ce8551052501e600d866f003e0704343865f055601e40f182ff08ea1162124c23b049205f4339427b8456092c061820483230e041b940e7869a039a032c01b041e19ba01ac0310e5d006e33c801b0cea00d40c881930d021a4c157868704f6019429884f50a72078c0f0847b08fa1a5c34a81c30cbe029c181c1d50cc507b60958129002d00d633c83f3003619d433981ed03321a4c20883dd060613d429c867903c611f401a43dd803619d421e80358d2a070c32f8687003619d401a867904f60aac3a341ed83da1a0400d86730cea1a1c11f817d0a5a13dc299827b00c90c0e295853102fe0afe00281ac83db1a0433981ed0ce6006c33a82bf000a05ec29684f70a66089c03242bf8d0e006c33a83df035a14c427a854b0d0200d433c82ad04c5089e13d868683db08fc34340b982520a1200dc67900361a0415781bf0172074c0e7871f0ce61a1c0f18753061502e633c801b0d020abc0de865f02d606fc01a86630172029c0f0853909ea14ac0f686730326074438f848b0ba507b61858686803719e40c881990ce61a4c208801b037a197c0e986870cc60aac01c80a702fe02fe29585a10a72078200dc01b017d060622280d1899a1a5200dc01b044e034205fc1990d2e006c0df8695091602fc068c67d04f21a1a05fc1990d2619e423d8277051a00d43238269099a080c24b86988037006c33e8227017e066434986790d2e11ec01a81bf035e122c32240bf803619f411381d30cc600d433c81bd035e197c05c80a70b9d006e0c8867303321a4c208801b09ea14ac1f2401b817e08ec0cc8693006a19e40df81bd02d61a5432f847d00360afc33340bf817e066434981910ce6104401a867903da1d2c0f583dd07c6124c33380070d3200bc0c0852b037e06f427a86950cbe163c23e8302817f064433981990d2610442a084f70a5a0f9200dc54f0a1202fc00d80d10526040c154827487cb0f940be430b847e05f40bd841300721a5c0e9866286130c2c166430786120c1c1d344398216108627f8512808f011c1b943f18b4614ea01ac28f006907a62d0852a806b00d433e81e9041a1a020f4c0350cfa07a40df867903321a4c34a847d032219cc20883f102fa14ac27a853903c60fce155868687e3064433983e584821a1a15fc5390e8107a60cc8693032219cc20880350cfa19d43a781e9057e1a541f88420857f064433981990d26104433a80650a6613dc296817f000214d427c85870a6213d401a867d0e9e07a40b6816f0416084410986670d320afc348834d09590afe2ad820b07e60f9421c843f0d2e110c27e82bf068a19ac08880e889fb0bfc22c4443890a1a6a210c74d087a14dc1f284fd0b110c0e22682ff06061cbc348431f808e0c7c21082dc806b1d4433380c1005e082c3ab86750eb2110c340819103321d3c339869304760194208871b0a66132427b852d02fe00d400b812b050d1d060f182a90cd6044413a44438ea2199c10584430e36125c3a044438eb205bc10581fb043212a434c444188b2110422183a68eb31d5c3a886670182082c10382010d3208ec3a782190d011d3e3a786748eaf1d4433380c1005e082c0d7820704021a6410c868104d603823aac1e30ea714ac2d08538831f0fbc00b818f07de005c25c810104a91d46105816f04461a6424b84a88e9f06440cc86730d2610440be852d09ee14cc032c0650356197c21e81c30d291d3621e81aa80cb01940d4474b817e07aa3a3c065052606a43a3854e881f00cc20782c88e9300cc20782ca8e8f1684298474586d20952281c5770a05081e24b82068e871674291474184321a6239fc3b306fe0f5a39ec03902fd1cee2d785148bb319bc10f86668bab175425085d88e7306940cf8403086d1cde03883a68e6b125c1ff84a68e670f041e984db07420c82191c3c1067e0dfc1b942e787820c8a172c2e705ca0dca398c4cb09920fba178c72302860496092801685db0bc41b282ec8e5f0d3420582cc8e5b15ec395c5a70ad50c8e17a83228e5306bc1434727898e137a392c3c1076a0f521d2c5150b5e1432141c4d50237146c2c185b6822b046c1b4811485030a0c1d282808e4703e409181428c9f0ffc21b45e9824e04f2084c0ed019e04222f3c29b0e4117961dc837507520f2a130c5e504c2193c12e86488bcb17a42f3825b0bc90986130825f0c851c8607781308e3f1a5c34a84790cf10f261bd83c88e3b09ec0d5471b8182081238cc029010d) (ReplayFast.packedGroup 6 0x14fe21a82ee8a7b0b4c190453b87460c42165c2cb080e0c4229cc099013a005a29bc2f50a0114d602e81148a670d941b781168a6312bc26a452d84661cd411c452b854204840984525872204ba1aec4bd08ba134c1ae8318808301040d0452389361c6a1efc3df099d14861d780cf09420d2a28fc1890972108a28ec4b708d913e609084f8807b00f403043638b6603b41b1451b855a146228ac30d005a0b2a289c43305990f860dc8286878f1cec0f082fb85f60f821d3c37f078d09fe13f83a68a23049c0a1450f804a0182285c3ff0c9e0fac2534507854e141c0d4450985a20c521ddc1010775141e2db80a702691406235832483c7078c1e544ff81f2005a26ac4bd09a913f6025810489f7102c16444ad85ea0c82255c4ad07d212aa27cc4c105420a0a27bc18304a913d6085823d0afa0ee2271c425034d138601882c889bf02541a444dd8306093a26dc401058d0f3e012802706a10f1e1d983d4877703ec00b42f1878e0bc20b2c3a902c904261bc8108803b0fec00e4133877e04ca1dcc3b9079d0c561dd831486970cf41a543cd87720f3226ac3bd09a904be1df812e826b0efc09a44d7877a135a269c3bd09a513661de84d886370eec18d431987760c6218bc3bb062d13362d1852086c7167c1b143958b4e0e5224ec5a70abd124e2a9855c872b15d41ca43638ae60d8a098c0ef077e04c2112c381076e089223ec3bf0bcd0c2e0ab830a88f70f1439343db86821272063c343018d0f661e083d887af0f041eb4351867e0d421e1c3c107b50c961e1832486430f0c190432787860c9a236c3c509c5117e1e284da88870f1426f4141878e050209dc3c7027504f61e3813c827f0f1c09f443f878a137221ec3c509c110e61e3872282870f1c0a143c986f60ee4085823f07910fe617a831087e710e42c2425381fe094a131c3c104c50fc62c1856087bf0f7c2d54091878a131c26e408d811a024400b43cb87720f2a1aac4c1077a0a8c25784d481a7034c1ab835505050f961e0814d07b10f8e039830487ab0f041ea4075877e01d2005c00b0aee13ea0c0c3bf03010f861df82a70e41001e1e2800687bf160c2b743dd8ab2141a1d2c5af0ac5019e1e0814900cd089619f822480130cfc00443538b3616621a7c5430b5e0d362aa82b084f70cfc13d4283877a0a0a1a4c3c701fe049c0a1434786de0db4129434588d213ca149c3b9075612f41494251878213a4003424f849e0dc41284283850604c203ac13100ea0ac2185c3c109d60f62184c33d05760d22183c46d060712c425a83ee85f70e4c0d442e587820e141ea42bf8b6a0ab62cd856482370efc153811a852713540f183ca84f703741a942798e620a1414381fb0329046e25e811b0e41058604a816081cf0cfc0734181830203ac2c2813104ef156428e4263876a0f5a124c2430483167c2a2423f8afa08f62cf85108237046c0d4423b878e019a114c3c5098e138a113c33f06a50896160834e843b0cfc1a7421b8b061602105c3a5020d081e1e2846909c1080e236846f07dd07be12e824281a70ef41e585790b5e14542d680d282c70de419e816283d715642a441e38af207862d785ac83570ef4257829d09a906a61de84af054e13520cac1bb07dd06061bd83ca82fb0b4c177417b8b4e16920b4c59f0ad9059619e837506961cb42f241638696041c2b585a70a1d034e098836109a9029e2c1851a80eb14542d7855480cf03cc2f4406585f60e9a00fc3c10e7d0076010816680130edc1608350800f131c25b84dc800b007c33c8687000a19f403280070ce601d4349801d0a3e14842d085a30a6214fc29d806703de00240d4867503a21a5c23d82ab03c5019e032867900ea1a4c00e85230b3a164429085a30a76147c2d085930a7e14c40038673003e1a1c002867d07c60f840d5867503a21a5c23d845f03c60a743a5866700ca001c3398067014a007c33c801b0cde06ac33a81cf0cc6029c32f802900da021c0e082ff0d2a0fdc226407580ca001c3398075032a1a0203ac6870cf20aac03280050cfa08f400e85210b46153413140678cf21a1c1558066800f001433e86870482007c00e851f0b4214ac29f817b000e07aa033c06500ce14f42ce85230039019e0f0867880cb0014032867c803f1a1c00282790cf90016343801f0ce6060428f85a10a6214ac0028681047e0c2c0be817b0cea0f7c15f401f8d0e00143408679055a019c0b1801b0cde007c33a81cf03a2198c03a865f03821a5438f83f703c6034c0b2407582d219e200fc1810a3e1684298807503aa007a03ac0750d2d05a6053818103c2034e1f8852080cf05a413b82030302147c2d0853101a606a433980670605080e13b8697087e06ac29a859d0a4606060028681003619bc10a801c82c70014340801b0cde086c10e866703021a6201cc40b0951007600d866f02ca00e40b183f70d32007434a41ad86ca0d9c3994181818208bc10340e787660d4a068c3f702cd02f61158079892e0812031c41907dd006616b8016800b001400c8679000a074434b868700c611ec0ca8692803f198c033801e803319d400c851f0b4214c400f80670cc6075434b868700eb10fc38e406380320aac29083f103c5007e11381a8800b00142d0851f0033006c33780390d3208ac00f869507ee05940b385d90032008406080e70d21)) (q (ReplayFast.packedGroup 6 0x7b431d40b780fa02da27dc35109f6089a063c0d5018d190e0d781d68a1b03bc14d8134880f0a7c2864405880e101410e46418052038a2b3c56704ee04ba291c16b0a4506c603e81c480af12dc297805703610a8615081808c7f10fc05b41818756060231ec265096d0c3e0b581af034212240e340c78252031a165c2cb061d045602c80d9022901d614d80ef00e918ee1f080168bf3134414f84f10dc9119e1c3826288bf10f404341ad835a119c1cc839b06420db422f44b7830612dc12a45a7852218022a4c3b50b4e12b2161c2c307bd058e07581628a370a342fc403986a200e41134517851a0a442fc444d835e15a2223c2a70899064607a819087c7017c2a442fd81160bcc17e43bf879e045a1cac407058d0d6e07b826b022d0c560e381c508920f8a17ec1350a360c5214bc44705f906a604582f307620efc0908297097e04cc0d4851706b60e5218ac32b06290fc619982f307e118e6272846881cf0dfc073417d82ea071a074c2d3070a03a40be4635830609940cf420789ca081a1acc46b091506b6272846707b206b41ea41a9877e0bcc045832b035204bc1ac83950a2d183621a848a8a5f060c04041f183e21482005c00b0a5d106e20d84368bd30bec15382428adb15b411a459f808201540d342d786fe039c27d859e83230b5c0c845e7834e067c20e864e8bcb05ac0e64445888a11622ecc18303ad0f1624b83c48ba70fa41f6845885df0b5c1774131854e04c22e7c1af03b116be04f8016808301040d3444f889e0fba2d2c3670e8916561d7816b00830104030440d82d615da15dc2bb0e2d0f1620684a883730f142638737050d063e0dd81b9031d13de1b3836909ed143614d82970c990d162ca83450c7d05f61c2817c83530bcc045812f0a360c52098c0ed020e04c4286839303c206a22acc38505a60ba417780270ab106c60c183bb0362075a040c26502d6067a03ec07d0102005a063c1f501e2031a024c0f500910d1614b85a4812302441a282288b5b11ac29e45ab81ee017413581188b5312dc07b826b09ed0a6611c8233092e08220a0c4b70962081209fc141027e0da41ce83d6852b0a6414a860c8b4f0d941eb45a5852a0a6431d41638942058a283c0ef0a0d0ebe13683ae8b270a742c945a3897a06aa2cfc37f0b3d0be6193832505b60be2194c4e7056d064619f819085db0ca417643df86fe0ecc10e43af82d6069a1a5c3af07be0d2a2d0c1af038e08b4140459f87660d422cec1af02ea07121c6c38d07260602253c239080a08cc24b84a6809f013c294446188ca11841f74247895e091a2c4c5890c811136152864a887710ec226459b82d6071227cc4af09f116661d580d28b2b0a7c14e82990c69164e15382a30c7900de01b84128b130a843294413882605fa2c3c45107dd160e03480a28b0311240e3457784ca150a123c0ef054e0bec12345758aea1b1410f86e88aeb084410786bc8ae7052c2b9457182a20ad2231c46305b20c822b6c239018208222b5c5ff0c2a079c30544bb883212ea05dc0570175152621a817c89a701b404343cb87560f2a019c02f00660d4223dc54907950c16238847a85db0bcc22e830505da134a205c37f0766038424b871b081500c610e8031044d102e254840b06a10386113821d018200c601880e08ad30e6c1ce82868abf06bc04181c88a4706bc0e342f985f2005a221c4bb08320bba004c381001110f6014802d06a1023607c808c824b0a1c291828081fb06140eb408d811a03e40a0813f01fa0492181c303087910fe0478093002d0f2602b804f002d042608483a984da17fa183c43f060e110a1bac33907910a4e1bd83ca847f1c0405586b482d300441024109821218aa091c4af05250426084827302d208fa07cc12301f204f211fc2730bc609a430583a906ea096411f41658942059211fc0ed047d124e25782428213042431642bd89260af229fc1af0391082e011808682c7033c0b1410984b209a4136827304160422290c1af050113fe1c2853e89370a0412ec1290409082e2ff814f02d218ac12e85e282d318ac06785e28213082c139826d04d2178c08484e909d605a2210c49b04090b8e07e84fe82d312ac31585ff0c1618cc3188379019e12bc2508521097a0ebc361856902d207842d484d308f2133a084c26904da09cc10585e304b218ac2ff860b094218ac2ff80cf06f215942b186250c42157c2b88421021215b425582bb05c615aa2b9c095027d15be25086428adb12ac366456b8d96136c3674565876a0f622b1c3850785082e139826d01c9058e1d78162826303bc1058130879301341e44561871a0f2a2afc3ad0695106e20d841906e508fe083823f079509761d784a104ba058c07586388abb06bc0e2454783d616e2074c54705d10396074801101c9097607684a104b9156e03780168ab3015400b455388d6123a2a8c4eb0a89097612e81628a9f0e641ea454d84da0ada2a5c1f707dd15261e385788a8f009c166454584d20ada234c46908f513061b2832085f7151c12080a70b660bea069c121054a13040694543830606822a0c04b033d14a60c2819e8a4b022c29283168a2706ec1434493892614a2164c40705910b7616e837289f303bc27c450985d6144c17743f181161422176c3f10b6d0b9e16d809f05cd00d602f8435070e14fc17680350a65) (q (ReplayFast.packedGroup 6 0x256242817d08c1023604a808c83a307442c0848083c70e0c19140bb8996144a046c0bb011905760f18354811f0574372405780ae14bc047863c85a3136c1ca8490855b0b441f882fd055a0d842da84d48647043c1c942f7868a0bda021c6b10e2a02bc37d403f80c200fc0218322872313e42fa42a58c66185415285f481571acc34c80ab0dfd0d8e05580b10d51058e2e685c50b7a058c2e842f785ee162432842f7888e164c31b40b7830a02da03fc2f700fe135a184c0af0ced0a8e057866083d30ef425783630b4505fe23c803681a30e7429d40a3881e0edc3a4407b84ae12cc2304077883e0dca023c3e1034d000e03b800300f501160518047008a028a01bc755006d00061fb83910b1e16440f4874308260004068416787ea1044184858b0b1a07a4266817f0002059a14ac2a3052a185c14e86028547183c30f82a30c0912961cc836507a91176318845d0c510f860118040844f0e0c113430783da005c39883e0844f0c1c113446782de150a0cac7310329094e25981fb04a5063625c818c878b05ac0d1402f84d600ba1cbc16b07f50a9e0a48466832b06541434245854e0912116c22d0789050e1cb8142863707c418d436b84e20daa19cc26d0b2901b61d9837f039a071c036845e860f125c28a41f58a4206bc0fa84d303b908ae07b8338837711bc27283ef06e206ec08b822b05010b0e25282c2858b087421b40df81be0b12109c213060d0976140825d050d13de101851c89cb080c11444e1867e101422044d7876a14920c7c1af018e09c40c743e388d612b21c4c38907c5036606c81730465134e049843f00fa05cc2ae447788aa157a1bec3b506f9114e093872881e70284079440d89ca1c921fcc4570b0d0dde06c847684cb0ed41fc41f388a610c424841538306099420684dd085610c40f983ef0366123a06ac455091501760c3848e809f05ac138815306ee0174027811501aa01f431f442f82aa0ad2200c4a7038d046626981c681eb03d408c43a388a610bc248435b801a135a0d8c02901c5063e0b5804f036103ee1d083a30e5100960128350811f03ec04783c882e303fc200402f830613dc26e805d03f2063c017835a80b309c40b88059033d0f9623785230a42115c228854a848f020c2ce85870a7d05362838247011205e40eb413b829a0f941ce83c306d204ea26cc46b09b111160e681c5080a1112118c40f0461131628d85fa896f12dc2ef448f88c20762214c1f501710eb62328429091d0af61d682bc882f123420b8490896b07f412b446f88de12d4114442185021084143428b8516185223bc27108ed039e1ef84e101cd0ede1db83f889830e841cd84c107ad0c0e25282268427130c26282030605044608882128a33176c14785dc822304441074165819e059225bc0cf0c350a8609082a0880309a425b43ff8bfe131c18c421d88020ffc10e4515870600e2213c16f038a071c22b808686fb0bd428a83f886ef054c29a433984ce045a05fc0bf006d0c261fa8411084d009601280e2857b0ddc184421985c21462109c2130431018e259806281c7030407140218db61b6436e86d10d3a0c0416f8020852f0df419c402180420af2024c051009101c6038829680af099402b435f801a167a077c0ef06bd06e609581b8888f0a7c22343fb8342044c0d1418d831a095215ec3fb057a0072162c3b70589151e0b58271033d14f6137857086a305ac2964315870e0562179c2f3062908c610e823106a1138e276854c86371484226831b06a1113e02584e286bb13a415b433186620d7218bc0830b35081e1b382068443053400f4219862e088410c831685f7114c22741e7854612bc0f3835483df028429b41e78a8e079a0d6c4e50359079e07681e703dd091607782fb04890d3614e83c704be0d3209dc09502750d7622e835d011604ca18dc497063501a603487188a73054c10842c9804e0b2228cc301015a175a288c0dd01cd0d7613b85b90a320ab4045835c89b30e142a7853c84ff052c15a427d84fa09fa26bc013010d03ce079851088ef016408b443b89da0ada03cc281050e04a403c43cd835e0ee20c0c12103010ee609384c7050d01ae0358086874b19542508648873f0e1c0a985aa84130044104422184421ba2109c213062d08ee0f683e0828b051411d436b80b203640b885ac868705ac25385228623051c15a414386d60d0c1cf8143061a0c44016853887270f3c27d421f80fe021400b416181fe04f40b0814284230e1c1e1420f8422087c110820f0d8d08461c9821104461baa1c9c6bb04261afa1c8c47708750e2e24a8499046d0d7e25785e8863708bc38d4319851e185213dc38304f50c5e18b86eb042a1c0a18bc20d041e1bb2122c4af04890afe2758564826b0cbc18c857909ae0c5a099c13502660d7c1b0839107260c6c15f84d886330e9439d8318862f0f341dc838b062d101e1d583cc868b101c1a2431786ae0c5a26bc38f07990c5e0458567062d11ee1a1834104090e3625e84d685070dec07582a7095e11ec1c6838f0505166e0d7859a8c8f022c283418f830610fc0cf824f034a075c0fd8403031d16be1b482568b5b14b40d3452588aa0c42024c18500910b16162835089eb0bd42d643398672013427a402f805e067a04dc09b0b5d0c66045852506be0c62322c2f50a79045613881148c77) (ReplayFast.packedGroup 6 0x18a40ba82f2806300e401882b6808b00240ab823a8063002401c80310083055c15a40318bfe13b4018831907fe02f400487290a4204a40fd84f70172190c0c580b7002d00c62ff8031063100fe0048151047500c627683ff006206bc03c4031801200e415a815109da0ffc05e81250e5206bc237839d0252097401883c907d20e0439c8437030a09cc0da40258aea085410b820d0d7500560c1848e801f06bc29081e50299002600a8025074e01140b58015007e009427580df001e0b0c275816b07660dfc19f83c100720ad40aa8009008e0104162841b031204040308080808f0894160822f049e0d1c175819705d1002619f82390012179c02080610202106a022c039002a00fc01283b306fe137415a815501c208b424b8543043a12a2012c015007e01140b5803909ba0ad42bb863502aa0092022c03f002a154401f8545008e18ac00a84e9095608ec0aa80e50c6612f40228518808f00fc0f8803f04a6005401c82b502aa13ac12880e5095618ac31984bd0bc601162ff83790942033c36186cd069611fc318403f80720adc00a8039007e053c15a403f802a13a40bb803f0c29003e1d9837f00d6003c0dc403f802a0144022803f09d6153201fc16b0072016c023837f0766037c19c82c50832107401f819e808f05ac01c80bb075e0d7c023850f094e179205dc16b06a2142c06086410b35016e0b5838500b6037c035822505820c6a035c3b3078201b4035844480b705ac01c80bb075e016c0d7852101c6100205dc03906a214840d8859a808b0054022807789d6094a022c23b00a200541e08039008a094c07d81af0a4204ac1e983d108f6102c03b80bb02de05b40618087039211042e9849a81871d2418681c3059502ee02381c480ef0f0403b816f046d01de21b83eb08f60814061841a808b005411d814f00a200e41ae83c1070a1484095847b008a0154069816f02da02ec00b818705aa030c03b85ce81a704ac0d781a1034e071c0e281870416115c06940458a42102c09581af085a10cc02281c7038a034c09a808681a7114404280d308e602ec0c285ce808b10b4290847b025606bc1c283c102da066c0c980eb0a12173c0eb82d3008903ae219842d0a4211ec09581af070a0f040b681930b9e075c02280d385ce02ea022c473008a0fb425d405580aa0bba05dc12b01671cc40f68017050a07fc0ca4051807210bc00a402b80a203d200ac02b0166054c00a402b8c5a02ec01580eb075618cc30a860b0bc605f40ae40bb805603ac01c82b5028e09a2015c015016600e42a68521061e148c0fb818705f500563168141002a034c01580b2802b03ac06980b30072005418883ab02d2185200ac127002a06bc22980bb08421324008842700ba0fba069c0d301fe0592069c0eb01fe034c30a40ff81fe02cc01c810384a606bc290818303f6173c247848708cd03fe075862d04d202cc07585c901f6182c31985f5097a0f1c28385790112140407f40eb84da02ce05984e302b502ce08181710c5a182c01c80eb0206056c11d81470b9209bc30a84bf0b0a0f742be823d0af605ec1d5816b0bc605f407686310676041424f84cf0892112c0e385e50c4a01cc0598299043e032427e8528816710e404481cf0a8202ca082c57f06a615f411e816b007208e411a856d0192130c24c810508da012c22d83af033e10940e840c18472030411a415b81d6050630a828f0bfd040e0db803909da040c0ad82b8820706dc2768545020606dc27680eb0072185415c81f9028205ca0dbc1b702b608ea0dbc0eb0b52172431681418bea18c419d84070af21cec305852b0c2903ae12981af01d60ee427640eb84a613b431684c70e5204a40dd8039056a056c29080eb0b3606dc1a183e50e3103ae0a0822908b611c4075427382de05b4183426d89ce094e01c82b683f309b40a385ba831b00e41ae40ff880e0cbc314402b8692027404c803901fe0634129852103f200aa137c40707960cec1bd85e0805706bc17d80170a7e00ac0e3426d8b8216fc2e385990b9509a631686150bea1664319423b80720ad2109c4c703da0a1a0ddc4c70179034e1d5828f0c02034c2f5412f8ad604bc31940398072185414783a882fb0dec31641738be6182427c862e81bf05cc007837f0766037c0dc41778c660e443054169851e17dc2ed860106f605720b2c613051e17f209ac5d302d104be2fa80ef0c1504ae0958015802a05f2092c62b0c5a17fc0b285e2821318c419a862481d717242fa81350c5102f6009800f047502e6049843f016f01f40bb855c807300e4084827304da09a405e4039816e049c139826d04d2042412c85e30c1618b407681af08a615cc2b481250992172401c82970702188205bc27304d202dc31985f50bc6182c141862c816f17d431684c704e609b4134810904b2178c1bd80eb035e1ca405c856904ba0474094803107560f2c1f48381052615e4109862100961cec1598375025e172404480b70c8502f62058520817306bc3948281025202f2018c0e1017200c20dcc45f088901ae03584e0836f09bc06e8383067e148415b844d0a7a07dc13d830309da168411681bb08de06e41fc820b036d0a4e1bd80eb07e60a4a0dbc1c5039a06dc22c423787fa071a024c09f05b6012208cc119039906d615981a682fb06d4210414b82d608da046c14b0119)))) (q (q (ReplayFast.packedGroup 6 0x5ac0c18025004d00862fa86150242046c305401d806e019c00ac01500370a442ff40158bc6006c25e8037002a17d4305825f01de046c122850703ca04740bc8089003a0a240ed84c90129005600a8521035e07dc04a81dc802b0054110837f0766000404c845f0b35005600a801b851a07c430a40158c56005430585e3095e097c07685310b7207ac12181e50b6608f42d8872b06f20cf40f482cf000a041c08580c90096052c24f84ff057a188200ac29d02a6182a002c625000300042e483b50616187400085c908aa020c2f285ff08ee0a2a000c0050002098c1b4801508aa04f407c80d1013a087a002c001027e0052000c0150052008400a807f000a000417180fd05e1001622a8004800300540168029054e029409c845500fe00140008385086a0154306801708ca07540e981c7084e123c0b580b3003607f4023401b8a2e0102000c01500520a9c0528455000a00f403f8137027202740a1800106fe0f4c24681f3082e12440ea81d30166071c0b58199095603942d282610036008c02286828047145c021401b8d92199405886c08003005401482a7014a1154002803d00fe0f04392800103aa121c18f81d3034a0f141b9842704ea09340234001802a02740f782a7014a1154002803d0782122c000842b05b9001604280228003005404e8455091610c4215807f005a00a415382ff0166006c0e381cf0366018c0268005052a1a243458671000219b2026c015054e188402685e28087177c0268618803705ac0cc819303b206cc0de806304c2145c30c85df009a006c184865a807f0fac1f3805c8053053c15f4015802a029400184f50012115401481c7007e0ed417a84d7010a030c1f1853708d6026c06a80d7033606642994029814a0ed4014403f89d611ac0ac8548802b01dc00a85ef05220a342f5803f0bd90056314808b005a187400a850d04ee16e42d184550b4e0a342918616802b0054305403f88aa148a00ac03708aa06bc29081c703f605bc00a4037851a1852018c05f09fd00b6103840c80530f5418a83d8801f037400782d6804705b40e6400388d6000c02b84eb0043187400ec28d035e1852001c1b3006e02840e7809708d6000c03082d90856118c211839906ce00841eb4003835e028400e8037039e025c04f846b07d2000c0118009035a0bdc23a8025003e009c01886e10daa1b4c014802d06b2068c07486e30592059c16f86de805b10d40ce84db0cd21b7c05882e10b8500a60cf81a10a5a10d4287402784e2016410881a109120462012c00902b2151c1cb838904e2016408782d70a59008e1f4800908aa1524322837d02b2004625185108007008c1f48009035a000c22a83b50a920994322837d02b2087c06b8227004a0964097400387d200240d682f700de009c260801f09560f6c1008011010e0b3400185170749009e00481ad05ee05641c483fb004e0e9c24682d10956070400180430ba9009e004848900da0464255801104020444262402380120d9c1b68495093212b4190839907ae0f540108489039a01a41c5803e804300241fd8158803b06cc235805b00c212cc235805b036601841f48153035e00dc05081cf012e027c035801d06de0b4c18e825704aa125c12c826b0046135c07382c706ca00240ac802080071abc37c86ef0e1a000c3894021839a00241e184890041008e004802d00520f7c03c401d813e073c23581b300b601840358153035e002401b80a1012e12b41908399003a10d401381c10052008c036819f04d601e60ac84ab0a2e13141d284b70d7101ae037855b077612d2013c009039a12241d383d505a20e1c2d2819d04b2009c03586a50e0219ec25580ad0432175437e406b855612ac1d28163015602c415140278e2a1c3c34782190d610076235832107420e64256805b036601840a981af006e02840e78097013e01bc1ac8553034606840e08027003a095c1ed83bb079e12aa013c26b04b20d041f4800900de0f040fe84970496156c2ac80e706e6009c1e980218042145c1d281630d3e02bc373405b85b2016a030c2fb07de10c4245405b8856147a01fc20f0989009601284c4806f11ac23a81ad013e025c0e780a1007e06bc0df848d091613ac0de826503660224306816b02da0664215819b0146156c1f7803703fa093a01bc2f700b609841c380f1022e01ac01b80d700c21bd434286f10e16145c1b180be80c30bdc0308301097a189a02dc6a70cfe016c383403780361c4437986f70a2e00da035c6ab0d5a197435086a30a2e05fa030c4ab0602086431386230be21a34283856e80b70864382403f881200fa02bc327094a0c92028c25b0c1500761b385ae800702bc180801d0a4e140c001404783aa01ea022c22309890106302861f0bbe17ec0f3860e807f100c24540398b66090401c403b869e00e614e849280630bdc36b400b897a0de419e825f048a07a4098811b0a0e00ec20a80cb019a047c005873c801f0e0c06d83be801301143168009011a003c01f80470081003e2fa8051006212f4007860a806300e401883290c65014601c81030061011e13680308083178c15285f503021852018c009007209fc0048039008200c401c843a806306340188009007e18b42f1805706f60f2c2bd849d0bea0eac01880090c160a8430a81af0a4211bc0fa81f7048e11c410181090c4a) (ReplayFast.packedGroup 5 0x176430584af052211f42ff838f0b360c5c29180730c4a112417640038012134400084ef0c62077c2e481af000a17d400380970a720e9c2ec85e30c56002c3054001800a17d40038639000218cc312829f001a003c001862106660ab43148553074e136c15d862a800b006430584df0b92077c22981af000a18c2009c009024e00743168453098e18cc278801f002617240798629065e1c02009c0090c5a004c0b0860a803f0074316814509be004c305401d80ce178c2298521098e0794319801f0036182a00cc3cd0c66007403385e30a42079400c401d879a18cc14e84af0c5a14840f281230b460d5c2d982af0491001e316801d0c66008c0038469060a182c318862905360cb438a402380120a442ff801d0c6611bc04884f3096206bc011401d801213442788009053e04b400e8027005e023a013c62d0c16009c14185e2804f0a442ff818f00390096319800d0002003c00186250c420ccc380402382d60bec0e3402182da071200fc29d04be03b401d40198b46097c0768038802700642f1825f00250076004812d02be17e200dc1f1003500661bd85e2802f131c21481af0a4207dc00b820302ea0064269855d03ae061403e40198a4207dc00b820302ea113426380bd08a600240af8159070e09c4291859b07ca101438c84a6802f00240fa84c708a60564114837106ce10a41bb863b0b360f941ad4015818e09c401581150c750016264800480270a7415885550aae078410d85610355004604980fc801f004400786288023000c2b182e5073a00340008011029212f41468313002600541958610802b0c4c1d683a304f2004c19586070c8e17c2009c0a50e020abc38481130d3608fc054835b0b061ada008c00305ca0e6c2b1800d014a0aa40ac8453006d003e00184d8801b000c00685c9027617d2006c0030b9214e41d385e30c560a44146800b0bfe18540f8860a800b060c01f848f05f605bc0e34003800a000400a801b003a144400f8003006a037400883b3070e08c40f182d7046608ac1044005802a09c400d4003800a0ec425e80150036007400f8511093e0ecc19f838700020f04007800d006610f400985b102f6133c00b8449021a072c06c800300e209f200bc38706ed004e2d1860a801b005400d801d07820004268838707660044063800d01ba0c0c19f84fb03da005c00982d50061004e398806507dd003e1d98511000203dc1338035001d003606e800d002613ec00c8053032208ac221401d803a17d400a84bd0036000401080c703e2182c0b5804f06d6172408c8507090a022404582f90c51008600d80150bea0014000861500420e7c2e481a90c52)) (q (ReplayFast.packedGroup 2 0x155428285970562096402885ff009e148c2cd816b018e17242248073066218a4024821f0c4a0cdc241844f0169000e004801b0c390006000863103be172400280030c6500160d784c70a42004414380c5042601f40104003800a17d414f80010c62077c2e481af097a000c314845d071a16dc05381330112) (q (ReplayFast.packedGroup 1 0x1c0d780030c16001431984c7050e047403a829104be17fc2f18017070e0052002c0090c3a004c2fa800709a2009431880030c160d342f1829b078e) (ReplayFast.packedGroup 0 0x2430e80370012000c000861c8007002430e80130bea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12241 : (runProg 5 (evenMask 217) (s12241,get4 s12241 0) p12241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h88 h95 h104 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4177 u14 14) u60 60) u78 78) u124 124)
  have u81 := (R (R (R (R Z4178 u14 14) u60 60) u78 78) u124 124)
  have u33 := (R (R (R (R Z4179 u14 14) u60 60) u78 78) u124 124)
  have u97 := (R (R (R (R Z4180 u14 14) u60 60) u78 78) u124 124)
  have u86 := (R (R (R (R (R Z5099 u14 14) u22 22) u60 60) u78 78) u124 124)
  have good : Claims4 f s12241 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1301 u81 81),(R u113 Z2551 113),(R (R Z5126 u14 14) u78 78)⟩,⟨(R u86 Z285 86),(R (R Z1513 u94 94) u95 95),(R Z2861 u64 64),(R Z6842 u104 104)⟩,⟨(R u107 Z558 107),Z1956,Z3375,(R (R (R Z7677 u64 64) u88 88) u104 104)⟩,⟨(R (R Z960 u17 17) u20 20),(R u107 Z2270 107),Z3762,(R (R Z960 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z45 1),(R u30 Z1325 30),(R u113 Z2613 113),(R (R (R (R Z5162 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u87 Z346 87),Z1584,(R u62 Z2965 62),(R Z6951 u95 95)⟩,⟨(R u45 Z634 45),(R Z2043 u104 104),Z3489,(R u45 Z634 45)⟩,⟨(R (R u84 Z1037 84) u88 88),(R u109 Z2325 109),Z3866,(R (R u84 Z1037 84) u88 88)⟩⟩,⟨⟨(R u65 Z117 65),Z1371,(R u113 Z2712 113),Z5276⟩,⟨(R u65 Z440 65),Z1768,(R u45 Z3121 45),(R Z7228 u88 88)⟩,⟨(R Z775 u95 95),(R u109 (R u107 Z2140 107) 109),Z3555,(R Z775 u95 95)⟩,⟨(R u86 Z1131 86),(R u109 (R u107 Z2409 107) 109),(R (R Z4757 u14 14) u78 78),(R u86 Z1131 86)⟩⟩,⟨⟨Z189,Z1425,(R u87 Z2817 87),Z6729⟩,⟨(R Z506 u78 78),Z1850,(R Z3262 u95 95),(R (R (R Z7371 u16 16) u95 95) u104 104)⟩,⟨(R Z829 u78 78),(R u43 Z2224 43),Z3677,(R Z829 u78 78)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R u49 Z2496 49),(R (R Z4917 u14 14) u78 78),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R Z1306 u81 81),(R u113 Z2555 113),(R (R Z5133 u14 14) u78 78)⟩,⟨Z300,(R Z1517 u94 94),Z2877,(R Z6859 u95 95)⟩,⟨Z589,Z1986,Z3412,(R (R Z7758 u64 64) u104 104)⟩,⟨(R u84 Z971 84),(R u107 Z2277 107),Z3774,(R u84 Z971 84)⟩⟩,⟨⟨(R u65 Z66 65),Z1336,Z2660,(R (R (R (R Z5175 u14 14) u60 60) u78 78) u124 124)⟩,⟨Z359,Z1625,(R (R Z2994 u124 124) u126 126),(R (R Z7010 u95 95) u104 104)⟩,⟨(R u109 Z663 109),Z2052,Z3496,(R u109 Z663 109)⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),(R u45 Z2330 45),Z3876,(R (R (R Z1063 u17 17) u22 22) u23 23)⟩⟩,⟨⟨Z139,Z1388,Z2734,(R (R Z5614 u60 60) u124 124)⟩,⟨Z459,(R Z1780 u97 97),(R u109 Z3150 109),(R Z7251 u104 104)⟩,⟨Z810,Z2176,Z3579,Z810⟩,⟨(R (R (R u86 Z1145 86) u88 88) u94 94),(R Z2456 u64 64),(R (R (R (R Z4765 u14 14) u60 60) u78 78) u124 124),(R (R (R u86 Z1145 86) u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z221 65),(R u84 Z1444 84),(R u87 Z2822 87),(R (R Z6771 u16 16) u95 95)⟩,⟨(R Z511 u78 78),(R Z1884 u104 104),Z3300,Z7434⟩,⟨(R (R Z907 u17 17) u20 20),(R u107 Z2230 107),Z3707,(R (R Z907 u17 17) u20 20)⟩,⟨Z1258,(R u113 Z2508 113),(R (R Z5018 u60 60) u124 124),Z1258⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u30 Z1313 30),(R u49 Z2579 49),(R (R Z5140 u14 14) u78 78)⟩,⟨Z331,(R u62 (R u30 Z1532 30) 62),(R (R Z2892 u88 88) u104 104),(R Z6863 u104 104)⟩,⟨Z603,(R Z1993 u104 104),Z3434,(R (R Z7805 u95 95) u104 104)⟩,⟨(R u84 Z1017 84),(R u45 Z2310 45),Z3813,(R u84 Z1017 84)⟩⟩,⟨⟨(R u65 Z70 65),Z1353,(R u84 Z2667 84),(R (R (R (R Z5187 u14 14) u60 60) u78 78) u124 124)⟩,⟨Z372,(R (R Z1650 u16 16) u64 64),(R u107 Z3037 107),(R (R Z7015 u64 64) u95 95)⟩,⟨(R Z747 u16 16),Z2059,Z3517,(R Z747 u16 16)⟩,⟨(R u87 (R u86 Z1071 86) 87),(R u62 (R u45 Z2337 45) 62),Z3882,(R u87 (R u86 Z1071 86) 87)⟩⟩,⟨⟨(R u84 Z175 84),(R Z1408 u95 95),(R u86 Z2770 86),Z5671⟩,⟨(R Z480 u14 14),(R u43 Z1789 43),Z3211,(R (R Z7295 u16 16) u88 88)⟩,⟨Z820,Z2203,Z3601,Z820⟩,⟨(R u87 Z1187 87),Z2477,Z4828,(R u87 Z1187 87)⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1453 84),(R u87 Z2833 87),(R Z6798 u95 95)⟩,⟨(R u107 Z542 107),(R Z1889 u104 104),(R (R Z3313 u124 124) u126 126),(R Z7539 u95 95)⟩,⟨(R u84 Z923 84),(R u107 Z2240 107),Z3715,(R u84 Z923 84)⟩,⟨Z1281,(R u49 Z2523 49),(R (R Z5065 u14 14) u78 78),Z1281⟩⟩⟩,⟨⟨⟨Z35,(R u30 Z1320 30),(R u113 Z2603 113),(R (R Z5148 u14 14) u78 78)⟩,⟨(R u87 Z340 87),Z1576,(R u113 Z2934 113),(R Z6872 u104 104)⟩,⟨Z616,Z2021,Z3464,Z616⟩,⟨(R u84 Z1030 84),(R u109 Z2315 109),Z3829,(R u84 Z1030 84)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1359 u94 94),Z2681,(R (R Z5255 u60 60) u124 124)⟩,⟨(R (R Z402 u88 88) u104 104),(R (R Z1677 u88 88) u94 94),(R u107 Z3045 107),(R Z7186 u16 16)⟩,⟨Z755,Z2067,Z3545,Z755⟩,⟨(R u87 Z1082 87),(R u45 (R u43 Z2383 43) 45),Z3886,(R u87 Z1082 87)⟩⟩,⟨⟨(R u84 Z181 84),Z1413,(R Z2781 u126 126),(R Z6008 u104 104)⟩,⟨Z499,(R u107 Z1827 107),Z3237,(R (R Z7336 u16 16) u88 88)⟩,⟨(R Z824 u78 78),(R u43 Z2216 43),Z3620,(R Z824 u78 78)⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R Z2485 u104 104),(R (R Z4891 u60 60) u124 124),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R u30 Z1467 30),Z2844,(R (R Z6823 u88 88) u104 104)⟩,⟨(R u107 Z551 107),(R u109 Z1931 109),Z3322,(R (R Z7665 u88 88) u95 95)⟩,⟨Z936,(R u43 Z2246 43),Z3758,Z936⟩,⟨Z1292,(R u49 Z2531 49),(R (R Z5116 u14 14) u78 78),Z1292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R Z1302 u81 81),(R u113 Z2552 113),(R (R Z5127 u14 14) u78 78)⟩,⟨(R u86 Z289 86),(R (R Z1514 u94 94) u95 95),(R Z2866 u64 64),Z6846⟩,⟨Z565,Z1962,Z3378,Z7695⟩,⟨(R u87 (R u84 Z967 84) 87),(R u107 Z2272 107),Z3763,(R u87 (R u84 Z967 84) 87)⟩⟩,⟨⟨(R u65 Z62 65),(R u30 Z1326 30),Z2626,(R (R Z5166 u14 14) u78 78)⟩,⟨Z348,Z1585,Z2982,(R (R Z6974 u88 88) u95 95)⟩,⟨(R u109 Z657 109),(R Z2044 u104 104),Z3491,(R u109 Z657 109)⟩,⟨(R (R u84 Z1038 84) u88 88),(R u109 Z2326 109),Z3868,(R (R u84 Z1038 84) u88 88)⟩⟩,⟨⟨(R u65 Z118 65),Z1383,(R u113 Z2713 113),(R (R Z5595 u60 60) u124 124)⟩,⟨(R u65 Z446 65),Z1774,(R u109 Z3143 109),(R Z7236 u88 88)⟩,⟨(R Z776 u95 95),(R u109 (R u107 Z2141 107) 109),Z3572,(R Z776 u95 95)⟩,⟨(R u86 Z1140 86),(R u109 (R u107 Z2419 107) 109),(R (R Z4759 u14 14) u78 78),(R u86 Z1140 86)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1435 u20 20) u60 60),Z2819,(R Z6742 u104 104)⟩,⟨(R Z507 u78 78),Z1856,(R Z3263 u95 95),(R (R Z7372 u16 16) u95 95)⟩,⟨(R (R (R Z904 u17 17) u20 20) u22 22),(R u43 Z2225 43),Z3680,(R (R (R Z904 u17 17) u20 20) u22 22)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R u49 Z2499 49),(R (R (R (R Z4918 u14 14) u60 60) u78 78) u124 124),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z1307,(R u113 Z2556 113),(R (R (R (R Z5135 u14 14) u60 60) u78 78) u124 124)⟩,⟨Z309,(R u30 Z1520 30),(R (R Z2889 u88 88) u104 104),(R Z6860 u95 95)⟩,⟨(R Z590 u16 16),Z1988,Z3417,(R Z7800 u95 95)⟩,⟨(R u87 Z979 87),(R u45 Z2299 45),Z3793,(R u87 Z979 87)⟩⟩,⟨⟨(R u65 Z67 65),Z1337,(R u84 Z2661 84),(R (R (R (R Z5180 u14 14) u60 60) u78 78) u124 124)⟩,⟨Z365,(R u30 Z1627 30),(R (R Z2995 u124 124) u126 126),(R Z7012 u95 95)⟩,⟨(R u109 Z664 109),Z2053,Z3498,(R u109 Z664 109)⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),(R u62 (R u45 Z2332 45) 62),Z3878,(R (R (R Z1064 u17 17) u22 22) u23 23)⟩⟩,⟨⟨Z141,Z1389,(R u62 Z2748 62),Z5653⟩,⟨Z463,(R Z1781 u97 97),(R u109 Z3151 109),Z7276⟩,⟨Z811,Z2178,Z3581,Z811⟩,⟨(R (R u86 Z1146 86) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z4767 u14 14) u78 78),(R (R u86 Z1146 86) u94 94)⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1447 84),(R u87 Z2823 87),(R (R Z6773 u16 16) u104 104)⟩,⟨(R u43 Z519 43),(R Z1885 u104 104),Z3310,Z7442⟩,⟨(R u86 (R u84 Z920 84) 86),(R u107 Z2234 107),Z3708,(R u86 (R u84 Z920 84) 86)⟩,⟨(R Z1275 u17 17),(R u113 Z2512 113),(R (R Z5060 u14 14) u78 78),(R Z1275 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u30 Z1314 30),(R u49 Z2588 49),(R (R Z5143 u14 14) u78 78)⟩,⟨(R u87 Z332 87),(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u49 Z2902 49),(R Z6869 u104 104)⟩,⟨Z608,Z1996,Z3439,(R (R Z7806 u95 95) u104 104)⟩,⟨(R u84 Z1019 84),(R u45 Z2311 45),Z3818,(R u84 Z1019 84)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1354 u94 94),(R u84 Z2670 84),(R (R (R (R Z5191 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R Z375 u16 16),Z1670,(R u107 Z3041 107),(R Z7025 u104 104)⟩,⟨(R Z748 u16 16),Z2062,Z3519,(R Z748 u16 16)⟩,⟨(R u87 (R u86 Z1072 86) 87),(R u109 Z2356 109),Z3883,(R u87 (R u86 Z1072 86) 87)⟩⟩,⟨⟨Z176,(R Z1409 u95 95),(R u86 Z2773 86),Z5716⟩,⟨(R Z484 u14 14),(R u107 Z1815 107),(R Z3232 u64 64),(R (R Z7299 u16 16) u95 95)⟩,⟨Z821,Z2204,Z3613,Z821⟩,⟨(R u87 Z1190 87),Z2480,Z4834,(R u87 Z1190 87)⟩⟩,⟨⟨Z247,(R u84 Z1456 84),Z2834,(R Z6800 u104 104)⟩,⟨(R u107 Z545 107),(R u45 Z1892 45),(R (R Z3316 u124 124) u126 126),(R (R Z7540 u95 95) u104 104)⟩,⟨(R u86 Z926 86),(R u107 Z2241 107),Z3719,(R u86 Z926 86)⟩,⟨Z1284,(R u49 Z2525 49),(R (R Z5068 u14 14) u78 78),Z1284⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1321,(R u113 Z2604 113),(R (R Z5151 u14 14) u78 78)⟩,⟨(R u87 Z342 87),Z1578,(R u113 Z2937 113),(R (R Z6873 u64 64) u104 104)⟩,⟨Z617,Z2022,Z3465,Z617⟩,⟨(R u84 Z1031 84),(R u109 Z2316 109),Z3830,(R u84 Z1031 84)⟩⟩,⟨⟨(R u1 Z104 1),Z1360,(R u49 Z2682 49),Z5257⟩,⟨(R (R Z404 u88 88) u104 104),Z1742,(R Z3047 u124 124),Z7191⟩,⟨Z772,Z2069,Z3546,Z772⟩,⟨(R u87 Z1083 87),(R u45 (R u43 Z2393 43) 45),(R (R Z4733 u14 14) u78 78),(R u87 Z1083 87)⟩⟩,⟨⟨(R u84 Z183 84),Z1414,Z2787,Z6721⟩,⟨Z500,(R u107 Z1828 107),Z3258,(R (R (R Z7337 u16 16) u88 88) u104 104)⟩,⟨(R Z825 u78 78),(R u43 Z2218 43),Z3632,(R Z825 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z2486 u104 104),(R (R Z4908 u14 14) u78 78),(R (R u87 Z1197 87) u88 88)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R u30 Z1468 30),Z2847,(R (R Z6828 u64 64) u88 88)⟩,⟨(R u107 Z554 107),(R u109 Z1936 109),Z3325,(R (R (R Z7666 u64 64) u88 88) u95 95)⟩,⟨(R (R (R Z957 u17 17) u20 20) u23 23),(R u43 Z2249 43),Z3759,(R (R (R Z957 u17 17) u20 20) u23 23)⟩,⟨Z1293,(R u49 Z2532 49),(R (R Z5117 u14 14) u78 78),Z1293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z1304 u81 81),(R u113 Z2553 113),(R (R Z5128 u14 14) u78 78)⟩,⟨(R u86 Z292 86),(R (R Z1515 u94 94) u95 95),Z2868,(R Z6856 u95 95)⟩,⟨(R Z587 u16 16),Z1967,Z3392,(R Z7741 u95 95)⟩,⟨(R u87 (R u84 Z968 84) 87),(R u107 Z2273 107),Z3764,(R u87 (R u84 Z968 84) 87)⟩⟩,⟨⟨(R u65 Z63 65),Z1327,Z2628,(R (R (R (R Z5169 u14 14) u60 60) u78 78) u124 124)⟩,⟨Z353,Z1588,Z2992,(R (R Z6981 u64 64) u88 88)⟩,⟨(R u109 Z659 109),(R Z2046 u104 104),Z3493,(R u109 Z659 109)⟩,⟨(R (R u84 Z1040 84) u88 88),(R u109 Z2327 109),Z3874,(R (R u84 Z1040 84) u88 88)⟩⟩,⟨⟨(R u65 Z125 65),Z1385,(R u113 Z2714 113),Z5604⟩,⟨(R u65 Z449 65),Z1775,(R u109 Z3145 109),Z7238⟩,⟨Z808,Z2155,Z3575,Z808⟩,⟨(R (R (R u86 Z1142 86) u88 88) u94 94),(R u109 (R u107 Z2420 107) 109),(R (R Z4762 u14 14) u78 78),(R (R (R u86 Z1142 86) u88 88) u94 94)⟩⟩,⟨⟨(R u1 Z200 1),(R u84 Z1441 84),(R u87 Z2820 87),Z6754⟩,⟨(R Z508 u78 78),Z1866,Z3298,(R (R (R Z7376 u16 16) u64 64) u95 95)⟩,⟨(R (R (R Z905 u17 17) u20 20) u22 22),(R u107 Z2228 107),Z3684,(R (R (R Z905 u17 17) u20 20) u22 22)⟩,⟨Z1254,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4988 u60 60) u124 124),Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u30 Z1308 30),(R u113 Z2557 113),(R (R Z5137 u14 14) u78 78)⟩,⟨Z328,(R u62 (R u30 Z1523 30) 62),(R (R Z2890 u88 88) u104 104),(R Z6861 u95 95)⟩,⟨Z597,(R Z1990 u104 104),Z3432,(R Z7801 u95 95)⟩,⟨(R u87 Z980 87),(R u45 Z2300 45),Z3794,(R u87 Z980 87)⟩⟩,⟨⟨(R u65 Z68 65),Z1342,(R u84 Z2664 84),(R (R (R (R Z5184 u14 14) u60 60) u78 78) u124 124)⟩,⟨Z366,Z1630,(R (R Z2998 u124 124) u126 126),(R Z7013 u95 95)⟩,⟨Z724,Z2057,Z3500,Z724⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R u45 Z2334 45),Z3880,(R (R (R Z1065 u17 17) u22 22) u23 23)⟩⟩,⟨⟨Z159,Z1390,(R Z2757 u22 22),Z5662⟩,⟨Z474,(R Z1782 u97 97),(R u62 (R u30 Z3176 30) 62),(R Z7281 u104 104)⟩,⟨Z812,Z2201,Z3582,Z812⟩,⟨(R (R (R u86 Z1147 86) u88 88) u94 94),(R (R Z2459 u16 16) u64 64),Z4774,(R (R (R u86 Z1147 86) u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z226 65),(R u84 Z1450 84),(R u87 Z2828 87),(R Z6785 u95 95)⟩,⟨(R u43 Z522 43),(R Z1886 u104 104),(R (R Z3311 u124 124) u126 126),Z7451⟩,⟨(R u86 (R u84 Z921 84) 86),(R u107 Z2238 107),Z3710,(R u86 (R u84 Z921 84) 86)⟩,⟨(R Z1276 u17 17),(R u113 Z2515 113),(R (R Z5062 u14 14) u78 78),(R Z1276 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u30 Z1318 30),(R u49 Z2591 49),(R (R (R (R Z5145 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u87 Z334 87),Z1573,(R u113 Z2921 113),(R Z6870 u104 104)⟩,⟨Z612,Z2018,Z3460,(R (R (R Z7807 u64 64) u95 95) u104 104)⟩,⟨(R u84 Z1024 84),(R u45 Z2312 45),Z3823,(R u84 Z1024 84)⟩⟩,⟨⟨Z88,(R Z1355 u94 94),(R u84 Z2673 84),Z5247⟩,⟨(R Z379 u16 16),(R (R (R Z1672 u88 88) u94 94) u95 95),(R u107 Z3042 107),(R (R Z7026 u64 64) u104 104)⟩,⟨(R Z749 u16 16),Z2063,Z3521,(R Z749 u16 16)⟩,⟨(R u86 Z1076 86),(R u109 Z2357 109),Z3884,(R u86 Z1076 86)⟩⟩,⟨⟨(R u84 Z177 84),(R Z1411 u95 95),(R u86 Z2776 86),(R (R Z5776 u60 60) u124 124)⟩,⟨Z488,(R u107 Z1818 107),(R Z3234 u64 64),(R (R Z7312 u16 16) u95 95)⟩,⟨Z822,(R u43 Z2213 43),Z3614,Z822⟩,⟨(R u87 Z1193 87),(R Z2482 u104 104),(R (R Z4835 u60 60) u124 124),(R u87 Z1193 87)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z1462 u124 124),Z2840,(R Z6812 u104 104)⟩,⟨(R u107 Z547 107),(R u109 Z1918 109),Z3318,(R (R Z7660 u88 88) u95 95)⟩,⟨(R u86 Z927 86),(R u43 Z2243 43),Z3735,(R u86 Z927 86)⟩,⟨Z1286,(R u49 Z2526 49),(R (R (R (R Z5070 u14 14) u60 60) u78 78) u124 124),Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1322,(R u113 Z2605 113),(R (R (R (R Z5154 u14 14) u60 60) u78 78) u124 124)⟩,⟨(R u87 Z343 87),Z1579,Z2942,(R (R Z6920 u16 16) u88 88)⟩,⟨Z618,Z2035,Z3467,Z618⟩,⟨(R u84 Z1035 84),(R u109 Z2317 109),Z3854,(R u84 Z1035 84)⟩⟩,⟨⟨(R u65 Z115 65),Z1361,(R u49 Z2688 49),Z5258⟩,⟨Z406,(R Z1754 u33 33),(R u62 (R u45 Z3108 45) 62),Z7192⟩,⟨(R Z773 u95 95),(R u45 (R u43 Z2103 43) 45),Z3547,(R Z773 u95 95)⟩,⟨(R u86 Z1127 86),(R u45 (R u43 Z2394 43) 45),Z4741,(R u86 Z1127 86)⟩⟩,⟨⟨(R u84 Z184 84),Z1416,Z2795,(R Z6723 u95 95)⟩,⟨Z501,(R Z1833 u97 97),(R Z3260 u95 95),(R (R Z7338 u16 16) u88 88)⟩,⟨(R Z826 u78 78),(R u43 Z2222 43),Z3641,(R Z826 u78 78)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R u49 Z2492 49),(R (R Z4910 u14 14) u78 78),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩⟩,⟨⟨(R u86 Z276 86),Z1509,Z2853,(R Z6833 u104 104)⟩,⟨(R u107 Z556 107),(R Z1939 u97 97),Z3328,(R Z7671 u88 88)⟩,⟨(R (R (R Z958 u17 17) u20 20) u23 23),(R u43 Z2251 43),Z3760,(R (R (R Z958 u17 17) u20 20) u23 23)⟩,⟨Z1296,(R u113 Z2549 113),(R (R Z5122 u14 14) u78 78),Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1305 u81 81),(R u113 Z2554 113),(R (R Z5130 u14 14) u78 78)⟩,⟨(R Z295 u78 78),(R (R Z1516 u94 94) u95 95),Z2871,(R (R Z6857 u95 95) u104 104)⟩,⟨(R Z588 u16 16),Z1975,Z3399,(R (R Z7742 u95 95) u104 104)⟩,⟨(R u87 (R u84 Z969 84) 87),(R u107 Z2275 107),Z3769,(R u87 (R u84 Z969 84) 87)⟩⟩,⟨⟨(R u65 Z65 65),Z1335,(R Z2651 u20 20),(R (R Z5171 u14 14) u78 78)⟩,⟨Z356,Z1591,(R (R Z2993 u124 124) u126 126),(R Z6993 u95 95)⟩,⟨(R u109 Z660 109),(R Z2047 u104 104),Z3495,(R u109 Z660 109)⟩,⟨(R (R u84 Z1041 84) u88 88),(R u109 Z2328 109),Z3875,(R (R u84 Z1041 84) u88 88)⟩⟩,⟨⟨(R u65 Z127 65),Z1386,(R u113 Z2726 113),Z5613⟩,⟨Z455,(R Z1778 u97 97),(R u109 Z3147 109),Z7246⟩,⟨Z809,Z2175,Z3578,Z809⟩,⟨(R (R (R u86 Z1143 86) u88 88) u94 94),(R u109 (R u107 Z2421 107) 109),(R (R Z4763 u14 14) u78 78),(R (R (R u86 Z1143 86) u88 88) u94 94)⟩⟩,⟨⟨(R u1 Z206 1),Z1442,Z2821,(R Z6758 u104 104)⟩,⟨(R Z510 u78 78),Z1877,Z3299,(R (R Z7386 u16 16) u104 104)⟩,⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R u107 Z2229 107),Z3688,(R (R (R Z906 u17 17) u20 20) u22 22)⟩,⟨Z1255,(R u113 Z2506 113),(R (R Z4999 u60 60) u124 124),Z1255⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u30 Z1312 30),(R u113 Z2558 113),(R (R Z5138 u14 14) u78 78)⟩,⟨(R u87 Z329 87),(R u62 (R u30 Z1526 30) 62),(R (R Z2891 u88 88) u104 104),(R (R Z6862 u64 64) u95 95)⟩,⟨Z602,(R Z1991 u104 104),Z3433,(R (R Z7802 u64 64) u95 95)⟩,⟨Z982,(R u45 Z2301 45),Z3810,Z982⟩⟩,⟨⟨(R u65 Z69 65),Z1343,Z2666,(R (R Z5186 u14 14) u78 78)⟩,⟨Z369,(R u30 Z1636 30),(R u43 Z3018 43),(R Z7014 u95 95)⟩,⟨(R Z746 u16 16),Z2058,Z3505,(R Z746 u16 16)⟩,⟨(R u87 (R u86 Z1070 86) 87),(R u62 (R u45 Z2335 45) 62),Z3881,(R u87 (R u86 Z1070 86) 87)⟩⟩,⟨⟨(R u84 Z173 84),(R Z1407 u95 95),(R u86 Z2764 86),(R (R Z5669 u60 60) u124 124)⟩,⟨Z475,Z1784,(R (R u62 Z3179 62) u64 64),Z7285⟩,⟨Z813,Z2202,Z3598,Z813⟩,⟨(R u87 Z1186 87),(R (R Z2460 u16 16) u64 64),Z4827,(R u87 Z1186 87)⟩⟩,⟨⟨(R u65 Z232 65),Z1451,(R u87 Z2831 87),(R Z6787 u104 104)⟩,⟨(R u43 Z531 43),(R Z1888 u104 104),(R (R Z3312 u124 124) u126 126),(R Z7466 u95 95)⟩,⟨(R u86 (R u84 Z922 84) 86),(R u107 Z2239 107),Z3713,(R u86 (R u84 Z922 84) 86)⟩,⟨(R Z1279 u17 17),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5063 u14 14) u78 78),(R Z1279 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u30 Z1319 30),(R u113 Z2602 113),(R (R Z5147 u14 14) u78 78)⟩,⟨(R u87 Z336 87),Z1575,(R u113 Z2928 113),(R Z6871 u104 104)⟩,⟨Z615,Z2020,Z3462,(R (R Z7822 u64 64) u104 104)⟩,⟨(R u84 Z1025 84),(R u109 Z2314 109),Z3826,(R u84 Z1025 84)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1358 u94 94),(R Z2675 u124 124),Z5248⟩,⟨(R Z400 u88 88),(R (R (R Z1673 u88 88) u94 94) u95 95),(R u107 Z3044 107),(R (R Z7162 u64 64) u104 104)⟩,⟨Z752,Z2065,Z3525,Z752⟩,⟨(R u86 Z1077 86),(R u109 Z2360 109),Z3885,(R u86 Z1077 86)⟩⟩,⟨⟨(R u84 Z179 84),(R Z1412 u95 95),(R u86 Z2779 86),(R Z6006 u104 104)⟩,⟨Z489,(R u107 Z1819 107),(R Z3235 u64 64),(R (R (R Z7335 u16 16) u88 88) u95 95)⟩,⟨Z823,(R u43 Z2214 43),Z3618,Z823⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R Z2483 u104 104),Z4868,(R (R (R u87 Z1195 87) u88 88) u95 95)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z1466,Z2843,(R Z6819 u88 88)⟩,⟨(R u107 Z548 107),(R u109 Z1925 109),Z3320,(R (R (R Z7661 u88 88) u95 95) u104 104)⟩,⟨(R u86 Z928 86),(R u43 Z2244 43),Z3756,(R u86 Z928 86)⟩,⟨Z1287,(R u49 Z2529 49),(R (R Z5115 u14 14) u78 78),Z1287⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u30 Z1324 30),(R u113 Z2612 113),(R (R Z5156 u14 14) u78 78)⟩,⟨(R u87 Z345 87),Z1582,Z2946,(R Z6930 u16 16)⟩,⟨(R u45 Z633 45),Z2041,Z3488,(R u45 Z633 45)⟩,⟨(R (R u84 Z1036 84) u88 88),(R u109 Z2322 109),Z3861,(R (R u84 Z1036 84) u88 88)⟩⟩,⟨⟨(R u65 Z116 65),Z1365,(R u49 Z2694 49),Z5267⟩,⟨(R u1 Z414 1),(R Z1756 u33 33),(R u62 (R u45 Z3115 45) 62),Z7200⟩,⟨(R Z774 u95 95),(R u109 (R u107 Z2129 107) 109),Z3553,(R Z774 u95 95)⟩,⟨(R u86 Z1128 86),(R u45 (R u43 Z2395 43) 45),(R (R Z4751 u14 14) u78 78),(R u86 Z1128 86)⟩⟩,⟨⟨(R u84 Z187 84),Z1419,(R Z2809 u23 23),(R Z6725 u104 104)⟩,⟨Z505,Z1849,(R Z3261 u95 95),(R (R Z7370 u16 16) u95 95)⟩,⟨(R Z827 u78 78),(R u43 Z2223 43),Z3672,(R Z827 u78 78)⟩,⟨Z1221,(R u49 Z2495 49),(R (R Z4911 u14 14) u78 78),Z1221⟩⟩,⟨⟨(R u86 Z283 86),Z1510,Z2856,(R Z6840 u95 95)⟩,⟨(R u107 Z557 107),Z1943,Z3339,(R (R Z7676 u88 88) u104 104)⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),(R u107 Z2269 107),Z3761,(R (R (R Z959 u17 17) u20 20) u23 23)⟩,⟨Z1299,(R u113 Z2550 113),(R (R (R (R Z5124 u14 14) u60 60) u78 78) u124 124),Z1299⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12241 ok12241)
