import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s14148 : Store4 := (node (node (node (node (node (lf 57349) (lf 140200686117051) (lf 13503584177088541573222) (lf 92369580261406)) (node (lf 11879440525) (lf 100949364644900102929465414) (lf 13872496543863466164312) (lf 123159530176596)) (node (lf 8191210140627843104918) (lf 8120901657) (lf 3522847) (lf 1044923083607834632)) (node (lf 11476983951) (lf 7852564549) (lf 3457393) (lf 1098971778305130538))) (node (node (lf 10000375941) (lf 106115691421857) (lf 62129856913457) (lf 123155906297886)) (node (lf 10134659219) (lf 123709085573321) (lf 16980599027) (lf 123157785346106)) (node (lf 15302197413) (lf 12765696389844098957338) (lf 3408193) (lf 127554087387240)) (node (lf 62126769446953) (lf 15638257831) (lf 3506557) (lf 13154648132))) (node (node (lf 79791760605869319544422404) (lf 116561655931012) (lf 16577880243) (lf 102265856147496)) (node (lf 10671562903) (lf 12544308436063486623764) (lf 1139548160517701820) (lf 136353267253326)) (node (lf 97318121824421) (lf 778271) (lf 3359055) (lf 747685509006147604)) (node (lf 35737953443865) (lf 136905372803241) (lf 92369177608216) (lf 127555697705016))) (node (node (lf 11476885643) (lf 99135754527527676485861384) (lf 1135043461982863572) (lf 2080894)) (node (lf 7969822190145161560200) (lf 2023641) (lf 3326217) (lf 122606553661476)) (node (lf 8560118009301034107016) (lf 843877) (lf 3408225) (lf 792723705108496420)) (node (lf 103916399648939) (lf 16846250155) (lf 123155503644696) (lf 103916399648939)))) (node (node (node (lf 1204359) (lf 12819325087) (lf 16175194343) (lf 102265185058846)) (node (lf 14027071631) (lf 8781650092566125265038) (lf 1121531563521933528) (lf 139652204838996)) (node (lf 10805829785) (lf 14564368537) (lf 3162411) (lf 936852085713534984)) (node (lf 16040419471) (lf 15638241445) (lf 3252619) (lf 936845490254381104))) (node (node (lf 13221666949) (lf 106115557105825) (lf 13577312605488510795824) (lf 7600896314765679738910)) (node (lf 5704425491) (lf 132506252353737) (lf 17114816747) (lf 139650460008506)) (node (lf 1324114368224616454) (lf 2056403) (lf 3547567) (lf 103365502664746)) (node (lf 16174686377) (lf 66528037642313) (lf 3408255) (lf 15570567272))) (node (node (lf 110512261111943) (lf 13893181639) (lf 68727329415253) (lf 8265006128515753967656)) (node (lf 1253401) (lf 9002984002601856041108) (lf 14093884496544902398014) (lf 136354475212896)) (node (lf 97318121824393) (lf 1826975) (lf 3375445) (lf 855771900063236116)) (node (lf 106115288604825) (lf 8855486620552901755048) (lf 109961363914776) (lf 13154877508))) (node (node (lf 1215988393071165446) (lf 8560226109437932765320) (lf 2023543) (lf 131953878499386)) (node (lf 3959676955) (lf 1630359) (lf 3408153) (lf 122608164306980)) (node (lf 128655344099466) (lf 1892581) (lf 3514795) (lf 1071946882005975076)) (node (lf 139101174472891) (lf 8389533805) (lf 7600896311467144855576) (lf 139101174472891)))) (node (node (node (lf 1409359877) (lf 1144019871287689374) (lf 17114718439) (lf 131951999451166)) (node (lf 11879587981) (lf 6510223439) (lf 1121531562716496056) (lf 138554572243056)) (node (lf 15100813471) (lf 16711885001) (lf 3309873) (lf 90170692042788)) (node (lf 855780697633505422) (lf 16443547845) (lf 3424633) (lf 11812470832))) (node (node (lf 2617368583) (lf 869298094524989600) (lf 132507192107185) (lf 8855301933377975222302)) (node (lf 83572884127876) (lf 1080987069898670280) (lf 208915598884972) (lf 123158187999296)) (node (lf 26940786663433) (lf 2056347) (lf 3342661) (lf 1540236)) (node (lf 12953460905) (lf 108807456308923179341512744) (lf 3539327) (lf 12617826342))) (node (node (lf 13490135177) (lf 57729259986953) (lf 13724918087124272316500) (lf 1572928)) (node (lf 10330573028832560988180) (lf 679959) (lf 1148555360443678942) (lf 139654889193596)) (node (lf 97318121808009) (lf 193520556818520) (lf 3490133) (lf 10738630676)) (node (lf 136352328261800) (lf 7181262891) (lf 131951596797976) (lf 1099008064067895404))) (node (node (lf 13892706443) (lf 1663051) (lf 13798732086666477846630) (lf 131954281152576)) (node (lf 837756402512576650) (lf 6510288981) (lf 3440925) (lf 720654014831771656)) (node (lf 7315267621) (lf 1990887) (lf 3178857) (lf 792724804620124198)) (node (lf 16913006781) (lf 1135039063399416036) (lf 9371783742546483036184) (lf 16913006781)))) (node (node (node (lf 9463472261) (lf 175926223028272) (lf 62129856946281) (lf 102265185058846)) (node (lf 14027202697) (lf 6510223433) (lf 8389615723) (lf 139654889193596)) (node (lf 123708011454617) (lf 1007699) (lf 3391803) (lf 101165808320568)) (node (lf 1450033) (lf 7047274535) (lf 3219847) (lf 104466222415934))) (node (node (lf 1122313) (lf 11953940565910847266820) (lf 1085498367919390896) (lf 1376296)) (node (lf 1237015) (lf 1744981) (lf 139104127525053) (lf 113263120072776)) (node (lf 26940786647049) (lf 16980353237) (lf 3375437) (lf 765699907113009166)) (node (lf 16241868979) (lf 136905372803303) (lf 7600770210677578252312) (lf 8707718983484380266544))) (node (node (lf 2885804043) (lf 57729796874249) (lf 139104933028053) (lf 1835104)) (node (lf 7969714099905612644488) (lf 103367511432038938879508502) (lf 9408965512754617893054) (lf 8855446067257749012544)) (node (lf 128104447385737) (lf 8302034753247350751392) (lf 3391835) (lf 12617678868)) (node (lf 67624193450027) (lf 15906726059) (lf 102264782405656) (lf 8707800059272789360708))) (node (node (lf 1695887) (lf 182524299526212) (lf 17114783987) (lf 139651399532616)) (node (lf 1302559) (lf 8120967257) (lf 3359007) (lf 765699906710355976)) (node (lf 11879637135) (lf 7852597349) (lf 3342697) (lf 828755800662409258)) (node (lf 69823350956063) (lf 138554371817700) (lf 9298086838244058185752) (lf 69823350956063))))) (node (node (node (node (lf 1106053) (lf 12953575583) (lf 13503521126143666995278) (lf 92369580261406)) (node (lf 11879440521) (lf 100949364644900102929465358) (lf 13872496543863466033208) (lf 131955623329876)) (node (lf 8191210140627843104910) (lf 15101272277) (lf 3162407) (lf 1062937482117349384)) (node (lf 16040419495) (lf 15906709733) (lf 3482023) (lf 11409817642))) (node (node (lf 11074117765) (lf 106115691389089) (lf 62129856716849) (lf 136350046027806)) (node (lf 10403094675) (lf 14027448521) (lf 16980599019) (lf 131953878499386)) (node (lf 125355601207428) (lf 1810635) (lf 3440961) (lf 129753110642796)) (node (lf 1369155863667154984) (lf 16040911015) (lf 3539325) (lf 1044949473497514064))) (node (node (lf 9740205152083657170950) (lf 125357748953220) (lf 16846315699) (lf 139649252048936)) (node (lf 10268893319) (lf 9003002018649834406084) (lf 1139544861982818492) (lf 138552290541646)) (node (lf 101716168335525) (lf 1843423) (lf 3408207) (lf 765699907515662356)) (node (lf 66524816023593) (lf 132506789159081) (lf 92369177608216) (lf 12752224318))) (node (node (lf 13624500363) (lf 128107132035269) (lf 1117027414004498644) (lf 109963645616186)) (node (lf 1269787) (lf 1777815) (lf 3162383) (lf 122607358967856)) (node (lf 1400875) (lf 876645) (lf 3440993) (lf 855774099891798052)) (node (lf 103916399583387) (lf 15772246187) (lf 131951596797976) (lf 103916399583387)))) (node (node (node (lf 1204363) (lf 17114325179) (lf 17114734831) (lf 109961766567966)) (node (lf 10805682313) (lf 8781650092016033906830) (lf 1121531563521933496) (lf 131956428636256)) (node (lf 106113677910169) (lf 15101272265) (lf 3457325) (lf 1044938476770623496)) (node (lf 12819161231) (lf 16443613413) (lf 3277175) (lf 1044931881311469616))) (node (node (lf 13221798021) (lf 869299194305118384) (lf 13577312605488242360368) (lf 8855274911780210950174)) (node (lf 5704458261) (lf 15101206729) (lf 17114816699) (lf 109964048269376)) (node (lf 126455112851590) (lf 1728667) (lf 3178821) (lf 103365905317936)) (node (lf 1581233) (lf 66528037642281) (lf 3441023) (lf 15839002732))) (node (node (lf 10268778629) (lf 1035941177416278150) (lf 68727597867093) (lf 8855301938875533361192)) (node (lf 31337759285257) (lf 9003002017000365523092) (lf 14093884496544365527102) (lf 138553498501216)) (node (lf 128104984289447) (lf 1843297) (lf 3391829) (lf 1044923084413141012)) (node (lf 136902151184553) (lf 7449976939) (lf 113259898847256) (lf 1044949475376562256))) (node (node (lf 1216014781350232070) (lf 8560262138234951729288) (lf 8523817079) (lf 139650460008506)) (node (lf 10671579283) (lf 2023575) (lf 3424537) (lf 122608164356138)) (node (lf 3288686629) (lf 1925349) (lf 3539297) (lf 1098968479770247204)) (node (lf 138551351550138) (lf 925805) (lf 8264979098121896673304) (lf 138551351550138)))) (node (node (node (lf 2483101701) (lf 1581121) (lf 17114718415) (lf 136350046027806)) (node (lf 14027071629) (lf 7583965263) (lf 1121530463204868280) (lf 139654083887216)) (node (lf 123708011454623) (lf 14564270233) (lf 3162419) (lf 91270203670566)) (node (lf 1071953479747289230) (lf 16443547813) (lf 3449251) (lf 11946688562))) (node (node (lf 11208351879) (lf 1613893) (lf 132507057856721) (lf 8855364983772758523934)) (node (lf 116558434312338) (lf 696403) (lf 208915598835820) (lf 131954281152576)) (node (lf 57727649128487) (lf 9224371956932425629850) (lf 3408201) (lf 1062963870664851536)) (node (lf 16174817457) (lf 108807751456828358694338600) (lf 86871619387416) (lf 12617859114))) (node (node (lf 13490266249) (lf 57729796874309) (lf 139104933028083) (lf 1638472)) (node (lf 10330573028832560988168) (lf 974919) (lf 1148555360443547838) (lf 8265042167208377647162)) (node (lf 128104984289445) (lf 193520556818512) (lf 3359063) (lf 90169885884436)) (node (lf 136352328261784) (lf 16040960235) (lf 136349643374616) (lf 15839232108))) (node (node (lf 10671480967) (lf 647243) (lf 16712130803) (lf 131954818023496)) (node (lf 19059130388) (lf 5973385289) (lf 3473693) (lf 720657313366704136)) (node (lf 164933992316964) (lf 1990891) (lf 3211625) (lf 828753601639153702)) (node (lf 1564735) (lf 1135039063399416036) (lf 7379562404179991855128) (lf 1564735)))) (node (node (node (lf 10000343173) (lf 175926222979120) (lf 62129856946257) (lf 109961766567966)) (node (lf 14027202721) (lf 7583965257) (lf 8389615675) (lf 109963645616186)) (node (lf 15101075617) (lf 679963) (lf 3506491) (lf 104464343203902)) (node (lf 4362477609) (lf 7986864231) (lf 3375485) (lf 1540256))) (node (node (lf 40134926082057) (lf 125908377215173) (lf 1085498367650955440) (lf 109962437656616)) (node (lf 2080579607) (lf 64327135043605) (lf 1139548161054703836) (lf 138551887888456)) (node (lf 31338833158153) (lf 794719) (lf 3391821) (lf 792721504877281294)) (node (lf 16241811602) (lf 136905372803301) (lf 8264852997332330070040) (lf 8781505959779352690736))) (node (node (lf 10403029131) (lf 99135754527527676485877828) (lf 136905641205973) (lf 1966192)) (node (lf 7969822190145161576596) (lf 1777875) (lf 3178761) (lf 116009215361044)) (node (lf 8560118009301034123428) (lf 1013431976714764448) (lf 3490139) (lf 127553281785876)) (node (lf 11585104751532957909018) (lf 16846282987) (lf 105563317338136) (lf 129755526299716))) (node (node (lf 13892837519) (lf 182526178623562) (lf 17114783975) (lf 116562057658446)) (node (lf 10551960965571011592206) (lf 6510288921) (lf 3408159) (lf 792721504474628104)) (node (lf 16040468647) (lf 7047258181) (lf 3162479) (lf 882798996190953514)) (node (lf 69823216705567) (lf 138554573168868) (lf 8265096191712208519192) (lf 69823216705567))))) (node (node (node (node (lf 1138821) (lf 17114341567) (lf 140203907735787) (lf 8855193846986918133790)) (node (lf 14026924169) (lf 8191291231262545068174) (lf 13872496543862660726840) (lf 136353669906516)) (node (lf 8191210140627843072142) (lf 14564368585) (lf 3309863) (lf 1098966279136378888)) (node (lf 12819193999) (lf 16443580645) (lf 3178869) (lf 828759099197292592))) (node (node (lf 13221601413) (lf 106115557171377) (lf 62129722695729) (lf 138549069316126)) (node (lf 12013707411) (lf 15101206735) (lf 16980598971) (lf 136351925076026)) (node (lf 15302172804) (lf 2056413) (lf 3506497) (lf 134151157153908)) (node (lf 12953460905) (lf 15503777959) (lf 3359103) (lf 1062977066146562152))) (node (node (lf 9740205152083657170948) (lf 125358554259588) (lf 9224480056519836713138) (lf 8264979106917989695528)) (node (lf 10671546515) (lf 8117540287063797563540) (lf 2089087) (lf 139651802185806)) (node (lf 92919941079177) (lf 1827023) (lf 3440975) (lf 792721505279934484)) (node (lf 66524816023577) (lf 136904835670185) (lf 8855193843688383250456) (lf 936856487249707076))) (node (node (lf 9463480452) (lf 8560262142083443769540) (lf 1135041812513980628) (lf 113262180548666)) (node (lf 253979) (lf 2023647) (lf 3293455) (lf 12617777235)) (node (lf 1342130966965346314) (lf 942183) (lf 3473761) (lf 882795697656070180)) (node (lf 7010609527555859234970) (lf 1941613) (lf 138548666662936) (lf 7010609527555859234970)))) (node (node (node (lf 80273610948740) (lf 140200551866527) (lf 16175194319) (lf 116558836432926)) (node (lf 11879424137) (lf 1712209) (lf 1121531563521802424) (lf 136354475212896)) (node (lf 123705863954585) (lf 16711950553) (lf 3178801) (lf 12617580552)) (node (lf 16040583335) (lf 15906676933) (lf 3375481) (lf 1062946279820984368))) (node (node (lf 1006706695) (lf 869299194305052832) (lf 132507192107241) (lf 9297996769550045495326)) (node (lf 117108257235091) (lf 16174948553) (lf 2072701) (lf 113262583201856)) (node (lf 1384489) (lf 2056395) (lf 3195205) (lf 11812306992)) (node (lf 16174817457) (lf 66527500509225) (lf 3473791) (lf 16375873652))) (node (node (lf 11342520453) (lf 1646665) (lf 68727329300565) (lf 8855446054063609479208)) (node (lf 10330428896601853558792) (lf 974937) (lf 14093884494345342271550) (lf 139653010145376)) (node (lf 128105521160359) (lf 1585320401457315920) (lf 3424597) (lf 1062937482922655764)) (node (lf 136902151184537) (lf 7315742795) (lf 116558433779736) (lf 13960183888))) (node (node (lf 1216014782356905990) (lf 8560262142083443769480) (lf 8523800691) (lf 109964048269376)) (node (lf 10671579275) (lf 9076798002143725928598) (lf 3375389) (lf 122608164405296)) (node (lf 7315267627) (lf 1990885) (lf 3162467) (lf 11007164452)) (node (lf 138551351550138) (lf 1024109) (lf 8855274908481676066840) (lf 138551351550138)))) (node (node (node (lf 4630585349) (lf 35738356228145) (lf 9372026984762366017742) (lf 138549069316126)) (node (lf 14027202701) (lf 62127843434569) (lf 2056315) (lf 138555109113976)) (node (lf 12953329817) (lf 16711884953) (lf 3178809) (lf 93469226926122)) (node (lf 1071961176731369614) (lf 15369543845) (lf 3506553) (lf 1044936279357980728))) (node (node (lf 11208417415) (lf 5704851525) (lf 132507057660081) (lf 9298086841542593069086)) (node (lf 116558232961156) (lf 1745107) (lf 139105067180221) (lf 138551351017536)) (node (lf 57727112241161) (lf 15101305045) (lf 3424585) (lf 738678309348737038)) (node (lf 168232929878034) (lf 108807751488355205487591464) (lf 86871619387416) (lf 12617908272))) (node (node (lf 110512261243017) (lf 44535120437257) (lf 136905641320661) (lf 1687630)) (node (lf 10330573028832560971784) (lf 581655) (lf 1148555359906676926) (lf 8855337980866691924032)) (node (lf 101716168319113) (lf 123709890896033) (lf 3424599) (lf 96766955749396)) (node (lf 136351858360472) (lf 16846266603) (lf 138548666662936) (lf 15973449838))) (node (node (lf 1302671) (lf 13893197963) (lf 17114800375) (lf 136352864600136)) (node (lf 2326554) (lf 8120901717) (lf 3490077) (lf 738678308946083848)) (node (lf 11879669927) (lf 133056612319460) (lf 3228009) (lf 1098969579281874982)) (node (lf 35738356244511) (lf 131957302051044) (lf 7600923333064909127704) (lf 35738356244511)))) (node (node (node (lf 11074084997) (lf 106115691421881) (lf 62129856946225) (lf 113260301500446)) (node (lf 792721504878035080) (lf 7584096337) (lf 8523833403) (lf 113262180548666)) (node (lf 1008911880453079192) (lf 1007691) (lf 3350935) (lf 107762878087236)) (node (lf 7583703081) (lf 7449927719) (lf 3391869) (lf 1062953976402378814))) (node (node (lf 9740061028098481635332) (lf 117111478853765) (lf 1085497268139327664) (lf 123156577386536)) (node (lf 1677910023) (lf 12544308436063486623812) (lf 1139548161054703804) (lf 139651399532616)) (node (lf 57727649128457) (lf 778319) (lf 3457357) (lf 12617629710)) (node (lf 133053390676114) (lf 136904835899561) (lf 8855148807692109463576) (lf 104465416306736))) (node (node (lf 11476770955) (lf 99135164195684672269221896) (lf 139104664461525) (lf 2031736)) (node (lf 7969822186296669536392) (lf 1827033) (lf 3227913) (lf 87970863112212)) (node (lf 8560081976655523119240) (lf 1013431976714698912) (lf 3318163) (lf 747687708834709540)) (node (lf 11585104751532957843482) (lf 16040943819) (lf 109961363914776) (lf 130857722298476))) (node (node (lf 9597722761) (lf 1695823) (lf 2039929) (lf 136353267253326)) (node (lf 10551960982613777399830) (lf 8120901705) (lf 3440927) (lf 828750301493657608)) (node (lf 16040583345) (lf 7852630117) (lf 3285391) (lf 1044928582776586282)) (node (lf 12953575611) (lf 1957999) (lf 9371954879332323426328) (lf 12953575611))))) (node (node (node (node (lf 1204357) (lf 140200686117023) (lf 16175194347) (lf 1294366)) (node (lf 11879587983) (lf 8781650092566125297806) (lf 13872496542763149099064) (lf 138552693194836)) (node (lf 8191210140077751713934) (lf 16711885013) (lf 3326247) (lf 882808890184990728)) (node (lf 16040583339) (lf 15638241477) (lf 3195253) (lf 855780696961564720))) (node (node (lf 11074183301) (lf 106115557171361) (lf 62129454063665) (lf 139648580960286)) (node (lf 1220629) (lf 16174948559) (lf 17114816755) (lf 138550948364346)) (node (lf 1324114368224616454) (lf 1810587) (lf 3522881) (lf 103365100011556)) (node (lf 1450153) (lf 1908841) (lf 3383707) (lf 1099005863165591656))) (node (node (lf 10268778631) (lf 5302198343) (lf 2007157) (lf 7600923341861002149928)) (node (lf 10671546503) (lf 9003002018649834406036) (lf 14093884496544902529118) (lf 138552693194836)) (node (lf 128104447402149) (lf 2089183) (lf 3457359) (lf 801728704534691860)) (node (lf 1405189058262794264) (lf 9150666052579048063176) (lf 1245208) (lf 1044942878306795588))) (node (node (lf 1171471) (lf 7969930299079227113608) (lf 1135043461982748884) (lf 116560715481146)) (node (lf 483355) (lf 2023623) (lf 3375385) (lf 129757338665068)) (node (lf 15772115115) (lf 1594336947366314084) (lf 3490145) (lf 1062939682751217700)) (node (lf 9224227824150620029098) (lf 8389533805) (lf 139648178307096) (lf 9224227824150620029098)))) (node (node (node (lf 1089541) (lf 17114325151) (lf 17114718443) (lf 123155906297886)) (node (lf 14026907785) (lf 5436465225) (lf 9187586568371679461560) (lf 136355548954736)) (node (lf 12953329823) (lf 15101272217) (lf 3244337) (lf 87970863480852)) (node (lf 16040386703) (lf 15906676901) (lf 3408249) (lf 1098975076840013872))) (node (node (lf 2617319431) (lf 869299194036617376) (lf 132507192107217) (lf 9371783745845017919518)) (node (lf 117108257235077) (lf 16175079633) (lf 208915598884980) (lf 116561118134336)) (node (lf 22542605918217) (lf 1663131) (lf 3293509) (lf 129754989690988)) (node (lf 1974449) (lf 108807751488355205487820840) (lf 3506559) (lf 12617809956))) (node (node (lf 11342651529) (lf 40136939708425) (lf 13724936103172250681444) (lf 1523770)) (node (lf 10330573011789929414664) (lf 729111) (lf 140204578824383) (lf 138555109113976)) (node (lf 101716705222821) (lf 1585320401457315920) (lf 3473749) (lf 1071944682177413140)) (node (lf 105565532782744) (lf 7449960491) (lf 123155503644696) (lf 15570796648))) (node (node (lf 10671480971) (lf 8560262142083443753096) (lf 8523800679) (lf 113262583201856)) (node (lf 12550660251) (lf 1777753) (lf 3391773) (lf 87970326577160)) (node (lf 7315218469) (lf 1925351) (lf 3260771) (lf 765703206855852070)) (node (lf 16912982202) (lf 139104396091627) (lf 9297996766251510611992) (lf 16912982202)))) (node (node (node (lf 4630683653) (lf 175926223028280) (lf 1974385) (lf 139648580960286)) (node (lf 14027071625) (lf 62128917192783) (lf 8523849851) (lf 139654620758136)) (node (lf 15100813465) (lf 680011) (lf 3359035) (lf 96767761809456)) (node (lf 1071961176731336846) (lf 7449944167) (lf 3187075) (lf 12349341752))) (node (node (lf 13356032135) (lf 5704818693) (lf 1085498367919587504) (lf 9371954882630858309662)) (node (lf 116558434312324) (lf 1990867) (lf 139104664527037) (lf 139650862661696)) (node (lf 31339370061861) (lf 16980386013) (lf 3457353) (lf 747685508603494414)) (node (lf 12483715218) (lf 108807751488355205353373736) (lf 6862900447727854010392) (lf 8560145030894435418160))) (node (node (lf 1812062219) (lf 57729259970569) (lf 139104933028069) (lf 1736788)) (node (lf 6789122479188201341064) (lf 974871) (lf 1148553160883421374) (lf 8855365002464456196160)) (node (lf 128105521160357) (lf 1013431976714764496) (lf 3359067) (lf 101165002326036)) (node (lf 34638576115755) (lf 15906726091) (lf 139648178307096) (lf 127556100358206))) (node (node (lf 13892837519) (lf 1495254455284219972) (lf 16712130791) (lf 138551887888456)) (node (lf 2326548) (lf 5973385241) (lf 3522845) (lf 747685508200841224)) (node (lf 16040468651) (lf 7315726437) (lf 3309929) (lf 792727003643379754)) (node (lf 69823350956091) (lf 138554573168874) (lf 8855301930079440338968) (lf 69823350956091)))) (node (node (node (lf 13221568645) (lf 106115691421873) (lf 62129856913489) (lf 116558836432926)) (node (lf 936845490254889096) (lf 62128917192777) (lf 17114833147) (lf 116560715481146)) (node (lf 11275640964) (lf 1007643) (lf 3375425) (lf 114359947853904)) (node (lf 7583834161) (lf 16040927463) (lf 3416479) (lf 12751994942))) (node (node (lf 9740205152082650513412) (lf 125358554284229) (lf 7852679219) (lf 131952670539816)) (node (lf 2080563219) (lf 12544182333624451366932) (lf 1139548161054572732) (lf 116562057658446)) (node (lf 57728185999369) (lf 1040479) (lf 3490125) (lf 738678309751390228)) (node (lf 1515577) (lf 136905372803273) (lf 9297870665461944008728) (lf 12617973816))) (node (node (lf 13624254603) (lf 99135754527527676485877768) (lf 1135043461982863588) (lf 2064508)) (node (lf 7969822190145161576584) (lf 1777863) (lf 3293449) (lf 122606285127700)) (node (lf 8560118009301034123400) (lf 1013431976446263456) (lf 3375457) (lf 765702107344224292)) (node (lf 105016045559987) (lf 16040943787) (lf 113259898847256) (lf 105016045559987))) (node (node (lf 10805698701) (lf 61028331806735) (lf 66528306077753) (lf 138552290541646)) (node (lf 8191075032088930599054) (lf 5973286937) (lf 3490079) (lf 936836692550746120)) (node (lf 12819194023) (lf 7315693637) (lf 3342703) (lf 1062942981286101034)) (node (lf 106115691405471) (lf 69826572574799) (lf 9298239960631389061144) (lf 106115691405471))))))
set_option maxRecDepth 524288 in
private def p14148 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd1c26a41058692041207fc34901fd04061a4810082070d2408144d3868e134a26bc34709ad225624f88c29123123424588c508e62252083c349020d21be1a381f310dd11ee12482a304d90d3617d833b01a622441a6439f88f60e7a45dc0db01be02b4023485d8692217227cc4f90b4e22ea29fc5690a7d23c62a085a09083210429d48ef81ca03ca427c475106b0d1c25588348a97152c12d43f98676213a037c06f00e600321a8c33b06a1059e0b383f88b3b11ac24b82f50896120c2c7859f0b3a12ba476c58f090123ae1a080bb01f91fc6055887a8a6b029c44144a3814e036a250c4a309420dd2294c5930a690afe15980ab10f61fc415f44f78a5213da274c0ab019a13a443d48e9866e2262467c49f119d218e24f886291670cfc24e88b28b4b169c19f85a50991239e1a1882290c70d1c43148e5868e11d443148e3893a039c0fd8837906e0b3c16681e291330d0c088889891c30d24193820f0201237e15982be91bb0d2419b830f021a0d6a465c8cb0435236e1a182af06ad236616b848491af209429048d587a6229a163c307058d234e23a848c8a030d0428048d181760342277c5610b3e13bc07a48cf83e623222a8c2e901b115062b4855081ab169c2a040cd81aa0b3c06648158686043440a48c9868e2322466c31f01e5232e06884eb0a450b1e15a82c69193102c26a45818b061602463c2e305d61232462c47707721222461c34708ea134a163c459058d227e17b889e8acf159c2b485250435230605580f290430d04410481f83ea02ec10b881f108522fe4228520917b07ec0f1c33f03c5212e19f884a91370cec24b889a917713b407a48b989ea15a42d041e383c603f2450c347114122de159844b058122d6180844b105d22ce23581f71095207640e82189163029c07948af86862262456c3b50b1d011e0258047001920fe235883e90570cec17c882a8a33167c28c48ab8b1e120a454c40f114d154e2d3855305b1229e23c847b06e922961a182a906160d5a293c5290a4d228e2d685478b06151a450c49f09a5227e05580d0913b0be41a8489b899221541a84899855e0d7244bc2fd0752121244ac3bb06ea0fbc25184ba8fcb0e2409041ff869207fc3f242c786720b1a434c51f0a4a169c2b484f90ace21a407e4807856a201a280c84f017615ac07e85290a01224e17d884f01a222462b184eb8b2613aa447c59f0b3a12c2446c5250ad2159c1a84821904203f240ec81d0b49222e1a482090fc921f619f887c902b082440a4889868e081c080833109a5221e25484a706e9221601080b100160192400c2b51001220e15a82c687e70e0c1f942c3856a0b0a440c5690acd21fe1e9842d101d029605281b690fb0bec42c835090f7039c079487981e613a641284e89033039405d881901f921de0f380d090eb02ec421487383e60862438c347041e21be20584d690db0d1c10784d2880b0eec202486b89f2169c28f821890d30b3c1a8486788aa116c432c40f08220dd2431c40b09a120be05582b3105d218624d84ae90bf0c5406d4837867e0d442af85a709f2169441b4849867e2122426c34310992176076806f01fd20f617b82b31079216e3f18859842e159c2b4852490af0c441df849090ab157c429c5a70b4921462af87e2907307e441c484f85f60d42426c307066a0d6a425c4c90b4a169c28f82169093206c41f859d059a167c2b0835090630d0c4184847849209b2422c59f0b39210e1a081f501d203f22a5c54b1083167c299482d862a0734416454d8b26153241fc33f092e206c264859d0b3e16a241ec2c101a220ee2a5859f09d120e619f8497103616742cf84fb0b5220de07e82d7099120d610584d2906712ac23a83470402134a418c30d104520be160854d0b2613c4079482d8216030406d439f873e1342415c4af06a21fb63f6859c880b11d41a383b906ea12a420284d087b70ad422d83db06e920a6229845706e913fe2b484fe904f1fbc07948258b3e13ba411c33706b516562b385690b29208610b881f89f220762d3851e9037125c257481981e6205e27c85a709d9205606087e487f70d0c1fd4813860e12321d2c1c50602034a01bc3a5006d20460108064901f0e0c1fa480d87b2202e02e816890130e4422f4807866a0b1a402c311078a123a297c55d0a5d1f8615d8238892707d43034037806e04aa245c48b05c2124a2bac5890ae9161e25c84b50fc114562c385990ae5130e28a81a2897b12f419284c28a07008c08f43d78b2e140a1eac3d507ae0cca28ac5030b2e1432289c5130b2e1452401c02b072a090a400c307059114262cb85088fff0f641fa43e380560e54091406387c6018c0b443fb866a0c0c1ac43f787ee0dac1fd41278062049a3fec5a709f11fee1c684ba8ff300bc13745378b0614da3fbc34306160aac1ac47f58c16184c1d486108fe70d0c186835a8fd70d143f5441587b610521eec0ed001909be1cc812884d309bc16f826887b70f741ed8332876f0c4c06f43b58b3e152a1b0c3b706c20ed23f8c54d0b2613c23f7c4ef0fdb167c2b047eb84920a223f4c4ab09a9079e27c85a709cd078e26484ff0ad216ba070c0e703b5035e07082e301ad01860f1806102d107960f3833103c91f9e1c283c68fcb03bc08047e386760bc41a8434d85f60d323f0c05b00be0cca3efc0270249) (q (ReplayFast.packedGroup 6 0x195c055882706a105de3ce85af11420b84473849f09aa11a40bb822f037e102c20986390cb2196c2ca865482ef06e40f4849f09aa05dc327879f03af075c3c1406180c60f7c03083328f3b01343ce459587560a5c17c859509091e760d2822e85930ce424f88a708ba0b2425d45af912a19722d6c151023d0b2617082c3071a229a0dcc1e903721e4a13cc38f0241008601080b4809b072402685c6847b009c01582c4809b08f42d784790c0e081c026423d8b5a196417d85af08f2072c0df865d0c0e198408783f908d6157c2b085630a7615b42418485088e256c17180b90afe029c16488830672197c44d81f300de09e411e86528b5f16b432c85af0ec70be41a88561104a1c6e07280f48b5f072c32e45ad823611e418ec303066a0d62140c31d0501110e2d6854708e1110613983ff04f616bc26343dd8716117a1e1c2c30786220a0dcc1b90886110426943c3805202c21a6c71b0ec624b43ce404d821e0132143c2ad078609b2026c04d00dd06c6144828705d20cbc083404d8362080c03a896b0206013417183270677008401282c480df0314037415d87060572037c06f018a041408180c707b90136062896b00ea031c081809d01da01340064317914e135a14cc4d31152135213cc29905f60cec1a6825104ae154c18b827888f3072423c85c692b7043c4b5447988f2256c32c497181de040a135c2e305d209aa4adc65712b606fc05589710c0e043c3a8497181762512111c2230f35031607580c50201259e26f8576911b15841fc428384e60a0a23cc11b12cd118e450849f08f212fc23184c088e30a6c139824708e109de14d8273111a09da4b7c075020525b6152835a92d7080c444c0750209097612e835905c20b8c444425d864e0c94103825d040e134a4b4c30b05560d7a4b3c65712b607244b2c5c712c702ac3a849618ada12124afc3e7093612c24aec30b05520d7a4adc1c901650c8619085a092b30fb4258495785c60d624aac02712a70e4c09245fb85f217ea43bc0bb10ee23aa2fdc2f5060217ea4a8c38f0249253e11a88de929b23c440d40d1860215b4275848505ae03424a5c3ed0fa1252632e844b0cbd24f649e856e928f039c07a40b789ea146a059c0b7000e02ca4a2c0ab0afd250e2ab84ec80930124006493b815624ea4a0c87b0fdf1fbc1fc493f81560fe449ec561104a23ba49dc82707f124e600f8244926f102c26b493588160d72499c1fd045524c6102841309ad24be0fd849d106d24b61c7892b80460492231c38b08c524a61c583d306e9249e10284d2920703a448149258782122a491c38d048524661d482fd08d60cfc139824707fe0a042a28547123216b418c84c69243039407e424b84960bb23edc2350fb516be29f85ae923315b429482d9090a097c05c81bf1231247e16c85aa923b0e143f3837108bd246e25584d8923300e406f4917863a09ea48ac5a111020d4a489c025048124461238598918b231416043cd879a155a027c04f01ad243e24f890d88ea1342485c0c101bd24261488598920f0ff426c490587a60fd2481c1fb11d5228e012824284c30a0445184c684bb0bac08040d385fe111c165823304c2034c12e486d893e21b2480c3c5077a090a41dc20f0956134a066c83b019923fe18f84c88b130c0c2c448fd88d6131a47dc00b0161034e16a847f01a523e623584c88a6b111c29a48f7803e090247ac30d06bd23ce186834491b301e414344b5896a0cca07dc35101ca157c3fe80fa88f7014c23d485590aa0d4223dc311078a11ea462c3b5117715841a84277846a237c13b853d0a9d152e11a854b11bd210612d884104ed22b605180fe9157125c264489d841e22522cbc311078a165c1354467915a0af2230c46706da118241ec2f708960b0441e83b505ae22aa449c3870485223620c82808ff313ac2b6830111b2227a2d3c05d00c912063fc84808b3f15b42cf85a70466111c165486987be05a240cc02b072a04922cac595069d1fe6169825a8b4f0ea4243459f8a5215b41d4825b05a612122ccc2730501165e173848e8b2709dc18e84b08b2300a4121447187fe0a021b3c47106cd006e00d801f0589162e05382c88b130cd41a2453984ee0a0406a853887b711541ed4583861222ea2bfc33b112515f619d888c8af70d0440c4579867621a22b7c33b113915a609a87f885830acc16042bd85660af21a9c33b06a5132619f84c881f70d0407d44cb867e132a263c33f098d0a0619e828085070cf414143218ad20c8227ac56909e913762c484dc8a5b1664296453d8b0614f2285c5830a150b662c982d88adb164c2c845558b3e155229dc59f0a75155e2d385568a2f169c28b451d8a3a15fa2aec51d0af114c628e853089cb157427244df8aba137a238c57d08e115662cb85588ab7165c2bd44e38b2e138a238c58b08e10d9e2b783668ab315b41b343218ab60c822abc557064115562ac832085b3155416c48bd88d6127407488bc81fb0d0407e434f86760d3a461c00b0379133619f84cc873f0d1c1cf4823893e23223f4c11b115d11161a3882286bb0d1c3f442b7856e11121adc34306b90d661a1835a86af0d0c1ac434586860d5a165c2b505950b1615a82c485930ad41644285868a0a121afc34306bd0a1e1a2828685130d14144428b868a0a2a26cc34709b113461a384d089ab) (ReplayFast.packedGroup 6 0x198448c865485fb078c02886e70be50b7e0f181d100a20bf415084670cb50a8616f84e705410bf632d81d103c6014437382df119e0a8216fc1bf009e24f432c42a1842e1494440856f0cb1078e2c7805105420b7c07285f505fa139c0f183a909f9078e23385d103c61a4a273c1f90cc10b7e2fa824d00a211f424f82df082e0ea42f983370f5212161cf83c70fce12ea16fc0510542119c48880510542119c24282df0d45121640f85e285431d8c4ca8251838a17820f1c0bb05fa0d0423581f90542078c2c684e706360c7c12884848a3b067c10c43a5853e0d3a128c3a511f2094448f45078a3a141a0e8c1d10c7113f610b882112c2148a18cc027023d07460e1847d03a1078e0e280bb05fa0d0423582a103f2078c2c684e711d60c6424283a5130213f20f3c03b03cd17d602885f3066e1fdc32945f38ec619620e8c1d10f2d176e45888828aab067c3da454b83f21552233c337115d0dc63fb85dc85bf082c22282e1114109ee223898284cf04c4094424984920a22057c32509a501464cd86b50d62266c2ed827b015e112c028854b09021aca028c44b061e0aac02886b307ce0dc416f862f04cd0dc617a844b06e1099e16f80d704ce06fc233454b93361aaa1b8c0a70a9622da057c0af13361aba13dc6b11332176a057c99b13521ac423e827b07f60a3415582af054a19b435586b307ce0ea42fa80af06e217ca2fac303100e24742f9c7a706ba1e9213dc3fb051a0aac15782a50cda17dc2f9827b0be919b6223882f046619b4338866f07ce0bf41d48273130900ce019812a93570e341c582c28bb7176c4d4c99b0d6a039445a89a884bf032c12f49a993361abc18e86b18ec6266c35848b987da03d445c84b08bb7266c2ed49a787d61eaa4d2c44b0901207640e85489347235c07a45598ab2161227fc0e909fd26862258860933f029c0684999861e262a233c23308cd14de0fa8998851f08d429b828e933b067c10d486b90d603f2024c4f309ee14f42d18048922307142f1428f851e24424cdc21303e21e6a49ec0a71279266624d8487095d265e15583fa932b11f44bf4429833e10a24c9c5a310c126460e288d092c30b5c4b0480984262642162c2c51012220a4c8c1eb0f35263e45c80f484f70f9c13d84b2931b068410d498b855e0d7a240c29b0901262622587ac930f11843d6458f838a171a2a3c1f50c9d14de2a385368a9f08d429b4481846a0ea4240453785ea0af2240c2fd057a153c1da85370b1e12024c2c247108114fe16b884284f709cc14d85a10a7e09ea49ac20b1269260e1818806904f209c348498184a20b624bfc1d30f2d25460e2830108d607e44a8497d82d61eba1e3c383078d010e139804292f707e4366497985461faa2a3c5470a9d12f60e2881e847f12f411f4951890616343fe885311fe23aa22fc02712a10dc622f8371105d25c61ec81689127105c1d584d488bf098c44943dd85ea22da1b8c38506e2117a1aec35d07b90b7616e833287e30e2c1c682ca86bb0db41b983f0840308041ae49378896195a48bc407032d23ce1028936917f112c40d4071849201c2413c44b0d0518be1d3826c8aab07d43544045904e01143174487917e0862150c7fd10a6121a024c9170961007e18582a104920994136801f009115461f384b2890f07e447c831f11d5079e0fa80bb12d6079c1d2446785ea119a16fc2df0aa101160fa88f280870acc2aa400180860004022446788ce121a4abc20912e121b647382e110d904160818105064e255a130c46b093a0ffc1304299893e134c14c82e1037125de082810305c60c9c1ab428980f2104c144432f854a0d5c16f82e3050a0cbc07f48f383ee189a41cc0e5107104060608100881f017420745ad803a16b2469c30d11a507fe06081fe8dd70c0c3754463861e118a12ec11304b920de19b88f28a9312740fb88f88a37125c0fc883689ff076c28d851909fe16a42a4497582320c720ffc10b03fd0b463fe83410936210c07482d10aad14e6139853892e7042406080df10ba011a4b7c20502ed11061498440905f0c0c19a82c28ddb0814117454b91e212ca1dbc26b076d152607482ff83f6132413ac2d701f9048e0a9812280e301c413a828484ef091c17f82350156237c2a5854901aa09da375c33505891ba617b882e88530fa421446e7861e1112371c6ed0dc61baa204c1fd10190916012838d0489101e204840706e9057e0c6815e8dc705ac3744479804611e2091c3890046048a370c6e10dce05c4371496b81d223aa0acc38902b2007409143c9879223561b783f491530e8409548a781ce22d2413c1f903ee1862094c02f02511fee2108397076100c60188129873a04a2137c03104dd1e761d887298aba141a1acc30f06b118ee18a84908bf7200c121801f02c116be101810f12dd0dc61b884550fcd1656183833908b20b0a06cc309009602bc06c4431871e0fd2207c02300c90f7e21883f482ef05dc44a81ab07be103a25ec38d072212f226ac63f075218ea1efc33907bd1306397872902de1c9a23cc38f02450406085810088c70464473445d87260482207c22d045604540eac47903a90f7e0bb88a105c2127c26a889508c613040dc88d4859301340ea41b9867211743fd82c282ef05dc0f4849f09aa228444a865d0c9e039c20781150236171c16485fb0cb2))) (q (ReplayFast.packedGroup 6 0x1d8438b807d0ee2008c09f814312a61e143c7847f05420ecc2ae874482af010405a815702821c4c040873682af05bc02080b50e6a05e43ae4041825a0104000816d02de049c0ab857709be0d840a48377805a00fa1b0c00102da1e420abc12d06fe0ecc1d8841902ae1d8438b87710046050c4a9878508fe1e3a0abc15704731d740bd876882af053c0a087730e2611fc01189530ee905260a486f702821bd20a4c14902a21d72020c37f008102d609680b5000205b40b7813f00fa0544046871080fb1c5c03e873a827f1bec37780810de102d61cc825706fe15a4020c3eb0f39004623f837f027e0fb41f5844f0a2a0d82000c0110ef201043bd837f02de1d7c1f284e102aa053c0ab86f90eee1df4000883b04720eba008c041002205bc3af81bf016a047c0908027003a0e243a186f9076e1df409f80cb0b8102d609680410ef60dfc008824d02de1d7c1f280b50056071c2d681410f021df437c876f08fe0e641d982a10e2a08e62b98743004614c205ac16f0ebe01043bd837f0022093409683e50eee20ec01189530f0224ac1c4877d084a11fc1b085730a5a005c3a180b500a61be200bc0170fc101060b788190ebd00460b7875f002208e40b7875f0a5e054c3be81410ede0e640208377029e04b41f286f904ae1de40158781072a11fc01383b30e2a15762b985318a5a02d2297c16f0ebe13862818714872b1d0c37c877901ae032c2e4423982de1d7c1f2883b0046047c0b7875f07ca20ec011877712a61e041be80410df204b427087df07120e543be877b04ae109405a852f0aee0ebc3d68360816b005412b8239057202d4005881089c305bc3af80410df21d0c000801190061dea000c12d02de1d7c1f2883b00461ddc4a9878106fa004429785310aee13841d787790196000412b877d08bb0e2449543af825a050c0ab876f0efa0e6412b842507610046008816f0ebe0f9441d802312a61e041be87e104ae1df41c48124808305bc3af83e5003a05643be837700821ddc41d842512a61e0422e812d028a05543b78779073211fc1d7857107ae049c03e873888bb007408f404182de16b43af402b88ba25541c989531256003c015801d025a1c3c41d87230e3a1bbc0e38141029e0dfc39087130e32095c1cc802f01960104270855d07d60ec2394c7290765212e26d83d70ad11eb623f87788f531eb43d4847f0f2d20f638a816b0e2120ee38b872302da1c52413c11700a12086055883c84eb07e413a457b815607d42bd48078156237a402c339058e11642ca84bb0052248a3f6c1f306bd015e02b88c08fcf158419dc82501ed02f601680bd019d027608d87f2803701d4037833b003602723f2c5610fbb209442280f5063e25623ddc47510091ee608988e68f6f11d441d47a5867e0acc07387f1093a250a3c9c3390665146e072851a8f07045c18e476b81e61d96276882510a6158426482cd06a11d8e08b8830806f045c01b42d781ca07e407a84ed0ffa214c49082d71155159e2b781c30acd1cbe03a80fe89df039427787e2862301d44ab426d862209b2057c475015e1fca145c20d1129041e107807b09b20cb4198828b05d2041a066c44b107d00ee0e080ab00760332395c85907f11c9e05389828b3307d435245138f6e1eec20c87b887bb209c347437983f2039424b884b05ae208206fc44b10c223c41ee40838182037c4b980831159071e0a987e4836b071c28981b4854300441bc8257057608e415083b2898f0354429859905a6131a35ac84512bd15f63f6834e81c3126c07045598afa0862228c55908a11ace08680c111c20d62202c405094e2432358c2f910aa1522357c51f0afa15e442982cd11fd135e23581c510950fc60e288b286bf01d408342ed88ea135a165c3f10596220c18288a2806f0c3c1af4035806e04ac01a82ec82df05bc3c145438f0605bc3b641b5887e06d2238c1f90af50c2e155830b068903ae08b8358810b030406f8973010a03ac07f41e187ce125c238888f0a85033606682f281870a940f040738186042403980fe83af1e7c0eb87928d471c3412b87c88ce3108421287dc8cdf028c078466d82221fda26ac46b0cc112d625c84b4875b224c26a83ad0ce5027e060895a808f030442e80ff013e03ac02346558caa1c9a1f0c3e102d1133624b81f901ca21ac10c82d70999120e18081c5090509ee412884510f62184053827a854711dc239837510520a8a246c3150919195639781710e550dce3b5873f05761d92197c58f0cb90c8e203843685930ce424f84ba8163028c05842858592074a0f0c077065e04441918327050a0ba407f41bd800e00140f0816906e606f2317c2af11e917de055887681a7032c069454b815615ea0eac1d503a501162a58044865f044419745f5840a2322179c2f3129d17ce149891884ef0a4c13b42ff88ea23ca074c0e910a61ff424e82fe8bc70ff42d2c20b123510a614b84288b3f0f0424844cd8b4a147a13ac7fd10a6132c266831f04e9163624b84b089fb05c43d743bb8ab2113a151c3bb091509ae02a826a84930a8c1244071854601c2135c31304d60372273c1c50bb10e963f684b086af24dc32f42fd87d212c216fc2f907520e9414f8563133e167a150c52d0ae5078e05582c083a302ac47740518ca217d416f81e303a2014417e82a1066e0c3c1ab828d054a) (q (ReplayFast.packedGroup 6 0x1d5c3aa856107120ef41fc8753026e18f2069c3470b8e0d5c198807d068e034c06f80ab0cad037e06f825d12820a7a06fc5cd01be174a12ec49f04ba0d7c3428613129202d2069c2070cb6034c1ab8331094e127c192895f0b4213d443d80a7058a196216fc3470b8d034e103834706ae0cc406985d10ba60be41ac40d3840e0d5c198865b07f2158442280e7104a21ec05388610ac613ac2948317060a0c9432e80d30ca50a7e2e7868d114e1a02069c29f01a60b7a1c2c5d3013a173a17fc0e7131e2182125c3030785081e1c3807d05fe081c1a3849f095606b412581d503de08aa125c07d05fe21c417081ad04950bfe03e82ff068e0cc41ab838500fa0c943f4834706620d5c2e3860701ce196418b850105c221ba1c3c2ff00f90e162e3865d06bf039c45a865686b30a742be895e868f01f408a84ab093e07bc3cd4317898e2232002c00511f501f603e865084770c1c11d424b89520c94102840b04960c5a11dc23b08b61222198c4ab0c9d0026183841108ea129c1988325068e21941ed800911050ca617184e1118d092e4d5843704770e1c1c282c280130da4194832507860b0c00480a10476092a1abc49f0cbd01f624f865f00fa0efc1af4309821a0d6203ec4ab083a0d7c24f821303d6125425d87d50c0e0e8c072879b0cb215e41ab82170cb606fc03e830887470d7c19280ea86af0fcc1a987cd0ac2026c42283a30f690c2632e882b0ade0d5c184856087e7106c211848709610d7e1f984ab0662193c32c85c707f2039c2af85610ffa209443a88c10c0e195c107835f05c6131a1f9c4ab093e084c0f583f30b1e11f426743f38cba0c943f9850702220c9418683450fe612ac24f821303d612a404d87b507e61f5425d841d8926151c30443f3882e107421087d307e61f3a283c30d064a236c32d43098612131a270c385092102de43d80b701c10b1618182c4899f074c3df44c7892a0c94412884501e614d425744bb899e1f0a0aec38f02b9128e0cf865a893708d4420439d81ce05e216ec41d0b1904ce099826e85b70b6c16e4313873a00c428384028387070c30140558626015442343a58d0e08d433b434f874a0d3a23bc83d0e2d0ece225854e869307e4357432b85e211da143c0f90765078e17b880681b30bdc0f1405380a60a1a037c0c101b201ba081c121023e0dac002816880c301d4101834902060c9c195833100c206ac0cb41078826041a242c1171331042e0e683150216242a0cdc19b0acd09d62a285ab04e911fe0df84a288ef02ac46243bb81820eea077c0ef04120d7a106c20d01de20d4175835e88bb046c317443d823625a2057c20f015d10962b0884505f9106608a81cd045d101608d831c87ff04644cc43e585ea126c22583b0877f042406083be87bf1fbc3f843d590f613dc4c943bf841e22221ddc109111105e624d833d04e605e21dcc7b30f6a05b43e943b78dd6255441743b3869604721d8c4af108a23b21d7c1ab0dd90e8e20e84b0872b07dc1bf4391866e0c3446d437f893a0ffc265436f88ea21c21b2c1c113190d86072887911a10c86072822f03e613e44754311866e0d12076c203006b043c1a48075062216bc4ad81ab06420cac07682e305d600d41b783a302d20652190c10f00ea0c442d781ab0322065c076886885cb044443642a982220c420a7c14f0f710a861058298852b236c17088628503127c2424275848e0a541ff828111f909b60f1880707020eea132c27510a109060608109111508f6186859e84730a4c1f384970b1a0ffc263859a82f30c844af416f81821cba0abc1f7103905560e28820804f07e4013415181661d420a7c2e312b50526088862e81970c3445282a9077e215c19a848b05ce032a020c04111ee035a09fc2a5006d04ae11e895281fb071401340cb84ca09b41c88938816b039437440b181ca23bc40b80fc813311dc1dc8490811f10f4494843a801f0ce415a859508b20b1c2458813070e00a4172847708e602c41ba84a1001d01f623a84050c75010601482408057045c317402781ca0bdc2fb4023823625b200bc0e510ed00461578588801f0f5425d400387a60f7a000c16f0eda000440c87a0800300040b6816f0006003c3b680110e2e11743c54011829e071c2818720801f05bc3b68011000600040b680170f161c840078885007208cc1db865304aa02543d1400f8046254c3d38795007208cc3a580d701960aec3d4800e802f0f9422e81c710750046001800102da150c00886fb0dde048c380401182b21e2c0468720801f174c40085cc8007000c1298257001e004437780990e3d004604680950dfd003e001825304ae00040b687170df6023c3c44003800205b40b7800f00061d8428187168007150c0078503001e150c1bf83e50056047c2d681210e4a000c01386ef06d21c3c00b852b07ae15a40958712801f00040b78011001e0054020807d0e22023437a407d808205241cc812d06fe05b40a7815112a61bf409f8705024e11fc3944041825a0dfc0b687610df6254c0a2807d02aa1e3c3b8878508fe0e643948126802300040b6816f00820d941cc80b50ec21c5c3b88023028605144a987850df600443c740b580820e641b2816f029202d40a781410ee61c4c011895300221dd205ac16f00820e641cb8238808304b41bf800102da05bc02080b502ae) (ReplayFast.packedGroup 6 0x2be08880ae81a7015c06a81510cb6034c23a820f113a041c2f282f106a215942c08561108a11d44af82fd0bd21254483842881a70a2c2ea80d308ea041c17883510ac2177c14b817681a70a2c2f282f106a2034c2b0415180ae178406ac7b701aa0fe42b088250fe2196c070889d0d4d03861fc85610156034e412884501a5035632d80d5113a1b2a06ac6a10fe213dc2d1895e817f13b441284f70a2e14842d180e1042e086406a8860816f07d407280f307aa02dc27688250ffa14844218217043202fc06ac1a10369034e46682fc80af171c02b889503e6152c069883705560a9432d861d04ee186a069c0ab04260ae408e815080af213c02b40bd888e154202bc057056602f406a85b70b7e16f42dd80e702f2034c2dc40d581aa13dc2d186250c32257c32d40d58fe2186205ec0bd0e3613dc2d185e50cb6257c2ec40d38826034c196890c817b039417b80ab0af603cc37484f1088e13ac2a688d105e606fc0e088d30c8a1eec369405788ea05c417883510ac613ac2b083b5104a157c06a8175052205fc0c385e303c608d4055829105e20a0c48480bd05aa015a0c3c2f106a2158441285bf0b7a0f9c0bb818680af078c055889f046e033c0e0803f09b6138c02b806882ff0bc41a88561104a07442f282f106a2158441288ef0cb605de422853b07ce05da0bac175053a196a0bbc1770aa105d617883510ac220942d2841302ea18cc2dc819d0c6905d617883510ac220940e885de82e30bc41a88561104a157c0b8829104e605fc3f8817505a217920bfc2f106a21584412817f0c5616dc316819d81560f9c0c3c8cd069d05fe17883510ac2209407288c105e20d442b088450a7620942f785ed07ce154447781778576164a0b8c2f106a21584412894702e105d62df82b70b7905c617883510ac220940b885e903a218a20b8c2f106a215841da82490bb21a6c11a81e282d7268c4ce416984160a94209828905ce246a0b1c0a70afd04960fb812482b300244864125892e135c17d884906a2226c2af856108da11bc4298845099616341be83cb08a1041610b847f10f5040e181835d13560812078c17f00950086104840d0361002e005802080c708b4204804a809f04540e4804e80bb130c1374033874200ca026c3630805012e3d9897d0f69006602e8018808710243984035867a010a005c00b05bd008e15a8792800b0c5404c882905461232000c207000a119c0d982c501ce0004078849d006a008c2d9860f01ea13b441285170ac215bc3098315083207340f981dd02c6098402581b7097212dc4484023840e00142338659058a039c49780f0800b07a410382c5006a03c4000800508c6008c031868a804706ac0f48207058a00d40788001000a008c231865880470b1407380f1093a00d410388e30f220674300804d009e08bc05381f30ed500162d985d111c6173c19b8023000903c64b7866080c7238c308404b823e0c640254005863a0d2c23188e70fee0d6c1c285cb05de172414683eb12de075a000c0c9058a00d41038105106200041128221001e05640ba40018002041423e80c9058a039c01a820703d212b400280b30cae02ac37480f30e8a13c42a681e30702018c39f812502061d1c096804d087e08bc00e844f02fe061c37985850e821d3c1eb812880c705c4387880d0e99001603182b5067216541638819000a19bc4b883e10dc20cca000c207020a20c401a82c5000203c423b883b1032117c2ca870f015625bc0ba40f18002081c082883101920b1401a82250442003c059817501561c3a000c20700021eac064810502d2003c0598207106200d416284b7125a09140b5821f044203c40bac60d0d02238c34440f181ce081c0f482b30156230436d86dd0e921d0c36f84ed0b0e07642ab827105be03c425a416b82ea02ac1b9874502d61d0a0bac3210c1905a606482c501ce00d4103804d043a08942818177036e12e425b8175110a1d0c16580ab0c1a05a4344417582ee0b140738035040e05d40b48606836f00040de81b70f1906f6000877e82eb081c0b1800102ea20ec3c68503036f05ac3b3417582c6032410384b9096e09e423b888505961a2412280ab06e605ac3a24169893a240c0fd84fb0f0e14640ee816d02d60d32082c0350c0e25bc16282070cc202ec0fd854b117a1a1418e88e30d19018603a8104806b0b1410381e9006a087c0db817500c100d61038203045e013401a41598166258a00ec01d02b2254c245412582d206f4092412b82560b0a103c1e9040e193c0738115021e171c30384f912d5081e10381e90cc2193c0fd810f0c0d098649284b704c10b7e0038064858b07a4327416986d60db4461816884c3114c22b83c10645036606c85e083af09cc12383a90936199c13086888033006403241b7818a06dc0eb410182020c9c18440d788ea0024269404b822a012c06b42b792be0a7448a429f88ea0024493425d822220c2114c499079a12c2113c5990c45088610f8176840f08840bb4205905e16444c1413786d2235206fc453056d034e15288d8813b0754117400980fa0c94069809d00fa034c23a8931040a0bb42088887068e0024103833106ae0b7c07380df0d1624ec34140df81661254073813701e6037c27b8447132504de055867b0d020a5c17d83e9069d037e3ac875101e6089c11488250916)))) (q (q (ReplayFast.packedGroup 6 0xe401a86570cb201241fc8561104a0b1c053887b119a1654119830708b200ec19c808f0fda0fe42b185290abe214c17d887d0ab2132c26481bf038211a41698891091e190432d83a7078a108c12d869a811f0b1c2ca8029014e0c1c22c80b905d615fc0df81c1091e240432040498cb2193c092865e80770c9c07185da806b001432c80c90cae0c1c01d833908b200d4163403b8cae0fe42b088450a76209417d80c9060e084c32f803b0092196a03ec10902dd00e61098039029209740618111015e0aa40f586e50da21aa4070865a80930c1c03a8209035e03bc17580c70092073c463849106521154454891680930c1c1e0848908aa116c203819502ce10da01cc0390cc1011e14e83530ac2209429d8845008d00e644e836f0056002423a83bf041e136402485e10cb6219c01c4049860e19641fc82fb0ac2209429d88450cb6197c01dc0bd007500e6183829d06a61584412853b108a00e42f240478aa2111c01cc3e7007212c201dc29d07ce0d3c01cc593119a08cc2c5403587860284077402b800a195a013c23f017d001632e8035004e00ac02480b70c0e00ec32c803903f209941fe8035004e1f8c2af87fd124202e42b0882505e20c5442d855911de06fc0cc80a7000a037406d83ef012e10e201dc1710c0d00e60248660804f171c01c81bf016e012401d8027016e181a01dc2f7015606fc1b08626807300d405b803907220ae40598213023a259201cc035016e0124047803b0072012401a80b7011e00ec07480cb008e07e42a582d70bc9011e03e85b48077011c31380d90196179c321803b0d79023e0478049016e011c01cc03902a216d2023c34b008d023e01a804901ce00d41e081a9016e0ae4074830d124a08f446d809908e61194047839307160d540ad8437031a03543cb40e981d218842a585e081d307e431040e7878206a4366830d124a08f4157809908e6023a06cc97b01b218da05bc035029202dc32c82f106a2158441289470c9d02de1208035029202da06bc561104a251c2ec40b78b8e196401cc7e30ac2209405580f6806b196c01a80b70ec600e205fc2350f9100e605b8659007213bc3034039877607cc01c81bf10b500e60848038816f00d402480b7017e20dc418825d0136084c1088045033e1ef205fc0b7006a012405f85e10fc615ac29385d90bce07dc28e40bf815612b405f87e70fc502fe02480bf02ea1a8205fc6cd07be1aa205bc035009202dc41888370126026c0cf872c816f19840cf80b7017e16d40fc85e10692086205fc0ab08e2181a05bc5c701de02e415c80ab05ee232c0e080b30c72069c3aa40b58b5216c44128527020902a624b84ed09ee04ea041c1f70c9d011e08386268073030418a885f0106021403a8046806b012405a80350072015c08b8213042201140f68798807300d405a80390152015c353862511c61b2a054c039006a02d402b865b015207dc0cf80d28153186428d86a08073012434c8049006a02d435480570cb60324024862703ea02dc05480bf128d00d601c80d7016a05b40b985ff0bde039c0fb80350b7e03a428f851c806b127406185f9006a0e520b9c0b501ae00e40b6817302eb039c3f881f7093a1e9437484ed09e2145c429854d03ba076c1e8843f05ee1324237826c82e702d406b80390d4e05b60b685d902e6196a01ac0350b5105ce0fb80d3034205d40b985b482eb07dc24b883906f202dc27f80a9036905ce06182390bbd05b624b817301ce1fc40fb84ed104a13dc28b85210b46077410c816d0b1905ce32d80ab08e205ae30c80c304721a7201cc0490da202d406b865b0092179c02482b30072189c06186a901c30e7436240d7816a035c07086cb0fc6158441285e50fe21a9a070c65b092e03842f084250fc5038624b80e10d421fc40fb84ed09ee034c09dc8530b460b7426540d78092196c36885e701c21b32067c94d058102d632f80d7016a033c1548606819f128c26640b581ae012405a865b019e039408b83e707ee067c07a816b0f1a1c8c27981a7011a142c3218703027605ca067c2a90c4d02d615480490c4e196c02485e7007303941a08049056602ac17b80b50a9602ec07984470892113427684f109e613dc275854d0b02168c46880cf03c608a40df8215038200e411986430b2e1af4127825504ae154c215839b06cd035e02480d682e319840b4c6590a36197a06bc65b01ae05a40fc8171069214720b8c6cb033e13320b4c6cd0fc615843ee86d082a3146c2f24107820e24fc2f3410792f603662a585fc81af035c32d86210c4a189c3f184970849035e120865b01ae03640a885a1063e041a06bc44701ae03ba0a8c6e901b217942f385a11035041e25786cb0656179206cc8810a821f8c06c40d78172231c0df819f0436148c29284eb1102227c3f185e080af0424404404981ae041c02481170dcd012608380d700ae1b3c02484850cb50126359819f0092089c06986a480930fa4359862301ca05a436080f505260122083c10700ae1b2417883510ac2209438d8622820f0efc06bc0570ba6015c19782b90166084c0e980ab0ead03563c882150f3d01f6301803b0c35015e02b821300fa239202bc65b00ae03543b1884f08ea084c03e84d101ae07ac0be855481ab196c0cf865905e20d442b5852710e6035a069c2190d6a148202bc05701a6) (q (ReplayFast.packedGroup 6 0x2400b81c50192001410981d303d61efa010c009002e071417180b902c6220a00bc02900921584412871b0c0e005c010802900120904358864e8053003432c4021802e0efc33040178012084c0068017023a00aa00bc009002e008401c800d004217ac00b800904a201ca010c009002e11ac19f80ef05c602e4174802905f201240cd85610ac615ac41285270b86008432d858f1339008602985dd0042177c12382d9063603d2010c2a70041005e00b802901ae012201cc6b10bb100ae02885b4805300342f04017841a179a008c2130b1e25fa006c00d0012084c00888270b8d003600680110cae039401c40118052181c00b88dd001a195c0048011038a02ac015899d06761482008c03b002e0cdc008403b8186002400686570076071402b82a900560ea43fc807a8077030c154802b001200ec273819f010900ee004846b00e6225c2f4856d04e900ae32d88e9002d00a60148017066e03aa014c029005600ec00b833706160014140800d0cae16cc05587f501661d6a01dc6270057005c01582e5002e0cdc336800d0cae00242f380ab038a1fc402384e90d7a13c412b80d08057044400b886d05521aa2014c017055e0c441708863002e23a43134017802e00a40fc82d70012003410988270cae01842f240298052189401d80290c4a00a415480170bca015c35340298052005c0158497001211ac006806f037e070c30f82f50896011440d83b1014e16841d38541057a08cc13583b30c3501be047861e80570c3c00b800d0182043440a8009005606fc06d80a7008a1a7c2a481f70169011617a844b019d00ae04780730d3d00a600b800d0012195c047806f019a07dc02282a90bb1005e0048213002e209c01540178052005c01580e500e9018607e8008805700a4312802b0222083c03040758bca00e6055887900120bd4055899080571b44014c009042600ac41380290056005c01c8009089601bc2ec865b033e14da01cc00900de0abc0d780390816176421d89a1074e166c1f287fd0a7d00e6004844b00de0bfc2f84029801200ac0148213104d00a601580e5002e00a449a80090896196c1f4898f096500ae0158039077e181a01cc02b002e01bc00485b50896083c0888075007225dc32d82ab0902177201dc07d064e03aa01cc1110186112c4c5896911320b8419284d107fa177c14785dc805700ac00b800d001200142258627021a261a015c0170da200a603785e6802f003432b401182220dc2006c783001a0cd4185400d8012171c0e280170052003402b80390c11003600885c7001a005c014809900560cd4002803b0502025a04cc009038a00143fa83a9103e198a04bc009038a001414287c0807700ec0044029802e00242e381c5005200e430340298012171c0e2801100560c0c19a8005042619842228281068a074c04d80970f8200a41d64017801200342e381c50552005c262846b00ae026444b856d018601ee13a8664802f00ac1818111088a1982006c5c700120c040e2801100560c0c19a80050ce6003430880390d26127c2228281068a06e404d82a10cd207d40f380170c7e029c37582850bf5003600885c70012071401582a9001a01ea04cc66300e619e203dc69300e619a2010c07b0041023e2ce8008810b055c004407391660022037c1550011015e1f88008809315bc004400588fa0012023c2f7057d00ae015831c808b07142da403b8cd612f430b403980120c04072895103f2111c3938876806b09fc189402b8022162419a830b0136024c109800908fa0cd408181f10caa20641db402989560c0c0dc85fb076e0582007c1f10f7d0036107829880131974002c005006a00240088656801300d40158783006a00ac19a82b5068600341098029001e196c004865f0072111c41c86608073260c41780a7046600e2004c33508ea002411d830b009100e607280f309e6209427b80390a7a14842d185e706ca0f9c321859305260a6c023403983f202a42664029806a00ac19a82b5068600341098039001f20c441b8459058e1654185800f049600a401d81cf054a026c0518923048624044028369094a105410880450cb6144c33887d68073196c0158035066a00342c4830b0072189c23a8009047601262688867040900e631282a50556186c0f0861c806b003401c802b058e029c32c8607009207e401a404980761982023c6bd08f61b1201dc2c708b20ce41838475112a243c24f82c90476122425f83d3073e00ec06f83748077077c0524039808e05a401c803b0cc1011e00686068077102c0ac40398056196432d865f060e011a01ac8ef0162209416788ba801b001401c800d061a052412e82a9007600d408883fb132e030c07c865b00ae05ac0fb827b0a4216a410b837f037e02142ef4035800a00e400680c304ba052401a403b85520444061825d029203e401d899707f60a3432d804900af1a9c36186bb03ee110c1bf4049892e05ac0fb827b01a6148429985a90152085c26484cb06fe21ec16682d30842097c35c403b818600d632d86c704721afa006c039000a195c183803500ae11641638595005201240608109015a2174047806f001a07cc039821711ae00ea024c2c7014e196404c80490bb102660fb849d0eca21ea02bc04900ae17942f080490bb2125c0fb8765128d023e0df8582809309042e34035800a) (ReplayFast.packedGroup 6 0x191a00ac02b0f6a009c38680050022005401487cf027a192c21087d5030601ea014c02b0022018c01440158e1a1cf4016802b0f6a009c00280110f6204c432580150f9e04cc21085050faa137c3988479120a1ebc1c680130d4600fa00ac70d0f6a1ec409880110706241400a402b806600bc3e687b50f9e109c01380050e1a1b64015803905221b5a01cc7cd0f6a1f3c213800504b21b5403b80550c620a1c3cd4033805600cc0a38181009500ce0088383005e1f3409687b50e1a001403987b0805f0114015c02b0f9e1ed4386873d005a04b40138005002200bc3ea842100720e5c36c81a3071a143428484e30ab601f43d983cf00b2059420088e300d100be017818300220f4c024402f80561f3c3da873d025a001400887b102ba017421089050fa900ae0968075002a051c014c01100960f6440740158f6a1cf43ea801107061c3401680050f6200c403785050f9a137c27280150ffe1ecc02c806a804f06ac38680110f6a00bc013813900c61eba013c02f0056009c014873d00c2063c0198089087500a6017802b082e1ed438680050022010c3ea81a30a1e137401d87cf00720f8c014403b805a00441c184330f9a00ec12682550f92228c3984043805a105c0028011085e10b43e687cf04b200ec26f8511034500be0138051025a00ac20b87b5004e1c3400280110e7a00bc3e780430faa10ec01c81a30a1e137402680298f5e004c1bb8731049a00a2026c2ad1005010e017804280571ed4013870d00561f3c09e804d00a6019c0c780610faa1084326810f022a18142e280bb05f603ea029c04d0f6a1c3401587cf027a009c008873d00e21f5401c838d00a601f63ff801080f7018c02540718306014e029804a80c711e4398404d804e0134028c181031608ac0a1804a809b1ed4386802b0f9e04f401380050e7a01443ea8397084200e40d1850f0a1a15d42ad80630f9a096413f804d0ff5018e008838d0ffe012c0a18731012608c2028c02b0086009a024c0110862012a021c1830092012a015c02700220e0c017873108f200aa017c147029a03c41154027804e06b401384170f621c3400287b5026200bc02887d4805f1ec438680270f6a00bc3e78131082e0014008805d00c61cf2017c131000a004421684330faa01bc3e640278f62010c01380710f9e1c3409a802f00421f3412c884b007501ae035827d056101c6013804700220e0c01387b10e1a1cf403d87d500421f34038827f005e0044094850509ca01ac02c87ff0f6501ee00883830006009a038c12f038e1eba013c0430f621c3400287b50262009c03887d500de01143e640718f62010c013801100c70624038804a8077004401f8731002611e43d740278e1a1ed4098800500221cf401d87cf0706009c3ea826700de14143e684df002a0f2201dc7b50e1a04c4002801100761f3439884790126018a013c027002101d643f801080870694096870d0f62001400887b502ba010c3e6807380de1f544828010808701140214071925a1cc2021c1a5008501be2118050802b09341318377002a1f22021c01102ba241400881930086065a030c18b0459013e02787cb0e12095c3e24057870625e41e440538a061cc2028c4c304cd004600880410772103c398401180221cc2027c04f0f8e0964383404f84a609543854049828a050c0af822a806b0e3c00187d5081e11e409180950f66020409681410f9e1f341e7873d0f62107c01a4047810e1e6a022c0890f3501063da84fd0fa500ee213805c80731c343e486a3002a0dec1bb89670ff500ae1fa83d9009500a61c688a2804f0e0c482402181361e6a00fc08b0e61007635187ce802f05ec3d8401181221e6a004c00900020032004c017001219640f886570156032400840178cb210140f840118166046c3a8400b800207ba004c65900120034005833708c6000420286570616009c2e4400b8016005c08c8011039a213432b843d07fe010432f83f7134e19cc1f687da8023046418780e512ea195c21e83ff07ee00441f5800f0d2a19dc1d2829b0be619fc152873312261f62008c69100221a3a00bc0e50baa003e24b88b88017002c231814f0b65002e0078975002e002c3034017802e195c230801d0c2618544d2843d0c15007620b83f707d607fc0f789490fa1005e00b800b08ba1842005c11911ea07340ff800b03de0fdc21a8230802f00740ff81ef07fe005c348401d87fe184200bc46107fe0fdc1ee894a801704643f98327039a03040ff882d0216040407f81ef001600740c284c0801f1014007845d07ee046c3d583eb07da17fa007c657001e005c2ea85d30b6617441f5849708d6112c17a883f134a0ec422081f30b920e9c1d585cb018a01c400f85c0802f195c4ae85d50ba6172445f88f10765003e08985b280131b3400485d708c6046400781cd109a195c34c843d07fe0fb433c804107ee1f6a007c4630d32003c34b4011892e11ac02282f50896029c1d8804f0759003e202843d07fe195c33c89a50d250036002865080131adc002c029001a0014106820f009215ac2938009002e07144ce865b104600aa006c029001a002400b81c50e56020c330400d8052003c002c00d002e0324109811d00120014008400f8092158c2b68009002e07140648005042603bc05c84d503a625142418657088e008419c800e8057))) (q (q (ReplayFast.packedGroup 4 0x4aa00dc2230459005e1b681ba802b06ac4994013801a027c006810f040606ac00a8013013900560d58203021e08bc0e580ec8027043c101895b0b5e0c9c171801a80231f942b74009801a002414f800d001225bc00980150cb61a54004800d07ce10f400b8037051a04fc00a84050cae07bc10083fd0cea004433e4017801a0024202811b03aa0eba00ac00d080a118432f800d080a195c08d89888027005c009801503d9005e00487e9064a17d200ac337052a0022008c2350021004e49a800986960022008c2470a71000e00a8047002a009c38680050e7a00843e680030f9e096400887d504fe107c014401182f61ec409a8012800700843e6873d00ea1f5413f80110006009c00280570d59000e00180470029000e00a80270e1a001439e80030f62052c3e780170faa00843e6841f04b209fc014c6d50fd61b5a00bc015002e000e09680030f9e1cf400a870d00421f34009c259073200b400881270a0a1cc401a84df0f5e004c01f40038e1a1cf4016812d002a009c0a987af002600843e680030faa09fc018850509be139401e806d01921e6c07c811c80070054008838300050086010801580561ed4013870d000a005401787b1031e1f5401487cf027a1084325402f804e0014015870d0f6a04c4324864b002a01143e6829700f2) (ReplayFast.packedGroup 3 0x103c0108191000e0052005c1ab0016006a000c001003900560008014804300040f2401f800208b200cc1ab0016006400dc00100810066000800b03560ee4398880b06d624aa00bc0010fa5004e000804e8023000419c802305b60084371400f80021e6a001c0010005001e0a180068017002c006c0010e61002e0058019011a0004496804a801700040148026800f047c0908007002d00260028651001200a4000801f004d002600081b3003608c2000c00100121962000c00d0016003c41980010cbe004432e400f8026181c000865f0cc20394007400b80160032014c11b005100ae1f5865a805300243cd40219032)) (q (ReplayFast.packedGroup 2 0x91403285a700b6017c00483f7026e128400840018012000c004801507ee002400a8137000220dc00a80090026001c18583c68003002400a800d01260aac1fb8831026e00141e38000802b0024015801680270cdc0014007802609a4002c005000e1aaa005c091001d001e00681ab003207f400f807f0016) (ReplayFast.packedGroup 0 0xf001a022c006800b001a00540008025071a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14148 : (runProg 6 (evenMask 217) (s14148,get4 s14148 0) p14148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h26 h27 h30 h64 h72 h78 h87 h90 h91 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4421 u26 26) u27 27) u90 90) u91 91)
  have u81 := (R (R (R (R Z4422 u26 26) u27 27) u90 90) u91 91)
  have u33 := (R (R (R (R Z4423 u26 26) u27 27) u90 90) u91 91)
  have u97 := (R (R (R (R Z4424 u26 26) u27 27) u90 90) u91 91)
  have u14 := (R (R (R (R (R Z5115 u26 26) u27 27) u78 78) u90 90) u91 91)
  have u38 := (R (R (R (R (R Z5590 u26 26) u27 27) u90 90) u91 91) u102 102)
  have u6 := (R u38 (R u22 (R u14 Z267 14) 22) 38)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s14148 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1602,(R Z2809 u23 23),(R (R Z5195 u26 26) u90 90)⟩,⟨(R u72 Z382 72),Z2017,(R Z3073 u64 64),(R (R Z5638 u26 26) u90 90)⟩,⟨Z773,(R u43 Z2252 43),Z3467,(R Z6774 u16 16)⟩,⟨(R u87 Z1186 87),(R u49 Z2530 49),Z3829,(R Z7330 u16 16)⟩⟩,⟨⟨(R u65 Z66 65),Z1654,Z2847,(R (R Z5253 u27 27) u91 91)⟩,⟨(R u65 Z434 65),Z2080,(R u109 Z3137 109),(R (R Z5658 u27 27) u91 91)⟩,⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R (R u45 Z2312 45) u46 46),Z3615,(R (R Z6927 u6 6) u16 16)⟩,⟨Z1219,(R u113 Z2605 113),Z3878,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩⟩,⟨⟨Z165,(R (R Z1779 u97 97) u102 102),(R u113 Z2934 113),(R (R Z5352 u27 27) u91 91)⟩,⟨(R u107 Z545 107),(R Z2178 u46 46),(R Z3208 u128 128),(R (R Z5690 u27 27) u91 91)⟩,⟨Z1016,(R u45 (R u43 Z2395 43) 45),Z3680,(R Z7174 u16 16)⟩,⟨Z1430,Z2672,(R (R Z4939 u26 26) u90 90),(R (R Z7762 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z1863,(R Z2995 u90 90),(R (R (R (R Z5597 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z617,(R u107 Z2229 107),Z3359,(R Z6236 u16 16)⟩,⟨Z1041,(R u49 Z2490 49),Z3759,(R Z7295 u16 16)⟩,⟨Z1497,(R u113 Z2725 113),(R (R Z4997 u27 27) u91 91),Z1497⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u87 Z1612 87),(R u87 Z2820 87),(R (R Z5236 u26 26) u90 90)⟩,⟨(R u72 Z388 72),Z2047,(R Z3099 u128 128),(R (R Z5642 u26 26) u90 90)⟩,⟨(R u72 Z808 72),(R u107 Z2272 107),Z3517,(R Z6850 u30 30)⟩,⟨(R u87 Z1190 87),(R u113 Z2552 113),Z3854,(R Z7337 u16 16)⟩⟩,⟨⟨(R u65 Z70 65),Z1665,(R Z2864 u64 64),Z5261⟩,⟨(R u14 Z466 14),Z2092,(R u109 Z3145 109),(R (R Z5662 u27 27) u91 91)⟩,⟨(R (R Z960 u17 17) u27 27),(R u109 Z2323 109),Z3620,(R (R Z6962 u6 6) u30 30)⟩,⟨(R u87 Z1234 87),Z2645,Z3882,(R (R (R Z7391 u16 16) u64 64) u128 128)⟩⟩,⟨⟨Z177,(R u107 Z1815 107),Z2952,Z5377⟩,⟨Z565,Z2205,(R Z3234 u64 64),(R (R Z5699 u27 27) u91 91)⟩,⟨Z1021,(R u109 (R u107 Z2421 107) 109),Z3707,(R Z7180 u16 16)⟩,⟨Z1456,Z2677,(R (R Z4982 u26 26) u90 90),(R (R (R Z7781 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z1886,Z2999,(R (R Z5604 u26 26) u90 90)⟩,⟨(R u45 Z634 45),(R u107 Z2239 107),Z3433,(R Z6316 u30 30)⟩,⟨(R (R Z1093 u81 81) u86 86),(R u113 Z2506 113),Z3763,(R Z7304 u16 16)⟩,⟨Z1549,(R u22 Z2749 22),Z5005,Z1549⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1621 u91 91),(R u87 Z2831 87),(R (R Z5243 u26 26) u90 90)⟩,⟨(R u72 Z393 72),(R u38 Z2051 38),(R Z3103 u128 128),(R (R Z5648 u26 26) u90 90)⟩,⟨(R u72 Z812 72),(R u107 Z2276 107),Z3550,(R (R Z6917 u6 6) u16 16)⟩,⟨(R u87 Z1195 87),(R u113 Z2556 113),Z3860,(R (R (R Z7342 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1677 u128 128),Z2870,Z5273⟩,⟨(R (R Z506 u78 78) u90 90),(R Z2096 u102 102),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z5667 u27 27) u91 91)⟩,⟨Z995,(R u109 Z2327 109),Z3641,(R (R (R (R Z7008 u6 6) u30 30) u64 64) u128 128)⟩,⟨(R u72 Z1244 72),Z2651,Z3886,(R (R (R Z7538 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z185 72),Z1847,(R Z2970 u26 26),(R (R (R (R Z5588 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R Z588 u16 16),(R u43 Z2218 43),(R Z3258 u128 128),(R (R Z5707 u27 27) u91 91)⟩,⟨Z1027,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3713,(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1461 u90 90) u91 91),(R u49 Z2700 49),(R (R Z4987 u26 26) u90 90),(R Z7792 u30 30)⟩⟩,⟨⟨(R u72 Z330 72),Z1890,(R Z3021 u27 27),(R (R Z5613 u26 26) u90 90)⟩,⟨(R Z665 u78 78),(R u43 Z2243 43),Z3454,(R Z6732 u16 16)⟩,⟨(R u22 Z1108 22),(R u113 Z2512 113),Z3793,(R Z7308 u16 16)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u90 90),(R Z2781 u102 102),Z5011,(R (R (R Z1571 u78 78) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1649 u16 16) u30 30) u64 64),Z2841,(R (R Z5247 u27 27) u91 91)⟩,⟨(R u72 Z398 72),(R u38 Z2060 38),(R u45 Z3113 45),(R (R Z5652 u26 26) u90 90)⟩,⟨Z822,(R u45 Z2307 45),Z3591,(R (R Z6922 u6 6) u16 16)⟩,⟨Z1201,(R u49 Z2579 49),Z3868,(R (R Z7362 u16 16) u30 30)⟩⟩,⟨⟨Z141,(R Z1755 u33 33),(R Z2890 u128 128),(R (R (R (R Z5340 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z512,Z2155,Z3204,(R (R Z5673 u27 27) u91 91)⟩,⟨Z1001,(R u109 Z2361 109),Z3671,(R Z7055 u16 16)⟩,⟨(R (R (R Z1302 u81 81) u90 90) u91 91),Z2659,Z4930,Z7663⟩⟩,⟨⟨(R u1 Z206 1),Z1856,Z2984,(R (R (R (R Z5593 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z613,(R u43 Z2225 43),Z3263,Z5779⟩,⟨Z1031,Z2483,Z3735,(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨Z1481,(R u113 Z2714 113),(R (R Z4991 u27 27) u91 91),Z7819⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R u38 (R Z1965 u6 6) 38) u46 46),(R u107 Z3037 107),(R (R Z5624 u26 26) u90 90)⟩,⟨Z724,(R u43 Z2248 43),Z3460,(R Z6766 u16 16)⟩,⟨(R u87 Z1180 87),(R u49 Z2524 49),Z3800,(R Z7322 u16 16)⟩,⟨Z1582,(R (R Z2785 u86 86) u102 102),Z5040,Z1582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u87 Z1606 87),(R Z2810 u23 23),(R (R Z5196 u27 27) u91 91)⟩,⟨(R u72 Z385 72),Z2020,(R Z3075 u64 64),(R (R Z5639 u26 26) u90 90)⟩,⟨Z774,(R u107 Z2269 107),Z3498,(R Z6775 u16 16)⟩,⟨(R u87 Z1187 87),(R u113 Z2549 113),Z3830,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z67 65),Z1657,Z2850,(R (R Z5255 u27 27) u91 91)⟩,⟨(R u65 Z437 65),(R u72 Z2082 72),(R u109 Z3139 109),(R (R Z5659 u27 27) u91 91)⟩,⟨(R (R Z932 u81 81) u86 86),(R u109 Z2315 109),Z3616,(R (R Z6928 u6 6) u16 16)⟩,⟨(R (R Z1226 u8 8) u23 23),(R u113 Z2614 113),Z3879,(R Z7383 u16 16)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z1780 u97 97) u102 102),(R u113 Z2937 113),(R (R Z5362 u27 27) u91 91)⟩,⟨(R u107 Z547 107),Z2202,(R Z3210 u128 128),(R (R Z5691 u27 27) u91 91)⟩,⟨Z1017,(R u109 (R u107 Z2409 107) 109),Z3682,(R Z7175 u16 16)⟩,⟨Z1431,Z2673,(R (R Z4940 u27 27) u91 91),(R (R (R Z7775 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z1875,(R Z2996 u90 90),(R (R Z5599 u26 26) u90 90)⟩,⟨Z618,(R u107 Z2230 107),Z3382,(R Z6248 u16 16)⟩,⟨Z1042,(R u49 Z2491 49),Z3760,(R Z7299 u16 16)⟩,⟨Z1500,(R u113 Z2726 113),(R (R Z4998 u27 27) u91 91),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u87 Z1613 87),(R u87 Z2822 87),(R (R Z5238 u26 26) u90 90)⟩,⟨(R u72 Z390 72),Z2048,(R Z3100 u128 128),(R (R Z5643 u26 26) u90 90)⟩,⟨Z809,(R u107 Z2273 107),Z3531,(R Z6851 u30 30)⟩,⟨(R u87 Z1191 87),(R u113 Z2553 113),Z3855,(R Z7338 u16 16)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1673 u128 128),(R Z2865 u64 64),Z5264⟩,⟨(R u14 Z472 14),(R u72 Z2093 72),(R u109 Z3147 109),(R (R Z5663 u27 27) u91 91)⟩,⟨(R (R Z986 u81 81) u91 91),(R u109 Z2324 109),Z3632,(R (R Z6973 u6 6) u30 30)⟩,⟨(R u87 (R u72 Z1235 72) 87),Z2646,Z3883,(R (R (R Z7394 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z178 72),(R Z1833 u97 97),Z2958,Z5378⟩,⟨Z579,Z2206,(R Z3235 u64 64),(R (R Z5700 u27 27) u91 91)⟩,⟨Z1022,Z2435,Z3708,(R Z7183 u16 16)⟩,⟨Z1457,(R u49 Z2682 49),(R (R Z4984 u26 26) u90 90),(R Z7782 u30 30)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z1887,(R u43 Z3005 43),(R (R Z5607 u26 26) u90 90)⟩,⟨(R u109 Z657 109),(R u107 Z2240 107),Z3434,(R Z6416 u30 30)⟩,⟨(R u22 Z1096 22),(R u113 Z2507 113),Z3764,(R Z7305 u16 16)⟩,⟨(R (R Z1568 u78 78) u90 90),(R u38 (R u22 Z2750 22) 38),Z5007,(R (R Z1568 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1625,(R u87 Z2833 87),(R (R Z5244 u26 26) u90 90)⟩,⟨(R u72 Z394 72),(R u38 Z2052 38),(R Z3104 u128 128),(R (R Z5649 u26 26) u90 90)⟩,⟨Z813,(R u107 Z2277 107),Z3553,(R (R Z6918 u6 6) u16 16)⟩,⟨(R u87 Z1197 87),(R u113 Z2557 113),Z3861,(R (R (R Z7352 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z126 65),Z1731,Z2878,Z5294⟩,⟨(R (R Z508 u78 78) u90 90),(R u45 (R u43 Z2103 43) 45),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z5668 u27 27) u91 91)⟩,⟨Z996,(R u109 Z2328 109),Z3653,(R Z7023 u6 6)⟩,⟨(R u72 Z1247 72),Z2652,(R (R Z4924 u26 26) u90 90),(R (R (R Z7604 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z186 72),Z1849,Z2973,(R (R (R (R Z5589 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R Z590 u16 16),(R u43 Z2222 43),(R Z3260 u128 128),Z5720⟩,⟨Z1028,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3716,(R (R Z7201 u64 64) u128 128)⟩,⟨(R (R Z1462 u90 90) u91 91),(R u113 Z2708 113),(R (R Z4988 u26 26) u90 90),(R (R (R Z7793 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z331 72),(R u45 (R u38 Z1892 38) 45),(R u107 Z3028 107),(R (R Z5621 u26 26) u90 90)⟩,⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R u43 Z2244 43),Z3455,(R Z6748 u16 16)⟩,⟨(R (R u22 (R Z1121 u6 6) 22) u30 30),(R u113 Z2515 113),Z3794,(R Z7310 u16 16)⟩,⟨Z1572,(R Z2782 u86 86),Z5012,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1651 u16 16) u30 30) u64 64),Z2843,(R (R Z5249 u27 27) u91 91)⟩,⟨(R u72 Z399 72),(R u38 Z2061 38),(R u45 Z3115 45),(R (R Z5654 u27 27) u91 91)⟩,⟨(R u72 Z823 72),(R u45 Z2308 45),Z3595,(R (R Z6924 u6 6) u16 16)⟩,⟨(R u22 Z1212 22),(R u49 Z2586 49),Z3873,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩⟩,⟨⟨Z161,Z1771,(R Z2891 u128 128),(R (R Z5343 u26 26) u90 90)⟩,⟨(R u43 Z519 43),Z2175,(R Z3205 u128 128),(R (R Z5678 u27 27) u91 91)⟩,⟨Z1003,(R u45 (R u43 Z2383 43) 45),Z3672,(R Z7056 u16 16)⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),Z2665,Z4932,Z7664⟩⟩,⟨⟨(R u65 Z225 65),Z1858,Z2986,(R (R (R (R Z5594 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z614,(R u107 Z2226 107),Z3351,(R Z6170 u16 16)⟩,⟨Z1037,(R Z2484 u128 128),Z3739,(R (R Z7286 u64 64) u128 128)⟩,⟨(R Z1489 u30 30),(R u113 Z2718 113),(R (R Z4992 u27 27) u91 91),(R (R Z7829 u64 64) u128 128)⟩⟩,⟨⟨(R u87 Z346 87),(R (R u38 (R Z1967 u6 6) 38) u46 46),(R u107 Z3042 107),(R (R Z5632 u26 26) u90 90)⟩,⟨(R Z746 u16 16),(R u43 Z2249 43),Z3462,(R Z6767 u16 16)⟩,⟨(R u87 Z1181 87),(R u49 Z2525 49),Z3818,(R Z7325 u16 16)⟩,⟨Z1588,(R (R Z2786 u86 86) u102 102),Z5042,Z1588⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u87 Z1607 87),Z2815,Z5204⟩,⟨(R u72 Z386 72),Z2044,(R Z3077 u64 64),(R (R Z5640 u26 26) u90 90)⟩,⟨Z775,(R u107 Z2270 107),Z3505,(R Z6777 u16 16)⟩,⟨(R u87 Z1188 87),(R u113 Z2550 113),Z3842,(R Z7333 u16 16)⟩⟩,⟨⟨(R u65 Z68 65),Z1662,Z2853,(R (R Z5256 u27 27) u91 91)⟩,⟨(R u65 Z440 65),(R u72 Z2084 72),(R u109 Z3141 109),(R (R Z5660 u27 27) u91 91)⟩,⟨(R (R (R Z934 u81 81) u86 86) u90 90),(R u109 Z2316 109),Z3618,(R (R Z6930 u6 6) u16 16)⟩,⟨(R u87 Z1232 87),(R u113 Z2617 113),Z3880,(R Z7388 u16 16)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z1782 u97 97) u102 102),Z2942,Z5368⟩,⟨(R u107 Z551 107),Z2203,Z3211,(R (R Z5692 u27 27) u91 91)⟩,⟨Z1018,(R u109 (R u107 Z2419 107) 109),Z3683,(R Z7176 u16 16)⟩,⟨Z1432,Z2674,Z4948,(R Z7776 u30 30)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z1884,(R Z2997 u90 90),(R (R Z5601 u26 26) u90 90)⟩,⟨(R u45 (R u14 Z622 14) 45),(R u107 Z2236 107),Z3388,(R (R Z6257 u16 16) u30 30)⟩,⟨(R (R Z1068 u17 17) u23 23),(R u49 Z2496 49),Z3761,(R Z7300 u16 16)⟩,⟨Z1513,Z2734,(R (R Z5000 u27 27) u91 91),Z1513⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1614,(R u87 Z2823 87),(R (R Z5241 u26 26) u90 90)⟩,⟨(R u72 Z391 72),Z2049,(R Z3101 u128 128),(R (R Z5644 u26 26) u90 90)⟩,⟨Z810,(R u107 Z2274 107),Z3545,(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1192 87),(R u113 Z2554 113),Z3858,(R Z7339 u16 16)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1675 u128 128),Z2867,Z5266⟩,⟨Z489,(R u72 Z2094 72),Z3158,(R (R Z5665 u27 27) u91 91)⟩,⟨Z989,(R u109 Z2325 109),Z3633,(R (R (R Z6981 u6 6) u64 64) u128 128)⟩,⟨(R u87 Z1236 87),Z2648,Z3884,(R (R (R Z7397 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z179 72),Z1837,Z2963,Z5408⟩,⟨(R Z586 u16 16),(R u43 Z2213 43),(R Z3236 u64 64),(R (R Z5701 u27 27) u91 91)⟩,⟨Z1024,(R (R Z2456 u46 46) u64 64),Z3710,(R Z7184 u16 16)⟩,⟨Z1458,(R u49 Z2687 49),(R (R Z4985 u26 26) u90 90),(R (R (R Z7786 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z1888,(R u43 Z3011 43),(R (R Z5608 u26 26) u90 90)⟩,⟨(R u109 Z659 109),(R u107 Z2241 107),Z3451,(R Z6460 u30 30)⟩,⟨(R u22 Z1099 22),(R u113 Z2508 113),Z3765,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R (R Z1569 u78 78) u86 86),(R u38 (R u22 Z2754 22) 38),Z5008,(R (R Z1569 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1630,Z2834,(R (R Z5245 u26 26) u90 90)⟩,⟨(R u72 Z395 72),Z2055,Z3105,(R (R Z5650 u26 26) u90 90)⟩,⟨(R u72 Z820 72),(R u107 Z2278 107),Z3581,(R (R Z6919 u6 6) u16 16)⟩,⟨(R u87 Z1198 87),(R u113 Z2558 113),Z3863,(R Z7357 u16 16)⟩⟩,⟨⟨(R u65 Z128 65),(R u38 Z1742 38),Z2882,Z5296⟩,⟨(R (R Z510 u78 78) u90 90),(R u109 (R u107 Z2129 107) 109),Z3193,(R (R Z5670 u27 27) u91 91)⟩,⟨Z999,(R u109 Z2356 109),Z3654,(R Z7053 u16 16)⟩,⟨(R (R (R Z1278 u17 17) u26 26) u27 27),Z2653,(R (R Z4925 u27 27) u91 91),(R (R (R Z7659 u30 30) u64 64) u128 128)⟩⟩,⟨⟨Z187,Z1850,Z2975,(R (R (R (R Z5591 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R Z591 u16 16),(R u43 Z2223 43),(R Z3261 u128 128),Z5757⟩,⟨Z1029,Z2476,Z3719,(R (R Z7237 u64 64) u128 128)⟩,⟨(R (R Z1463 u90 90) u91 91),(R u113 Z2712 113),(R (R Z4989 u26 26) u90 90),(R (R (R Z7795 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R u109 Z1931 109),(R u107 Z3031 107),(R (R Z5622 u26 26) u90 90)⟩,⟨(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46),(R u43 Z2245 43),Z3456,(R Z6764 u16 16)⟩,⟨(R u87 Z1175 87),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3795,(R Z7318 u16 16)⟩,⟨Z1575,(R (R Z2783 u86 86) u102 102),Z5014,Z1575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1652,Z2844,(R (R Z5251 u27 27) u91 91)⟩,⟨(R u72 Z400 72),(R u38 Z2063 38),(R u45 Z3121 45),(R (R Z5656 u27 27) u91 91)⟩,⟨(R Z826 u78 78),(R u45 Z2309 45),Z3613,(R (R Z6925 u6 6) u16 16)⟩,⟨(R u22 Z1214 22),(R u49 Z2588 49),Z3874,(R Z7373 u16 16)⟩⟩,⟨⟨(R Z162 u8 8),Z1772,(R Z2892 u128 128),(R (R Z5347 u26 26) u90 90)⟩,⟨(R u43 Z521 43),(R Z2176 u46 46),(R Z3206 u128 128),(R (R Z5679 u27 27) u91 91)⟩,⟨Z1008,(R u45 (R u43 Z2393 43) 45),Z3675,(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1306 u81 81) u91 91),Z2669,Z4933,(R (R Z7666 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z1859,Z2989,(R (R (R (R Z5595 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z615,(R u107 Z2227 107),Z3353,(R Z6171 u16 16)⟩,⟨Z1038,(R Z2485 u128 128),Z3756,(R Z7293 u16 16)⟩,⟨(R Z1490 u30 30),(R u113 Z2719 113),(R (R Z4993 u27 27) u91 91),(R (R Z7850 u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),Z1996,Z3052,(R (R Z5635 u26 26) u90 90)⟩,⟨(R Z747 u16 16),(R u43 Z2250 43),Z3463,(R Z6769 u16 16)⟩,⟨(R u87 Z1183 87),(R u49 Z2527 49),Z3823,(R Z7327 u16 16)⟩,⟨(R u87 Z1600 87),Z2787,Z5050,(R u87 Z1600 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1608,(R u87 Z2817 87),(R (R (R (R Z5235 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R u72 Z387 72),Z2046,(R Z3078 u64 64),(R (R Z5641 u26 26) u90 90)⟩,⟨Z776,(R u107 Z2271 107),Z3506,(R Z6849 u30 30)⟩,⟨(R u87 Z1189 87),(R u113 Z2551 113),Z3843,(R Z7335 u16 16)⟩⟩,⟨⟨(R u65 Z69 65),Z1663,Z2859,(R (R Z5257 u27 27) u91 91)⟩,⟨Z459,(R u72 Z2085 72),(R u109 Z3143 109),(R (R Z5661 u27 27) u91 91)⟩,⟨(R (R Z959 u17 17) u23 23),(R u109 Z2317 109),Z3619,(R (R Z6937 u6 6) u30 30)⟩,⟨(R u87 (R u72 Z1233 72) 87),Z2628,Z3881,(R Z7390 u16 16)⟩⟩,⟨⟨(R u72 Z172 72),(R u43 Z1789 43),Z2946,Z5375⟩,⟨(R u107 Z556 107),Z2204,(R Z3232 u64 64),(R (R Z5696 u27 27) u91 91)⟩,⟨Z1019,(R u109 (R u107 Z2420 107) 109),Z3684,(R Z7177 u16 16)⟩,⟨(R (R Z1437 u26 26) u27 27),Z2675,(R (R (R (R Z4979 u26 26) u27 27) u90 90) u91 91),(R Z7777 u30 30)⟩⟩,⟨⟨Z300,Z1885,(R Z2998 u90 90),(R (R Z5602 u26 26) u90 90)⟩,⟨(R u45 (R u14 Z628 14) 45),(R u107 Z2238 107),Z3432,(R Z6280 u16 16)⟩,⟨(R u87 Z1083 87),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3762,(R Z7303 u16 16)⟩,⟨Z1514,(R u38 Z2748 38),(R (R Z5001 u27 27) u91 91),Z1514⟩⟩⟩,⟨⟨⟨Z35,(R u87 Z1618 87),(R u87 Z2828 87),(R (R Z5242 u26 26) u90 90)⟩,⟨(R u72 Z392 72),(R u38 Z2050 38),Z3102,(R (R Z5647 u26 26) u90 90)⟩,⟨(R u72 Z811 72),(R u107 Z2275 107),Z3547,(R (R Z6901 u6 6) u16 16)⟩,⟨(R u87 Z1193 87),(R u113 Z2555 113),Z3859,(R Z7341 u16 16)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1676 u128 128),Z2869,Z5267⟩,⟨Z500,(R u72 Z2095 72),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z5666 u27 27) u91 91)⟩,⟨Z992,(R u109 Z2326 109),Z3639,(R (R Z7005 u6 6) u30 30)⟩,⟨(R u87 (R u72 Z1237 72) 87),Z2650,Z3885,(R (R (R Z7460 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z184 72),Z1841,(R Z2968 u26 26),(R (R (R (R Z5587 u26 26) u27 27) u90 90) u91 91)⟩,⟨(R Z587 u16 16),(R u43 Z2214 43),Z3252,(R (R Z5705 u27 27) u91 91)⟩,⟨Z1026,(R (R Z2457 u16 16) u46 46),Z3712,(R Z7185 u16 16)⟩,⟨(R (R Z1460 u90 90) u91 91),(R u49 Z2694 49),(R (R Z4986 u26 26) u90 90),(R (R (R Z7790 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z328 72),Z1889,(R u43 Z3016 43),(R (R Z5610 u26 26) u90 90)⟩,⟨(R u109 Z660 109),Z2242,Z3452,(R (R Z6715 u6 6) u16 16)⟩,⟨(R u22 Z1102 22),(R u113 Z2511 113),Z3771,(R Z7307 u16 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u90 90),Z2762,Z5010,(R (R (R Z1570 u78 78) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1648 u16 16) u30 30) u64 64),Z2840,(R (R Z5246 u26 26) u90 90)⟩,⟨(R u72 Z397 72),Z2057,(R u45 Z3108 45),(R (R Z5651 u26 26) u90 90)⟩,⟨(R u72 Z821 72),(R u45 Z2306 45),Z3589,(R (R Z6920 u6 6) u16 16)⟩,⟨(R u87 Z1199 87),(R u49 Z2576 49),Z3866,(R (R (R Z7361 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z130 65),(R u38 Z1749 38),(R Z2888 u128 128),Z5306⟩,⟨(R (R Z511 u78 78) u90 90),(R u109 (R u107 Z2140 107) 109),Z3202,(R (R Z5671 u27 27) u91 91)⟩,⟨Z1000,(R u109 Z2358 109),Z3656,(R Z7054 u16 16)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u91 91),Z2654,Z4926,Z7662⟩⟩,⟨⟨(R u1 Z205 1),Z1853,Z2983,(R (R (R (R Z5592 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z612,(R u43 Z2224 43),(R Z3262 u128 128),Z5770⟩,⟨Z1030,(R Z2482 u128 128),Z3733,(R (R Z7256 u64 64) u128 128)⟩,⟨Z1477,(R u113 Z2713 113),(R (R Z4990 u26 26) u90 90),(R (R Z7811 u64 64) u128 128)⟩⟩,⟨⟨(R u72 Z335 72),(R (R u38 Z1964 38) u46 46),(R u107 Z3033 107),(R (R Z5623 u26 26) u90 90)⟩,⟨(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46),(R u43 Z2246 43),Z3458,(R Z6765 u16 16)⟩,⟨(R u87 Z1178 87),(R u49 Z2523 49),Z3799,(R Z7320 u16 16)⟩,⟨Z1576,(R (R Z2784 u86 86) u102 102),Z5017,Z1576⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1653,Z2846,(R (R Z5252 u27 27) u91 91)⟩,⟨(R u72 Z404 72),Z2066,(R u109 Z3134 109),(R (R Z5657 u27 27) u91 91)⟩,⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R u45 Z2311 45),Z3614,(R (R Z6926 u6 6) u16 16)⟩,⟨(R u22 Z1216 22),(R u113 Z2602 113),Z3875,(R (R (R Z7376 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z1778 u97 97) u102 102),(R u49 Z2902 49),(R (R Z5348 u26 26) u90 90)⟩,⟨(R u43 Z525 43),(R Z2177 u46 46),(R Z3207 u128 128),(R (R Z5687 u27 27) u91 91)⟩,⟨Z1009,(R u45 (R u43 Z2394 43) 45),Z3677,(R Z7173 u16 16)⟩,⟨Z1413,Z2671,Z4935,(R (R (R Z7740 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z1862,(R Z2994 u90 90),(R (R (R (R Z5596 u26 26) u27 27) u90 90) u91 91)⟩,⟨Z616,(R u107 Z2228 107),Z3357,(R Z6172 u16 16)⟩,⟨Z1040,(R Z2486 u128 128),Z3758,(R Z7294 u16 16)⟩,⟨Z1493,(R u113 Z2720 113),(R (R Z4995 u27 27) u91 91),Z1493⟩⟩,⟨⟨(R u72 Z381 72),Z2006,Z3067,(R (R Z5636 u26 26) u90 90)⟩,⟨Z772,(R u43 Z2251 43),Z3465,(R Z6773 u16 16)⟩,⟨(R u87 Z1185 87),(R u49 Z2528 49),Z3825,(R Z7328 u16 16)⟩,⟨Z1601,Z2795,Z5052,Z1601⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14148 ok14148)
