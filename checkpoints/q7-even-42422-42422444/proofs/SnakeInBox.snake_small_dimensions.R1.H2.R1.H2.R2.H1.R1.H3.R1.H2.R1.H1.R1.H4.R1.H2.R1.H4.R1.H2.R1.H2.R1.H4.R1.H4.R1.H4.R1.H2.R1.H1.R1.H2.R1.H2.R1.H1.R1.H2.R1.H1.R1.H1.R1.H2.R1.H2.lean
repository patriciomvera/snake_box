import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s31974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 9076689888258703278118) (lf 57349)) (node (lf 103365905588364) (lf 981897979403911246) (lf 103365905588364) (lf 103365905588364)) (node (lf 13758980237) (lf 747672307484598280) (lf 13758980237) (lf 13758980237)) (node (lf 17114734799) (lf 7748380185467472363532) (lf 17114734799) (lf 17114734799))) (node (node (lf 95118293049483) (lf 878297595049787416) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633258007) (lf 7822176175558769311768) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 1056818) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284696) (lf 7748542316153569624078) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 99516071190675) (lf 774711505823563816) (lf 99516071190675) (lf 99516071190675)) (node (lf 16980091067) (lf 9371927866530652176424) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 111061479784522) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 1107966880113295380) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613844549646) (lf 981883685752750132) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 954875284611965122) (lf 9372026953419035902006) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778333) (lf 747672308289945608) (lf 778333) (lf 778333)) (node (lf 3309875) (lf 13154189380) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483200005) (lf 3309947) (lf 115455700910130) (lf 2483200005)) (node (lf 7583703087) (lf 1135026965952036954) (lf 7583703087) (lf 7583703087)) (node (lf 14027448519) (lf 88520081571852) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 7748524300655548481548) (lf 16174948529) (lf 16174948529))) (node (node (lf 43433863553039) (lf 1134996726496591896) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 6641584557038233780252) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 16778215457) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204578857179) (lf 9932406804) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 30238650343447) (lf 981877088682983464) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 630578717038575624) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408145) (lf 82470351699990) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 981884785264377910) (lf 1319057) (lf 1319057)) (node (lf 57730333745223) (lf 9150566947541339553850) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810641) (lf 1098953083654569992) (lf 1810641) (lf 1810641)) (node (lf 3227973) (lf 134154512400466) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926016521) (lf 734170311808974864) (lf 9076743949046417866822) (lf 40134926016521)) (node (lf 16174686353) (lf 6346391609265000529936) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 88520216346638) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028083) (lf 675618016410648590) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 918841536836894748) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 6862972508620426952734) (lf 16711622837) (lf 16711622837)) (node (lf 14564253847) (lf 909818394999078950) (lf 14564253847) (lf 14564253847)) (node (lf 139105067245757) (lf 945837291111481364) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054144109948558278664) (lf 918841537910636588) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 499769) (lf 7600896326860307644468) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 6124985639985762959368) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 1098960780235964438) (lf 3375389) (lf 3375389))) (node (node (lf 1384489) (lf 1080966176089964602) (lf 1384489) (lf 1384489)) (node (lf 972891882211819716) (lf 9372081006510169096264) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007269) (lf 7305577262904345001996) (lf 2007269) (lf 2007269)) (node (lf 3457357) (lf 107756703334436) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033287691) (lf 927848735286345744) (lf 5033287691) (lf 5033287691)) (node (lf 93091568025198314593337364) (lf 8855274904083629555728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027399313) (lf 1098959680723755028) (lf 14027399313) (lf 14027399313)) (node (lf 17114800375) (lf 78072305188878) (lf 17114800375) (lf 17114800375))) (node (node (lf 7674638256168252850316) (lf 837759151492251678) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16778756283) (lf 7379508369780556333096) (lf 16778756283) (lf 16778756283)) (node (lf 1108007568620961942) (lf 945863679390810145) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17114816703) (lf 7305793440084505690132) (lf 17114816703) (lf 17114816703))) (node (node (lf 10478164998020239958036) (lf 981880387217866798) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105521) (lf 8855392017465150701620) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 107761266884616) (lf 8523604059) (lf 8523604059)) (node (lf 3326245) (lf 115459861659686) (lf 3326245) (lf 3326245))) (node (node (lf 101166412513416) (lf 1135017068199903304) (lf 101166412513416) (lf 101166412513416)) (node (lf 981896882577490058) (lf 9298276025712291807322) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129453998121) (lf 108861046964236) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293535) (lf 111057654333476) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1335435) (lf 3342709) (lf 9076743931454231822374) (lf 1335435)) (node (lf 11142112670088899641358) (lf 1135020368882270286) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738501) (lf 1157533965012746248) (lf 14832738501) (lf 14832738501)) (node (lf 17047617742) (lf 891789696731332620) (lf 17047617742) (lf 17047617742))) (node (node (lf 112710479126669) (lf 878301993096364056) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407757334) (lf 6862972505321892069400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 13288874054) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410180837560) (lf 1098956382189453326) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117110136283283) (lf 878300894658461736) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978123) (lf 1157562556744679498) (lf 67626206978123) (lf 67626206978123)) (node (lf 3318163) (lf 10066739222) (lf 3318163) (lf 3318163))) (node (node (lf 999887088878010510) (lf 1135006073083625524) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1630279) (lf 8043681238323460374586) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 9002758780282980319240) (lf 778273) (lf 778273)) (node (lf 3359031) (lf 111063962566726) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 7748524331441874059332) (lf 1543577607)) (node (lf 3288670225) (lf 1144046257687216240) (lf 3288670225) (lf 3288670225)) (node (lf 13893198023) (lf 1157533965281181708) (lf 13893198023) (lf 13893198023)) (node (lf 16846348531) (lf 945832894541742092) (lf 16846348531) (lf 16846348531))) (node (node (lf 96216999387275) (lf 878294296783290396) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825639465) (lf 7822194192156302082076) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206549) (lf 91270269943844) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144052860663513274) (lf 108861583835156) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1252030385236402182) (lf 1134999476013858856) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12819325087) (lf 9150422825756193669166) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051474) (lf 7305541231908302716936) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178773) (lf 9076545764274534137878) (lf 3178773) (lf 3178773))) (node (node (lf 1315079681179164676) (lf 1135007172595253302) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 57730333745221) (lf 9298239979323086733370) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105561) (lf 639588115316588556) (lf 2105561) (lf 2105561)) (node (lf 3211591) (lf 16509747304) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187435657) (lf 878294295977984016) (lf 110511187435657) (lf 110511187435657)) (node (lf 168229171789875) (lf 9150296708473952649232) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448785) (lf 1157562552718147598) (lf 5436448785) (lf 5436448785)) (node (lf 139104664330421) (lf 9529868302) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907356971112272592904) (lf 954870333855924252) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9150418326558640242840) (lf 7822230222052832739358) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967005335) (lf 141300532297778) (lf 14967005335) (lf 14967005335)) (node (lf 16980549821) (lf 7231871355800711905300) (lf 16980549821) (lf 16980549821))) (node (node (lf 84122774184073) (lf 981879287706239020) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 7822320306140008218676) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 666607518621007880) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 13153894436) (lf 3490077) (lf 3490077))) (node (node (lf 57727112241189) (lf 1144016570873266234) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 9372081008709192351820) (lf 1663051) (lf 1663051)) (node (lf 860231) (lf 9076464693983683182604) (lf 860231) (lf 860231)) (node (lf 3457359) (lf 6979731492) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13624270987) (lf 981891930814890000) (lf 13624270987) (lf 13624270987)) (node (lf 134153036562613) (lf 7822338300747308433424) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823505580115) (lf 10805755926) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577880247) (lf 747675610448707598) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 918841536971112478) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 8043618178033072422952) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 1107993271278157892) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 9002893894868871446548) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 1135002774548742190) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 9298140896832749518900) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 134149546344456) (lf 8523603999) (lf 8523603999)) (node (lf 3162411) (lf 137450094542886) (lf 3162411) (lf 3162411))) (node (node (lf 1342104577880981514) (lf 954875282128011340) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 51132458688581) (lf 9372063014101892137072) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175112365) (lf 135249326424076) (lf 16175112365) (lf 16175112365)) (node (lf 3440993) (lf 1108000964973576228) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 106663500726410) (lf 3424633) (lf 891820483057057842) (lf 106663500726410)) (node (lf 12819226791) (lf 1080980469741125716) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 141296371826696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 1098955282677383180) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379338) (lf 900827138058944536) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135802505322663) (lf 8043618169236979400728) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530389) (lf 852001) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727731871803) (lf 82473304375316) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 117110136348821) (lf 878304193193394216) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 9150395803058917769260) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 1157562557281550418) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 115458787917846) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 837769597188259894) (lf 1318945) (lf 1318945)) (node (lf 1468216364308684806) (lf 7822347331036307374138) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 729169) (lf 891787497708077064) (lf 729169) (lf 729169)) (node (lf 3375425) (lf 135253218738246) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 9002920942854914785348) (lf 2617368583)) (node (lf 11879702697) (lf 1144052854756982908) (lf 11879702697) (lf 11879702697)) (node (lf 14966972615) (lf 725162012908371982) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 81373390077966) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639529) (lf 9371756723147742019612) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406036) (lf 108862456250404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072701) (lf 134150351650836) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488019) (lf 810742501865848876) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325175) (lf 9372026949020989390894) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 5534662808028219293704) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 7305793441184017317910) (lf 3277079) (lf 3277079))) (node (node (lf 3154452519) (lf 900822190994817082) (lf 3154452519) (lf 3154452519)) (node (lf 99135754527527676485877768) (lf 9372080998813587701818) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9445732885817342951584) (lf 7305550241306580729868) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3539273) (lf 137455463252086) (lf 3539273) (lf 3539273)))) (node (node (node (lf 109961364504713) (lf 878300893047848976) (lf 109961364504713) (lf 109961364504713)) (node (lf 33538661834789) (lf 6862963493724590800912) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 747678910661312532) (lf 14027448525) (lf 14027448525)) (node (lf 9150688575524852891828) (lf 115458251046926) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 79724190736521) (lf 1116982328255512604) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341811) (lf 7600896314765679738910) (lf 4228341811) (lf 4228341811)) (node (lf 16577716423) (lf 17247830066) (lf 16577716423) (lf 16577716423)) (node (lf 14093889002893577470014) (lf 9076545763175022510100) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 101715094446217) (lf 1135001675037114412) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548473) (lf 9150503893848021368884) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 675614713312362504) (lf 16980353237) (lf 16980353237)) (node (lf 3473695) (lf 852004) (lf 3473695) (lf 3473695))) (node (node (lf 57727649128457) (lf 927851487487967304) (lf 57727649128457) (lf 57727649128457)) (node (lf 1486237360156401674) (lf 9298276019115222040654) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 581671) (lf 675616913275142156) (lf 581671) (lf 581671)) (node (lf 3277139) (lf 107759119400996) (lf 3277139) (lf 3277139)))) (node (node (node (lf 24740957921293) (lf 1144003925214478352) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925844) (lf 9372026932528314974224) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14698586323) (lf 1157533965952270358) (lf 14698586323) (lf 14698586323)) (node (lf 66528440393833) (lf 1098956382189010958) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944596496389) (lf 954870333990141982) (lf 15944596496389) (lf 15944596496389)) (node (lf 4094074909) (lf 9371783751342576058408) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 108862456528966) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 7748524305053594992660) (lf 1056881) (lf 1056881))) (node (node (lf 990895282853224596) (lf 878304193998700596) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 46734412161093) (lf 9298276004821570879540) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 74770146426888) (lf 17114587355) (lf 17114587355)) (node (lf 3326251) (lf 14093533234) (lf 3326251) (lf 3326251))) (node (node (lf 163831125229578) (lf 1080976071694614604) (lf 163831125229578) (lf 163831125229578)) (node (lf 114912724082885) (lf 141303619682337) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980418733) (lf 882782497342259212) (lf 16980418733) (lf 16980418733)) (node (lf 3539297) (lf 891803990382493734) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 108858631045170) (lf 4630585349)) (node (lf 1450033) (lf 1144030864524427348) (lf 1450033) (lf 1450033)) (node (lf 12322848423588720623630) (lf 666609719321985036) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13577380161131920359472) (lf 7748515293456293724172) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 1107989974287310998) (lf 9372026936926361485336) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704470319301) (lf 16375881844) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204713140467) (lf 675621314945531924) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 954862087519248530) (lf 918841537642201128) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228309039) (lf 9150539918246993887276) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 1157562559563251828) (lf 138003542139091) (lf 138003542139091)) (node (lf 3383707) (lf 137449020801046) (lf 3383707) (lf 3383707))) (node (node (lf 270353) (lf 918841538581725238) (lf 270353) (lf 270353)) (node (lf 44535120453701) (lf 9298086856935755857978) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 7305793433487435923464) (lf 1827025) (lf 1827025)) (node (lf 3506497) (lf 134153975529546) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 909835983359918150) (lf 4765048839)) (node (lf 11879686289) (lf 5829873768000938803216) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 17248141326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 666610817155891214) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927828394321764490) (lf 878304192388087836) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639129) (lf 9371864809538799108124) (lf 12416639129) (lf 12416639129)) (node (lf 14564352199) (lf 10805379108) (lf 14564352199) (lf 14564352199)) (node (lf 14020102025499227422780) (lf 81367216193556) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 819742003801809042) (lf 878304193461829676) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9371806279240076607646) (lf 9150404814656219037748) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869853) (lf 639585920856735752) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 7748524306153106620438) (lf 3424537) (lf 3424537))) (node (node (lf 100617059377319) (lf 927843788759089210) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 9298140907827865796680) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 666609713080860684) (lf 1990851) (lf 1990851)) (node (lf 3293515) (lf 909818389160312868) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1006739467) (lf 900809545336029200) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412501) (lf 9371765723749927010320) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 891794098737430548) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511223) (lf 137448483930126) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114910844559503) (lf 878296495940796446) (lf 114910844559503) (lf 114910844559503)) (node (lf 12752224443) (lf 9150485867354883948574) (lf 12752224443) (lf 12752224443)) (node (lf 1108007568621060294) (lf 891820483057057825) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17114816759) (lf 81370840186900) (lf 17114816759) (lf 17114816759))) (node (node (lf 7969822190145161560200) (lf 900815593925050414) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515697) (lf 8855364995867386429492) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 9076473698983914684424) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 11140481062) (lf 3195173) (lf 3195173))) (node (node (lf 101716168335497) (lf 981894683016511560) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410282221707) (lf 9298276022413756923988) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121032745) (lf 9076473701182937939980) (lf 8121032745) (lf 8121032745)) (node (lf 3424597) (lf 945864778902454308) (lf 3424597) (lf 3424597)))) (node (node (node (lf 81000834017446539126980612) (lf 878294296514854936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680279) (lf 7822122132363240767512) (lf 34638307680279) (lf 34638307680279)) (node (lf 8929206032956583854226) (lf 11140382753) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554777) (lf 7748524301755060109326) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801187861) (lf 1116982328389730334) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 8043699242826365239336) (lf 8389107741) (lf 8389107741)) (node (lf 1777817) (lf 1157560357452955718) (lf 1777817) (lf 1777817)) (node (lf 2105585) (lf 945837292588253204) (lf 2105585) (lf 2105585))) (node (node (lf 52228882882575) (lf 918841538447507508) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463857246212) (lf 9371846809433940754486) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1826975) (lf 74773770305544) (lf 1826975) (lf 1826975)) (node (lf 3162419) (lf 16778215474) (lf 3162419) (lf 3162419))) (node (node (lf 3020201997) (lf 1144026466477916236) (lf 3020201997) (lf 3020201997)) (node (lf 13758980293) (lf 725157614459142152) (lf 13758980293) (lf 13758980293)) (node (lf 138554573095084) (lf 1107962482066227212) (lf 138554573095084) (lf 138554573095084)) (node (lf 3441009) (lf 882796793409601574) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 9002920926362240368678) (lf 90117)) (node (lf 1433647) (lf 981897981551394894) (lf 1433647) (lf 1433647)) (node (lf 14027432133) (lf 747686057956655112) (lf 14027432133) (lf 14027432133)) (node (lf 17114734767) (lf 747674510937079820) (lf 17114734767) (lf 17114734767))) (node (node (lf 112710479093899) (lf 810737553325326360) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 6641602569237720039448) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 2105394) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 909805197034340366) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108257235091) (lf 878296496611885096) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058221) (lf 9150666016837537234984) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 141300801011786) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 9224470996535902896148) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550765582) (lf 981891933230809140) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1026932878649893058) (lf 9298276005921082507318) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 778329) (lf 7231871349203642138632) (lf 778329) (lf 778329)) (node (lf 3326259) (lf 134153572876356) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630683653) (lf 3342715) (lf 1098993765584617522) (lf 4630683653)) (node (lf 3288703017) (lf 1144034163059310682) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 141296639705100) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 9076689873965052117004) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863536651) (lf 1144003925751349272) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825655849) (lf 7822176177757792567324) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771093) (lf 16778535034) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204578857147) (lf 91269397528596) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 30238247673863) (lf 981891932425502760) (lf 30238247673863) (lf 30238247673863)) (node (lf 8523341855) (lf 7600896323561772761134) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 6124949611188743929864) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440913) (lf 7231871356900223533078) (lf 3440913) (lf 3440913))) (node (node (lf 1368227) (lf 981891933365026870) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 9298140900131284402234) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105565) (lf 1107960283043528712) (lf 2105565) (lf 2105565)) (node (lf 3260741) (lf 135254024044626) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134926082057) (lf 734172510832263184) (lf 945866979402203210) (lf 40134926082057)) (node (lf 32439284441139) (lf 6862900443329807499280) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 141296774479886) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028053) (lf 9076473702282449567758) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9346855575561) (lf 927831143905607708) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 6862999530218191224862) (lf 12416524441) (lf 12416524441)) (node (lf 16577667223) (lf 1157536166049300518) (lf 16577667223) (lf 16577667223)) (node (lf 16980599005) (lf 81370840072212) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054252200188107210772) (lf 927836092177694764) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 466993) (lf 7822257255745224917044) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 666607514997129224) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 1107967979624923158) (lf 3391773) (lf 3391773))) (node (node (lf 26940786663461) (lf 1116994973108994106) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 9371900864724097204300) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876165) (lf 7748299120674179547148) (lf 1876165) (lf 1876165)) (node (lf 3490125) (lf 108856349179940) (lf 3490125) (lf 3490125)))) (node (node (node (lf 614411) (lf 954852740864573456) (lf 614411) (lf 614411)) (node (lf 93091568025198314593222676) (lf 9297996761853464100880) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 1157559254585868308) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672183) (lf 1107963581577854990) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7674638256168252850312) (lf 878304192522305566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16778772667) (lf 7527082322370501181480) (lf 16778772667) (lf 16778772667)) (node (lf 1108007568218308758) (lf 107762944901188) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17114783967) (lf 7453367392674450538516) (lf 17114783967) (lf 17114783967))) (node (node (lf 10478164998020239958028) (lf 981891932828155950) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105505) (lf 9150539922645040398388) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 111059801817096) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 11140923430) (lf 3211559) (lf 3211559))) (node (node (lf 828759099802173576) (lf 1135017070347386952) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 981897982089117834) (lf 9372063002007264231514) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500509225) (lf 115458116829196) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 1098989367538040868) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 9224317884044176670758) (lf 1597579)) (node (lf 11879702695) (lf 1144027565989544014) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 909815644542287880) (lf 121509793800333) (lf 121509793800333)) (node (lf 17047617710) (lf 909804095509250060) (lf 17047617710) (lf 17047617710))) (node (node (lf 112711552868493) (lf 837759151089598488) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107859607) (lf 6862999526919656341528) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400518164) (lf 13557309514) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 1107963581578412046) (lf 2056315) (lf 2056315))) (node (node (lf 99516339658901) (lf 819747502097350696) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091053) (lf 7379481350381815316524) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905995) (lf 115459526295634) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 107762206408726) (lf 3326211) (lf 3326211))) (node (node (lf 999903581619609750) (lf 1135014320561684532) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5302198343) (lf 8855337977568157040698) (lf 5302198343) (lf 5302198343)) (node (lf 761945) (lf 9076545756577952743432) (lf 761945) (lf 761945)) (node (lf 3522871) (lf 115462009143366) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 891820485338775620) (lf 2617319431)) (node (lf 7583703081) (lf 1144046259834699888) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 88520082128908) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 9002956940865608237068) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938927759) (lf 774708756574732316) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639449) (lf 6862972507520915324956) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 91268122460196) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144052860663316666) (lf 111060607123476) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10268893331) (lf 1144006675268616232) (lf 10268893331) (lf 10268893331)) (node (lf 17114325179) (lf 9297996778346138517550) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051466) (lf 7748263089678137262088) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293461) (lf 9224119716864478986262) (lf 3293461) (lf 3293461))) (node (node (lf 1315079681447600132) (lf 1135014320695902262) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729259970569) (lf 9372026955618059157562) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 6124958620587021942796) (lf 1777825) (lf 1777825)) (node (lf 3342663) (lf 16778215528) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261177481) (lf 774708755769425936) (lf 110512261177481) (lf 110512261177481)) (node (lf 168229171806259) (lf 6641584550441164013584) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965257) (lf 10805739540) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618513108) (lf 107761669537806) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907429036952849072140) (lf 981874339434151964) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 8043591150937750011934) (lf 1531963) (lf 1531963)) (node (lf 16577618119) (lf 141300800766002) (lf 16577618119) (lf 16577618119)) (node (lf 16980353213) (lf 7748380189865518874644) (lf 16980353213) (lf 16980353213))) (node (node (lf 101715094462613) (lf 981891932693938220) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564849) (lf 8855337974269622157364) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 9002677715489687502856) (lf 16980353243) (lf 16980353243)) (node (lf 3359007) (lf 13288128548) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241161) (lf 918844286085726280) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 9150539936938691559502) (lf 50033081294923) (lf 50033081294923)) (node (lf 860199) (lf 82472767504396) (lf 860199) (lf 860199)) (node (lf 3162451) (lf 891820483057057828) (lf 3162451) (lf 3162451)))) (node (node (node (lf 111060205011083) (lf 1080953530431176720) (lf 111060205011083) (lf 111060205011083)) (node (lf 1098981675520925844) (lf 9371864802941729341456) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 22683484243) (lf 141297310793750) (lf 22683484243) (lf 22683484243)) (node (lf 17114783927) (lf 891790796242960398) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 927831144039825438) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 8855274917277769089064) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 909835987185123398) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 9076680871163843870740) (lf 1056895) (lf 1056895))) (node (node (lf 121508719730837) (lf 819754099167117364) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 9150666023434607001652) (lf 1663171) (lf 1663171)) (node (lf 12913288357382577569822) (lf 135249057988616) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244331) (lf 13153894450) (lf 3244331) (lf 3244331))) (node (node (lf 163831125229612) (lf 954875284275494988) (lf 163831125229612) (lf 163831125229612)) (node (lf 42336231399437) (lf 9372081028500401651824) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517069) (lf 137448349712396) (lf 16980517069) (lf 16980517069)) (node (lf 3473761) (lf 135247849914404) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 945863679390810162) (lf 872488965)) (node (lf 11745419407) (lf 1117009266760155220) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 1098966828892192776) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 1107962482066341900) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891648401546) (lf 918823944382414872) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135801968320663) (lf 9371783742546483036184) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330785989) (lf 1319016) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827243499579) (lf 6124994653782087483412) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 810733705035423890) (lf 900812295390167080) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228341815) (lf 9297969755648862617644) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 141303619682408) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3482023) (lf 10067181590) (lf 3482023) (lf 3482023))) (node (node (lf 270367) (lf 900819991971561526) (lf 270367) (lf 270367)) (node (lf 13893181639) (lf 8043708259921224646714) (lf 13893181639) (lf 13893181639)) (node (lf 106390194915959185433296928) (lf 74773770420232) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408193) (lf 137452242026566) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 945863680867319876) (lf 4764852231)) (node (lf 11879702673) (lf 1144052856904466556) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 1157507577135939598) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867093) (lf 6124985643284297842702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198697611) (lf 878300893853155356) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639513) (lf 9371765730346996776988) (lf 8120639513) (lf 8120639513)) (node (lf 9002984002601856041108) (lf 141300532297764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727732084797) (lf 135249863294996) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10671546515) (lf 878300894926897196) (lf 10671546515) (lf 10671546515)) (node (lf 12819226783) (lf 9372080992216517935150) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 78074452492296) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 7453367393773962166294) (lf 3293463) (lf 3293463))) (node (node (lf 3691323431) (lf 900827140340645946) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485861384) (lf 9371864833728054919240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990885) (lf 7748272099076415275020) (lf 1990885) (lf 1990885)) (node (lf 3162443) (lf 91262820859940) (lf 3162443) (lf 3162443)))) (node (node (node (lf 109962438246537) (lf 819744752043212816) (lf 109962438246537) (lf 109962438246537)) (node (lf 64325524299827) (lf 6862999522521609830416) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448521) (lf 141297176690708) (lf 14027448521) (lf 14027448521)) (node (lf 9298262528114529304756) (lf 9530310670) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 97316511015053) (lf 1134996726765027356) (lf 97316511015053) (lf 97316511015053)) (node (lf 8254906427) (lf 8043618172535514284062) (lf 8254906427) (lf 8254906427)) (node (lf 14966907031) (lf 141303619682354) (lf 14966907031) (lf 14966907031)) (node (lf 115457138711704186634616894) (lf 882786895388885012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119307280490633) (lf 810743601377476654) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548465) (lf 9371864822732938641460) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 6124994647185017716744) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 16375513124) (lf 3490079) (lf 3490079))) (node (node (lf 89462576903014139050622984) (lf 954873083104755784) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486237360290619402) (lf 9150566961834990714964) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8121098345) (lf 7231799293808627335180) (lf 8121098345) (lf 8121098345)) (node (lf 3293523) (lf 1098986069003108388) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42333143965709) (lf 734172511369134104) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 9372080975723843518480) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 909815645481811990) (lf 14295916691) (lf 14295916691)) (node (lf 113643749955258445950812216) (lf 1107963581577969678) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 981874339568369694) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 9150485872852442087464) (lf 8389107765) (lf 8389107765)) (node (lf 1777877) (lf 141300532576326) (lf 1777877) (lf 1777877)) (node (lf 2105599) (lf 891794097059708948) (lf 2105599) (lf 2105599))) (node (node (lf 990895282853224588) (lf 900818892459933748) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1459212463857270853) (lf 9372080995515052818484) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 882780298319003656) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 852018) (lf 3457325) (lf 3457325))) (node (node (lf 1417261) (lf 1117004868713644108) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 725156514947497992) (lf 14027432139) (lf 14027432139)) (node (lf 15369609389) (lf 891789696731217932) (lf 15369609389) (lf 15369609389)) (node (lf 3285391) (lf 91266444836902) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 1098987168514752562) (lf 1409392645)) (node (lf 3288719405) (lf 1080983768276009050) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 1157506477490077708) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161131920359472) (lf 9002893890470824935436) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 17043571204103) (lf 981874339165716504) (lf 17043571204103) (lf 17043571204103)) (node (lf 1107986675685179542) (lf 9372080980121890029592) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 117112149942421) (lf 17248977012) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204713140443) (lf 9002686729286012026900) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 954862087519273109) (lf 927833893154439208) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228309023) (lf 9298113870836938735660) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 1157562559697469558) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211529) (lf 747680004066017302) (lf 3211529) (lf 3211529))) (node (node (lf 1319071) (lf 927841589735833654) (lf 1319071) (lf 1319071)) (node (lf 48933166964805) (lf 9150539925943575281722) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 882780300735184904) (lf 2105567) (lf 2105567)) (node (lf 3522881) (lf 135253487173706) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3473791) (lf 9002920943954426413126) (lf 1122313)) (node (lf 16174686381) (lf 6862891436130552741904) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 88520215789582) (lf 1712209) (lf 1712209)) (node (lf 1675407239156768852) (lf 9002677718788222386190) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 927837190414786698) (lf 900809546141335580) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622839) (lf 9372026939125384740892) (lf 16711622839) (lf 16711622839)) (node (lf 16577667283) (lf 17247830052) (lf 16577667283) (lf 16577667283)) (node (lf 14020102025498824769596) (lf 882786895388770324) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1253401) (lf 900814494413422636) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 9297978767246163886132) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 9076437670186895654920) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 7748542320551616135190) (lf 3473689) (lf 3473689))) (node (node (lf 95668787273890) (lf 954865386523361338) (lf 95668787273890) (lf 95668787273890)) (node (lf 114912455614601) (lf 9371927884122838220872) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 6124985642184786214924) (lf 1990819) (lf 1990819)) (node (lf 3342667) (lf 945847186716147748) (lf 3342667) (lf 3342667)))) (node (node (node (lf 106507) (lf 900827137522073616) (lf 106507) (lf 106507)) (node (lf 64324987297813) (lf 7527109330774125920272) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 945837291111456788) (lf 16174948557) (lf 16174948557)) (node (lf 8121147447) (lf 747675606019506190) (lf 8121147447) (lf 8121147447))) (node (node (lf 97316510998665) (lf 783715955963707422) (lf 97316510998665) (lf 97316510998665)) (node (lf 137451705696443) (lf 9372026940224896368670) (lf 137451705696443) (lf 137451705696443)) (node (lf 999917878626533526) (lf 891820489163980868) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 140204578889951) (lf 1098959680723894292) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1286173) (lf 918829992434565166) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 9150512901047276126260) (lf 1515681) (lf 1515681)) (node (lf 9298154428528259072156) (lf 9127100424) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3227941) (lf 107763280150566) (lf 3227941) (lf 3227941))) (node (node (lf 828759099802173576) (lf 1080973872671359048) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416439435) (lf 9372081013107238862932) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047028777) (lf 9395535884) (lf 7047028777) (lf 7047028777)) (node (lf 3359067) (lf 108858631045156) (lf 3359067) (lf 3359067)))) (node (node (node (lf 86321394720907) (lf 774708756306296856) (lf 86321394720907) (lf 86321394720907)) (node (lf 65425170161715) (lf 6641539518842936737816) (lf 65425170161715) (lf 65425170161715)) (node (lf 1744981) (lf 11141390374) (lf 1744981) (lf 1744981)) (node (lf 136905775554745) (lf 891790798524825614) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182836931263069331460) (lf 1134996726899245086) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685107381) (lf 9371864816135868874792) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 1157562556476244038) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 9002956945263654748180) (lf 3162371) (lf 3162371))) (node (node (lf 52231030431759) (lf 927840490224205876) (lf 52231030431759) (lf 52231030431759)) (node (lf 117111747322053) (lf 9150539923744552026166) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 1098953083654012936) (lf 17114587343) (lf 17114587343)) (node (lf 3195187) (lf 108864805060676) (lf 3195187) (lf 3195187))) (node (node (lf 11068316686594672459788) (lf 1144026468625399884) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 112713566560397) (lf 725160912994074632) (lf 112713566560397) (lf 112713566560397)) (node (lf 131956697825452) (lf 747674507313201164) (lf 131956697825452) (lf 131956697825452)) (node (lf 3457393) (lf 9002893904764476096550) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 141837671120900) (lf 3277173) (lf 945847188192903206) (lf 141837671120900)) (node (lf 4228243495) (lf 1080977171206242382) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 1157532865501102088) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174932143) (lf 9076545758776975998988) (lf 16174932143) (lf 16174932143))) (node (node (lf 112711552835723) (lf 878300893584719896) (lf 112711552835723) (lf 112711552835723)) (node (lf 93694038668630720082395158) (lf 7527046284777389129752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 13154656324) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812229816) (lf 9002920913168100835342) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516339626131) (lf 783718705078321192) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058205) (lf 9372026945722454507560) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 1157559258209747018) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 10066624534) (lf 3260675) (lf 3260675))) (node (node (lf 122608365592719) (lf 1080962877555081268) (lf 122608365592719) (lf 122608365592719)) (node (lf 1026937276696404162) (lf 9372062982216054931510) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 778321) (lf 7305658325498614562824) (lf 778321) (lf 778321)) (node (lf 3391797) (lf 135253084520516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 134148204068914) (lf 4630814725)) (node (lf 3288702993) (lf 1144034165206794330) (lf 3288702993) (lf 3288702993)) (node (lf 14027448463) (lf 882782501436162060) (lf 14027448463) (lf 14027448463)) (node (lf 16846332147) (lf 7748542315054057996300) (lf 16846332147) (lf 16846332147))) (node (node (lf 43433863536647) (lf 734173611149213724) (lf 43433863536647) (lf 43433863536647)) (node (lf 3825655833) (lf 6641602571436743295004) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 16778272890) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204578660539) (lf 9932521492) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 30238650327047) (lf 1080956280485314600) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819325111) (lf 8043618181331607306286) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 630578717978099720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457297) (lf 7748380190965030502422) (lf 3457297) (lf 3457297))) (node (node (lf 29140078370853) (lf 1080963977066709046) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 9371927876426256826426) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 1125974681821446152) (lf 1810593) (lf 1810593)) (node (lf 3293509) (lf 137453047332946) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760605864921497911300) (lf 734173610343907344) (lf 1098989367538286666) (lf 79791760605864921497911300)) (node (lf 1378133375436881971) (lf 7526983229984559317008) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448841) (lf 1098966829294845966) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028021) (lf 9529753614) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 26939175854093) (lf 927848736091652124) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622825) (lf 7527082316872943042590) (lf 16711622825) (lf 16711622825)) (node (lf 14967005383) (lf 91266444738593) (lf 14967005383) (lf 14967005383)) (node (lf 16980598973) (lf 1098959680723779604) (lf 16980598973) (lf 16980598973))) (node (node (lf 84628054252200188107210760) (lf 954857689941966892) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 9150422829054728552500) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 7231790284410349322248) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 11140382756) (lf 3440925) (lf 3440925))) (node (node (lf 31338833174565) (lf 1135009371618508858) (lf 31338833174565) (lf 31338833174565)) (node (lf 972891882211819656) (lf 9372026965513663807564) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443547845) (lf 666609717644263436) (lf 16443547845) (lf 16443547845)) (node (lf 3359055) (lf 111055640870948) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597722763) (lf 954870333050617872) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460757) (lf 9371783738148436525072) (lf 134702859460757) (lf 134702859460757)) (node (lf 8855378520966094717072) (lf 1107974028952256532) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712130743) (lf 747675606824828942) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252833928) (lf 900809546275553310) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548349) (lf 9371765736944066543656) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 141300398358596) (lf 1777753) (lf 1777753)) (node (lf 17114783935) (lf 7748515297854340235284) (lf 17114783935) (lf 17114783935))) (node (node (lf 85837127663781805736230924) (lf 1080959579020197934) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 9298113875234985246772) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 115457848393736) (lf 8523604047) (lf 8523604047)) (node (lf 3424553) (lf 134151559610406) (lf 3424553) (lf 3424553))) (node (node (lf 101166882300040) (lf 1144024267454660680) (lf 101166882300040) (lf 101166882300040)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 16980517093) (lf 9396092940) (lf 16980517093) (lf 16980517093)) (node (lf 3375457) (lf 115455700910116) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1098969576328986662) (lf 1335443)) (node (lf 11879702671) (lf 981901277938794580) (lf 11879702671) (lf 11879702671)) (node (lf 13758931085) (lf 74773770280968) (lf 13758931085) (lf 13758931085)) (node (lf 16107815086) (lf 945832893065084940) (lf 16107815086) (lf 16107815086))) (node (node (lf 112711552966797) (lf 878304192119652376) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 7822230218754297856024) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 14094180434) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979483) (lf 1125977980356329486) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117108525703317) (lf 878301994170105896) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091037) (lf 6862999537914772619308) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195859) (lf 1098993765584617505) (lf 67626341195859) (lf 67626341195859)) (node (lf 3350935) (lf 108861718052886) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619609742) (lf 1144013272338382900) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4899528711) (lf 9150485882748046737466) (lf 4899528711) (lf 4899528711)) (node (lf 761937) (lf 9224119709167897591816) (lf 761937) (lf 761937)) (node (lf 3391803) (lf 13288407110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 9002902928456405270596) (lf 4764803079)) (node (lf 7583703057) (lf 1135043456478969976) (lf 7583703057) (lf 7583703057)) (node (lf 14966972619) (lf 141296640262156) (lf 14966972619) (lf 14966972619)) (node (lf 16846315731) (lf 9076743917160580661260) (lf 16846315731) (lf 16846315731))) (node (node (lf 113810124972175) (lf 878296495806578716) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 6862999529118679597084) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 3355738145) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135045111048782010) (lf 115458653700116) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10671562903) (lf 1144021519011135528) (lf 10671562903) (lf 10671562903)) (node (lf 12819292335) (lf 9371783754641110941742) (lf 12819292335) (lf 12819292335)) (node (lf 1126020867820241098) (lf 630578721601978376) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326229) (lf 909809593067388950) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 1144014371850010678) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 9298276008120105762874) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105553) (lf 639588116256112652) (lf 2105553) (lf 2105553)) (node (lf 3408201) (lf 135256305746036) (lf 3408201) (lf 3408201)))) (node (node (node (lf 110512261243017) (lf 783715955024183312) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 7527028265980833103888) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 88520618442772) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513076) (lf 108861181181966) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 82209907429036952849072136) (lf 981891931620196380) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124083) (lf 9150395795362336374814) (lf 4094124083) (lf 4094124083)) (node (lf 14161600663) (lf 115459526115378) (lf 14161600663) (lf 14161600663)) (node (lf 9445872513900345000124) (lf 747678908983590932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101715094462601) (lf 1080958479508570156) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564833) (lf 9150485879449511854132) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 9076464691784659927048) (lf 14832853149) (lf 14832853149)) (node (lf 3408159) (lf 13556596772) (lf 3408159) (lf 3408159))) (node (node (lf 26940786647049) (lf 918844288233209928) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175256455500821782538) (lf 9298113889528636407886) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 974919) (lf 675616912335618060) (lf 974919) (lf 974919)) (node (lf 3195219) (lf 909834881834975268) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1155085) (lf 1116982327450206224) (lf 1155085) (lf 1155085)) (node (lf 134152768102548) (lf 8855391997673941401616) (lf 134152768102548) (lf 134152768102548)) (node (lf 185823505580115) (lf 1157516373765963798) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144050661371822262) (lf 909805195020877838) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 115458788458643) (lf 927848736225869854) (lf 115458788458643) (lf 115458788458643)) (node (lf 8389107771) (lf 9150422822457658785832) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 945864784204152902) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 9224254823753788719124) (lf 1056893) (lf 1056893))) (node (node (lf 121508719730829) (lf 878301994975412276) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 9298239976024551850036) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 137448081276936) (lf 1827035) (lf 1827035)) (node (lf 3260715) (lf 13288128562) (lf 3260715) (lf 3260715))) (node (node (lf 163830319906826) (lf 981896879892283468) (lf 163830319906826) (lf 163830319906826)) (node (lf 12249052440094493458444) (lf 9372081032898448162936) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517037) (lf 747674506507878412) (lf 16980517037) (lf 16980517037)) (node (lf 3490145) (lf 137447141605412) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1409359877) (lf 3473785) (lf 107759119401010) (lf 1409359877)) (node (lf 12819226767) (lf 1135023665269669972) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 1157559253780561928) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200673840) (lf 7305793435686459179020) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 918828892453707914) (lf 927831143637172248) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 855785096552431766) (lf 7822338305145354944536) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 134705007206611) (lf 2105448) (lf 134705007206611) (lf 134705007206611)) (node (lf 1702428837122097210) (lf 7305586274501646270484) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 954848893111279762) (lf 900827139132686376) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228341791) (lf 7527109346167288709164) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185290) (lf 141303753916520) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3514795) (lf 134150485868566) (lf 3514795) (lf 3514795))) (node (node (lf 270365) (lf 900827140072210486) (lf 270365) (lf 270365)) (node (lf 113263121064130) (lf 8855364999165921312826) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827037) (lf 1098953083654127624) (lf 1827037) (lf 1827037)) (node (lf 3440961) (lf 115462277578826) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 9002956971651933814852) (lf 2617434119)) (node (lf 16174686383) (lf 6862873421732043227152) (lf 16174686383) (lf 16174686383)) (node (lf 13893165199) (lf 10805690382) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 666610813532012558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198828687) (lf 819744752848519196) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639157) (lf 7527109337371195686940) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 111061479538724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020102025499227619420) (lf 137448886583316) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 12282159251) (lf 12282159251)) (node (lf 17114325167) (lf 7600878312461798129716) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 6124958618387998687240) (lf 6241869901) (lf 6241869901)) (node (lf 3375385) (lf 7748515298953851863062) (lf 3375385) (lf 3375385))) (node (node (lf 3691372583) (lf 918836589504331834) (lf 3691372583) (lf 3691372583)) (node (lf 114912455614661) (lf 9150539933640156676168) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 9076437672385918910476) (lf 1876163) (lf 1876163)) (node (lf 3244363) (lf 882796790993436708) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109962438312073) (lf 837759150552727568) (lf 109962438312073) (lf 109962438312073)) (node (lf 29140480991253) (lf 7822230214356251344912) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948559) (lf 882786895388745748) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040562678857908) (lf 134149948997646) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114908697059469) (lf 756694358199435294) (lf 114908697059469) (lf 114908697059469)) (node (lf 8254873651) (lf 9297996769550045495326) (lf 8254873651) (lf 8254873651)) (node (lf 16577716375) (lf 137447141163041) (lf 16577716375) (lf 16577716375)) (node (lf 14093889002893577273406) (lf 891794094777843732) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 7969822190145161576596) (lf 819750800632234030) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548449) (lf 7822347327737772490804) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 675614714251886600) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 16509747236) (lf 3522847) (lf 3522847))) (node (node (lf 89464347826477860678582280) (lf 954873085252239432) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410416455883) (lf 9298239993616737894484) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161865) (lf 7305586270103599759372) (lf 7584161865) (lf 7584161865)) (node (lf 3342675) (lf 1126007667169984548) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42334217707533) (lf 734173610880778264) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796967) (lf 6346382606463792283672) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698569875) (lf 1157559254720086038) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445145505848) (lf 7748515294555805351950) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190542357) (lf 981891931754414110) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 9371846801737359360040) (lf 4094009373) (lf 4094009373)) (node (lf 1777865) (lf 1157559257941311558) (lf 1777865) (lf 1777865)) (node (lf 2105597) (lf 9002902902068126203924) (lf 2105597) (lf 2105597))) (node (node (lf 8117414157133615890572) (lf 900827139937992756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459208065542299652) (lf 7600896327959819272246) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827023) (lf 891787497707962376) (lf 1827023) (lf 1827023)) (node (lf 3457327) (lf 16375513138) (lf 3457327) (lf 3457327))) (node (node (lf 3288703013) (lf 1135019267223158860) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 630578723279699976) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980222125) (lf 945832893064970252) (lf 16980222125) (lf 16980222125)) (node (lf 3375473) (lf 1098969576328544294) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 2483134469) (lf 3244411) (lf 111057654333490) (lf 2483134469)) (node (lf 3288719401) (lf 1117012565295038554) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 1157507577001721868) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974481) (lf 9076680866765797359628) (lf 1974481) (lf 1974481))) (node (node (lf 25840603766799) (lf 1080953530968047640) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974220062870) (lf 6346391615862070296604) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470319253) (lf 16510099574) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204713140411) (lf 9076473705580984451092) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1237015) (lf 954855490918711336) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 9372026947921477763116) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 5460866824533992112136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 82466727821334) (lf 3326221) (lf 3326221))) (node (node (lf 1319069) (lf 927848737836482614) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 9298113878533520130106) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 891787499989942280) (lf 1826977) (lf 1826977)) (node (lf 3547567) (lf 137452510462026) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 945864780378947654) (lf 22541666230281)) (node (lf 11879653521) (lf 7822122127965194256400) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 1157516373229092878) (lf 5436465229) (lf 5436465229)) (node (lf 1675405039931916340) (lf 9076464695083194810382) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927837191354318991) (lf 900827138327379996) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622761) (lf 9372080982320913285148) (lf 12416622761) (lf 12416622761)) (node (lf 14564352151) (lf 135250735710244) (lf 14564352151) (lf 14564352151)) (node (lf 16980599029) (lf 891794094777729044) (lf 16980599029) (lf 16980599029))) (node (node (lf 13745439023113) (lf 900827139401121836) (lf 13745439023113) (lf 13745439023113)) (node (lf 516145) (lf 9371765743541136310324) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 81372987424776) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 9002920917566147346454) (lf 3490073) (lf 3490073))) (node (node (lf 100066833784994) (lf 981886984287633466) (lf 100066833784994) (lf 100066833784994)) (node (lf 114912455598217) (lf 9372026963314640552008) (lf 114912455598217) (lf 114912455598217)) (node (lf 1597603) (lf 666609714020384780) (lf 1597603) (lf 1597603)) (node (lf 3391821) (lf 91266444738596) (lf 3391821) (lf 3391821)))) (node (node (node (lf 5033271307) (lf 918823943845543952) (lf 5033271307) (lf 5033271307)) (node (lf 93089501971846011145191444) (lf 7822257235954015617040) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 945844442366623764) (lf 14027432081) (lf 14027432081)) (node (lf 8523800631) (lf 891790796242845710) (lf 8523800631) (lf 8523800631))) (node (node (lf 114908697043081) (lf 810737553727979550) (lf 114908697043081) (lf 114908697043081)) (node (lf 137451705696443) (lf 9372080983420424912926) (lf 137451705696443) (lf 137451705696443)) (node (lf 1108007568621060246) (lf 891820487016497220) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 140204578889919) (lf 1107966880112853012) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10478020867438799912972) (lf 927837191689322542) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 2105529) (lf 9298086853637220974644) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 91268592222216) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 108862791794726) (lf 3260709) (lf 3260709))) (node (node (lf 101166882300070) (lf 1080973874818842696) (lf 101166882300070) (lf 101166882300070)) (node (lf 981897982156300482) (lf 9298239996915272777818) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642313) (lf 9395650572) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391835) (lf 1098987168514752548) (lf 3391835) (lf 3391835)))) (node (node (node (lf 95117487743115) (lf 878296495538143256) (lf 95117487743115) (lf 95117487743115)) (node (lf 30239992635415) (lf 9150296712871999160344) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 11141128230) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775325369) (lf 9002902898769591320590) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182981059645284720644) (lf 1135014319085289502) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107373) (lf 8043735271623384268840) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 945866983227408458) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 9224317874148572020756) (lf 3187075) (lf 3187075))) (node (node (lf 10551816850933027094542) (lf 954862087988478004) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 125908377247941) (lf 9298113876334496874550) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 1107960283042971656) (lf 14966972575) (lf 14966972575)) (node (lf 3227955) (lf 111063828348996) (lf 3227955) (lf 3227955))) (node (node (lf 11879686285) (lf 954876381639639118) (lf 11879686285) (lf 11879686285)) (node (lf 14832738507) (lf 10805641224) (lf 14832738507) (lf 14832738507)) (node (lf 138554572898476) (lf 7231871351402665394188) (lf 138554572898476) (lf 138554572898476)) (node (lf 3482023) (lf 9076680881059448520742) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1204363) (lf 3309941) (lf 9002956955159259398182) (lf 1204363)) (node (lf 3154436111) (lf 1135020366734786638) (lf 3154436111) (lf 3154436111)) (node (lf 14027432077) (lf 891801246032773128) (lf 14027432077) (lf 14027432077)) (node (lf 17114456239) (lf 882782497342373900) (lf 17114456239) (lf 17114456239))) (node (node (lf 95118293082253) (lf 819744752580083736) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407855654) (lf 7822194189957278826520) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 13154394180) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315055288) (lf 945833994053369870) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117108525670547) (lf 810740302842593320) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091061) (lf 9372062974519473537064) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278219) (lf 1157560357721391178) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 91269531746326) (lf 3293443) (lf 3293443))) (node (node (lf 855771900802154638) (lf 1116991674574110772) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1026937276964839618) (lf 9372080996614564446262) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1056863) (lf 747672311913824264) (lf 1056863) (lf 1056863)) (node (lf 3424565) (lf 137452107808836) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 135247849914418) (lf 1006706695)) (node (lf 7583703085) (lf 1117024659922944112) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 891801246301208588) (lf 122609439695047) (lf 122609439695047)) (node (lf 16443662547) (lf 9076707888363561631756) (lf 16443662547) (lf 16443662547))) (node (node (lf 43433863667727) (lf 756694358065217564) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639543) (lf 6862963500321660567580) (lf 8120639543) (lf 8120639543)) (node (lf 121510330671253) (lf 17249026170) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144052860663513306) (lf 107762072190996) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1252030384833748998) (lf 1116985077504344104) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 12819325103) (lf 8855274920576303972398) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 7231754255613330292744) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490065) (lf 747680008495218710) (lf 3490065) (lf 3490065))) (node (node (lf 1315075283132653572) (lf 1116992774085738550) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57729796874309) (lf 9150666026733141884986) (lf 57729796874309) (lf 57729796874309)) (node (lf 1777873) (lf 78074720927756) (lf 1777873) (lf 1777873)) (node (lf 3342661) (lf 16375513192) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92919001391241) (lf 756694357259911184) (lf 1098993765584797778) (lf 92919001391241)) (node (lf 168228903354419) (lf 7822131135164449013776) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965261) (lf 1107974028549603342) (lf 7583965261) (lf 7583965261)) (node (lf 136905641074869) (lf 91268994875406) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 26939175854089) (lf 954852741669879836) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622809) (lf 7600869293167915466782) (lf 16711622809) (lf 16711622809)) (node (lf 16577716435) (lf 91270270484518) (lf 16577716435) (lf 16577716435)) (node (lf 16980549853) (lf 747678905359712276) (lf 16980549853) (lf 16980549853))) (node (node (lf 84628054252200188107194376) (lf 954870334929666092) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 9297996781644673400884) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 7305577260705321746440) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 409636) (lf 3473693) (lf 3473693))) (node (node (lf 22542605918217) (lf 1135014320964337722) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211803272) (lf 9372062994310682837068) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974953) (lf 9002677717688710758412) (lf 974953) (lf 974953)) (node (lf 3408207) (lf 115454224252964) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13624254603) (lf 981874338628845584) (lf 13624254603) (lf 13624254603)) (node (lf 103366442524820) (lf 9150485859658302554128) (lf 103366442524820) (lf 103366442524820)) (node (lf 1728595) (lf 1107966880851607572) (lf 1728595) (lf 1728595)) (node (lf 17114783987) (lf 7453232281387094294542) (lf 17114783987) (lf 17114783987))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 10134659219) (lf 10134659219)) (node (lf 4094124085) (lf 7379535391378320605224) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 1098986069003108385) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099733975230) (lf 882786897804951572) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386137229) (lf 1116988376039227438) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 9150566944242804670516) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 9127657480) (lf 6375989279) (lf 6375989279)) (node (lf 3522857) (lf 135251071254566) (lf 3522857) (lf 3522857))) (node (node (lf 3959808045) (lf 927853684363739212) (lf 3959808045) (lf 3959808045)) (node (lf 44535388921925) (lf 9298276037806919712880) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112397) (lf 134149814779916) (lf 16175112397) (lf 16175112397)) (node (lf 3408225) (lf 1098993765584617508) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1107976775717945382) (lf 1597587)) (node (lf 105015105872015) (lf 981901280086278228) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738445) (lf 88519813693448) (lf 14832738445) (lf 14832738445)) (node (lf 17047339182) (lf 76972793675788) (lf 17047339182) (lf 17047339182))) (node (node (lf 774704907479523466) (lf 900809545872900120) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015642742935) (lf 9371765728147973521432) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771155) (lf 17248698450) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979451) (lf 9076897040647423164430) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117110136316053) (lf 837761900606865448) (lf 117110136316053) (lf 117110136316053)) (node (lf 9298010295745849426076) (lf 7822230229749414133804) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626341195851) (lf 1108000967859552338) (lf 67626341195851) (lf 67626341195851)) (node (lf 3416479) (lf 111060741341206) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843072142) (lf 1144021519816441908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302181895) (lf 8043699252721969889338) (lf 5302181895) (lf 5302181895)) (node (lf 1056861) (lf 882780298319118344) (lf 1056861) (lf 1056861)) (node (lf 3350935) (lf 134153707094086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3506557) (lf 9076689904751377694788) (lf 1543626759)) (node (lf 11879702701) (lf 1144050655733727352) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 725160913396727822) (lf 13893197967) (lf 13893197967)) (node (lf 1126035163149394130) (lf 1098955282677825548) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 113811198713999) (lf 783715955829489692) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 7822230220953321111580) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 8657453092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144052310303523002) (lf 9932963860) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 12282175639) (lf 783720904101576748) (lf 12282175639) (lf 12282175639)) (node (lf 12819292319) (lf 9150485876150976970798) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967331868874) (lf 9076428662987640897544) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211543) (lf 82470351814678) (lf 3211543) (lf 3211543))) (node (node (lf 30239724216359) (lf 1144021519950659638) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 9372062984415078187066) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1712289) (lf 7231763265011608305676) (lf 1712289) (lf 1712289)) (node (lf 3457353) (lf 137455329034356) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92369178460297) (lf 810737552788455440) (lf 92369178460297) (lf 92369178460297)) (node (lf 31339638579237) (lf 7822176171160722800656) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 141297176576020) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618382004) (lf 111060204470286) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 82209907429036952849055752) (lf 1080953531236483100) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8254890043) (lf 9297969747952281223198) (lf 8254890043) (lf 8254890043)) (node (lf 16577618071) (lf 141301337702450) (lf 16577618071) (lf 16577618071)) (node (lf 2089087) (lf 9002758786880050085908) (lf 2089087) (lf 2089087))) (node (node (lf 119307280507017) (lf 1116987276527599660) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105535) (lf 8855355988668131672116) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 82472499068936) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 14093533220) (lf 3440927) (lf 3440927))) (node (node (lf 57727112224777) (lf 927851485340483656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486230763086635018) (lf 9372026966613175435342) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 974887) (lf 6124994649384040972300) (lf 974887) (lf 974887)) (node (lf 3227987) (lf 945863679390810148) (lf 3227987) (lf 3227987)))) (node (node (node (lf 42333143932939) (lf 1134996725959720976) (lf 42333143932939) (lf 42333143932939)) (node (lf 134153036538004) (lf 9150539902853831098384) (lf 134153036538004) (lf 134153036538004)) (node (lf 22683533395) (lf 1157532866440626198) (lf 22683533395) (lf 22683533395)) (node (lf 2039929) (lf 78072305303566) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 954852741804097566) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 9297996775047603634216) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 1157540566243360838) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 7453376399873705295892) (lf 1056889) (lf 1056889))) (node (node (lf 990879889489035404) (lf 837768497676632116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 9372026952319524274228) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 747672307484622856) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 13556596786) (lf 3309867) (lf 3309867))) (node (node (lf 163831125213194) (lf 981896882039767116) (lf 163831125213194) (lf 163831125213194)) (node (lf 12249052440094493409292) (lf 1319041) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16174915757) (lf 76969169682444) (lf 16174915757) (lf 16174915757)) (node (lf 3514795) (lf 882796790993535014) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 2483101701) (lf 3506553) (lf 909835981346619442) (lf 2483101701)) (node (lf 855780697969049742) (lf 1135023667417153620) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534031) (lf 1107974028146950152) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657395039200477232) (lf 7453367388276404027404) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 918828892453732493) (lf 954852741401444376) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989974287311014) (lf 9371864807339775852568) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510330785941) (lf 16375513121) (lf 121510330785941) (lf 121510330785941)) (node (lf 1702429936633724986) (lf 7453160227091591118868) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 954862087250813074) (lf 918826693899681832) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341883) (lf 8043618180232095678508) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 141304022384744) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 135249997512726) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 918834390481076278) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 9150512904345811009594) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 1107960283043086344) (lf 1827033) (lf 1827033)) (node (lf 3473729) (lf 13556842570) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 1126007667170279492) (lf 4764917767)) (node (lf 11879686313) (lf 7526956208386795044880) (lf 11879686313) (lf 11879686313)) (node (lf 14966972559) (lf 9530515470) (lf 14966972559) (lf 14966972559)) (node (lf 66528305913909) (lf 7305577264003856629774) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 783713206245908618) (lf 837759151358033948) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639145) (lf 8043618171436002656284) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834291348) (lf 6979616801) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852675792889672658288700) (lf 747678904554389524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282224791) (lf 837764099630121004) (lf 12282224791) (lf 12282224791)) (node (lf 17114325151) (lf 7822239241346715402292) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 7305550239107557474312) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 9224254824853300346902) (lf 3408153) (lf 3408153))) (node (node (lf 10846928735012546469894) (lf 918841538850160698) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 119310502125765) (lf 9298113886230101524552) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876131) (lf 81373255860236) (lf 1876131) (lf 1876131)) (node (lf 3260747) (lf 891803990382395428) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138699) (lf 878304191582781456) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 8855247882485865283600) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 891801246838079508) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 135249460641806) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 774708756708950046) (lf 114908697059465) (lf 114908697059465)) (node (lf 11585104751533025091634) (lf 9371783745845017919518) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16577519767) (lf 141304022384690) (lf 16577519767) (lf 16577519767)) (node (lf 14093889002893308837950) (lf 945837291111596052) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7969822190145161576584) (lf 837765199141748782) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105533) (lf 8043708256622689763380) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 675614717875765256) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 16778215460) (lf 3178789) (lf 3178789))) (node (node (lf 97318121824393) (lf 981894680869027912) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813212455051) (lf 9372026969911710318676) (lf 113813212455051) (lf 113813212455051)) (node (lf 8121032777) (lf 7748308127873434304524) (lf 8121032777) (lf 8121032777)) (node (lf 3391829) (lf 909835981346619428) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217805837) (lf 756694357796782104) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 7526974227183351070744) (lf 34638307680295) (lf 34638307680295)) (node (lf 133605361344659) (lf 1318948) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955257345633878072) (lf 9002893891570336563214) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801155093) (lf 1080953531370700830) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 7822338313941447966760) (lf 8389107757) (lf 8389107757)) (node (lf 2040025) (lf 1107994370789785670) (lf 2040025) (lf 2040025)) (node (lf 2105593) (lf 909808495569223700) (lf 2105593) (lf 2105593))) (node (node (lf 34636696838159) (lf 918833290969448500) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463588810756) (lf 9371783759039157452854) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2089183) (lf 909801896485879816) (lf 2089183) (lf 2089183)) (node (lf 3522863) (lf 16509747250) (lf 3522863) (lf 3522863))) (node (node (lf 4094009381) (lf 1135019269370642508) (lf 4094009381) (lf 4094009381)) (node (lf 121509793849541) (lf 1157502079175065608) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554573095116) (lf 1098955282677268492) (lf 138554573095116) (lf 138554573095116)) (node (lf 3408241) (lf 7748515307749944885286) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 4630618117) (lf 3277179) (lf 1107996566926999602) (lf 4630618117)) (node (lf 3288719377) (lf 1135026963804553306) (lf 3288719377) (lf 3288719377)) (node (lf 14027448523) (lf 10805673996) (lf 14027448523) (lf 14027448523)) (node (lf 1974449) (lf 9224254819355742208012) (lf 1974449) (lf 1974449))) (node (node (lf 43432789811215) (lf 1116982327987077144) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 7526983236581629083676) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 17248993398) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067032763) (lf 9224047658170929299476) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 17044108140551) (lf 954870334661230632) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228243487) (lf 9298276000423524368428) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 76974940848136) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375377) (lf 909809593067274262) (lf 3375377) (lf 3375377))) (node (node (lf 1319065) (lf 954863187500105782) (lf 1319065) (lf 1319065)) (node (lf 40136939708425) (lf 8855419042361449857082) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 9002920909869565952008) (lf 1810649) (lf 1810649)) (node (lf 3178821) (lf 14093713490) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 9002956972751445442630) (lf 40133852274697)) (node (lf 16174686377) (lf 6198817656675055681552) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 88520215904270) (lf 5436465225) (lf 5436465225)) (node (lf 1675407238955171892) (lf 82472901722126) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927837191354310794) (lf 918823944650850332) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622745) (lf 7527046288075924013086) (lf 12416622745) (lf 12416622745)) (node (lf 16577667271) (lf 891803996489564198) (lf 16577667271) (lf 16577667271)) (node (lf 139105067245789) (lf 909808493555646484) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84626873552489231146975240) (lf 918828892922937388) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516129) (lf 7527109350565335220276) (lf 516129) (lf 516129)) (node (lf 6241820701) (lf 666607514057605128) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 9002956946363166375958) (lf 3522841) (lf 3522841))) (node (node (lf 100067236438178) (lf 981891933633462330) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502109321) (lf 9298276015816687157320) (lf 119310502109321) (lf 119310502109321)) (node (lf 133056209371298) (lf 7231790286609372577804) (lf 133056209371298) (lf 133056209371298)) (node (lf 3440973) (lf 1107976775717404708) (lf 3440973) (lf 3440973)))) (node (node (node (lf 122891) (lf 927831143100301328) (lf 122891) (lf 122891)) (node (lf 93091568025198314593337380) (lf 8043618164838932889616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 141297177133076) (lf 16174948553) (lf 16174948553)) (node (lf 16712130803) (lf 909805195020763150) (lf 16712130803) (lf 16712130803))) (node (node (lf 7674566190327676371080) (lf 819744752982736926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 6862999535715749363752) (lf 137451705696443) (lf 137451705696443)) (node (lf 1108004269683425430) (lf 1157533969039278148) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17114816735) (lf 1125981278890770452) (lf 17114816735) (lf 17114816735))) (node (node (lf 10478164982626875768844) (lf 954858789453594670) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1450145) (lf 8043735278220454035508) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 9127215112) (lf 6376087631) (lf 6376087631)) (node (lf 3309861) (lf 111061815083046) (lf 3309861) (lf 3309861))) (node (node (lf 96768366002312) (lf 1117002669690388552) (lf 96768366002312) (lf 96768366002312)) (node (lf 927853687049044106) (lf 9372026973210245202010) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642281) (lf 107761535320076) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539291) (lf 1107994367903711268) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112709673787531) (lf 783715955561054232) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633258023) (lf 9297870665461944008728) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610195) (lf 1318962) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641107641) (lf 9076689875064563744782) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981059645553156100) (lf 1144003926154002462) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685107357) (lf 9298140890235679752232) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 1157540566511796298) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 1098959680724336660) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613844549654) (lf 954870335466537012) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8412670172896167502018) (lf 9371900852629469298742) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 1125974681820889096) (lf 17114587295) (lf 17114587295)) (node (lf 3277107) (lf 115461874925636) (lf 3277107) (lf 3277107))) (node (node (lf 12684992653) (lf 954876383787122766) (lf 12684992653) (lf 12684992653)) (node (lf 121509793849485) (lf 88519813136392) (lf 121509793849485) (lf 121509793849485)) (node (lf 138553767592108) (lf 7305658327697637818380) (lf 138553767592108) (lf 138553767592108)) (node (lf 3506545) (lf 891803992664358950) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p31974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c414873693f71bdc3798bc70dea2f245bb863513f62d4a5bbc6f50df21bdc3798bc7178a0d841ae81e515f6177c68985c10bed1fee38987fa93f71bd437c85fd00da1bcc4fd89f90dee2f1c5e4835d06ae18c43198271178603bc0848111021e2ae454b81950a8a0be40b284f105661d0c3878737028e1fe457d803d14d601f40084b3d86c20d5c1004ab38dee1bcc33647af981230141ce8c10876719dc1d988150ffa1eba32ac6550b66193a558c0f701ea2ac23b3c7170ecd2a3e2ee8c9494b3019c00847f986c20d740f247f78e2a1ffc30b461b8e86058a2c5c6f30dee2e1437a8b8706ba0d5c68c858b0b82344c31a82691679162e68c86f30dee2e1437c8b810dea2e1c37485a90b46166c2fc85f716ee1fe42c5859109d213b42788b7f16f22a3c1bd84ad095e18c4086810f1566193417c86230d76137441381490e1e445c3fb8a59045a186a3fccb770dea346437986f7170a2e1c88f80ef0ff218cc31a8b7f167a043c0888a8f1566065c2a282f9223a1c3c3a18160a23b1bcc37b8b850566065c37485a90b361cdc40781430cea0474572c65709b91fe688f80ef1a321bcc37b8b850df22e0437a8b870dd216b41b183610ff22acc0ca854505f2447435d834305620acc413882f15ca2a3c38787150fee1d2430d81650896113c0368b7914b2013407247f9a23e03bc37c86f50bee17e468c86f30dee2e145c086e9224219dc4078811102e1c3c3888715104e1fe439e9125151e065c0a3803b222e2964893c22d089e186a892c6f50de62e1c374810d02162dfc59e853d22470bcc35d512185660ab4547810b1679447e5bb86f90dea17dc2fc86f30b460d8c1ab911f22422acc0468174a243346437986f7170a1be45c086f5170e1ba42d4836306ba151417c86bb223a209c1a182b105661c3c5728a8f0fee056430d804d08962de288fc6f30dee2e1437a8b870b52168c318863309622dfa88ec2f90a8a19dc35d911b901e44664148826a22f16b41b1836101160392669c75f0f4b1f8c3d24b778df21bd42fc86f30dee2e145c389ad135e0d741ab834f222e16fc31690a7167a18d46698b76a22f189c2df5115902620aa68cc6f30dee2e1437c85d317012dde16d8b7699a7346416a8cd2a227168c1b1835702e5444603083cea21f0b54838510d8df21bd42fb510b88de1f4600287d10fe61c12884c1f1209e1f3a829c25b20a5441e288846ca20b176c1bb457b8de615ec2d851038a9a05ca880c329031943fe18c82a1068943f61a28675218e1e5287dd0c502c943e6379860aa1ef0d3c2cd818ca183164c860848aa1e7164c87986d2a1eb164c84690f390661f92878c2ff21df06740b850c9865a4322826c35906924132876c35106920b62875c6250b7d43a617d82d8a1cf13ec25850d186ce114c2b790df21a216c41ea84fb070d43962cd859d06c9438e3148298a1c30dec2a78410a1bf151c2a48386a1bb1e4c1a250d188a643442d850db8c5a14aa86cc23103c9435e1b38384a17742ec1a250d58346076a869c6230cd906260cd8188a1a30edc21c458f8542163a867c27d1da1433616a824aa1971c5c3f850c983720a52583c6eb0dde2c1a863c711102143162c9874310521f9a0aed0a302b9430e1a882d884bb0c4c12e50c18fce42fe41487d68fdb1c543f68592a17b165c21c47c38fde1f0a85dc791106720d441950b987aa149a397c81b0e5d42d60ed81bf834606fa12ec2e70542090c1a290b504b942de4148784a16b1e144148792a16713fc34350b188ce03b253fc4ab04d129f653f863514f9308e6118c2106c942be11b83030401163e178858ea15b067c84b85a906c942ae0b282630e8a1e1e4098786a15318a42df50a7860609a22c7c2430626163c12e50a588b20dec1e350a38e920d1438a8798a1431b84305509f864a0b6283ed07d0e5d42763f9876ca13707cc0f6505da0ba07ba84cc5c30b7d055e0cf850102ad425e0cf8156830f066c1948186a12b1ed43e7509386ce0dac70b508b85f2422a848c0e90021423e36c86088daf1bac2b286d6a11b1bac36b508b8dda15141a281650f2642264148742a10f1bc4576c61915d70d143fd87fd0f2d20763e7880b901620723e2c8350f89163e3c287870e1e1c443c98745068a163c0b247318fe61cc2573c6f90dee2bb457385dd15d541b6315906c8e031c04002508580c6420e1e99081a0ba07c283fc05f040e07c2386c70d0ee11c263b78707800a1c243834cef835a1be437b86f50de6168c2cd907f0c521a9c354906d0c1219b428282cb0a4e09cc214908120e2174467750818ba2332283fc5cf0b9634523d4c7a920fb206c3e647b590161ed23cfc79f10321de23b5c02503551c0e3b581a70e061d6a3b0c70d0ec141ce37c86f520e51da68348768a0f7416c3e55057800a415c0d5472990321ca283cc24920de11b23e9c7e30fa541de3f987d0a0eb039c008507387f217da838c46f049641be3e987e30f0141b637b86f306ba0d3c33684cf052941ae3bc906990321d5a833c2570491419637b86f5093a192a831c7f30efd418603183d0a0bf00940d3505d8ede1ee63f187b8a0b720643cf5059800a415e3ab88190df541560328010a0a700840d5505190361ea2827c80b0ed51d8e40d8762a09b068c10b504b889608ac2f08618a0930d841ae81b903b9) (ReplayFast.packedGroup 6 0xacc278819714521bd45f58a2b0dd20d5c1a7811d01ce050c00887390e220b643ca8bab05da0c541a28229044629c403e8b1c8faf0d745bf8c6d01de070412686f30df204cc56d86f717d205ec54c84f1032e1ba41b0835d069e18c45c283e518e233bc3eb81210b160a6432b9131007607923ebc6f30dee1be45f482b309e2065c37a8beb0dd2050c6358c6f0e6e1cf40128bb30e1e1c5429e87d7102e122433984670cae30f2677c6f70dea171453f8c330c96188c61e4c71970a18c407786f30dee1be45f4817b15320acc278819714521bd45f58a2b023a039c0a180110e6e020c3878abb0a8a0be48994c6d86ba0d5c1334c498dee1bcc8694c3d8b52166c26e4c338dee1bd424c86270c952f3e1a281450f2a2ac6409873882672ac437986f9145228ac099801096632aec2a280f3223e2ddc0a141338b360d8c1a7813303152ac61b1806521ed186e2d1836306ae05c203fc6f90de628a45158bcf00fe004430d813315b5186e37a86f30df22fac1ab8bcf145628a403f80110b460d8c073817115760be40bd8a99156218c408e86f717d20acc27881970dd20d841ae834f0c361c3c39b8793101e051433b86730076195c0f18297160a162c0e891208c371bd437986f917d60d5c5e78a2b145201fc00885a306c6039c0b88abb05f215140bd8a99032e01b430d407f8df21bd4379836306c20d3c0328c33042e43dc5988adb013a29c403f807d0bf92ac637a86f30df22fac37b8be90b52168c1b1835d06ae039c075826b096205c45b78bd7156218d46314bcf82f62f3c37986f915321be4379859b06c60d741a7818b052a2b6c090858a98671bd437986f917d6168c2cd8357069e01940338c3d19de0b7c2958c4917561a445ef4bcf979e31b46388c330de61be487cc4350c1131c637c86f306c20d3c04c8207042e2cc25e7cc6d0ba231c2408c6f921f11d2e0cb8147019e1c8e39c88130e4505de0cb8811102e1c4438a87230f2a1cf4065834502ee050a0bdc06d02f604ac08e86f90de628a4515836300222f3c0328067156643dc55d8adb0e9644e637a86f30df22fac37b8be90c6618d45eb810f16dd1e2e38b878a979f05ec08e806d0df21bcc5148a2b06c600440328067156643dc55d8adb179e1d2e3a59138906b0b7c5d5474b8dea1bcc37c8beb05f215140ca86e90b46166c18d81630e821d2438c87150e9620bc0bf86b70ac61a2c2958bde8f1320d43c44bcf8de61be437a8beb0dee2fa41ae83570c6218d41358b6e82f70d841ae8357069e05ec8564ab38dea1be4559417b8df21bcc5148a2b02f600441b1835d0b52055437a86f30df22fac37b8be9020604045eb86550c66326a0bdc36306ba16a40aa80ef0dea1bcc37c859b069e01940c78adb02f62aec559c083010217f20bdc19300da1bd437986f917d61bdc5f486e906ae151417c911f0e861c3c3c98ab3163a05ec58282b104460d1418d83150b16427c5d5417b8de61bdc37c8be9009a011c5de8a71044a05ea559c6f50de61be45f58545032601b488f87490e2a20bc3a1870f0f5a1c8417c806700ca00ec37b8be90dd216b42cd8361069e01f40428a7113f6112406780c9043e08a404f8b31160a2f3c10b804d087206e45de838909da0ec488686bb0b6619c45598c9e82f71be437986f517d6151422686e909da06543f385930f261c8417c85a906ba033c065803b007e05ec54c8345212e0a9c89cc12f0b1544de37a86f30df22fac37485a30b360d8c1b0835d07ae01b4042808300ca01fc0338b1d157643dc53882f7044a06542a28adb089a43145ef852b0d161ae4413870f226b0794390803b019d43160ca8563187343140b143d78df21bcc2d685a306c60d84208806907ae038487b8bcf14e22b6c04f8c38a2671ba441386baa2630acc3398147225f205c896c7ef0e7944ae0348010a2531be437982130c15449637c86f30c11448e0979096a2430c6c1a2511f85f205925e1c63522451ebe5e187af19be0e946724bc78df21bd42e085f895eb1be43798af50bba2f1a57ac6f90de62bd45de511da22a1f9288bc73910261fa2389c7130e491f7e38b87dea22b20d43a5510f8b52166c07480e709b542ae88a87d8a0df0d9c8374cf599ea1724689506f8b860e1a68cc14716ee0592669c6f70dea1bcc311866d0c9a09cc1268c1188d641bc1234c098dee1bd42db85bb0c991d5e0d181dc8dfb00940d487570dfa30163e5846a97871ebc1d58bc297e314448874bc78bc62c1257ac5df15e92f1637a86f30dee2fb437c8beb0b5a16a41e38bc10bba00fc6084bc3873e33ca083c6f90dee1bcc5f48a99160a2ef42f180431821041637b86f5020e041432a47858c6a0bcc13086770f0a20a44074a7f86ba0d5c53f826697670de45c3ccd303512de637b86f50b52168c32686550c4e12ba5a9c195215527ee4fd8afb8dea1be459e85fc95730dd454bccd3034d27ee37a86f90de61bdc5e38bc9178a1ba42d1836306ae01b44fd803b16f22e1c5a982f3055a2e146898bf10bba177c5d98afb009601345358a97045a113c27880cf0e421c8c3878711104e1ce435d81470a8a03bc0b88ab8970f2e045c2c5c122192e061ae8b7f86ae09a25bcc6f70de62f1c37a8bc906ba0d5c31886350c662d4c5e1827101de04440878ab9152e06542a282f902ca13c4159814716ef)) (q (ReplayFast.packedGroup 6 0xf5c2c586330c6a2f5c5b790e1177a00fc244870f81de09c22c5c3d70b5a01f437986f906c20d3c1ab835d018a047409590ad15320d8c0728a71018e30521ebc5ad00fa04cc2d184110b861bcc37b86f917d20d841a7835706ba031408e812b215a2a6415984f10dea2fac17c85450dd216a42cd863118661c3a095c133018a047437a86f30df22fac17c854500fa1bdc5f486e90b5a16a42d1859b0076162c5eb83d7153213c4159812b0c621c444fd841109321c3e35d88270e1e203c57286728e2301f41f28afa82571bd437986f917d6151417c803b07ae2a6437b8be909e20acc24480ef01e604ac5b74489832a12221ebc0c5023a1bd437986f917d60be42a281950dd216a41b1835d07ad162e37986f70df22fa437a8beb0c66031408e82f90a8a065437485a906c60d742c58a9902aa03bc1d7458b89d2065415980f50913051c5bb816082670f24062811d0df21bd4379859b06c60d741a7818b15b604cc5ef8711153204842c58489194e438c35344898dea1bcc37c8beb06ae0d3c24447118de61be41a7859b018a04741b1818b15b6158c37a8beb05f215140ca85a906ba0d5c0aa80ef02c21d0438c87db0a2a12263458691106904ce062811d0dea1bcc37c8beb05f215140ca86e90b520d8c1ae813315320f5e0aa80ef22720ebe0b0817d8e921c5441786ba82671bcc37c834f0b36031408e836303162b6c37a8beb0dee2fa42d485a30242162c0be813317ae11c429484dd0cd21aa2099c2b309e20be42a281950dd20d741a7863301ea05843a18133053105f606286f30df20d3c2cd811d06c6062c56d81210dee2fa427885050dea2fac17c8545032a0b2c0be8bd70c6603d40b0874519061c4483887d9091105f637986f90b36031408e86f517d61bdc5f486e90b52168c27882b308e2137429486570d1605ec3188635095a29fc5b7417b85f2151435b911b0ce504ce3878657101e19ca062c6f50de61be45f58545018a1c3c37486f717d2209c5e18b6f05f21aec3188b8082570d741ab826a820f18d41568262818b1bcc37c819500fa1bdc5f485ad06c60d8439b80c5153213c415981450076039453880c7807a041a062c6f30df203145b7880f145228ac37b8be90dea16a41b1836106ba0d5c1a780c702aa42b40809139021e31d45eb8b8509d204ac15882a7160a162c0268299177a004431191370b8a192a095c36306ba16a40aa913918ea2e1403e8c1d06c20d3c1ab90ad0de61bdc37c8be90dd219dc33983af0cae29c40388b1d187a189c2f99064818f1bcc37c87930dea2fac17c81950dee2fa4374812d025e2b6c2c582a70636031c1a241078ff22c12063c6f30df203145b7874d032a01f42d6836306c2031c53880e1013205f2063c07d0df21bcc1148225160a42bc58e40c58f261d3439b86f50de61be45f582f9032a01f437b8be90dd216b41b183610c6a0ab403f8a99020e160c27484ed17ae2ef40958133025a04bc56d858b06360d140c1809901c229c406280c6826701f437c86f3145228ac2d4836306ba055463a8b85095605ea095c5a906c60d74095810302a9031637c86f30b520d7419e8229018a2c140c1804d15b604b484b40c78de61be437b8be9020e13b45de85830e6e01fc54c82ad0f261d3437a8beb05f2065403e86e9183a04b40978adb0b160c6c1a281830452031c582804d17ed041e37986f90dee2fa439b807f15320ab437a8beb0c6a203c3908195145228ac37485a906c60d7433b810701de03e40ac815517ae00ec095801102660ebc53883d70f5a033a1ebc07d0df21bcc224844d13f62ef41bd83d68f5b01f437c86f306c20d5c112820116390ebe023804915e904ce1b1835d0de61be437b8be90e6e01fc54c85a9020e03bc0aa82ad0dea2fac37487930e9a0be40ca807d0b5a0d84096812f15b6162c18d817d068a026406280e114e1041e37986f70df22fa415686f517d618d4374880f0ce619dc39b807f15320934083813318c61bd437b865506c60d742d481590076195c3d686f30df22fa42cd87d706de171424c881706f62ef457a804714e211341d7838909b1205e37986f9145627ec1c18073009229c23ebc5c116f104ce08386f50de61be45f586f717d218d4126807d145228ac0998c750caa2e14255810302f70f5c00841338de61bdc37c8be9049a056c03e85ad06c60d841ae814901ce0394538807313f604cc0f28af4826716b42d483c706f60462083c6f30dee1be45f482ad0dea2fac31a82f90a8a01f41b0835d183630745a9814917ee07940e78b0480ff0ab40ca84f101e6050a03ec6f50de61be45f586f717d201b40bd8a99032e13c4159807d16de041c03f8b30820f1bd437986f917d61bdc5f4807d16de18d40998adb02f62a6415984f100da1ba41ae834f023a04842c582990cae19cc407870f0e86041403f8aba820b065c2a280f3223d01fe37986f70df22fa437a8beb00fa2dbc31a8a291456168c1b1835702e22acc0088105193501f603f87d70de61be4582835d06ae2e04133807d19dd01fe3eb81070de61be4582807f145216b42d4835d06ae0f1c01d81bd170218c440b826696ff065c68c48178de61bdc37c8be902f62a6427881970dd20d741a780ef00fa44c432b8298820f05ec02a81068e7308a43a5407d81de1bcc37c813315b61bdc5f4817b1532) (ReplayFast.packedGroup 6 0x164c865879a8f231e441a24adb868a1e743cd4ad9849607c43bfd09d0efd2af603280d101251c16382800482131bd43798108903f1fcc40f4aa78dee2a9c5734a6795b22cbc04e8a6695771bdc379807d17c6177c5804ab38df21bd403e8bdd0d1e2e7a553c5df17192a6634b881d08dd1dc63b886970f1e208a3d8c68f0d1a420a080c6930d22040239fcb15154e01cc52843b1828e0ec43d8873e952f00fc11280710e952a3e11c80e094ff15dc26c4a7182a2045a515c4630482038a514c4590a9216c230cc6f10c3120d623080e08c9319242a886cc82eb06740ba481785f21ae22c5c5370dda158c0c982ed0d220c542c586b88ff304bc15c81028fef170c1c147df89ea15d422985b08eab0dc422283ee8e87164c88e81828e330bcc376821b21fe1c64327473d8d22090c7bc4727832a0bac0b0451382fe144c3ef87548e4b065417a807102c91c3e1aa835308ba0224072464f8dda14f431c86ba8c37095c12d8ed486c7189c1b680e9093a11e20b8c2b309e2164c88b8142820713e40aa4101820604040b880650dea1bcc5188a3306ae0d3c1b1801082031bd4379861b02022af2081c5a30b5a040c57d841102e201a437a86f3146228cc1ab834f0022444c55e810106c7039c07482d9176204cc61e81098c521aa2080c10302021bd437985a90b460d741ab84b717b6205c07c8834820705c404c86f50de61bdc5f6807d06c616b42d485a306ae1c9c39e8bdb09d2040c2ee85df17822c241e2804b009a00ec3278a731536066422780cd05661c943fe873b028e03bc08441038e861c9c37a86f3146228cc387810318bd1c3e37986f50e7a2f6c37b8bed0202344c31b8b7306ba0d5c387473d8e4e1fdc39e87430dea1bcc5188a3300211cf639e910f18bd1cf60808d130dea1bcc1ae835701de1cf23fbc7430e4e05c404c81010dea1bcc37b8bed146228cc03e85ad0b52168c2ee85df17822c241e2837b009600ec327804d179200445398a9b088e066415984f1019a1c943fe873b028e03bc23984b08e871c9c0b880990dea1bcc37b8bed00fa0d8c2d685a90b460d5c0328173157a065451485dd0bbe2f0458483c5009600ec327804d14e62a6c22782b309e2033439287fd0e761fe40a343858b860e12393c74307721c9a39ec26b19a209645b947278dea1bcc37b8bed00fa0d841ae81e51612177c51446e9877207922c8ca9706ed05c63a1817102021bd437986f717da01f42d485a306c20d741ab859104e21c9c5b985df161207941dc804d102e12dc54d80f717b516463a186f50de61bdc5f6807d1452177c584807d06c20d740f2817107721bcc37a804b14e603bc327859100761bdc5f6804d153613c415986e90332051c3fb873c945304046898cbb0dea1bcc1ae835704d2334412b8b728e4f04046898cbb0dea1bcc1ae83570e4d27ee1fd882780ce02423d8c79d0f6105c60b8874380fa1bd437986f717da2a3c5e041718b5a05c42d483c482e31bd437986f717da01f41b185a306ae00ec64a85dd0bbe2f04584864f009a012c54d8a73056613c422788270e9603bc0b880ef02021bd4379835d06ae1d0a41ac27116e5209e036807d0de61bd437b8bed192a17745e085df1612012c539804d153616b42d483c102021fe440b88271702444c08d482780da1bd437983630b460d5c1bd8bc900e605cc55e481782021bd4379835d06ae318c1388c4f16e6095c62947f982021bd437983630b460d741ab80ef02ea1d0e1388abd01e62dca2e9c0f50a7e2dfa2c8c03b02021bd437986f717da01f41b185ad0b52168c1b085910b1a113c2238a73179203840258049011602240368b0915362c8455e82b105ea2dfc07a85d28e4f317c138825b16e5193e03e86f50de608ac1168b09009629ca2e9c0ef096e2f6a1d9c7ff0fde1c9a0bbc22d089e032a080c10106c6168c1ab81710de61bd40bb8b73020231b20bbc6f50de62af42e081010c621bdc5f6807d0dd20d8c2d4835d049a0ab45bc865506de05dc54d815900760ecc5e0837b17090ece22585dd09da0eca0bbc6f70dea04043798bed00fa03cc2e98c5e821303d40b88abc8207443c0084101978e2cf45c280ef0c621bd437986f717da28c4519807d06c6166c1a7806d010a022c0468a73157a08b4227874307f6004407480e703162b7461e862302062f6c32784e902022a6c1598bc500761d2a081c0e701d230f432b807d089e08b407786f50de61bdc5f686e90212040c5b98a9b055a0bc427881770ce51d0e37986f5170a022c539808d157a0214036807d089e08b40cc80ef0dea1bcc37b8bed146228cc2d1859b06c20d7400880e90a4e2f9429c815f192a1d0c2ef8829226a2c220bec19505f215140be911e8fb70d741ab826718110ebe2a282f9075d1f5e41787498fde1d223d6c6230b7d1e4e1dc80548e3344643c9471786ae0d3c16c47158b8a16fa388c35706c208045e3458b906206041ebc7170ea904ce65382d5190504ae2ef82b115d9031603e86f70de62ebc2ef8af080fb1be437985a306c60d5c03e80c502e62aea063c3b900a1031603e86f30df216b41b1836106ba0d5c1a780c5023a04ac07290ad14e22a6409989fb00e6031c5fb41338de61bdc37c8be906c20d3c1ab835d018a047409590ad15320acc27885ad06c601f40728a7102661bd45f582f90a8a))) (q (q (ReplayFast.packedGroup 6 0x1f6c2df4aff8b8216fa577c7111022080c37c86f50de6171c304910d1a0e2aee2fc841307ca018c0f98ab398c60f3a062cab30189040640886f90de60d841a790f9042d0316062810115752ace37c86f70dea2acc080868d17522eb42ef8aee95671bd45598bbb0bbe2bfc3478ae897771bdc37a8bb997c21a3c5d04b898dea1bcc5c48bbb0d1e2ee25d3d05b06ed1c4667a871106ae0d3c6168cf31a2e17345d38d14985b0d5c1a785c70b9233e467d8ba785b20422388c71119be33d437c86f70dea1bcc5d385fd0bee07cc2d98c2d0b8e172467c8cb30cda00941398b6f199130b637b86f319e632ec2e680251a2a19b41398b6f19a12e9e67a8cdf1022080c37c86f307ca10045d38cf3185a1824217801f00b6310c0198cd119cb0b54614c70903e12e9e34586f90dee0d5c1a785c91852007c02d82db19920b540f8876f0f4a0dd42eb85d5174d337e8398cf519be1724672514b834642a267ac6f90de610a43044711a24a10a43888cf48ee31dc40f847118dea1be42e085f708021c42234c48108d104c6098818a8f63018c3d84785855a1e128a4c441228f44643cc5145962a0ecc0bb51438a2211ba8a0c063079d44fe02d8ae4a27b019c20083dea277016c0f6513980b60b5457250738b8641ca89bc2bb0d0d44d60b78173060a045a899c333031944c602682c302b1449e15c8296a2431f4c2374bc984062f2288fc2ed0d6e447688c90dca23709cc0de5117840609cc56c511386520b625edc02917b5437e01790de991f0c0c1178364991b323c6468364a1430844850510f890218fa881c4811d9d440627c84d8a1ff11541ca50fba1761b5287bc7b507a13b562e78ed4a1c7141423650e188ba2a3a631cc630f75437e3808c9b0f6a4192869c24b2197418c382479f8f3e0de2864c5c71ea143162108c5ea1670aec34250ad8502092a84ec5c71fc931d663a8394a117171c7cf429d83de1dfc124429b853a0d2414d50838932435a289c5630a25307660e8378a0d703a424b847899df1714677506596f20f3a6aac27f1aa9412e22f84fb078134b60e48d2c8a3f146428f85b09dab17342e38ffe9a33171c7fc4d138b8a0e0a677c499070d0dce23587cf0f961ed482d83cf16f20dca653c3970729326e60e837499070f4c84a846c98eb10c426e4c71890a11aa637d09507a531b61408c3298d71f44235471d85ce1e6a03cc37500f21c743d34c638e1a07b262fc3b50729314e00b8bbc989f1d4c1a247c98f921f9261ec14900a930ce12b8246983b416c0024c1b840e07b260ac6710c791cc609387310e093026013870697ef1c1c3c0824697d709641234be98a06045a5f2c6df0c11203e40791190d6d2f7e205838697bb1e0c1234bdb802a1c1a5ebc1cf002e069a5e4c273037d2f162e38f7297870ee41c04bc1872a1f3c20987b507a52ef6014870697571f4c3af4b8d842606ea5c2c25500422d4a5c0c27316ef06fc0de820303822dda5bcc39708260e525bbc70303d92dce31286bf0d592dbe12b8b53848e2cf683581aa966307b4597c1c1040606ea38ac3670c4a1c5254bc48108d520a60a4811490371fb441e48198fa611aa40bc46b102741ec1bc48058c2e1fec3f248038a9214a21d8c4ef0761144e0c98512825708ac09547fd832a43ea0aec19502b91fce2268a96870b0d9c1c2417b8dda05ea0b8c19702e11fc61788b528f0b1bb43c247ef8a7243123f5c2b72191163e0ca858e8ba713ac2e943af832a0eba3f1c1952115041e17981068eab14ec3aa479d8dda205a3c7c195223d19de37786768ceb1bbc33a4163832a058a0b0c19502c1057e0ca815e82cb06540b246d38dd61b4a36ac6eb0da91b4637586d08193066406446738dde19ca067c199019d032e0cc80ca8c2b1bc430a4147832e051a0a0c1970281050e0cb8142827f065c09f4145832e051235bc6ed0d6d1aee37686ba8d6b1bb435a46b98dda1ae230bc6f10c2d1dde3ce87768ea71fbc3a9470b8f1e1c2a3c1c78f0f051cb63c7872c8e3b1e3c38e456b8fc615aa399c7e30e651cae3f1872a8f931ff43e447c18ffa1f023bac7fd0ee91dce3fe87728fb3204c3ec47dd90521f723dec8290f791e36414878c8fd31fcc402471b90361c6a3f3c8191005164e3f885928fcb1fac2c947e18fd2164a3ccc7e70b251e5e3f285928ad71f842b543458f320d1237dc7970689001637d80048e171c2c00246ff8dfe0012590c36720a905fe0c9817e8303064c0c040cd833203320c1c1930305192637a8648963b1bdc8594a8f83422a3a41ac1a11069040e0cf81028fef0d9c3fb464f85e6193a0bbc19902ed1c9e29c8726962b1bc48934b0986ce437a582c19d22052c060cd910095f711648704af5857a429a072c1a101c9037e0d080de81c70684071438386ce0e0a070c1a101c105be0ce816e82e706740b943df86d60f7a0c7c19b031d062e0cd818a87030d9c1c0438786ce0e1a578c6f120950dfe1b3837e872b0da41ca447986da11e21eec36b07b90f8e1b583e282b3067c0ac4155833e05520ddc1a303752b9e313906487c30dac1f046898dee1a220dec1a303791a1e37b86868d0b1bdc34246838dee1a0a340c6f70d0106360cd818c8dcf1bcc37346cd8dea1b32515c1a114551fe60cf87f88f2b07543b2c3450f2a204c3b24ae584961dfc0f7479b868a) (ReplayFast.packedGroup 6 0x296e52d869314d5298e53186910d1a2992531ca630d2629ca8d7c1a114be46b616a8c7ea357172464451a987ca0f828d3c709227546965fe83ab1925468e15585d2a343081c55950fd856613c487e519f993a171c649519d991a1444645519b840606840cd8413017a028461a51998ce2324a8cbc6d90d0d1f6e2b487da901f203c33b51958cc21a1a8c9c06d019d464638986faa31f1e24144518d82420a946278182a3171b6467951898a922dca8c3c54d21dd46161ca839721a1460e8c08ec509063f4a8c0c481090a3aea662c1f9034d306e02f8c1a981b15b426d4c01998a30340e48c00998b071c0e78cc4a2ff0154071517d8472039224fc49f094a0d928bdc3f907c145e61498cfea2ef0c0c13351758c462bfa8b9c30b045e08028b8c6290d5d45be1f0845107c545b631286bd0d5945ae2bf86e6a2d3120460a43b7876e435a659c4510c5a2ae43168cb308f1459e241846c903b1444236881d0d2905460a8804ea2cb17242e88cc6a0f706840cf805088d3120483d8468a2c706840cd842b017145860e0804ea2bf071c084515da2ae015c02d8c1f034206742008090a2b732241cf8bfc967b000c59e8248a2b30954124515780c6322a8aac16102fe44543a051538b9a327216fc355069a0b7a8a8c2f90d6d453e2678296a29b0eac1ce8c06a2530af415a81bca24b16cc18183070bfd1c5e2a3856d0e2d063e0198415031e1c0203cc3eb00f1444602a804f09ea11841b244e3856613c40a287230199137e271859709bd1f861f383e90fc144361598672830f061c19484c9031943e629684c50a5543ce33684bf0d114346235907ba0f60dda859c3070c914256034842b07bd420621783dea0eb13dc3405073851e06fa836c72d0f4d417615c81bca0930cdc2bf818ca03315c435286e69a370cc43734d17872a28a62b68a289a2b0ae414a4d118af244ca684c5111905341e8a386b69a0b030c0224d03881a0f1a67fc213037d33ee80c839f202933e62a7836499eb011c0ac4cf38cda337e27b86888ecb144466f41d38eca074a514c4f51451337e1e9909508dd335e14682e2831f1ed48884137865e04dc2bc818e99a715f42bf860e99a308dc17e82e2999f121c1bb4cc999920de2665c05f0e15332683d846c998706840cd80b6997715e40c44cb389e6329e2ba8364993f148c1f04591804a164264ac609015e182a647c06907c1318e33290b2989313dc3434c4389e611c426e4c39858a1a22616c313054243725f0c5452112058a5e3c2ad0c6a19ca5c5c57717152eee05e8ba98af204dc197818a97170cc433586e697130fe41ef4b8784820392596c50302a92cae0b381129607140c3444aef82a60efc0284ae78a4618b41f0800708f12aee19a8608957315242a7847880fb01f4647451f80fa147a514c07d14511f7e03e87de8b6301f4868436580fa16c2171c07d06c90b8616a8ea484df0b841a382e284db09bc1a8826c954f2cac596868d1649205e3c18248902b00945c38376902315a419190f28fb70c8c36a47b18902205a3d7c56906461e6a38bc4710a4d1c46068805082ef058c0bb87130e8d1be615984f10cea18643fd88148def18641d980cc8deb09f412346f38a5611e2099c0210265175601283748b5b12041bb45a9a0c6091a2d1c06320ba4182292c5b70b6a41d21b0c069017d0d7603383fb07bd0d5e01f874a869f068c2df41eb8c521372080c19505ea01dc61c40c582fe0f5c2c9407d8e2201f468180c510221be437b86f30b8e175c2ea85db0b9604046838b0306ae330a080c5b30e2201f468180c50df21bdc2eb85d50bb62bbc58186231752332c0f58d0480fb32541ae836108260d3c40882030b66149408080c50df21bdc37a86f30b8e175c2ea85db00fa2c0c5f381b90f6219b468d459b804a0de2292c6f50de61a9c3548505059642121b0cca701890d76062834f0b861ebc89280c5072e1c4440885ad0b360d841ae8439015e14940ee80528a4b1c442d6859b225210e21a7c81104061be437a912515764432099c25b035103160628c948213009455c40c595ce1c442d685a90b46166c3ed834f0e2e04240998d091a0a0b540f580c5154e14941b684cb0c5641b41e081a3213107ae38888110dee1bcc0f58cff0c5641b41abc1b90cd907ae08487111a120b5440882030df21bdc37a86f306ae19b42d985f903e607ac3b7876d0fa6418c23582490c7218dc5d643578e2220440dc85cb198504ce573834f1022080c0998b8904e60d5a5c4c6f90dee1bd4379866d0b6617e42fb81f307ca2044101806303da1dbc3dc8bbb079d04ce5738717021204ca553c6f9154e2e2a1abc06315b10d3e5738357069e2e2416f86f50de618a4353850505961c4440882031996018c0f8876f0f720f4c5ddc41322492ea640886f70de60d5c1a782db0c5241243364b8995ce042466b87110b46166c8928ba9099614946678ccb0a220e4c5c44ba98b9233223edc6f70b821bd4311864b08f63124388881104061be42d1859b0fb617dc1f2904917761414292810905962ea46698ccb00c642048304ba98e222ea467f4bbb8dee1bd4311864b08f61bcc1ab834f0d4e0b6c0628d1119a6335a559c06315652ea640882030df21bd437985c10c4a2f1c2fb86a703e60f94282906100c6318a573c5c7193d1f6e1b685c115ce)) (q (ReplayFast.packedGroup 6 0x3a22549ca931cb942fe2d982930db206f433684c3187142463ea846aa0330eec1ca4cc580ce16dc2da9090993b151c2a783e098c713f43404be188f631142438be0989f019c20f83f507bd310e2db85b5002130b612d8e3c97df148c64f8cb307c52fb672385cb1ca52f8e12b81a90deb41a43bc9066836706cc12344b584ae1bd2259c4b50b3e12ca5f0c19f033a046c6174bcf890239525dcc3e50b350ffe1ff8364976314a405e4baf89f2425a5d2c42922792e8e11a8216974314148d44b9f88520f7c5c3cd1707c52cce2149184965b03fc829815b03e60252594c3e5072e326a593c7d108d91ebe37587ae964b065c8c64a4b89d6292a51ac19714691dc60cc87708c9306643244b23832e43f203cc05d00f1063e030818e962f0bac5f0481183262042080c54302010ec60cb83b082571bbc09546fb86261bea581c2e718591fce27787f282e31bbc0b84a9188a22a42297c22d0a5d296e18d8a5a95db007466243af8dda0eba531c2c514c5294e2788a5283c315148a841df83c20d640ef4ae589e2443256fc56d18851e762a2879c8f1f15143c74add80d2458a56bc33722d52b5627f8c3895870b1c5814ac189ee318a55ac463170d2ab61638b2c95570cac80c45018a0244c2553c01907560dda550c2c302a92a6e1b4834e952717247304a918b42169c229838307022a2e2e284b094a30d2c1ac82948a5f113c06583b314a114b629785950a592a2610581be94e70a4c0df4a6b89da177433a4a65845e085a531c4fd0d11297e0cb82ab21b91bee17382a10df51cd61ac835304cd0a260a282890f121cd2529c2b30ce9292e07a8147091642fc39b4a3589e20acc5e748698bca16fa402c44f14a11fd631685be8ee71fec30b4771845a113c57646b38a6e1ad205ec0bd02be467a167c06707c107ee2f586088323292c0398aa082bf1b648b840bd994616741a68771059e02f40c8815f0ee61fd20afc0bd194616ac2ce835b06aa16941a686cd1932057c64e86e70d0a324c3388bb917c506460d0819b001623d44b18869016e298a0afc65719320d542d286cd017a328c3b88bef0b560d6c0fd880502be087c34491ad033606440cf8ad315222e8c5d28ba1064615a4359908d056642ea402c19b03421b3c63f82d515a61a5c52f809d1042466c61a87b9172610bc645915707a507ee8d68b24817b0d542d281fb0d9a02f20fdcca3100a1dc4167859d069a07ec3b9d1750dcd0b3e51a8a6a817b328c05e8c7f05aa31fc64c835b03420d5463b826904ae294a05ec77119460b3c5328773017a30d2535d1ad12ad1dce5f785ab06b61a248d6819b032206740cf8ac115122aac2b1809f0a722c8c300877294cb066c64c835b06aa31dc05e8c35013a31fc13482d504ae2b0a05ec19b1926068405e84352355298e04e8c34946b06840cd8009034631ec05b820718690b3e51a8c9917de16ac1ad8a630d12087c0cd8191033e29ac16982cf0d222a6c56e8bed0ac60274532818094d7087c0cd8191033e2b5c5498bb1175e158c04e831f03021acc532c2b3189d28d60cd8c990b560d6c36786930ac21a345538ad5064202740c08753107a423432b86851469298e5538691166528d68cc8bac8ee3328c63f82d50ee21fd451a4a5b82420a941444a35946a296a530c42f07c528d61018213186a017c0f8876d20c629823b8c203194616741af834d0d9e1b9c51a8c35042e017c0d18c7f05aa07c43b8876d100a418c8ba8a61993231fc8338c7694b7326463f8c7b06b60d541af8c9318ee09a40ee825703922b7a51ac21318f6172c64947f582be066c651819f0c6207ec63f82d515a62a445d28a35064615a45cf844f14a2182c3fa8203222a06040bf805f02422b62528c22d0c2d28d60ce8ab7146a2c5c2f685ef17462e3c2a282f900e6290a51ac19d156e28d417a80710bd62e8c2a28a438d7628ee3eb8162900b0d6c1aa835f069a0dac1b6919c8ee72c9c59484f10c9308b4227880483f731fc651864903f628ec521877318ed290e16a85c106d601b41aa835f040224dc2df4a3b983e31dc3b9879f80ce10041f0477385aa0d6c1aa835f069a322c8ab851103de32343b6836320c6456462541fb99460b540af835b06aa0d7c1a6819f044a28d41f28a3b183e10042068c8b190a14242888c8d06c6312c0118a4305ea058c3a3877303f609541338a8b049203d43cf4a43833a312c1ad835518ee099c12a8aac9477067432485c100e222dc45c85be946b07cc0d0819d012e307c03a8071156919260ce835b03420d541af834d0c46189c63f8c8d0a22322c32481f31476025c51a4a3b880228d660f81f918ed192616a8c9d0b56167432483e308521362324c19b033e001c02b8ae504e60a0409c8c6882bf0d542d28ca3034229cc53186cd14d6057c63f81a114c6066c0ce835b06aa0d7c1a6819f05aa290c5288a351476299452985630bea17b429c832301e60bc452d8a61189645540b0844706c604843a38c8d227e1f0428883ec82bf0d540cd819d194606845398a6314d62fbc0c8835f033e192463f82d51486294451a8a3b14ba158c2fa85ed0a7213ac07a8a5b14c2111c3cc8201211201b40af4a73a35e328a535c1f3033a328c1ad81a106aa16941af834d14c61b3463b81f9183e025c2008c8b0a2232341b18c4b18fe099c16a825514a5) (ReplayFast.packedGroup 6 0x47662e48efe859f17041678fa123c20b3c8ec51e1804a095c8f091630b92174480251e3a19612d28f0c0331835477e2e885c920193b1601280231d8947761f28b2ca3b7008412a81a8a3b317247f251d78b923e7a8ddcb3120bd44368ea8c1b80be1c1a3d4c76f18350b3e2e482cf23761ea42e283fb1f4e44347a847a98f5246a28ddc5c923754756010825522c50b3e2e482cea39b06fc15b81ba859f0b3c1c48e86a0a308f48da42cfa16244f42008413059e15bc167850500661ea423787cd20a20e441cb80071f02324c1c08c4f193a12841b247a9a39a001c20083df08260b3c28283891d0e00cc8e187a8a3a7332c84851d18b9246fa8e7c0ef01d947360128401059e0e247438505006611bc66587d4a22f06f488b81baa397039c75051c984e6471e09d8126a38b039c75851c3873a3d428e0c2eb0ba546fe8dd8f12a37b04ec07e51bb81ce3aba8dcc481199146de1ce8d78a36b06ec0df82b703c93ece7e481cb1f6546ce028804f072e070408451b1852606f2743c0071d0e100484051af8b9240525d9c025090609545d951ad80f639d2411c783104546ae00a839f199d46a62e48f80a0871724821519d8b923c4a8c6c5c91acd446e2e48f5095432a84029506d8042096c24380fd20da166a886c48500420b3c282846d0f961ca48348b2d800e096c59650f78666062a872c42f1993001c1f183df0a0a0f946644e83806e31aa5f6d0f70f412a9e27984ae89b716542cf84da851b0b8c87285ab09b501ee03d824d1d0e2fb48948e83041612e413684cb099a09a47208347060a0c1c0ff8299037e06f40e08aa7004a06a43ae9063221a11ec08a8047012e101c207828ca21b009440a8bb3072e0f948c683949d13103c1b24e839d0639141268e891ca1441668881389d133014012906920b606a48ce83770bb63a22832c7a50f7241942ea43f580ce0fd41b2841d07bd3a0674284811d01200e1f183df0ada200a213c42707e943f6134830502292ebe15f8baea1b306740d0808ea143018c16a8e8f0f02419a83dc4f3096d3a3e01b87069d0f44c47264e6f85f609a269bc0251d0d331615f81148f5f064c3d74be182d20452105c0e904d902062d9916a80f716dc2da85b317da01ec23d8be1041639bc74180e91a6e331425c84790232004426290f9010602041b28e8b88421874304869b0bf93a0e7418e549cf3101c06e80929c6f103c0b4809484172f8423d85b31d1638dc08c811702d2059c5618e8f1cf211e42b68cd709f214ac1b2820b09c13a3e71b8cc51cf13a2e71b80e91cf339e487e8e838902394271bd10d090e38da73fc39f19351ea623787a9072139ee3dd838b079d39e673e84811cf139ce1488e71842206fa737ce31090e39521ffc32505c50fd61fa83fe9cc70eec0284e35864a38d2720c34706a60d4414c81e50379335e0a4814b025e06f486c81be841716cc30e86d92142182c336820b19ad329e1f1916f194d38ee84f82d91c6b0c9c0df4331842206fc198860e986316842d384b6985b1b6435347e783b206f2337c5b30c121794353407b8cde2fb403d87e701d2132c26284b917ba2a9c0128d3706ca10841ca839706ee1e9c3c18c31223630c461682570b8e3a2269bc0e9092e311e0b48118987f108430e860c97bb067c5ee4c2d9d1e095c7394bdd833a044a3f3cbed00f619bc2658aa717ba30c43f384cd17ba00941238273037a07040d488150eba1fa46168e891c8231b474547e7804a1e043bc87a50fce166c1bb83e5072e30b41ca91991d1130c673785c71ce530b62e385d70c7a3a3a5eecbdd0b8e3a2412d8e3897bb30b47474aa79cc2171c7314a938466038a3d1ce351c760954738428d899a13141b28c47188a30c46368c3e80f719bc5f687a3221a2a4c7358257004a01ec0de81c1035220543ae87e90c7a175c729407ba21a2a4c735825704e62f7473f80250b360ddc1f28397154e0a34149829101d241ec03d81bb03ae0b8c0b381ff1656011c04b407b81d216d42db80110fd6014c02a807b01ba054c08c8497098e0d923d1d10d1a6e2fb45498e371cd639fc32b825b004a1e8c123824904e60c4c0de81bf0382080c0d488150ebe1d6c3ae872b209e1fa407e80ff0c7e18f417c86ed0bae3a0c591806303ea07b23d1c25b004a1e043bc872b0f4a41a488280fd06ee06a473d813b072e070402a87a29cd739ac8cdc5c91cdd16a60d485a90eb92f765ee87a69a6f019c3378d370f3d39fe8cd8e7f0b8e39ea8cdc5cd0b923a2a0fec1ff03fa0b8a69bc5b70b6a11d40084aa78f4634dc5538e7a8f4717241cf8d388cdf2fb433787a31ca13a363b08783227d1e8e72a8e45004a16cc8cd87a70f461d843c190770fd2392412b906708da18fc0d4863d05961a4428286b10bb21ab4746519b804a166c1bb83e5072e0e54724825723354676012859b06ee0f941cb8395233730148ccd0690fce06a40d5863f038207cc35881bb231b18142fe4e3584ae096c71a517184ae44fa88dd11b10293a1e834905b0fce06a41bb85e30c7919be3378e790b923a1a337ce45221a39342d985cd0b923a2c737825710321e044039067048e18f416a82730cde3a348b5c6d90cd9458e3af91518f0244fe88d81a8a26317247295105804a41a482d91050265446e0e0911b048d38de71b85c91c71443673e90fd8b92)))) (q (q (q (ReplayFast.packedGroup 6 0xbc5f68e85090231ac00c801f08ce047407683730bb23d446ed8d5b0b8e3d5425f8c77000e400c23687cf209e1ed41e98413072a13441dd83651c6e07cc2f481ed2073080c306500398ee14142888e7d1ead3a161b991fe97db0dcc207c0391e950dce2ec806308ce047407680251d0a2fb481c90910ec21e0c8b891850bb2400c014802f1abe31fc7b98e49084610cc1b985c707d63ddc6ee84bf081e0d9281cc0391eda3a145f680251033095c40c9162a00700946354e858bb2018c7428e5d1cf13a165f68025005e31aa5f6c5d900c62fb2207c00701a205a4207809097db48dc2408bed1cbb17049134bed890217047ba8025005e1bfc38d870708f642c42e08e5d246e12042ec916323de485c86f81f303f206941f283710b8e17040038fad1bce38dc04980c1008a2fb46b44e79807248ca664c80123a92fb625f8e7919910de65f683789d03172c8f74e6781fa048c1234cc989a20d923ebc7d70f3917662ec8cc9004a399c7a64e7d8b661b6433786a70862108436183649ccf007c0128007174a30845cf4cc98bb239f46648e672406397c736c48120a1399e2ec8e7d1992399c2e090510902411490c90029ccf119c73685c11d023a1484882570ec21e0c0d48247096a070413981bd1ccd39ae61d8b9e9993332423d8e6aa02f09cc879415183b2054273ece7d23a612048f54e7d8bb239f46644fff8b823dd273ec47b0bb239ae233811d000e03b42e08b9f1cbb067c1aa819d06b609a408d4cc9885233222ecc039202e1764012801f1fae3a1c6f945d9a02e176401c8f888bb348dc2e08e7d237239ac91b85c11cfa46e401c8e5d0072486c12b875f0f02201c90e863d035212d42ec8ffea02f405c01c80251e95405e017803921c63f5c80b85c100be40ec81c80050902095c69b50e3a1c648de01c8481246548d62eb863ca46717047c750e59c8a48647a5407b80f6369a735c42f1cd539f601c90e51cf91ea638387a8a46300d460e50b1823a42c2917c0070855109e2e58ff087eb109c290851b07e948b690c8f64a457172c7b25051886a46125ddc435042633fc5c6922920a22eea914c435042633fc5c68bbb00960e52913d2191ca9437e03090dea44b172c7af442787c6109c1f05223842e1832910c32d042d487e7c685cb1eb9487690d9162a3a700bc8e950038b96400a215cadd085539762178e5ca1c700bc871521b800e1e943e98ba18b362e842365219800e084c67f8435175202fa90bc025005e017c002870120d2413c8dd5215989a2e7a5c3c02f199510ae84a842b170d484e75280e71e1147ee8fd8f70a4233dc40748ea48073172401c8f72a41f3d3c0758f048073170c01c91a8a41b17247b1520b9e0e039c75152099efe03ac78552079d4603a47b0477f8efe419a8c7d18f1049480e2e08fe28073172401c8f50a3d30b540f84039a3d200e42e491dd9f3e03ac7894e7b9a6e1de207dc195032e03ea3b3ca53225e051201cc5c9006e0094901803900c600143948e8f0f021d7c07791ef090e12d473d91dd0ecd00e601c91f58b923e5a748ce9101d247d2901c5c924053aae75580e91f29480e7e991e98b920094901848323d200e47cb51e980c647a2901d20323a1481675580e71e1d480e01280390b9247bc2408e832403018c7cb51ff8b823d4a8fbc7d322c53a468fa80eb1d2147ae2e08f98a08b17048224fd39d5e03a47cf4e7b99361c2c73d4f2f873a326a6f8c5c31be138be00d8df098f3170c7a441f78b82170c7e94039a23631e401c81f701d63cba0fbce2f1ee200e68fb8c7903ee095c8f580eb1b96007402d81f923f22d4c01c827316ee3c1a8fec4871a6d47ae8fb82571c5e47ac00e805b03f247e45a9827316ee00e47b051fb81d63c228fbcc791c5e3d068f680eb1e8147b62e08fa098f347ec8fb803703ee37748f691f901d2096c63c51fba3ee17242e09024a3ef00dc0fb91f704ae40348fcc01d00b607e482b51f78b9247ba8f5ce2f03ee47aa8facead01ce3c428f9ce0d01d637428f8c57d031547be2e08fa6a3db38bc167406f804a096c24380ff00de0de28f5c5c91c51006e00e801b1d753cbe2e48f2e9c5f38bc3ca505383f2414a8f4c38d18d5479e2e08eb09c5f38bc88d438d871a4342871c05f21c54796027883500a9478624184811dfd438e0038c1d0e160f943ea90e307c1477e08e80ec9c5f07dc71791c3803a40362e48de49e83170478a4e9984aa371a717c5c903ee38bc0738e991e26379402d8e8e9d3317242e8876f0ebe3d8c6f281f915da2cbc89d4e2f8b9217342e881f70ece38bc7b18fa91bca0a4c0fc805b16ed38be0fb87d30b921704717805b1d1e3d046388e989c5f37146388e2e9003120c40c47678b821dbc3af876703f244ec57681ab0406070412b81bb20191d9e6e291d51c0507560ea8767100146ae2408818a043120c84841f78b8607da762cf4900423a9a0fbc5c903ee3e0263cc5c91db107de0fb87958b923dca167c5c9204107de1c48e87059e03a476281f70f2a008c0748ea08f2b03a40fb803319961e9c750848723860dda0fbc033004a095c8ef805f19961c1c82b87a70ebe1e040fb81f50352419c12382a3062617442e48ea318f231f48d58794a3bf095c0128c1b8066306c8b14ec5859e03a42e08ec51ea617048ef80e90066170402f870723aa) (ReplayFast.packedGroup 6 0x42a2239c4731761103e01882d500be103a5d8d22f1c0638c216ec34d0b4a0d5416e8bb0974f0e5c5d34e6b89ae3c12641c5110826320a733c02f219631b2732cfa501d23ad272fcfa301d23aca718ce3f01ce38c272ed1c51e29380e01887469aff10d472740ff80be03fa63ecf4301ce3c02602ced101ce3ca25f5cf1701ce3aca5b7c2d51afd2cce7b18b318b8e3d9a596d08d07af060c1eb883e962f008c241918494b710a45cf85bf069a0d7c2ce85ab15ba085c26e86670c1d2006007800d000e07ae2148b9f0b7e200c2ce85ab03d51ea624091848f13472c7824747800e10a47ff839516520f7a35fc6510c9a1afc257472d85aa3da203ed12900f91cae329864b0e130b04624450f8b8e3e6a07dc6b1049a194a037c03901f6143c03780e71d5101be01c806f01f63c3232dc65b01ce03ac778465b9e7203a474a450f81f601bc01c850f090648cc7b682591f1a30147a54525a4363e22287cf0d01d63e2a07ec2591fb903ee03780fb242603ec7b980fb00de47ec24180fd0b823dd412d8c0481ff00c43d440fd9e8e03ee037800701f63a4407e85252396009475780ff23cd03f603780fb1d2203f401285c1237e3c5407fc48104ae42443b08b230352072490540fd80de3c1207dc06f0046143c12a865b090640844008cc90e5a1d843c1880701f603fc07e91db0356092412382eb054a088c189870923de18f431f90530dde2c5c86e4709900e07240e78c7d146a18f4732465b8a1e0954037865b0c62121c8ee8d370ef2419c38480eb05aa3e942e585c71ec242fc7d1470980de477478885c709963c5a32dc06f1e8115ae0038c69173d143e037850f090640844008783100e47fc12c8beb0c7a15ac28791ff04b2200440391690046120c810878317d6092431e806f221e1cb407f80fd05660c4c16a85cb231e1e722b5cf2109ae196c7d4450f80de483a145c28b0fcd11ce01184831665103e384907e83db09f45fb4123803e37d2037c1ed00de00e40918f4a87db09f4869412380de048c02f80630a1e3d32091c1230ad609f4011803500de1c1c3c08beb23fd082e00c840e8247048c0f6c1ed01d201bc750412380de00e47a5806f23fe15ac1f6806303da01bc318848704b2082c09182470502132c7aa412380461e04395870701fa11cc08f812315922ea459b456b80de3d1a207c3ab0052326a1f6c3ed00de00e42078e5b1f6e48bc7dc440f80de00e42078f4b0a1f001c2158e6a881f01bc01c8fd72432397a1f6c1ed00de0fb42078023170e20243d380231e8e47fc24382590c7a3d442eb8376881f03a400392151d7d0fb6037840e83db01bc0f68f4e86e7101c74442798dc21aa203dcb3115d901be0378e5d0c6207b408e8039242203bc12d848704da3db403d81ad1ee2132c2398f7705360a0c59b407b807201bc7b6807b00be018c724922f1edd01ee01c81ed00de3db49088e5d00f600bc7ac92191c9101ee243825b004a1c1c0029057183a1d7c39483e501fe2cb403b8ddc80df39745b7802503da01bc01a84b50f021cac3d287070b96017c701920080df39745b7827900be01bc7238063245e3d7a037c1ed1cba2dbc13c805f04ae18c4012916316461cac3d2880907da380c8ab8373090e01bc07f859b06ee18fc03d815b07ca0e5c358839508ea12e42398e6687db009472e8b231012095c8b187a50e5607b45b7827900be18c41b79003245e0dcc24380fb00de03fc07e859b06ee18fc2a184ef07ca0e5c22286ed05f20e540b1841323321d043a3874921121de43c487c1105e1e64124824718da296c1f686b90a1e1a3c2b5437380c63aaa13cce5d16de095c0f682791cf603a41b99207090e3d8c69b877918da132c7b34373805200bc12b802522c61cac3d28e87090e166c1bb839706e60e52743cd3d245238c273dce5d04f2095c31881ed06de047473d920701de121c13684b3200a34dc3bc8249048e31b416a8273024640248058a8d155a020273dce5d04f200bc5b781ed24323942591c7610f0645c213cc257004a07b4383800520ae1d7c3c0880722c61ca40d48249048e31b4903822305d209e42438d3701fa18fc31e86ed16452dbe73d80251d0e2dbc01a91e29d0f00e402d80631bc23a1c7c44b6f84ae009401c903b01d23d747549163090e3e343958b6f0e0d40ee0f6903a9cf7095c0128039005e017c383878122c612d47ae4e678ab6108a5b7ce7b1ccd0dce1f2802504ae121c07e80ff1cce048c3bc8b6f20d234dc8cc807706e540ee01c8f8a9c0718c41e4922f1c0601bc03d500380b646b46d94fff800e45745cf4ff198a20d12740c70723a9108e219842306c939767408e5c9d0b172c7cf4e798b963dca72ece5d1ccb17047b24e5d9cca39e474280e923ce3974012802f00c21c1c8ea8ffe9d0b07b48f64e659cca00e40038f5d18f62e7c7af4e65804a07b473c85c123d63ffc7d0922f01d239548f3802f2219380e755922f1ca203a471841ed83da40ea2ecc5cb1ea107b62ec806303d90dce7018b2d1d9907b6742803506e61204012900303da00e485890df1fe2414473250df8902095c602cd37180942c60f68f62a08b00d46355003a00640ee0f68f510b963d12801c5d900c200bc742c0250e160dcc5f6c48121210dce0f685c124563e9a0f6c5d900c60dcc0f6803921c91ed62a5852683db)) (q (ReplayFast.packedGroup 6 0x152c2954fb980ba0fac1e84fb788be17da7cdc1690ab53d0e19782969e83140c163868687ef28a41fb87df07c53cfe2bb86ae9e770e1c514847899f3435c1c184f319f13ce61fd8382964b068c0084a4b80ce376a07fc27d006a03fa408c31b16491fd629f8a4a8c931bc432447718de21dc203cc01f00f11d8e37588108dff0dac3fa41b786d642a20bec6ed02f9006e00f801a81ff017c37f81ed0ec6081c0db81a501fd3cae15f82689e4b171c6fc4f0186d24152768c5cb1bd93aae1038ad88f6b1ed43544ea98c4a170454d4e9585fa0b62748c6bd0d4d3a267ed85c71fbd3a1e21483949d0700242df4e6b88521b645cf860f069a0d7c10b4c6f88260f725d0c369002107b601a81ec9047208c34a4b1783460dac895442b80d210aa1c6c38d0f622c5c1c68e7a96471af42ff4a618b923ea2409c02521a11ec62e485cd1f510e36037800f001a42a41c645a39f2614962e48faa871b14942e4838d1f55149658b8f93071b0e340128b171e9617240128f50871b2c5c1c6838f8f2a3db21c6c38d0a4a0b542d19021071e1e0c12482551e990e3e810806318de0e3c385438d8a4a168c24180072042204c2e4838d199610bc729452585aa168c58b8f4b09062c5c12a824920f21e042888524841f0a4410781be8b47168c8e885a314c200dc037800f001a001c2e685bf1eee188c7ba8a970f621f541f28b870e16392403190811edd298616a85a30b9201bc007800d0b9a16fc53085d1090246ac741878100be092c1398f6319fe394a530ca610c463ea2530c5d1000e3d9459187d31d1e11bc02f80630a0a39545308f9896471dbc3c0824b04e606fc67f82031caa017c0f845a3962e3d2c58b8f6d0b463d745918e7a8b472c5c7b682d51742003c00685a304fa173c7c4824b1f2245d43c08e6b1f1d39ee7c88e6d8b8e3e325d0cea901ce3c32591cb1700de003c00687ad1f1e12045918ba10faa11b42888f889743120459187a70faa001c5d04e6b8902486a732d1190d7503ee3119063103e092407d86949cbf0a048384b1788ce2c5a664c6bd0bed31f60318f9c902f120440b4c3f847a038a5f6d07d08d52c5e58b81b317da39e47ac4bed98fa0dbc5f68c3f1c9131f60128f46987f2e1c3ea8a97001e00347b98f750b8e45d47bb4bed886a084c914839509ea30fc1e34bbd88c20f1a58bc1b317da2c5c2148bbd1e5a135c80f85c720392ef67b98b17082601bc007800d0b8e2ef48548f7697db06cc9094bbd98de3de2239c0610e0d06ce23980ef23be06ca0f5c487182906ce0f581b323ba171c7d14a5ba13a3fa23a3c4010bfd11ce0d981eb1cbe171c7e941b38e8e11cc0f58a5b04aa40843b087830366476a52dc5cf1ea9200615b82968e8f11cc2e78473177a00d408e8801004a06b40f5806f001e00340038a5b1f36018c2d1870b17da1d1a5dec4730b9e11cc0f581ad177a31f2400c4730b9e11cc0f585cb1fd51ea602a8051047a07723a3cfad16663ec2239c473023a07ac037800f001a001c3a38f451ece0a043d48f6516663da45f88a5b1ebd1ea624087a918d91d1e23981eb1c0607ac4008819004a33243a34801823a01bc4004cc9801a01bc00785bf004a33243128bbb1cca3e7472782d5005e017c86590ac9ccb0a045f88e5d8b8e3eaa664c8190f13171c7d3474780de3eb45998fb11776395c017805f0e8e1e247cd4b33801e0034875447388e607ac5998cc91c0743247aa4819804a120440c4d7f8d4e1ab4641c32b05b1204e241802307be0f8c1f285051025301635e865297c716742d584dc9027204c8b34b3196623d8c2e78fa89663172c5984bbd8b96171c602447383d646fc2e38bea83d711cc08e91cf03d5168e03182d507d907ae239811d00de003c006800703d6168a5d8c0191779168e2d18bb1004a3d3a5d8c5a300de2ec47328eab08e60b5403183ed240e445c0e08c831f422f8c7a74c83801e00348ba4bcf87c202f41fe83648f531e0c84843ed806a0fb22d1c5a30032009400f8003001a01bc0078473023a001c07681eb001a01bc00785bf0c461ea46ad8ddb001a01bc00785bf0c523d5c5e784131a123d325e7c4d1097e001c1ca83bb0cce11ac30787cf0406413c84d8e3721b20d923d4c4811ea5168e006806f001e11cc08e800703d61ea4006806f001e16fc31185a28f530034037800f0b7e188c31487a9005e320c72c8e4f179e205a641c00d00de003c2df86290c461ea401a8e6d001a01bc00785bf0c4648b23d4c7a90e162fb47d74817990646123d4c7890e162fb47cc47898a22442a2d1c06300be3e646bf87a88b370fac0fc85a28ad7018c16a90d288e711cc01280230f1111ce26b84730b3615ac79d459b88e63a442cd8f250b9647722cdc47300de00340078e6b22ea3cfc24382570b7e3a343d388090b3618fc1f286b10bfe19a40f9806316ed11ce006806f001e16fc31186291cd6135c7018f1908e6205c9028e5d1c631444240825705aa41e2701ce311c0603bc72e920b1cf63c62701ce311c06205c7498e5d1cf7120412b921b1d1a1e0440387d50492443c348846c9c6339ec07792051cba482c7188f189cf7380c73d881784aa205a73dce93240a3974718c5110902095c8fb846c9c073cac74f82551d1a408240bc2d5102e4082637c51100c631bc8b343d380c60f4a5d8c00f001a) (ReplayFast.packedGroup 6 0x121c12c8b4287db0b740d883ed183e2b86642882180ce02121f6c355069a0b6c63f859d0c4e02f48ae8505151a3214651801f07da31ec57086b10d2a17044108a9b1d1e3222570c06d06aa0d7c1008aa98b8217fa552c36d0b7d2a3616a8ca294eb00cc3834a55801243624eec62515fd1ece00590d88be70d9c84c45dba09e44ea2cec09b18d10d3e613801d19610b7e01281a8810b06840ce90d9010a024204dc09b18fd06de5528a7501ee2aa204dc2df01361334075819b033e06dc09c8293069d06de04d80eb06b6066c1a6819f036d0b7e04d84cf22a5025e0f4809684e30fe43fb41b7a29e04e20d3d067002e432a078c2dd036e2aca04dc09b071227740cd819f05ba03c409c829322ca026a078c5ab01360e242ce84d900720034138409b834e135c2ed80f101360e3416e800d0e2a1eca0d3c0f10bb60e34006809b0be6336a078c19b033e04e40d382df18ae026c2ed835b06aa2774311866504ce32c412a80f108f6120c32885c519b527762d5859d09b11ece67485c719c50b7e2ed81a70336067c09c84d704e60b7c05e850508de1f543c182471896095465e85c7197117ce38a82dc834f039c0ce819f022a039c0d385da8137176c0ce819f0136039c08a81a797ba11ec12680f18336067c09c82731821026e625835506b609ac2d285ab0962176c0d0819b033a067c6448c9904b212145578a55151a2b240788355069a2acc16c8add017a069c61a850501362c9a2f8c50522cd176e67684d70bb50b762ce82dc84e306dc13845db9a1e171c685434f99ee171c678427181d62aca0f4c1a1033a0d541af820113ba0d3c0f483670b8602440048270869f06840ce8007012107a64ee835f06aa08040d0819d03d20244004800b04e3176c2df41e993ba0d7c1aa8201034206740488c9303e60d7c1aa8201190a170402b8065069e31dc2d5819d0b5e067c0f4847b022a17c413883c11932121c2408c5d0996171c632427186b60d5413885ab0d1206841af819f00a207942f98c13004e41645eb45f3890e2fec0e783ab15c218dc57945f1988a121c61741e983e632141af83550402015c0328c77176206c42f8859d0b4a2f7c3d981e917c6149c4e841e98342067c02881b10b8217c42d981f3069a07a42658a650be60eac2e58c028be716440e785f2976316ac0d085af033e0e5c1e391610b2107a60d0835f033e01441ca91b50826080c30386a90d4e0b2c28281e9210a1dbc6398bb118151ece2d581a10b5e067c1e0805122b616440e787b297bf07cc6428c770b5606842d7819f1566133426783c100a2456c2c881cf0b8e305a559c59d0b4a149c23b4a6784d22f721a7c5c1190a06840cf8019004a008c5ff834f189906c62ce85a50a5606c24eec3c306be0d54100840d190927463148c2c8f67172460345f38b560d6c34481a103362fe46078c17182619c453343c3810a0d7c1aa8200869f2f7457a804e85bf0d541a682d883630b7c05e41a780be30d2042c085034e0f9420085f317bd069e1b781f307ca16742d785a5079210442f985ef010a069c0d8834f19620f0c61d8439082a40e455943c38342066c3d9434f836201b40d0819b069e457c1e187b3842602da1e1c5af06de16ac1e183c90b3a06840cd84390c1a080c3d988e710b627744e8809f0a5d1ece8a68ab318821054678434f869e0f242ed402d805a39fa2edc59d0b4a11dc86d859d0b4a149a23bc355069a459a0d8c1a306d22a6c008838d036206cc66641b186aa0d3423b41a78bde07cc1f2834d196a29943068413034e32a48d08c3a834f07cc0128ab322821ecc834905b034e0dd42ed81b1198d32d62d285af06de0f2420880850342066c05c83e50b5e16941b783c9082202140f984131986080c5594bdf83e632d48af8cb506aa0d345ef81a31a020da454d8011071a33f423bc47722cf0b6405e4d01981633ac1cf8109039e34028afc1a1033e46ca5efcc0b196a33048af83ab1a010ede2508bdf076e0d92250c4a1094e0d925f4c4fd17d144ae83783c0a24745d4344511785aa3d1a887c4f30aa20d92886c349068e099a881c3070d9943ae150824304c1344e2578d13096143967c48f8b0fbb14447c94515879614d43cc87dd0a292206055860e90fb438c43e801110f6079c43f487d90fa079c44050e39116223400850df88ba104281dc2390401407604382009a1b0c2410048d991ae236400848e391c2238c0084ce785fe0b62670c087151d3186044903a98b7118c80e4c5598aa338462d84871a1931566308c55090a339a630c4810906318286ec1a520054086182902094fb41243074a7b832e064c53e8a7aa0171254805509b8572426a869c2b92245434618f818087ff0ad41ff50b18d7a45b435485710a8e149a84ec21120e5426e27c9122a103151c2b88364a00f3e1c7bf85111ef9400e7ab8f4f0a223d327afcf611ed214447af4ffb993a400a7fbc54907aa14aa765cecb1fee3fec2428ec89d97401c8818ecaa00f121c2419006a0ff137c26e84f5072941f605b91f10175414e2ac8172a0a31e2c41f503b8aae05ca810c10b21dd407e2be80ad03111dde3bb883ea03b0904070500b8c4e11e2804c32d046a0b8a802c4ff0d012f962188be4a00713cc6534fff8a8e13cc2b683649fd3115c1ca4f3b9e76435a7efc3df0a4d3f7618690ee9faf))) (q (q (ReplayFast.packedGroup 6 0x1b481d8201069608641ac823b04d218c436385f70aae1524359878f1436287c43382f9089e1dcc35d478f860601b4857903b04020d2c10c822f04760d6413486310d8e16dc2fb85570a920ff4359820b0e6a003408a80ef075e24a44b4878f135206bc2dd800d1572068c16c91891ebd1e3e0d1812f14a11ace46588d31086233c520844f0d661dce3b9882c841716dc2a78551041601b451483030cef17dc323c23b0401082e2a38a390416154c2a8854f001232742d0859f0b2a16dc3c785ff0c6212a4323917706060d2414f82bd057e0ad452188cb11a621cc45388d1148213c4359882b218e2ac457286770cae178c45d84dd078e0474533c03b0289290e5218a2d0dde0b644d48929143e065429881a316e627148018f5f05d60c4c0b181c32145290e3188531148529564508a4385f2290a522c2d921c51e3e136810f01de151c51c820b0aa615442a78009193a00342db85ff0606429c57a8349053e0b0415a8a45143a295444d88a10f1e1d24417879d0d161a4416d90e2943b2874516878f0e9220bc3ce868b0d220b6c4e14a558a6216ec2788a551252299c16c86ac94cf287c0d182db138a400c7af82eb038e2dfa52ac5950a620be43c78b7f0e8a1d24558882f02861e7408e868b05b6062c52a89a1024223ca52ac68b03461a448018f5f038e243a522c5311196234c43988a711a22904522882b0d720bb416c88b68a2b157c21e8514948b13c42d0859f1562051c01d8043078e22ea520c68b0d220b6c45b4a398b760034835900b04d9082e2d0859504160fb41364a378b6e17fa514c5b70aa227ee2a785fe939b07e480149cb865243a24cec1a31d363b3c13e8eda904f361c6d1827f1b25208615885df0ce91f7e11680cc8f6703a424d80588f572e2c307407b8f4e1d843d0904f00ae07e403d470380163a0a2f8c00d007216fa2eac5591fb916c62d78d711af6096469f45af8b5e365412d8d428b5f095c12a8d4a8b5736846bc82571b2516962ba838308a20fd22cec6c70ca515ee313849900b111de38181ee872715f40568457203e0634899834706920d2c19780e301c2052423b806708720e4c0df81dd00a9147e7d282d51ee112869128f9688ef115c07180e108ee115c07080e701c6052421c836b09422c941af811502d207740d844778292039c23b816902260454254826889430e441f080890229127e4cd899d002111de0a484c1017a0eec7f48e628847018420a876487ff114c22f908e87ef272c4e685be80b3016479d407d80b201f21fac05919f10fb602c84a087a3016488743c380b240221dbc059076d0e4602c8ffa86e70164653436580b242021afc0591ffd0d6e02c83fe86ab01641fb434f80b20dca1a6c05908450b8e02c8e7c85bb01641fa428d80b22fba135c059173d07f602c81fc8417016424f41e980b2345a0d8c0592221068602c8a28833f0164659419d80b2334209ec0590a3d047e02c87de81e301642d840c780b215ea05ec05906c9026e02c82e2812f0fe483740858e161eac1c8405d8f0242b202cd19f00b2170c042805d22ca132c644405d80ba021416e805906ce026c1ad835506be0d348548009051a2b74735405d9566021402c8097070e0f942658355069a0b6405e850522ae01741f6870b0f76031c2e883d11981031e8308cea812f0d541a682d90e2e02f2042c05906ce068c07880698c5616fa02ec1a100ba01640ce89fb081a01a202ec0590342067c042801d002e30ac02e8bf2810b01641ad81a106aa0d7c1a6819f184632e40098bff00bb031c2e4834e80b306840cf809717fa0144642805d00b2100460f801f0b3a021456e8c35005e45745944097990a167402c83e522ba082c6494085a2ba321402c83e50b3a322401b8085183e007c7978c92810b2b8402ec085189601745fe8c8500b2025c1f2859d027a41b463b4097836232642d785a500b232141e184110f6629544ee4085990a0174042802500322ffa042c05d0b4a16bc02c8411190a02140328097033e0674003811508f6015c1f28c1c812f299c2ce405d80b232142d285af08220d6c0ce8355033e02140038ab300ba2f7408a849d04d101762d285af00b2104464280850b5606840cf805103620f041cb804f00ca015c0e08c8500b20f942ce835b06be07747548c77004a175464d87a7005e1d846178133188901666428059004a007c02e8c2100d306840ce809680bb016400f8025104e308202cc069023e09ac02e81e915ce11ec02c859d005e1c2c3d381a1033e0ddc1cb8051234907a62ce8069005e047c02c81e90a0a11da0f4c34d06aa0d6c1af910b191901a608f826b00ba16741ad835506be0d3461a806915ba323c02d8c9f19121414646819b806e442a08fcc1f104201760d0819d00ba025c60f405d80ba16741aa834d03d2066c51c8a37023e1c2c3dd8c8b0be2418251cc3eb1915017602e8c8a8337066c5204a37833a067c53b81a1033e2a140388a36833706840cd819d14722a7c0388a44947306840cd819d00ee01d451c4a8d8b822c8a533c029005e2fe2520c1a10336067455f8a9d00e6290223ac20321090fb62ce8035006e32fa135c5ab06b60d542d2834d05b60fb463f847504d612dc6428c99151a2bcc625482783420674413447588ea0fb41ad835514cd11d61aa834d05b602f423a82dc95e7) (ReplayFast.packedGroup 6 0x3de441882d115b5081637681c9038a070c0d1825504b61aec412882d10621f143fd8adb040a0b4c4de89b512ae299404c8615138218144dc855f083310f41e5841885a70b4c7bc47bf8a8e012445888b7119609543bfc6911ef105762dd86ad009214c418883470cee01b40ae87bf0dda1dfc45888b711960bcc12a825b0d22335488e86ba8eff1bb4298819505f21dfa3dfc0490a62262446982f104aa0654640877fa146058a0aec5bb0d5a01243bf898911a62714178815d194a0b54640477f809214c437687e3116222dc46582f30d221ae44188ca115b51c9626e8049001a0464392877f0f7e24744be81c90faf095c76c47bf8efe1c94024800d023216ec3df87d71da6120476b84790a3209bc76f82e1138a18e44b747d78b6e1f5a3dfc77f0e4a01242dd85b70ca613742988257131222c44838633130e1efc560896a8f7f07140e1819505f21bb413b8a9c8eff1c9402485bb0b6e194c12d89890efe22c2392c4dd00921c943df8907114e03e448e47bf8092003408c81c3038a07243df89cd131203e450a49cd832a012429886ed05f21aec4188adb139a095413b897d12d603d43fc8882939b16ec2db865320491efe0e480490b7616dc32988b104aa4092392c049001a046426e820b009216ec2db865303923bfa26ec04909ba1c9412d898911621d0431880490eff25f431980f5130e2b0c4414741809226242dd81a30a8e260428687408e4b13740d187250a9e151c3bf82551eb11dfe02485310b76068c4c488b113020be435d882f0e92058c03681f9126219dc17e87418d5a25bc3488f688e4b01242dd85b70346194c7b2450d84de16ec2db854f0a8e1a9c19582d905fa17fa26ec0490b76068c26e850d0e4a1d0433b82fd0efe151c3568f691eb20b5412b896e8eff012400681a302323a8a3a0c631009216ec00681a30a9e2ae420481191d963b1c12b897c8e4b01242db872503f224c44a8863913f62512392c049001a16dc0d18dbb0bfe153c08c450d80da167c2ca81a300120d3c04a81f31eb201242988257131222c417c81650e9220bc3ce82d5167a1dfc0f744dd83463a8c024800d034604642548f64841724a41d788a6809316ec3df872514ee01248c482fb0a92320c353404994ee152410584dd0e8227343488a0d146e232c286800d009216ec55c87250c62147c20483af090607e47a449cd94ee1524024826f0a1a00342dd8ab9137a0ff44e6474180921d0428644dd8a1a29dc2a4826f00921efc4e28a1f09ba28c4349874183f23d5a26ec7bf041629dc0068a370b762ae446980490a1a01c4437806d0b6e1c9432582c10b42167c2ca866117161b9c56b84dd068e0d2c09c826702920392286c00d146e29dc2a4826f009216ec55c87bf041616dc392864b0b3e16542988a3b11a6271450f82f502c6147c54f87410a1a1a4c88a8a310cc213743738ad7023a0c440bf88fa947728ec51b8a770a9209bc45b88cb0d222a7e53b859f0b2a0d3c6f54a3b94ee15242dd87bf041616dc392864b0582165451d8a9f04ce0d1c55f86910d1e2acc5114abf8b761efc10585b70e4a192c1608a3b153e099c1a38a770a9209bc2ca89bd0d1a2724559c6610dcd2a7e392863101de05f251dc04905ee1c9431885311475012653b8549146e1c9431887bf0092082c2988951115625244a282f915662a7c13789370d2228ea559c7bf14ee15242dd872523121a9c17d8c82953f093454f826f126d2a7e4a488ab03461a440f08f791ed23d5c412882f05a2016c00e91150e9207b43938f1901ea21ec09688d70ac605fa51dca3b03c12a166f582d51bb928de3df80490aae28da521c2d904de0cac35347258f7e01242db87250aae17fa392c20b0b6e1c943ebc409070d1c9652187d7041609b40068115057e09a417d82e506a60d1c3df80490b3e16542dd8a771572152450f8949141a26f41a786ed01de14c454f886700e21c943a4882f150a377c2408de2953f065407785a10a62068c0728149008e0a5449089a104460c4c1518a9d868a1d240b04a858d6e0b547084a778b6e01243df85fe94871f5c3df80490b6e232c2a485fe8faf082c136800d022a0afc13482fb0f7e01242d0859f0b2a16ec004850508f2156c3568e37179e102480190070fae22ac52188c68faf16ec105800d0a0a11e415f826905f61efc35685a10b3e00242ca8bcf200601241368e3701de1f5c51c893714871f6424081f91bc528e64b484810a3d1f5e50a89bb0e4e1a443eb4a298ba243924fac9c5138618cc4dd49699f5e0b547ba47d99f323e842888fae8f7f082c00683070ab21b1c1368cc504d11e3e49f837112891dce4638371117d056e0388073127d01260ad86c70091056e181820b001a09b48538359057e2f8410040498606082c2dd85b70c960b0413380490a0a056c7cd867682b70c0c2cf859502b61ace1a7820082b717bc10585bb0b6e192c160859f045e1a1c330860a8093056c02485570a92232a024c3030b76082c2db864b0582099c07786310d6614c40068009070e19dc0b48091022a231c45f80490f1e22ea0adc3030b76082c2db864b0582099c07786310d6614c4006800902b604543b98a1f142a152458489f50cee024402489e10f1f139c1b8875509161f643df40498b42167c02483c68cef16dc33b477382fa1ace18185310b6e)) (q (ReplayFast.packedGroup 6 0x8c410b41fb8b7607ec353440980560e54170c575084202f2105c5bb001a15b423c420583f200748d341c381f203dc43941b58346077a0b6c1a31d6e3aec69f8ec30756072c4894049924a249c2ee8912805716dc024854f0aa200ac0da85fe80570034024854702da402c24b81c300563d1c1028f52838b2b5c19b84cf031506d602485510a8e07120b6c009009232742a88547005616ec35682e10a1a26f2024c02b009216ec00685b7001205b42aa854b0ab20e1c1f08479023206d424a8a0d0d86400a0b6c0490b7616dc329802b1ea60124006816d023200ac0e18f47040b0964750416d8b6e00ac2ab83871e9216ec006854d08f216dc2ab83870092194c0158205041612544f48a0d07d605b42048df682db00242a6855707c200ac2dd816d089110260e1802b1b7209646f7420b8aae16dc105816b0cee17fa102c0090a9a155c1f085bb009216dc32981c300563f147f182590bee17fc75f823b041634320e1c205005601242dd800d0b6e00240e1865312fa10242ab854d070e0f844c08479092a05ac224cd7f2005102602481c312fa16ec2db86530056003408c844904de10245848519092910260e18049001a04644be85bb0b6e194c01584790ab6102424a4449809200340e1811912fa16ec2db8653005625bc2248b09092a1464286d1171ead12568c18fcf1fce121c7604449809225bc4c4802b0b76260435686911ead070e01580490b76151c286896f03861ab416a8f5685c316ec356900282bb095c0ae420b8092003462341c392de26242dd89810d5a1dfa0dac0490b7616dc2ce402b809216ec00685b70056154c2ab854d0ab2194c1c384790bee17fc11d8d0d02d206d44be81c31f423e0c2418eb0838700ac2ab80490a62154c2a685590b7616dc32985ff0bee08ec686806d02d2021c0da8977109e11241c381a3001a11e44be8ecb1312167c31989871872241c0e181c70392033c39087bd07de12042438ef8836b057412d82571d49057675882551ee900ae24a85b702ba153c2a385ff038a0124105802b092a16dc0ae854f0bee17fc0f98547130225dc0048c9d13120be429885bb12de1ab434887411f3a1ae47bc83cb105e25ec3a4860502c2254c0da8b8482bb00ac24a820b02ba068c30a823705c2011410042e1809225f42dd85b70ca626242cf859500da0d3c1708c390d951856024820b12fa16ec2db802b092a194c4c4815d0b3e24c430a8c3903f21b2e441898701ea18cc0be46158092082c0ae800d023214044b9859f05860564023884f089a00ec4be85bb0b6e00ac24a865313120be42988931187207e40fa8987019e18cc732872085a70bf4100420b892a057402485bb0b6e18542fb854f0ca6082c16942e18586002404a8091046e011c86a42d38092167c2ca85bb001a16dc2fb85f90a9e2ae42a4834f07fa08dc100811905fa1ab416982e1138a26ec4de86390fb118560ae81a3047e1854327c2c303b918560ae823f034607740158615092a228407982ab001a0124089815d0b7616dc0d18351056e0b144d48a2d0c9a13c43278edb1d9e09f413f807f225e19ca327c4f101e60aac17885310b6e068c31b8a150a9e17fc33b806d16fe00ec0ef461582ba08fc01584950b6e068c0ee834906a20b14161864f075e18d431c8a130a9e151c2ff86151439193e29885b704b603cc07c88970a9e17fc52a861580da19da26ec4dd04aa096c81244dd8fae3bfa015c15d0056185432785471196153c02488b111a60bcc26e823f0a6216ec00685b7034600240ee81df06920a7c15b82c5058600ec2ff8a41116a2344326811310e619dc35c863509e20244068882b042e1e8c8638ab1115e2f1c0a2820705023fd2327c8d3047e0124458859f0b7616dc0d18653118e30e432788d110560ab42748ab103ba077c161803b10e603dc0a34615805600242aa85ed012a22ac36181f904de2a1445b44dd847e068c022402b809222c40ae859f0b2a16ec00685b70056234c2fb85f90a9e2ae42a483fd069e08dc32988c71196080431c82fd0d5a1f62022c35103b900ae0ae86c30b6e15442aa8387118e012400681190a96232c00483e10b7611e445881c103461b2c36385fb1d9607cc11b8201200e0244012877320be030445d875900961c6c2d8802b008905760ae8495892a0816361854b009226042a8897d0b6e15541c3800d00120f842dd847904de08144b744958d8609bc024800d0aa2046436185b70aa215541c380090a960f842dd800d08f21b1c10582d305c226ec4de87d91d4e120475642d39dbe095c781420b84aa096c7ba4205a00e1b1c51c415d82ba143439241c58b760bf4521415d8e4a151c26e80490b761ab40ae89071252243c49086911ef2095412b820a82bb153c2db85ff038a070c2a380490a6205741698989116225bc17c849505a20812169c15d0a8e070c0e280090b761ab464e82d3138a22dc4de83af04ae3a947b78f79092e14447b842d38a8e16ec356853105ce081412b82d51f5e12a475a42058b761ab416982050dda125446586910d72335488e44958dda065454e420591a6287c0ca87271902428a0aec54f0a8e070c0e2815d001216ec3568c9d009208144c489c5143e095412d8f6f1ef225a428884951ee108160e281c30a8e153c02485310dda1efc0ca82f9040a25bc4c086910f3a) (ReplayFast.packedGroup 6 0x5cc036835f0d5a1e6c42a89b908861ce23cdc8bb0f3607246b3477f9216241c4898929108e13bc179803f028e1cdc85b90eb0e930b6448746f3801a045c24e839506cb166426c41d3807a010c42c410580f219ec33f800d058a0b0415d82c706a20d641a48105022e044c2558643177a0e540e9836508c611742db85f686cb2ef42dd80e5010e0b643eb86ad06ca1aa20e9c887110621dc0068009072a1bcc447410580f219fc0068009058a0b0415d82c706a20d2408287c5072a1dfc0e9888f110e220c43b86f385d6162e1218a4485d71fc43fa87c683a719fc03c8105005616ec00682c105760b1c1a8835906921d241008087227a01b404588d305b6074c321820b0de5074e318802b0b7616dc32985f708c628ac05e809906be15e40e982eb0b1603cc0be458b916e232c2c588a491a700ac2dd85b70d7a17dc23180bd027a234636f86a68e930d441a482d90e91233e826860c8faf0b6c3eb896b120e25bc4b980430f361f1c45d81c9118f09fc6d148bb83460b546c647c783461f1a3ebc7d71216244c487824310031fd46c78d91073a364a3faccfb074a0eac80847f19ae23f0c1d28fc88faf068c3eb8937132226c40d280431ae21f8e6be827f1add1f5e0d187d70ba6010c121893b034a3eca3ebc1a30f36069449a82430f8f36040e48d928f372dbc6b847498cfe01e408287c500560b1416082bb06a243bc3a488bb1162229c45a88b71156010c12181a51ae11d260cb867f00f204143e282c505820aec163829f0fe21d2407980f512d6241c4bd896f12e624c44be8223062613bc21f864313121bb42a2879a8f8b00ac23083c50f7f131405e47498efe05b43a4890712e6010c69e477f8b6e420a3a4c00d0e921d1482680ab02721efc0d2890b121e1dfc46a47bf926a24dc46b877f84860484784474983461d240d28935126e24ec0d78243008636023a4c90103ce243a3a2c905034a24ba082c0790cf619fc15d82c706b2041422e858d01c91d0613e827f1d39174e48580431325163601580bd001a15e409c84df1a060e52082c67b0cfe0aec1638105072a16342bc84d88b1b0e540068740883703dc07988c6820b01e433f8631005616ec00685b700120b0415d82c706a20d641a48461017a039407183c5078e01b404c838906de0e1c2b685790aee190c35382db21de074c1758105113621d42c590e285d7260446e858b12dd041617982eb0f8e106c35d882d105e1f043a48105117e230c21e83ee883716342a0841b13cd0bae179911921121aec0828541117d074e4d489891142287c47d89c511a614e418d812105d603cc8aa40798cf619fc16282bb058e01e432181d28b3b00ac036820102ea21ec03b8872886702bc82642519252248439e890e83a700ac02a804f08c202f40e983c104a2098e2ba859c84a316dc1a88359209a0344215820115f617fa0e9c00d077212643b94165805602f41e084c5095d01e633f802b058e0b1402a804f08c202f401d867b0c6216ec00685b703460b0415d829f06a20d24329820b022e1f141c3807901a241340e9816504c609444b58953120e06bc68c8ffc84a3013c01d8433110e094448544338866163c07b8eeb04fe3b4a2c7c877035e21fa219c1a31f6a3b2412a8fee82cb01b4318800d001214fc35e82db086603e417881650ba61d1444390e30f0e43aa219c883238225ba131c04f0c62098c4a988b1010e24c40f3896f151a0b6a131c04f0076068c131890b10ee2414453819709d603dc18c8087028e240439b912d05de086c85b834504c2314413f8c6684c7068c128888710e621fc0d7808710f6069475b84831f7509460d1819709d603dc0a38737225a42dc13182ef0b1e1c840d78ec704a23ada131c1a304c606942c7821d08661c8649a80871169163e4978087115d10ce0d783191fe1074e036800d022e013c01d81a3133e25f448e889713d2257c0cb821d035e0c6421988c7010e25140d282ef1956074a219c2f101e6150c0b28c512112297a03cc2c7058a015402784610cfe16dc15d82c10cf61f141c383c1001a045c01580bd041616ec329803b0c620a7c1a88359069220d41008175212a10cc39080ab0ada15dc26982d90d5e163c244807912fa251448e90dd1419122645588b1114e43744654079807614fc3f88079110613ac07a848880f31fc402a8397009e030401d800d0012070c3eb87bf0efe01e449a88d910f6048474b47d78a7e21dc27584888eff070c0d28ea08b1f16dc1c3877f200e26844a4898113da26f450688cb0446069403b81c30b1d1f16006802b00aa013c23080bd04160d643eb88350f8a00ac1e0842b08211f5e2dd85b70ca6013c01d8631053e0d441a4806d01160224068904d0bd61af416d87d7123a21dc4838901114e0bbc2e947d78fc61efc45788b5115622c44678873116e08840d281c30fad1efe29f87f10ba61efa3f8c2eb05ea0bc458647e392be267c4be89451422225c46389bb044203cc0d287d78de2065c12e47c587721dca3dfc88310f6070c0d287f08eff247443b87f5114d1dce2bc87418272137a392c3510aaa116427f80bd200a1b3436d85eb0aea1822390c3690af21c8474180be8e43190432f90048c9f08fc0d1864e8d97068c40046158c6e0ab4339459d8aee183a2adcba30c11146601584c10699125e25e818a8893))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc2f08d79034a095449a874b00da08021d8c739034604742c284e1132626941c485e10762161e12a8d788b0b0a0413e8d8a8b03068c2c08d56839b068c0e688270b0335440e48d52839b068c08281cd1e36105e0e78f26839b071c0e640cd805625ac441816508ae114c22a81d312e603344c2440d805605962ba80bc819b1784413408d80b2114422b843b058e1674449405980f219ec33f8631005616ec2db82c505820aec163829f069201642ae85810b0602f404680cd120e246c2b2855f125624843738aab0d361a2c487865312520b9c2388adf0d6e136408e882b18be2ac425780ef0285033633f802b00b2157405e85890b0e160433d86310b7616dc16082bb053e0d24066896b12f615942af898d13021b9c555869b0d1625bc329898906260bb423886b709b220c41ca8adb08c208a442740cd86920a7c16382bb05820b14318867b00f20164046867f0056157405e8351081a05942b280cc82cb1ce44cd824305b226e2066c07905760b1433d80590cfe00ac2ae80bd06920a7c16382c10c62023420687390b0a160c004835106b2157c379846108b216340b283df045203bc3a5814700da1cec1008713019a026420b80a1209a1d146bb46f380b2157c15d82c50cf619fc015855d017a0d2414f82c7058218c403c808d081a0e543f186f30f351f8e2dd85b7134226b437384d90d3611c4329440d8346010c01e8105081a15942af858d08c2174c4f289d704862aac4d8458d90a621c4433824315562152206c9cf08c2217a0e6c1cb04fe3faa082cfb3038e073c7f9408d8b12161c2c0855d001a068c0048887110621dc44a85650abe228c44d86e715561a6c34590e31142090c18982e70e721adc7d98831039a2b6a02cc0790cf619fc00682c505820aec163835106b2041402c8887110621dc420889508861674449858d10f60804046840d080e044c1e3879b0e3b0104447458d858e016408288951082110c2ce8893058a21dc16088830576221c03c867b0cfe16ec2db81a3034a163432990a5072a223c02087e30fe1163616282c700b221dc1608883034a041444a88410886167444982bb110e01e433d867f001a0d443218117112e1c742c6879b8f361ce22c6c02b0082223c22c80bd041616323bfceb703963b0a38ec02b02ea21cc0e180711b7116761638841058a21dc16088830576221c03c863100560034004829f06a20d641a483e50e3a190c08b88970b3a1dfc43d8093034a05d40e18db88eff00340d180090bda1af444e82db21c6090c18982e70e721dc40e78fb28e3b21041148199053e0d441ac88a10dda0bcc2a0825d10f6080403686bb105a20c43898adb01960c6404c904d10fd09761f285b703e617fa02cc10500f219fc31882c505820b1c14f835106b209743bf89071236211c22180590402240417782250e3a245c03a87fd0c8621ba3fec9070056003408b891d02ea13ac07b853b114e30643fe471d8056116405e83c706f624740d085790aee13ac49088d5125614cc3d74059858a1dfc48d8105108e110c15d825d00f219ec33f85bb001a16dc163871d00b2245a38ec06d058a211c16089070576242c0cb80790cfe18c4004829f06a20d241f2809310de190c35e85ed123a0b6c49284eb0a76243c378822d0e3921be1f285b70bee26a4494477f8efe097408280790cf619fc31885b700120b0415d82c7053e0d441ac8349007a214c427885f117601b4469885d012610f44a4864310de17dc4d4c2f30a82117c35d83c7105a0dbc3e083ee9293213c0cb85bb0b6e194c43186bd0bda13ac29d82db10d62154378822b0e3b0c4c38e48d38b7600342db805988b20f1c1bd80590b1922ee42781a30402212c0d28fb304860b6442a477f84ba041403c867f001a16dc16082c702ca045c2558643118e0f1a1b2c9a11302090c4de416580f219ec33f82c505820aec14f83510692059432183651216241c48e879b01ee350a1b2c73906ca1e6c3bf899f01ee35240e48d3e86cb1ce401581a312d6213c4bd88bb12fa110c1148d8b1a8213ac14080f5028a22c439d81750e26464a0b2c5bb0b6e194c1b2849902ca231e22c8fb686cb068c1b2890b120e209c3cd85cb1b011e6e3bf827f11a635f23bfc1a31ade09546a04365805612bc3bf836507891dfe39c802b0b76317c1af80bd0af215dc26986a705b61e6c6a789910242238212ec10500f219ec2db82c505820aec1ca825d21ae12ac4a489931226074c3bf8827118e25a60e48d7092932524021803f108d25261ca877f118e365c2e68d90918f22ec46388d304aa242c0e48d48918f17446ba48bb92d6241c413827f039235f23bfc3950346362c2e68d8484bb0e5408280790cf6068c16282c1057609743bf88c71176242c423803f0f8e209c46c825511a6350246ccd8f073a3642469c25504fe3532413c1a3104d231e0d1896b120e074c17587c71196231c6c348cb8392360c1ce8d849177068c0e982eb0f8e09546a487d7839235023e3cd75236e35ca3bfc079058a0b0415d8993122625cc0e990ed1362090c39cc7c71ae109760cb810500f219ec33f8631001a0b1416082bb058e0a7c1a8834901de045c32186f30efe074c39c899312e6278442c86ed045209743e2c2d91361097612e82430f8d1ce60e9802b001a044c08b80ef072a16ec27782eb05b2) (ReplayFast.packedGroup 6 0x2f422f8608851f41cc1478333027128c60a48a1e9423335c08b81152252284250fc055009e11841e04a1da1fa045a508c30504d127ee30689430c11279e1a9835904d127867ec8257207d273e89a811487230e4423c49cd89f204524d4c0d70171269654584ae9313148c23c47df866e1f7a3bbc23f056e026a259c6d90c150be63768315223d078617c817f22aa1d340779119096618c40f041d595e201042f081d48da742343bb8208850f1b4c828828693030c6c2b38182929300fc15284ef02891d061dc83948b1b1d042c68e9292870cd437348d384aa09647a948bb8ba23da2449c5f722e617ea381c70304d5179e21483e307ba1c0c1fe83f30bce0e545f284f5017921f612d848512fd21c61b6836b200614344df42ab889a13bc01f82ab01e61d2a34ac07301e634721d9cb1507661a52437c0f301ea25fa2a2c1950a8a451c3ce483189ce0dc4860482d845a1774843481f825a062a408c6430d111a1632186848ffb1ff454180f5161d1ff607c80f3150d185627486148fe3064c221809f0e87159c3a147df8afe062a3e2c54f0f37116405e4749888e185a36dc6610d051a5e3308c488d2b113c3ef467f88a20f54208837d0bf10d5e07b844d05560d5a2c4c2fb078b0c9c04d4249a0c641dc40f824908da18e434a42519712170c8bd80f104e101e634b81f10d9e080c3074059878a15d41e2802b058a0aec1638251110e01e42e9805880f313fc22980bc80b30b0415d825112d60b1c44383c500f20164015800d058a0a7c1a8835900aa16c45f480bd0876115c22a858884a30f1403c8059005616dc16282c1058e13dc05e843b08ae114c22a845104a219fc1c186f70e92213c4c286db0bc225ca36dc2290346361c36d81af12a51d2639c802b001a068c20685b104fa045c2c084cf09591c76441889d111e17842d546f783a61c74420458d8502433a2c2c1a30b0a1ce21e2c02b0b1a0f142c5c4f701790f161e280790b161ce43a4805903460b0415d82c70dee160413e840d110604842bc88dc8b171d241e2858d00f2016401582c505820aec163835106b2013c02a84ff200a02f432b855d0dc6183c82680ab098e026406882010f8a162c44a8a0b128623ac37582ef044620422c5c29f0b161f8c0cb81210f351f8e451887b10ea1bac18e86d705de088c0c990ba8b17026401580bd0dee157414f87e310f6162c0d28f1c8fc7065c3f1879b91fe235c375831d0f351f8e015831b03061d3c3a98ab1107a04fc36b80ef01ee12c450c47c5910625ec4c688dd063a1b5c09083d68e930f142c6807900b200ac0d182c505820aec163888712d6065c3a487c508191d2616382bb110e065c160896b0b1a01e402c802b058a1d243e2c04f00aa13fc80280bd0cae266c14f835106b21b8c30789ad209a02ac37580d111be080419189350f371b5c177822321751d2615d82c112d60f1402c85cb0b550a0e1418d551ab11d16115822312991c96006800910f91bde006857902710a0e0d185850506365a2c7c58f110d0f162c6802b09ee0f1405e46f385ce0bcc4e243c58b1a00ec379807900b2068c16282bb058e0d441a48105078a162c02185d304861f122c5c00d00120d441a4858b110d1bce01d858d00f2016401582c1058e220c021897309fe02f41e2c4ff0d0213441e246dba09a026437b467f809e118402a458d8b1a169c02c86610d0119f64d2914510a510362068d808b1b1874304440d9b12095c6b7407980b201e483a42db8aee1822128c5a70d0101e603c82c1058a241c163887700b20a7c1a883590cfa0944206845708a61154228843b009e211c4898925011a16c4277822d040203bc036874a84a319f416082c5120e0aec485805900560b1c1a883490b1a19fc02a8461017a1bcc36d85710d9a0b6c12846f38cfa00ac2c682c7058a19fc02a8461017a246c160890710ee0aec48580590b760034004892b09a213542bc856d078223541f1892102421bcc1e589170e4a0dec49486a7022e247434680f71d3d1bce79e8f1f04ae3cb233fc58d0cfa01e416082c5120e0164015800d0b6e0b1c1ac85b1022e044c330859d017a039426884c701120f141c184ac8b3b118c304458d858a246c33e80790582241c02c802b001a16dc00482bb058e013c2d885ab022e198430480cd0af202f422d845f07be245c1c18395122612b43e388d908e2095c49083cb1b3d0336423804f123621dc485800d001204e446a80b90242027c6984079858a0b1c43b82c1120e0aec1a8834900f21634066859d08be1984304459d90ee163448585b7072a244c01f884708ba0e0c3fa82430e91033627b80590d0101e627b80590d020b1c15d82c509ee00ac05e855d007621dc48583590cae13443308579078a24ac46a8913063a048401f884701c60264596405980560b14163867f00b201e443b80cd02ca163622b84530763211c1a6c03f1225033616282c700f221dc02c867f005615d405e843b08ae033422984ef1225033603c82c5108e0b0448382c710ee01642db829f06a20d6422a8451124a08b404682010bee01b4321874b01ee2472046c5b70bf501e602c80790cf619fc015800d05820aec163829f06a20d641a480cd081a10ec2cc845708a6115404681d30762160409c85890f36045c24e84d9069a06322c4c1d30e72214c4c989a50452)) (q (ReplayFast.packedGroup 6 0x2c04a836d06ce25d44bf8979126622cc4c184e7088a0dc403b8c25212638642858100843b03341b3836d084e003c24480bd0ab204642a5836907820dac2f585ed043a251c49e8849129622b407c8ee31dca1444776421d83ea02f42ac854b019a003c1b6848906d606941b385eb06d20f0421386b10596046410e900310ca276210ec36d06ce0dac7e78fcd1faa3aec40e851101f223320fac4f70aa207d436380bc83eb154406683670bd60db427b842705560a442f684890d7a07d480a8fd1206e0b5449c8971034a24420fac55109ee0a44066836906ce0f04206805304821af416386870dc62f1c1b6842704be17ac2f6848903ea0cb4197860f0ade1e3c4b18983124627bc4a58a0f11ea289410e82ef0552111429d84e70f5d103627b85510c6203341b385eb06da109c155829104be12241b4840d1f0219ec3f987c68cf715741b383690cf617246cc467b86ce0da40e783a5123e242448c8cd919ba095441842c78aa2033416382bb0cf620022a8c0cd06ce17ac1b684f7084e0aac14883690782003c2448ac30d12287c08b82bb0d2a06f40fa897f12122acc6cd44278c86154425642ab89ee0a4412f80cd091217b442882ab084e1a22155c2c705760aaa213c4f70d8e02f435e86c9019a122412f82910bda21441b6836b0d0e1b8c21383c30c1e15bc801886593de0dc4507442789ee0a44066848906da0dac21381f51fc23f947f6856d0a2211f2148c2c5047e30e43e08687178e084414881be90a3204442481a512fe0dc44bc4849928e0dc44a04811923e0dc448c47f386ce0da41d283ab1f950aae0de836706d2287c5d882ab12111e3e1b6836706d20dac3c741f5884e097c066836906ce13dc1e0800f091217ac2f687f3017a15442ac86c702322b0c344829f03e91fce3f98f4110030db400783690ee51fce1b6836706d20dac2b6815f08fa1e3e803839d21c911f64c189bf0486268a213c0cd037a3dcc2e48369084d10361b383691001097e066836906ce13dc1e08489136625d43c789950486097c5618c39143e24540de81050b5625a4206425f819a0da41b384f7078212244ba89b30f1e265412182e70c86275412f82c5047e2f1c73887c084bf18c41b48367078225d44ca82a106da16e42da836b122a17ac2f686c707ee24f405e81a50aba3f04656825f1f8e3f14657847d0f0e1f823c7c4f70cca44da148c2bb047e2f1c14887c0855706f41b3836917621f1c15588788ec70d9c1b4894706e6247a34ac05506ce0da42d886450fea0aac4448243111919161b6836713aa2e7c48a42ab86ce0da43fa80431222090c48641f5837a0154322836d06ce002c04a8ab50d2a12540fc81f50ec62e7c4548849122a0aac43c476392ea2214459885110de1fca34ac0551192275444c89eb12fe247c43280430d2919161b68367128e24cc4818ab30b61179630f809a8a071bac87a40cd819a12261838644819b1794015800d019a2fa405e857900b200345f48687005602f440886e30aba1a2431880ef09a2140c1e0848912fa26344b988dd0dd6064c41885eb12ed140e2db85eb070d122601580bd00b21a1c26886e310221a241e0857504161574318865703462f3c2f680090c1e17ac35e861f07be2f1c193856d0912140c51189ed141a23cc4eb86eb032620c2281d007200606943c7893a891324ac48e891312362be449088d5122e243c273843d0d261d8a066c5e5019a016401584f70d0e1b8c05e4373834a2ec2066c5e5019a140a0e9c1a303a61f5a066c13b177a068c02c8bcf0bda00ac2db800909ee19943448811017a15d426885790ada082c1b98b2d0bd60e1c8958a1f0c3e2f1c307821522fe175424480cd03a61f5c3f1c0f301ea25f2066c13b07620332281c5e5177a00ac3f18503155a135405e47e38bca220c0d18059179e21dc1548bbd0cae17b401585bb0cca33cc4438679017a15d42bc87e311292f3e11f81dc978f1b2404d4bbd80b2312232fc43f0dd6159432f4bb197621f1c1d5839f1fb52c2e111821d16152ec66b98fd103963ed23ebcd490fae34fa418c4450a7620c2540c6eb21f521a627384ef15011f963218c628f830b140ee465f8a76139c3f287c10ea917962f2865f10d12e8e76b8edb09023b4a5cfc49509ba07240de8eca95fb3b0477d82571dad19066fb8e991c2117962f285bf0c8241d257ccaf90a6a14ec57e4af995f214cc57b4b898086051a322c2c10c8a09a25c2c1a10ada10141fa4b79898e423c5b9c45b01792dbe1ce891296a718942e08c04967b1b2432591250ca92cb63128e9096570d7c1ee4b29883a317a593c4791647131424980bc961b187409e43cd86ea2de41e64b098b8a420a51cca390729295622b8a549607154c2564afb8dca0a446794af3897202f2570cb2b01352b762b6852a8007000c16a829c94b30dac52c4aa58c5a2a9255fc5a721792ae6117913d04011e362b9913285af0b9c1218b030f1a0b5a559cecb038e125254fc22305de0d1216ec06705b90d6e17d835a952715bc22880bc951715d41fa4a878b8e3812542c34706a6085a541c5c91eb929de0118cce80bb2f6c02e4a398aea28e252fc62b08f2145c25d80bc94ab02bc5494a4584ae00740fc8b52948708c410b834903c5290615a8297068e09a251dc3f91e6928e61c190d708a20fb251bc51b0d42) (ReplayFast.packedGroup 6 0x270c0f3896681fb03f412a82571de903f607e8ebc88fb100c1c1440d857a39ba1fbc05f1d550f5e0d18327150a0b621e0c5ed0c150bb60d182ec877f16dc1c189f913ca28641d7c37102150dce02c868884bb09744ad432b834624944ed894d06e6261212ec25d125d0b0621280bc84f3010442542658de21bbc513410b83462ec408581cf038e3fe2085c1a306f2366a07cc6250d7a2d4c2e0864b0582099418180f9021608ec04d827906562cb41d7856f08aa16fc015858a875f099408585c116a60c0c31286bd0c960b0411d809b04f20cac1cc860e874f16fc100891712362474489892b00da197a13cc6bd0c4a09e21ccc335064e1aa21bcc8cb0f8d0cfe2b98b00867708ac30c43398d5a15c435443178882186217ec193033228fa176c325052d042e35e85c116a6189432587090d7a17042fb8b5304ca0c0c312864b0cf2042c3598b530c4a170435e864b05820994085830301361b742b68b2c83c71f5c0f1877e8217099411784b281f32d4c31285c10d7a192c160836b06d20d9c1b6810b01f21ab435485710a4e167c8cb410b918e0bb207cc26501f20ca474a40f98c4a1af45a985c10c96099407c810a858f15a41eb86d082fb172c7c0410b858245da07cc6250d7a2d4c2e0864b04ca0db41b483030c621a2c16c909f06960cac1008b2d00da03e420382fc81f303bc1b6800f06d20c5c0c984f7181a04e408580f902fa285c51989f70dd615a4418417d82fa232416388c0862f23c447e88e911ce0b1e2738371058d0bf627b82ab165a198453f42ed89fe0f02163c53d091642ac35a42c5864e183a15dc5490ade42e2132ca8d0b821af42fc845b0c4a192c5a982c104ca0aec2a482c5017a15c435482fb04cd0b162e086bd0c4a13dc32542bb85822cb48b6832b05f61cd404d42ab8a9215b405e426585562a342e086bd0bf2116c312864b04ca15242c5426596a609942e086bd0bf2189432582c1165a45b419585e4855715b4148c6df16590a1e29183dc84c30fe42e1827109f60e1a12fc64104b2095c6dc406580ca034483e41b383460da40d98010848302e487b80ba80d30db4034421d800e17142bd4211a17e42a20a9c3bf15de054c07081d700a907d600b8c0883c7071c0e78ecc819b073c26e400b801613dc11f82c518721a1c2e08623019907860df81dc831f14a41ee41858332065462a8a3c819b1d5c2df400b858a03342da85b90016194c66f400b89fa002c16286650d0d002e0c782c509fa1a1c0fa8a63030a12a42ca836d001e0da426d800b19ea04e40f0860f066602ac0fe8a8e83c30da41b580ad087106760558d1080170db40c28369058a13f4343823f031e07d426d811d019a151c4e885950a6217bc1b3904b00160dac0ce8e7303c60144096826f067218140f08a291ebd06762f7847b03e60db41b3836906d608fc0e0809b033a077417281bf19fe06343028871043a078480390e50b220e6c1cc839d0422282443088c511da1bb403987ee84230dac1e58f9683c30db41b38a21137e23345128a0311ea0904347856503c107d616286630c0606fc5e74185858a08fc0c785ef09fa0da41b3904b0d0e002c531863106da003c06680bd1a2603bc0898185008e07920c2c6e30aba17bc2dc823f058a06140fa82e505fa0774354821113ee0ebc4604211835a195c3328210848326fc18b8a24842311141b6836b0a5a0844376854104821aec19f833b105620bc3f6878704be260c23e826084bf0db41b3836906d6401c1cd90e4842328cc4d5898b138e288418e82a104861a4c14341f5847e026c0fa8211179d09062a0824110ae22e4039817c84830bb435d8825105620cc3c3908d131e43ac4d7421d92f227dc4f789b70e7a26620fac6e30aea183a0c2c5b90b6a0fdc45e80f900e6216a005c36d0612154c04d80bd1a2604340058ce100a239cc0f1400b801610dc0c28215017d063e1b683670b720da42da836b047e0b1406685ff03ca063c10e86530a9e13f482584af03ea1044086808900a1087616281e50f820d9c2dc836b15861a0c3448ad500a22bec2cf90df01360224187418f858a16d40f2803b07ca1f041b385b906d20dac71a809b05ca0bfc0fa865315861a2456a80510b3e139486f806d0e222afc0c7889112ea22f48d189d4831f003c08c85b50b72194c1b6836706d20dac10e825f092a00841208291205a40c40c78e7685230db41b48483207e0e748234241890e090212fc97f119203cc44c424186da0d9c12085c91fa221f4819424186da0d9c1b48fcb10fa40a210ec36706d2087477385c91dc1087610e836d06d20dac1208ef31df23bdc71c91e1082a27fa120c36d06d20dac1ce83a71d7a31647778ef1004a018c24083791192285c28585110a8908761b383691dd23bd41ce8efe83eb0db4007836700160dac2a784fd095e10440898047011d03e645e817d13c5033627b81f504de1af40fa869f01f21b7c2ae80cd06ce0db4213829106d20f042f584890bda003c3408ac30d12195c50f8117057609044ba897f12f2263c4b68c5509ce111429d821c848306f41b683670c8a1d8c5cf8c5509ce246457c892d121a111410ec31d0a0503e605e86c3019a002c2f683670bd602f42ac809506da109c00784890232152c14883690782090410e8915123e24644818811115203e403b8dbe8483))) (q (q (ReplayFast.packedGroup 6 0x454325826c80e304fc2bc802b0b7600342db80711396061c13689cf09e602f405d86ad03a711c438b84ad07e20e0a05dc57900560034038818704da273c27980bd027e014405d8ba90912187436386f70d0e056c0fc8d7880e304fc006811300e2074c0e180f9087b07541d8c05919bd074e0068113027e15e401585b709e602f40c3847d096d061e2bc80bb03e60892038c00d022604fc2bc802b0b7616dc004807109e602f422a845b07be0e0c6898717096e061c32686c1222619043574187801215e401584f3017a116c22a83df0e2e16ec32186ad0d4e1dfc0c3407181f215e401580710c3a02f2038c0bb00e204fc0e1800d0226014427b81d300a2068c0ef800d02260144361890683ab01440d180f3836a078c35d40bb827e01442bc800d01e602ec0ea8113069608dc11d818b031a10f428c837309e613dc24b80f902161aea1b9c02b017a114411586b306e503ce038813f175215e449a805101e606d448040f3844a212c49d844d09de0a9432f802b001a08a4079826d01de273c3a5814709e601d439d80bd0ff6116c578894c844b00ac2db86bd01f22a342fc84f316e503ce028800d0346044c07981e283ab01c409f80510b7600340d180bb04020b4c08983510d8a076c35481d50db61b7437b83b083ab1a5c35a4071827e01443c38ba903461a2c443888f108221cc038887b0176220c15082f103aa080416983510d8a222c0ed88a1062621dc376879d045244720eac219046e08bc11d88770b1e075444e40bb8af200ac0048303222608041a589e7045e1cd411d818d01f245b435980bb09462a4a038c88f1082113443980510f0e01c40da88770dee0a8c5fa82248ecf36f40fc8eb88b7309f413f8766844b068c17a822500e2033c69185b91a491cf64d385e313251b1e0d1805103be242c4898877108e0124492803f162a361c6c987ff04fa44b44a4415b8346056a115c1a300a216dc0ef800d0bee1acc2fd86c50402279c08986bb03c6070c3d783d0827f08ac09f8579005613d405e845f0012047c22c85bb0b6e1cf488986af0d8e412239ec579005613d405e845908be047c2db8009068e0634363c89301750c5e015800d226908ae015857909ea02f422c845f0b6e08ac34d85f6861311c4873413f827e1f0409680090056047c2bc84f5017a11641ef845f0b7600342db809101260c242fb83170baa444c08b87170d5d0c5e2bc802b09ea02f422c845f0b6e17dc036831704ca1f0409687870876047c19b869b031a026436387c70a5e289c44e8a050e7a27c23e3c78710da210442f885d0e7b13c42af84188d8f219c2978a1a89d72994306431780b213d48ca822b8af200ac27a80bd08be047c304413f805615e427a80bd08b2117c2db813f091217da09fc7c1025a04742bc802b09ea02f422c845f0876047c5d485b7001217dc35985fb060e09b44f390a715ea03bc1008349053e06c40368091031a044404c908f062e08ac09f873b0e2603244368853108e21ac2ef8826845708ac3634317913e21dc44e88410bbe4512115c4eb02861cec3fd822b108e2014492422b807a21b4435885f0456177c18b41c383861cf445847c18af200ac08f8009048232ea3d7c5b708fa30c230dc5b70b7613cc25f84bb0ca2033608580cd120d03f607e901b0c363f0a3d4c00d05b20bfc17d81128b0f161c39c40cd8346077c13685b721ae16c436480fd0f52274c066891c8f53068c24a8ab309ba0e94489478f8c6e26723c3c199032e21023bfc603017510f60048239045e02ea080c43d02011d8e6ec827d1c251cf60e187e311051bee0d18f428dbf1b741a6c6f7108e0d3443b40cd8346010c5d880cd11051b762d88987120e25cc2f18d668d93068c3fa81051225079e0d18ecb137625140f3895e8d8f225c48e803d10c51b0e0d181c303c6249c48e8847114e18dc0388dc68d77015443b890712260124423803f0b551ad62dd85b70d7a193220dc0ad22fd070e0e1841b112d056e6918d2d1a4101d603a815b127d1ace2db8cc88d2b068c19791268d1f0cbc36546878d0e289c2f089de8d0f177c2f189da8cc7114404644e3807a138a079c8ab126203cc43d415b80ea056c455407580ea01c43314075908601d445f4681924a242c48789070de21bea1d7c5b7070e217442c83af10c519ee6c386798ba23672331c85d02b7056c03b884a8cbf212c01f887a808f068c11e804703b519160d182c300a2077a320c6030176412216bc31305ad18662f1900e8bcb068c22b85310c1916e613b91908833106429a87c88b23109400480bb08c6183206cc4250012083406c80ba8b03068c004823103b626a410b457b8af6236c05088448af7029c04f884c8ab301642ac455d88c6117c029455983462f3a2a9c1a311be236c2c281af1f7e073c807455183463ca41038e428a93002405b8457017d151629c8535117d150629e854113d114ee2db845108aa17da298c233042d140e36f80bc882f068c3d441cb834616040e581c7082d072e0d185811e36072c790410b8b6e16ec32890d70346042c24a8bb113a5042e0d181e30b6e16ec32890d7021625cc175c0cd0b61042e2db85bb0ca20bac085825512fa261c24384830bc6411a27fc6d9052d139e0d184e70396073c72d44e7834639840e38e68895f09f41408f6689533c1c13f8f168917) (ReplayFast.packedGroup 6 0x4640e1817122fa03ca0b8c41700a20d4481d40d380e216ec00480d30bda08ec33b82d31a1a0d1c1a883030d52180c0b88c5b0c0202fa0b8c5bb0d521ab419c800902e218041ef417180e2002405b800d0056068c293871701f2046436d8171052e187405e81e109f213d48f286de82e3003408c802b0976133c05e810308be01440e181b5069a34f2069c5b71126034c2ba860c827f15ec475885f013a2572069c5b70bee0c2c10083590c821acc015800d01a602f41e884f709f213d41158a1d02e9034e35985b70bee0c2c10089e7046e08641a580711126002432080b7005610ec2d38e9502e6034c09f814102ce05dc422886b109e064c18a86f102e105de038857b005606640bb8315013a22bc4a9896512ba0bc4154811f0ee217844ac417780e200ac34588f711ba23ac378811f06e60b5c86988de82e30aa41738aeb0c2d059e4708855013a255a0a0c1a31c8e34cc0e38e44827f23544238905122e2494483890f114e0274173854300e605da069c02b00a6047c30640cd89ce34e2038c0d3019a01c40ce8a7c81a70334069833f00e215e401585bb0012115c05e80df197606740c69049072612f41a386a921de0aec1e0809481bf02f427c80de820f2e8c24284872025037e07080df047a06c2072c1a30a61034e06685790b76063482483290d5d033603880ad0156033406985eb0c19034e03880ad0a32033434d83f109f213d4072871109ee13940d1868b03be034c493891b10ee245c49086ef032e1452069c3f109f213d40728711175201c405680ab0a32034c066869d0d36041c2bc8337092e0e5427b84f3021645b4136410780da0cdc27a84f909ee13cc272800d034603bc08a81670112021c04d87df03be0a7c08e84c3020e1c940a181410e6e277c509813f13e50506377819702861cdc89687bd02e2010c2f18141104e265a0b8c993136224ec585831305d20d120a0c7550086178c413899e820f249c489891b10ee245c4908af9088a157c0b840cd81ca15e41f88519066e125c27c84f300e202b401585bb001a00240668115080e02247ef86ac819b0fc427985bb09ee16dc32584f909ea039438885790a320cdc24b8071015a0e5413681b5019903962bc83f109f2169c03880ab175200ac072917d207608e40d8835103c103961f884f30b7613dc2db80e50c9615e428c84f50b4e0fd427c8071015a00ac0068009020e0d4450e826d062e0c3c35283e321be17fa083c3f109e616ec27b85b701ca192c2bc8519066e125c27a85a707ea13e42728ba9001a068c3458663022a02ec226810710f624d44a88945129e22ac49882a50c6a3b2c13f817a820f0fc427984f50af216dc2d383f50a320cdc24b84f701ca13e433184e500e202ac056802b001217e42ff8ab521be00ec1f186a50fbe1b6408e80bb0386003408a85bb0b6e192c39281410e6e42dc24581071b8a371c3388dc8820f128c0fc897d020e2852331c02b02e511362dd85b70c96003408a80bb03861132320c30b207503960728071015a0fc427a84f90156183420b8ab481cb01c41f884f50af216dc2d383f50056146434d869d066e125c27c84f709e613940558ba90b7600341ac835101ca40ec01d81b1057a045c328831703ce070c22687df06ca0474261872502821cdc844864104fe3aca320c8b50e4e264228cc071015a2202251c1f9092911363b38ba312890fc603880ab0af200ac2c880bc80e315e4015807109f202f4096800919761094120413f8f7a1d52064c66109c101c62bc802b0b7601c41f88305027e032402c84f7091202f44e586a9066e412406c809a827f0c14015811121dd03261f88071060a03241a480f904d1032609f81a300a20fc40ef8071060a2ea42bc802b0b76128c4e5817321de062c0c686a900da03bc08e80990c8202f427280c90b1e1462064c34d10ee244c4238141089a1c8c06446418b6e435c0d1805103be0d3433186410a32244c434865e8c83002422d85ed012514660d1805103be0d3432044a3827e0fc40388305175215e401584a3092e02f40b9818b031a01b426780990b22180c28c46418d0e359a251c13f0af2190420484a28cc7068c0ef87391b26244c02490ff11b1197e0d181df10ee242c4938049056616e46c34641827e01c41f88305175200ac32081728c87068c6d58dad04fe36d2320c579001201b40c5818d0986026428c86010efd163e00485ed0bd6024a28cc0510d8e1bdc34388270cf9128e36c84d888fb198c23243f180e20fc409f8579005616ec00685b70baa101c08b83d108fa0cdc35786bd03a511f62bc83f1001a01c418690530baa045c1e884f3027e06341a7861d084a11921f8c071027e16ec2db818709e60fc43268059080e4654354440780560ca43d490f087e315e401584f3017a16ec2db83f103a61a9c35683370f51074e27981d287e313cc01585bb0b6e05bc87884b70d5a2e141c1418780a200ac2dd800d0b6e068c08b865321de43c41a983510d52076c36d86de80e304fc2bc85bb001a16dc00480710122023c0c3811307e2101c32985ef03860034089843c880f00ac2dd85b709e602f42028c31154e19342388059232a1a9a1f8c00900e2023c2fa8090830f0024038808f012217d40c340bb8b7600342db80ba830f15e401585bb001a16dc4e586ad080e02f41af84f70177)) (q (ReplayFast.packedGroup 6 0x1a2c560808d068e0d24370832d064a1aa4305860f01ba1abc22a820b06be1fe48c3816c811b00340ad82372136023408b42378346015461e8d14811b13cc0ad808700e200ac00681a30012434c0898237095a11c411c82970536132405e82af0c3a1834046904d08ba02e2046c08701190aee7ed85d11f790abe22b845108aa11f211cc9d102be0c3416c4237846e16ec2db87b3070608e433581710bd6100c54586088473136453f85750ada07ea0adcac1005600342db81a30ff2015411c84f3096e12c41c18471033e2de414d84c9017a117422d840502b508e63fc8055046e2b040d18239120e249c43b891d01ee18dc76785d11de908e63fc802b0346078c0e185d521de05c41a884fe846f068c20484bf09820a6a0b6c5b721ae01540d181c303c605b4483891311aa24ac583891d114e16bc26e83ad10d2064c2b487db0a7e206a116c2d901b9082e05e83d109f228720e9c30903a60d7a0ffc569030507b62dd81a313ce0ad4520835b04d219ac18386a882f709b44bb89970f1e27ca079c00d09f204e407941778ba2079a079c4f309f2003408a826d038613dc01581a30362186c0f181951215038e27a8461017903762dd856d1e7d01d60048095017e04fc03a8da681ab002405f809518b604fc03a864281a713dc27c866d027241fa048c27d07ed021e0158091010e047c27a8461017a15dc0bb819c813b237c4cd80a712a9021e0698091010e022c015800d0b6e0e0c04e80dd01aa038c20b8055057a03cc08986b520f503ce006807101c6027402a8417056e04e404882bd053e034c043808b0b6e0e0c06e80d5007607cc01585bb034604540e180f3017a13940bd916b032b163476e85cf1d8d05ee0368721132e221c4b5854305e22dfa079c5bb001a15d42bb820b072a19b43b940e381a6024404e80dd01a200ac27c80bd0aea06740bd85ed0c190356015800d00b213dc6248417017a1354263819d0206109c2448118819b02f4065c57505b502760d181df01a6024404e8a5502f6035404585b70706021c015800d0196229c4898917019a32542bb80bd09e613dc27c8115123a012443b80f506e23b9a066c0d30122021c04e80cb114e065452a817b01aa022c11c85bd0b7616dc2f6860303fe1a9c1af83a68197024452a817b042a034c06a8087005616ec00681a3019617b4301819d03fa1a9c05e805906be13e408a80bb0386078a065c0d301220354043808b005600340d18c950aee02f427984f9022a078c0e186b304d90276048809d01a60244043808b00e200ac00681a30012152405f8575017a13cc27b84f9022a06d406581e3038602ec13685ed0d65032e00681150b6e0e0c453891d10ee244c48b80f506e23b9c6a283a5086a3b8204ec2391456038c22b860c812301c400480cb040602dc04e84f509f2014427b81b5069a033407980490122183c09f86d90b8e34ea079c2071a71033604e84f909ea01440da834d09ee01c400480cb040602dc0d18d871a6a04fc0248091813a16dc27b84f909e6034c01585bb001a00242f686010c9617bc354809119ce43c41a48a1c8197027427a84f900a213dc03881a3001203cc0da80cd069a032c6c340498d0e0122079c09d09ea13e402884f700e200240da80cd03da032e06580f30d0e181405c817a83db027427c84f500a206d41a685b70b2e169c1fa84f309ca034c03681f300e200246bc8d9b004a08b40f680b9086a19e20f6c22f013a13d427c8051036a0d342cb85b70b4e0fd427b8d9b1af200946c984e500e216ec00681a302f634e453292210c0a017c1cc81390cbe1af40e585ab03d908b61a680511af2002405b884d12b2257c43f89051a7208a4018805f06ae415a066c09d09ea13dc27c8051036a01c40048413017205ec482857b01e603320bdc5bb034629941cc86e102ef17b430440f392b2259c2f189048197246c48286050091027607985ed00e200ac0d18009013a08dc0ee83490c8a047c0bb409d813a03cc18585ed01a601c401585bb001a068c00480cb019e2994306860b0966047c34d80c700a610242288a7f012211e487787e5021a1a1c1a68ed51b45033e05c84370581032e04e80f30bda034c0368071005616ec345831106921b8430586090d7a17d4193832d023e15d434486af0cda014c2048687017a136421d8471075e0efc11480cb10761c4c3fd80cf067601044ed40cb8fb61b4447c865911bd027607985ed01a601b403881a305fa211c492822d013a08bc35e85f5122e1d2429787fb013229948269221064e429c340409d924a113c116807111aa1a2c482809d01961c7c419911502f61a6c490856321a105ee3ed892a81e700ac0ce80bd0c3a067407980d282ef02e427541718b76339c35440f38b6e0d3c2fb40d380e200ac2dd81a30012034c2f785f5033a03cc0b880bd0a7602e4306839914c905c607980d30bea05c42f784f309ee13e407c81770176279c686417789f2014427b84f3001a045c0bb40f3847240ec0bd8d0d060603ca0b8c4f502e108ee25f80bc84570fd4208419d8b7615b4468417b81a617d401585bb047211741698339017905de35a815a82e300ac2dd84590342234405e415b8346077c35d834d0e721a1c38e85b102b636846bc8d87055e25cc4c38a4509de16e2079c0d30bde00340d185a709e613dc27c84f501f2) (ReplayFast.packedGroup 6 0x1dc08289ba80ef002404a81a3053609b40bd8077126a253c3c7893080ef068c14d826d0ece16344b588b500ee097a082c94512fa267c121876681e7169c0d184390c1e18248268bce81b30034004807101ba0104043802b0b6e068c37086d90d96035405e84f309f213d486b8139022a09b406c843d03be03cc303810502220a3425c84388223079c2e78eb2820b16dc86b802b00ca10bc86f85fa81e7010406e802b00e2021c37086d901aa02f42db80d909f2003427986cb027216ec83f84790d3617e206cc0dd005601c404380410dc21b6406a80bd09e6003436584f90272045400481a30c02180c05f80d9032a027206cce3d0b9e38ca06bc26d047a08fc0ea40d58b6e014c31082310281014e2d386cb005600340d180090eae0b0c09c80f308121382020c08700e200ac2dd800d0d16010413681ed01de014c06b82691cde0b9418283070d5a1aa436c86db01b213e408780bd020a23bc46a88f911be23ec274853d0c660a8c06a880f0bbe23da082c5b7020a17e406ac6010c06116c06a410b8dda1bbc5164105832624d44d3890b132222d44cf82230dde0ac418a853f1539036609c8adf1439035e020805304da03bc0f689e700e200ac00681a300120d2414f8059057e07ec09c81b101ae03cc06c810512161cf444385d31b0e173c6d141058326021c18d810512262404493887709da1bbc0908143225a042c1a282f705d224a434e890e8217089c10d89250c062412082c1a3039616140908105113e223c140827d0c31036600682bf0272235406c88de81e7047c27a80e3017a02e422f922281b30afc43a88e50396010c2c240d78082014c01582bf0362003403881ed027201640fd829f04da03bc34580d70b06036446a88f911fe237c43a86590aca0c7436888eb1072047c5588b8911c9036615f8569125626b445181210399035e020805300560afc0d8800d00e207b41a489e70346035c04c82170c16183c515811f08aa02f427980f302e2163c89a40d78d1601040f6826d01de0a7c02c82bf01b2035c029802b03620034038813906a20d2404382d9047202f427284f5021624ac4d688a30242072a085c19306461f6c0c188391562042c09085d3028d042e43b887b1116088c1748a8081b30104029802b057e06c4006807103da04e402c81fb053e09b407780870b761a2c46b88d511f223fc46f88750446196418e819709e22a0484682f705d20bd441c88fb11c222948638ab10d3e0444410814308f223dc0ad855281af1d3c3a98ab1107a1f6c51789ad11460484278814280a709b42ba857701ba06743078f2b064e1ea2020c02b0082047c029857701ba02360ce80758c1e0c9c16c4053808213d401580870b6e02f422c845f0bf5010603a861f008201d41ac8353011a00ac06580bd00e200ac006859709e613e40798a1d21dd010603a83590696023404380710b7600342db843b0b32169c029862101b208dc20486890092179409c81fb02b213643d980d7021605344b58973109e0104413414d85de16ac13c893a8217241c177890081af0cac06b890b120e244c46a8927108e0bf4150831b105901d6046808700e200ac2dd85b702da13e4204810b068e0b941a8819d046e02f408e843b158607ec26c805302b203bc3d9818700ea01240cf84570c12053434d80d71216241c48989271252243c12184ed0f09035e02480d6829b11742db85bb0f66003423c810d0299067e27c808700e200ac2db81a30012033c10b8141845a183203ac16d02160d4427c83470056067405e805302b210240468ac303f6136411b811d010e01c40d1800908c6116c22a80cf042e183c09f807508e21a6c12e81411216244c46a8927123624a4423831909da1bbc2a087f080eb16ec0068479021a01d20c3c5bb02da13e4204810b033a023401580bd158607ec26c8351068e014c0ac800d010e01c418082ff023211c416086a6829b012413280530876115c2f28099029a035e06b82a30562269a0a6c90b122623544938921123613b40c9831b0a8a1d0a06bc32b03461d1406b90870576053441386c904ee09ec807414d926a06944b540d78346300465b405380a6157406b85e4821705b427c802b0216026c370814d017a15d40c3414d8dc208e20a5c60b08aa183a085c08d02da067c27c840900e200ac345834900b205340a581fb021602f426c87af001a021c038802b0b7611e487782390d360b0629d82c108c6116c3018074858316dc2fc4239810e16dc30e8609045b11442fd410b823a102401581a30aea15dc264860f0962042c10b890b11aa249c4958099063a1964163419f89f210240cf834900b207ec11684e083f716ec8b5419f846e026c2ba8577030f0b1406e416d811a01c4006813903f605b450e84f3046e15d42bb80dd033a0f14307416d82da02340fd809b00e206740068139046e03cc18685b700aa067c04381870e1e17fa11bc5bb0812462c270419d833a0c0406e420b861a05c20fdc0590591067e015800d0b6e13cc25b84b108120e0c238819f16f213842bb81fa82db023401585bb0b6e1b84105816d09e612dc258838308e217ac353420b80aa16ec30483b10092182c52a866d087a0d3435d8587104e25aa0b6c6e1069202342dd8cf30dc20d241a3807100561a2c34190ef02d9056e302907e811b01c401585bb001a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce0998bab18e103b6161905c814b009c0e640a3a38e1e4a050cfa101d23ac2037c50f1f2d00e62e1819f036e017c0ce80a1005e028c2e5803901d206840d2806f03da3d6a051c06f1e91028601c846700de482201cc19d00de172c7ad81a503c20474076803900de071201cc1cb014210a401c806f01463df4052878122421414803813593a2057c1808e3a814b067c0db805f00de02943b28f86814b057c1658e3b0602092c4e882730a0a11d40df40a380de079a050c1d3040606fc09a860f04c619ac83f40398826074c101819f036e028c05280a1014e00e40d241298b8e40ba01cc06f00723dec09b81f5023a06fc139806f02521cbc3bd87cd186606542e09034832b065403781d508dd07d60df8273239a01bc0fa8195026a3ccc79a8bf10662183c79b86d9053107d603780391e62039c0f681a0826f06fc09b806f026a3c2a09bc06f1f9e06ec0fb8631037e09cc0cf81f503f60e540258ad5026e2924094863717d907ee01c806f1f9507d60df8273048e1dec397812883db008474041d383a607840f687cf209e072c0ca819f036e017c03781a51efa061c0f88f870596171c0af8f8483ab14140ea900683db04740378039000e11bc28283e3200e3dec0eac39509ea0754171907e83c301bc0e581e109ae079e2e38f8483c301bc78541d58aee15b433741d380de3dfa0e6c0050e0e41a48a8419f833e01bc7ad806f00722eec7bd41cb80de00e47bd41c581d23dfa0dbc06f1c9506960378f6a82c305840fa875e82bf16cc0af41a180de3a9a0cfc5cb0339057e26886d90f6a057a0cec06f1f01065e003826a832b0e5400383e303420f7a0c3c06323d105ee12b816082eb01041b489dc82630cbc098417186a2448c58e416d877205b4545839482db2a4462f4161839e005c0d4415b86421b4a0a9c19305f1053602d8204829742c407c4143854a0a2203ac31300e9050622982ae820f18c4083413f895e12a2088c5a702a500b61548a9e80330064016410b8ffa06da082c547061103ce2e08b3c81c30ee451c40df8a72058206cc57f03890116077804481af0c8c0ff40d58c5a2622069c4fd0d09033600785f0812700941bb408f89f61f12046c6250d7d012e230804b187d02261b38010810f3dcc13e8f6280ef15bc7fb407584860a12021c333065a04e201dc03b007e010c52a81b5108d019626182968083010403280870b2e0892038c0491acd01960208087151a0194020802b08b60aac14880bc80cb00ac0668041010e166411240538c1a118c09f40458042008c7174041810e00ac2db8041008a0194038857700a602f411f814080e30194022804100e20414307857501a90196022804100e208c40298105011a0352029c045008201c401585770dc21b6402980bc808b0114077826d008200ac0d184f309f213d40e180750dc201dc028823d00ca085c068816e80cb021c02280ef04da13cc27c808f00e2022403b803b038600ac03282e521dd023e498887b01ee2512044c193032e21d203bc1b50081019603a86d900821b8436584f909ee0114077826d00e2019446e896b130e220c4a9831b02421bbc10d8a3480cb003403884f900ea1b6402086e10d9604e402280ef04da13cc0e184f509ee13942cb85a7010e00ac00485b100a201dc14684b902de1754032808902162afc04788871142225c38c887e811f03dc477899f13a627f44af8a150636048421f80a70a821d0a03bc23d01de09b40e185b720fe137c300843501c202242fd4075808a03bc13684f309f2070c015809321dd0116022807701260104038808f020a03542ba807481270d1c105408f89ea13e403b80410346077c0478609082e0144219860a811f068c020802b03be13cc022800d047e077415e8a7121dd01de022804100e200ac00685770dc21b6403b835906a20b0c15e8053017a13cc08b90ee80ef1b640208577008a021c03b84f909ea105c0da40778056068c00480bd0eae18840ef8353046208f4306811f08a2108420b809309c205240ba40458082068c03b808f01b2037c37080d309ee13d416c80d70089037e038804100ee023c06c808d01aa13d427b80d70346037c1a481dc81bf01040388077011a035427a80d9011e13dc06b81a32186077206ac02b001202f406e814b0346035206ec4250b3a033a06cc08f00ee0104038802b0346002427c82c301a633d4067864f0c1603561938448811b15d4046408f808201dc206800d012a044c04780d38082021c038802b0aee1b8436c80d50179023e004808700820b0c023808f0056003404a80d30b6e036406e869f08e20d7c32784ad07fe423c33f838281bb16ec3538301213e33ca06cc009005601c4006809500820b0c02380cf01a616ec17680d90d4e0c0416c83d70696078206cc1a315be05240ef40d3801a045408c82bf1cdd025627989cc80ef003406c810509f201dc279811480ef036408284f509f213dc2dd86af0d52003403880dd0082021c01585b703a6035c04a80df027201dc06980f30a4d034e03885bb001a002414683d501a5037e0d182b703b9025627a84f909ee169c02080870056002426184bb03f61fac29382b70c1e10bc1ea90d5012a037c028410581ba00ac11c80bc81e716dc01580090b4e13dc25c84bb097a03cc03b822b0bd63254047407783460a6c1368009012a) (ReplayFast.packedGroup 6 0x2e545cc85330ac60a8418d880f0d6e341c309911c8097139434582e50096031675888d31ee901d637886ed0dde2f9a025c0750dde012c64b80c5020e03ac683404b888210fc2218b4b0096295a075c53d0a6e2d7a062c5670abe2b2a03acb6316ce2b345b88b6b0a7a157c0c986ed22921ada022c4f3035a046c022814f03c9011627984e501ce03ac08e8a7b09ea130403a812716c601145b38b45159a2dc459c853d087e157c18986ed0189049e37781070c662d2459b8b4315922d7c5b0843f062614dc2ee87431f1a10547cb410796ca2db45a38acf16762da429984410626159c06240758072435c03a86370c6a2edc5be8bd5173a090c2ee8f7280eb011421f807517b22eb45c18243020d01d6376863916f62f4c5cd82a100ea157c29b878b0b25046e08d8b5516b618cc5ae411b824e046c5e541278c6e18e45e8411b8c6a2f32089c6250d821932046c08d2069018602a80e701d600e40038113071a01841b785770d2e136404681b320450186089838d00aa039c0758039000e047411883350136080c03083970aee13640d986031dae29dc36285f7069e17e43d091f303e6176a089c0eb0c0e08c453f83950dd202ce7c280b18b8e3e02054c57f042644ca030c0eb0c0e0e5453f4055866a15dc373404d89e2431c5588a5303a2051a022cbb5169a18e45df4001808a00046f740458002170470880451bca013400084cb1c1a170c7038055004a172c6fd84d7177637446d6802f10260e5c7438e0b152e01843e840558902132c706404d9bca00042e38e12808b000470785c91c1100062e18de501660004022802503ed01160008ed11bc900060598001004a376a000c0b31bca170c2e085b31be202a400b8d2700021e048338c3304e61f9c2e485c71c2a387402a90f28003170c00b8d270b6601146df85c100021e0c8338c3304e61f9c0268dd318da3874679805585aa1b6470f404d837e16d401c8b2502920a3c09c857901620632000c7330072170c00b8d2704ae01146df80010b82202402a804d1ba6284423d81ed0225013608d81d90e6600e42d981ed143a04ec026812704e606fc67986070b920e5470a41ed8fa611ec2358e19099607b2089cc151c3901562da80390b86005c6938b25008a36fc00081bb037a0154139813b0292049c6e940b3816637942e1811303ef172c6fe4113816637942e1811303db172470a4113822602cc05482570b86458c5dd8daf03da170c2398e170e0e015c13541ed816637942e1802f1ba6135c08dc5c71c3902ce05985c11bcd02ce0898de50b6a170c01c8257201a02cc0e081cf0392046c619877b0f021de43978d3723fa11ec24081fb03da38846e18d2b03762c9402b80550e0e05246eb802f177636ca0f6c5c703da37042658dc883db00e40de85b503fe34a40f681bb164a37540fb802f042636c20ffc0390376132c266832d1a5e0a648948a7083f737fc70084cb150d046e6f2811301660704806825704e606f408d8d37090207ea08dd00d1bca044c05981c9038209cc0de8dff0f96046c1408e0509962a5c700411ba01a379408980b3039207040de85c71c0a373c26b8dfe816702cc23d81fe81673794089900d0166095c0d4875d0fd21d7c08d9235007216cc23c839706e2378426583950b8e14143dc87a5007216dc5d0805707b60f34713411b9bca044c80680b30756095c0d4875f0b5209cc2e081ff0902046c0fd41ff9bca044c80680b304ae06a43ae87e92469046e01c84870902370c7108d2b03fe28446eb40b38b82095c2d481a90ebe1e942d6881508f607ec53b82051bc211ec01c85b308f209cc2db81bd037e132c26682310b8e37246ec811b0fce2e8450e8057009a1c1c1ca802f016636d208dc47b03ca390489480ed160a046a102c5c104ae16a40d481fb0ebe09cc7108dc30b8e38b426b8dd703fe34ac629805704d6018c71241ff837e06f401c85b70fce2e8450e8057009a1c1c1ca802f016636ca0fdc1fb04fa0a046ff8e01099638120fdc1fb1c4238046eb827f09ae38b20fdc1fb099a133c6ff827f1c4507ee6e78dd504fe132c3b141139bca17246f28df11be617040898ded1bee00e42db8ba100ae171c6fc84cb09ae37d46e684812089044e2da8de51be237cc2e08df7007208140ff8df509022a5c84887cb20b616b4089870b00ae2c92089cdf31be217046fb8de503fe37d4240880703f62eec2eb8da90c7a00bc08942059be617046fb91ab03fe37d20fdc5cb1bda07ec0ff85c91be507fe2658f2483f70eac2e08df71bea16b482d85c91be607ec0028027177636a20fdcbbb00be36a20fac48103e907de0dd81bd23920152089cdf106de170401c824d1be6097c6908dcd0292133408b811309e62c0a054c5c10b86386a02ac055009e02a4119883483eb11b43e58ba7178107b625e8a3083cf010485441e18db2423c25d8b0d0cdd07560ea83e70fc21e64863911903c219d41a082ad0d7218fa0f0c63d0c760bcc35c41d58dda1bbc31d41d38072019c62141cb8af2207a0e2c4f90555022e04590e0836f159c0bf41a58b82194c2ff847b1771068637a817a833f05345978aec82db03840b6419d94a248820cac42d017904ce0108132826f04dc0ca8b190c722c7a0cac6370c6a2c6a09bcb13162218cc5874133890a096c63881330f96070439491bd0f25)) (q (ReplayFast.packedGroup 6 0xed41bf845118bd025e268823a811b08746778355161101ee2828c6e8047100c1de87f6803f189c57f400f898202f2000c429001e1304269839509ae032c22f80bd07fa2cac04b80b3001e135c0cb84290982134c1ca80cb08be02f41fe83dd0a9a2cac04b83c710522e94000801f004636da000c1970852003c26084d3072a135c065845f017a0ff41ee854d1656025c1e388290a96141430f8ba504d600241cb800106d611a403d808d1d62120c4098f52811b170432a85ff02e2080203dc429001e1304269839509ae032c22f80bd07fa0f742a58b2b0c3e2e94384807b155203cc100407b832e10a400784c109a60e5426b80cb08be02f41fe83dd0a9a2cac04b83c7105209b2007cba5085201ec00783dd072a13d4046808f09a202ca046c42907f20f72007c50500f60004233800f0852200c02b808d0e823e1c23787cf209e202c039807881873c2c0178e4a811b0004233800f0ada14a42d0859f08520e541e3800f0002119c2b685290a8e10a440183d920dd01f608c8baf022901ee03e800f08520004233880300ae10ac03d910b08de1f540618e3f1c8a369c03a808c818700bc0188dcb1e0a01d4783407b885214141ee8429001e00042338803072a0f9403e83970856015c64d837500f602340618f12811b00bc01a8e4680f702340178e4500f6369a046cf0500f6372a03ec00f085200042338803004a007c5254001801e10a4215808d00fa00041f1806701d604140818fa4820b10a400083e3072a0f741cb83e500ce023403e80eb06ea378c03d8f4e820739447b8840f1ec1000603e826b00ce003c2b685290a96153421483d90856040c7a780010bee191c2ff400184de00040828ab90bd21832082c5fd18b60412081c00f04d601f42b6852908520e54033854b0a9a0f642158353106a040c2ff800104de3d3c082c1f90a3e1cfa081c08d00fa09ac03380eb001e10a402b800908560dac0f981030b7e17a43068609150a2e2c0824103801e09ac046807d03e6040c03380eb0852015c215862f0cce19a43078a85020b2ddc7a74103801e09ac03e856d0a52152c2a38429072a13d41ec806700120dac2e085f70bfe187c100817101e503ae01281228197003c214860d0c12032c4a140c58dce085c30740c38b963c1a046c0c50186023404b84cd1e15030e00784290186031421483fd1476130408d40c5885601f406283f91cea00bc214913d1c3203ac0478263040605347e740eb89ea3a1a062c07d001e10a4061c3dd0ada063c2a380971efd01f60078429072a13d426584c5011e0f7428b807d0179023e1fe83f3017902362148395098a11c404783dc80fb117c4fd40739f0e0b547b5401b85aa0242007c17500fa170c03e85b308520e5427a826b072e2e940cb800f0856179c00085230a420f64082851b01c605bc05e81850876117c1dd83ff1d161834304907503e62ae41018d11045e2aac1728351060605640f2808d0036030c0c885b1018a12545518073149d031657687590e361e8c0138d048187061400d80c3092a0bac0d585db0eb5030e0618073018a16c455740c394ba29b452380c314dd0316039803d14f1023604680c50b620bac24a8a95007a29a2062cb4f158a2d4459f80c3862a04aa046caf715c6293424a85af01861e8a03ec429072a13d41358057072e2e940cb800f008210ac1b590a90e061bfc83a807d07ba0f9422c80eb07fa0fe40b7811b017a0f1c5f282630aee187c2f585ef04061aac165832705b20d4417d810323ca0704062808d1ea6041c0fc8e111b8e2ecc70d410782160424774408d9c56296c04681f90211031609b80c514b607e471685c71c5103160629181090a12040fc8dbe818b4424235407d88520e5427a8521146d003e21480c508560e541ee851b0a4213d405e845f0c121b84306800f0d3617f403e8a64818b003c2148ba5072a07a427a845901d603141fe80bc818b16545f282630aee273c30f85eb0d560afc2c4400f885203141a3835306a2041c08b811909f20bfc186816b001e0e540f484590a061aaa08dc39509a61e6a007c42909f210ac1ee8521072a02f422f83bb07fe183430490972136085c350800f0379041e21484f3072a03ac14383dd1656151c1da810681d70e541bd80ea818b0314214839502362ca41bd8b2a8237031421484f301d60a1c1ee8547020f05d425640eb872a13cc0f4808f0a9e13142bb8b2d095903162148117023213e416e8173160a155c1ee40a980b641640cf407583f2016c3b0870d2375012e16a851117e2197454c400f801e02a4025406185660512007c0610426003c0dc854708e21e3409c84f319ae2692025c6070372003c1098571018a01d42808395009501d610981b9001e01d2062c213001e06e406280748153018430182130ae2003c30381b9097a0354054813d0272335c2da81a30a0233d42328011069e01aa062c2310292079203ac78d027101861098571001e06e40d185bf15360db4025c78d220204e2022c11902d6149a007c1a3001e00e402a80450d4216fa022c0a900aa1a2c0738039001e001c08e8231066a026c17286070372068c1f1806109ca084c3018b330b7e1a8c34c84f30d2e011464b8075009603ac0628b5516b62d5c59a8ac716b22d7429982a70ac6054c40786131a0d03ae03a8b9117262b445a08b75172e) (ReplayFast.packedGroup 6 0x9bc015806d04fa023c2ba8439017a12e4070408f8346264414d85750056025c21c406d808209bc0a98957040e38fa00dc053006200ac2cc85a700da03dc17080c9003500fe028804104de003400481531a9e438c4d8803f10a9006e018805308ae114c0288455025601040d181b5069a01246a78d871a72006c6d2406d80a6115430540318062014c2be812d031100c60188053005610b420f80c48063014c020826f00560034004813700da00c447189bd12ae064c2b1831f011e393c72c8181186e142488a8575013a037c08f8e4d0876115c22a89b10f2e21544e083a307420eca047c06d008209bc018805301ca059a018c053008201b407f80df08a6114408684670b6e0e0c039809f026e04ec09582d50a1a0b440478e5918fa00944b088db12b600c429a851304fa1cc2086c0410b6e0e0c039809f0256147c16a850d011e3964012895912b600c46658371212103fe029804101fe04f2047c2d5040e3962036c053008201b404e808e81ff174404fc12b0082068c396409d8862108406f406d80a61814020813704de16dc4de89c1013a027c1f28535088e039442a88050ffe1f0c1f7806d1125027e020826f013e014a077ca29028d0276020826f00a6003400488e3013a027e4da8451013d0276020826f00a6039404e885481cb115c04fc57501bd0276020826f00a618144e08137137a14d42b1802b09f20b8408f89b10c920e6c1d48f8c8123010401580090b3214a48b74053813e0104029808f820a04ac0d182d51175014e029808f098a134c048405381ca00ac020808f013e027409580ef09f203fc05e82d51cb23e7420a8105072a13341dd8053209a055a077c12b013e0104047814701ca0b540708e591f3a105408284d70b9e3ec2072c02b0082023c295809f013a04ac0d18a0101ca051c801851f05a20b3416a80e1194239647ce8ca5023a081c018850b0a0e25740a6913311d605fc3a68753211220f40b186d51186282c810833512f6085c1278219068903960158041011e14ac500809f025616ec00681a308f203947ab8e591ed2081c4ae904d01de18245e78fab0392246a077c09d0082023c07f809f1716250c0b584cf02a50396020800d00121a4c3488a0b140e2e2c859849f048625ea047c009011d037e01580c589f202f204fc009013e023e1f183df013a023c304845b0389023e2b884f9011d027e0a7800d00120104137816f11c626e404e802b09f203142bb80bd013e255c053802b09f202f42db81a30c1a193c22d845f121e15742738383072a26c41bc8d38813f15dc006800911c626e4020904d0c06250c19a89c10cc203942c089c3013e2152062c09d09f2010413789bd13720034004816f11c6159c01585bb034627243078323150a4134062899101a620dc41e90890ea605c4048815508f203bc1b1810f021a1b344b788b70de6037a069c04104de26f409585bb001a068c36a908d0d1a195c13f8659138a3d7c4e180d308f105c608e8323036d027e487809f09ce177c1d9416f997604b404e40ff825a32ea04ec09d01ee03fc307413f808200ac2b9852a81ff00340d180430ab503de020800d20922e2c09c40c583462a1482683c30c110276062804104de003400480ff013a438c020826f137200340048cbb11c604fc07b80410f5504fe0068009008209bc65d88e302b203de4c881210256068c787813f1c7e10542658f0c813b03fc65d80c501ee054c04e815902d700342dd850508f213cc09580410056068c16a8f9d1cb23da413e899b11be0f2c20a809f132e0414429845d0f7d05660d1819c813b054c65d812b0082068c16a8f9d1cb23da413e8207013a257414d84cb082a04120a9c12b00820b5478c40f781fe32ec06280f71c7e053c50088f3013e219c0a980a712c1054e0a98abb01c9054e82681a3150a04ac020826f046a0f0c10b8365221a0d8c134414f808200ac56e40f7818a01040158add197601040d1889b11e604844d08a51171603da07fc0c501230384020826f0a5a26f40a3812b01fe3c640488e5881ff03fc728801b1e2103fe2888f0f0122393a070c147025601042db82d50a1a3c6472c80ff004a005c01080731ada3ad40708122828f0104296812b04de068c7af872d137903de910860e818b0104004880300120f8c1ef851d018a023a07ac1a303c635246a38b6f1a89031600483df0056003406284910802273a062c00907be16ec2db80c5091e13dc328864b060e099c2f588ce818b09b400483e30a3a12f407a84f50082068c23884bb01ee070c8c3834706a6031207bc1a305360e540208105025616344cd838b132503d600483e302560104137800d0346438c07a826d12de11c425d89bb053603dc2c6899081eb169c095804104de16ec00685b70346123c08a89bb09ee0a6c32589910baa163407a88b6828b16ec0068009072104f62188104826f0104015856f0a5504ae73c81a31eb1049e01585b721ae0e1c27a879a8247174408240fd84da0104137810501fa25ba00fc1a3003d046e20987648233018c0f841158c56297c28e847882170f7420f819480fb126c1c083b900f904261f6838080fb12e424d80e9098a13341c08387076a16cc59380bd0a9a01f2033c06704a1041e0208aa4820b3db416a8f92820703a403e40f38b8a189c395855519dd03ae1dc83848197))) (q (q (ReplayFast.packedGroup 6 0x238c05c85670636038c4d88a6b101a44540c0403d808209bc00d802d0c0e1b8c01580090fbe036426b8529100603bc4de402d808209bc01d89910036195c00785bb001a00244e4866d0dd600b418e805912ae083410a809b05ca00f405581cb016a215487189b90c121b5c2ac890f0f0e0a9441f822915b500f6020826f139200b44ab803b0b76006c33684f713220c7432b800f013204ac015800d0012238c06780dd0ad202bc05e908d1372131c41e88030ea6051c13e89808077006c32b800f013204ac020826f001a068c004803d067a0d0c01d89c317162ea44e488e3005a15a44ab908d042a20e441e90c70ea6035c08e82950fd60ae415a890f21c625bc026825915c900f6020826f007a2e2c4e4403d8036195c007809902560104137800d03460024375802d12ae085401d89c31752238c0c985690646423441c883d1066431c3a980d7023a0a5414f82b9056a1e44871896f04a62b9201dc665003500b6367801b0cae003c020826f0056080c19085910c1e10bc21b8137017a26f42b0908d1072431c27b804104de003c2178137137a00ac21b80bd086a006c32b800d0b6e00244e1811f09f20fd425d89b121c6401c872839d14a5006e020826f005a006c5d4899080370104137802d15ae272400d860f001e10bc09b89bd0ac2255c0568855043e06640158cd30b2202f427283210c161bac09581a3007609fc13a81af211a243c41c883f0ab208fc8638adb138619cc12981dd057a25ba01dc04104de00b456b89c90036183c007842f026e26f42b08957015a215410f859119a60264015815b0cb2162c4e1401b805a0ccc00d811d0af2062a00dc04104de00b400780b5137202ac42a844301320034004801b0d2a1bec34790e300b2243c4e1822909c5006e020826f005a003c05a80ab005600244c8803b048200f405e804104de00b456b89c9063a0034004812d0036438a01ec04104de00b456b89c9001e02d44dc80ab10aa110c0cc85650c121bac04c800908be116c4d883df136a04fc4de841909de04b4445403b8af200b6020826f005a272402a804104de00b44e4800d0012238c007812b0056068c4ab80bf016e152421784370c02031c09b8d1b0dce270427289bd13220d241a582210ac612bc018c04104de26444ab831f001e0264095800d0012060c3a7875115621dd41048275035e243c02390b514ce438a016c00d0012010413788e3001e02640d186cf0ad20c8c01d803113220a6c08e80d70ea21d4c3ba883d0daa00b44ab80bf0a92182c2178137137a1a344e285ed126e086c104802b001e10dc05e804104de10bc09b89bd086a12f4514402d801a0024020826f11c6003c04c81a3007600c44c8829b023a035c3a78ab10ea60c8c3758193065a083414b86cb025e0d4402c82b5121e438c4e1896f09e20184016807f007a24dc45b901d10a900c60068009008209bc47183230ad21b3c0078099025600ac140865901ae270c3a984f700b220f401880cf01ba02bc05e856d07c6034a01dc00d0012010413788e3064615a40078099211a20f43a98180806300ac00480bf0a92059200dc11d0256010413781a309ca130426184f309ee13d409389c31362196400d8f911f0a0a941cf839d0b71006e0a18ffd073e4002007c031008209bc004800d0086438c0078cbb11c601244c8812100a600ac08f89b10aea006c2dd81a3083e02f427b803f12ae41343038417007619b41418d52807f010413780430056014c2ba801b083e02f427989bb09ee16dc08f8a8b001209ac018800d21c6003c65d88e30092264409089b10256068c01f84df0aa2051413f80771e460dc44da403f938616ec32b866d0c022704110803e809300c4020826f0012003402190e300a600ac08f89b109de003c65d88e30aea006c0d18b8b02b20a6c33289c912ae195c4e183210ad20acc20f908d017a20e427990c7137619cc30a863113ea440c4b7404380360104004809f0ba209ac082403f8896177437c400f8036014c0158575007e1074007403f8062014c2ba802b00da06c408f801b034600fc22b845501220d342678bbd009100fe03680530aea00c40068065027206341a583490056047c01f80f7008216dc54580bd083612f427984f70c1614a4021406d80a615d4018800d00ca04e40c6834b06921d5a032c0530056047c00d803100ca169c22b8455083a024402884cf00da0adc86a834b0d9501b602881a3069a44dc024c0490cf5019602985750056047c01f803101ee16ec00685b7017a12f426084c309e613dc305806506b20ad415b81170ca245fc02786de80cb006c00480530aea00ac020852907c202f427b84f30b6e047c545826f0b7600340d18297068e0d2c021808b18c20254133865102ee03f2021c01b00120f84018802b001a068c02881db069a1e7c2f59135139e02ec0e180f4807f006c0188053005600340d1904d083e010c216818d017a019409c401b8062014c00d806d00e2014c018806d08a6115c028801b0346290c1a6803f03463572038c00d0346010c5328140807f014c00d806d0842114c22b8031025601041378159007e09f4091899080db006c0298605209a00c4015811f0aea02f427b8417036a29541a680708037014c015801b011e051c0368575001e10e2047c053005615d4579843880db006c029812b0082) (ReplayFast.packedGroup 6 0x1ddc2d4824d04ae002c7c79233022502ce006803f014e003c020838d0102018c3148025052629cc5bb81f303f237848bc910501da1b6433684f909aa0d3c5468688810318a401284670082135c7548a9b00c6020440c8f1517763954017910b0a0a04d2040c02501023dd2053c03f001e119c00680411e96135c059852d20063d1c7ab836904de018c88b8bbb1c8a32ec569802d1ea612041248d090eda029c08c40b386d2003c314800d229600fc0168f4708ce12fc36c82e302be14141658e3b20e20d4480b400f8f62380c73d800f0165021e01380170145014e12b80170149003e01f8053001a0104012838d01623ddc7d882d5010e1444051859b049a09546f48eb30136395c013802f1ad63c5c1458149213a003c57040b19cba171c0258f72812b00a48854053807e003475480530f1220645e240539f5a20647bb403f807e014c7bf800d1f3e010404a85c91f1502560318f4f004a0da40588fa51ee2025404340b5897e13441a78abc81630da47a7804d1f42135c7b88f1104ae458c383802f015f2eec728409584ae00b47d0405380a63e0404a803e811300a40514053807e02242678041007a014c3158795004a0db404e85c91f563c4c8508fa680a7133c029803900d1014e01280410c560db426581051e1a3db4031809d1f1e095c83387810ef21c1c834802f0ed607e402940a380c615ac5e48c28811300fc0448f81012b132c2e48f7a8113010400684cf007a00941b6802d011217247898fa71ee600dc0318257039902261b6914b0072132c0128f6d1e1a48cc031825722c61ee4383802f03c2014c20983eb079d011e01b80331c7d00f67a884cb007900fe01f908b1f4500fe04480471f52028c00680411f623e147aa8f77010e095c12a8fad1d66189c2e0849d06c600fc39540478162022c00680892192171c0208f731f56021c12b82551f4e47bc7e98eaf093a13140234089801a01040448f551f0a3ea47bb862d06da01347d6809104ae028c01c802506da13348b18f17004a018c832870707d600bc6f480951cad028e2e48f90811302c4044808b8b9a39b2044c00d00820db402684cd219200940318bbb0b8e3e9c7898e531cce3dca043c02505aa021c13982450ef21df4834904f03522cbc0c34087837a06fc0e0820305be1da40c34059850200bc5fb403f8a9643e201ac02917ed007e1b6801e801b2cc40068f45007e00d402c8f691ec62a0c2e18f6500da35747b18f5905aa068201ac041001a00fc7b48f4516623d6c0128035010e02247b285c91eba018c40b408980aa2a0a043ca8309963d8201fcb31007e020e3148060807f00fc0068f45006a2cc40208f5b150600941b4802d1eca18a40488063010307d428284bf05c500fe0068f61001a00d459884cb150500d67b1800d9662010404483670106119c2e5808b1ea200342968fab006a077c057403580da0ee401c83950022104c02b8764801b119c1b3806503ce3e9c26b8f13006a3dcc0438257096a00fc3bd8d670e5e12fc051815f1872003404040af84de3d446b38fab1ee6071c28882d515d102260448083015e05f402085d90b963eac7d38e311ee502be5988055011502b612b848120f102260be8b31010617640208089011502ae54b8fa6811318a41b48091005a00942e58c911f4e018c04484d71e250226240868b0cae00d491881f50e0a0fa4282850b0fd20b8c27281d4801300240444069801201a204fc009042102760048afe81370024780409980121eb204bc0090dfd0256004905481270024590401180120042048c0090b7d023e54b8f8e81073a14041808b8b9617447c6408389962cc203fcd6d1f5e04cc75a4077893603aa038c063221501be6b5806d877216941ca406580121c52030c0090be5013e004804e80a7002472690551bc1013e72490551bb9013600489dc808301342e180091e9a3dbc0298f9904ae3e5c2e48f8909422eec727804100de01341b3846702da42a46b18f9d002e073c01385a904e6013a029c00900de014c026405d85aa017c0d340598012014e1b3917480a30b5402e404d9e9a01bc7be8053038201347cc804100a23dba026c04d00ab00242e0862306d216fa029c0531f320104250802523561d7c3c091711edd014e0268009008212841c683691d5206ec0de8f9d040609cc7b782d515b2015c00840518902095c37e404f894206fc101805f19c90106020804da3ea3e22024c39f0125011e313872b08f203e47eb40438996131425c85c5093203cc06580bc80833e547cb84cb0a1d00fe00b81c704fa16a201ec5c91e9500ee05e82e1203100c60048a58805b00248ba402b95420142005c4550015006e2ab808302e5003e06d81d7009d003619282b70529002600485cb00190026004812b00820b547d5400d813e0026007804104de00ac004801b005a1b8c01e8591017a00344e08601017e130c3ef400d808209bc00d85bb007600ac01686e3001e00f42c880bd09e626ec272899112ae0c6432b8099025600340048611044218342178137137a11e40a3827d035e243c01f8855015a08f44718563030600c43a78059057a431c4e1861512dd00fe007803d003600ac01686e30b2202f437280090182130c83e403d808209bc01686071372180c4e0801b0dc600ec4c88657001e0264015800d001219844e182a7007a)) (q (ReplayFast.packedGroup 6 0xc003801f006e00040188067005e3e2a01cc38d0061001e0038001006e3e4c3cf8505020a3e3c02f8257053a00ec01881f30d6200e43a3403b9046419a01bc00700023e4c00a8de0806b03a459240078002001c7b6402188da129c282810a801f00047a5400d80be014a003c003000239340008021000e0dac01c914b1d11001e1b580210072001c3128090800f0084000800d06d600e48a58007001e017c01c8097006a0094814400f871a003a01ac36b0072452c04b902913c240fc820903d1d1a016440481eb0cb500be1c68f7a801b00040064021800200847a5400b820e148c00580d480430dac02680010062003602f8de100423e3a003c039000e0d741fd800d07c100ae2e685c9204d00a60018029042633fc217836119a604c200dc2d5003500762e480a91c1d005600e801480532c5c001401b80b6006a004c29314e646c454480092209009e255906e804307e400e8b811489006e0fc81ee802b016c00a40018002000a00ac1f916ee09cc89c4013804e0172005c48d001500461e48002801f04a4815400d81e23ce2005c37d0926042a004c0ed03c9000e00180410012003c031800b001a00442d182d50a22450c3b287cf0826413c40580788023006c3158060801b0e3c005c04100c6003c009800b0012000c1b3800d097e00540148035005613445dd90c5017a008403683b9007217141ca8011082601ac3b2840b021201fa010cd6d1a661444017910b003a008468f8d3d0b860eda015c02d005500d60318f19177638fc01a80371a9d00d616a8086805300fc01485c300da00d4015c0630056314c7d78fab0ebe05ea01ac4cb1ac900a62658f10802b12fc0318f791e1200a428884d11776431405e8e49005e442c00e8021002e377475280151abd00a62658f70802b102c1f68bc28027002c0048003001a010478280631e8e003c7ab803d1e9e400c01a8f4b002600dc6ad401380c600d47a5836f0052442c00980151bb63a8426890c518f20eda01acbf1084609cc67f8e44801f000c041800880170024001800d008229cc267820309ae002c007801b006a14940c3876f0fa6450a01acf93020a1f740c3876f0eda1f4c12491071f1e11ec2e280fa8037475c7c5400f89ae0e3a005c36700ca027a004c003001a0104004800b00363d547bb8fb11e2e003c23384df00c600ac01b8d6a80570b5400b8088801f003c7bb8f171f620b54031803f1f5a419c3c085c318a601ba00dc0090082006c01d80090016006c02080030056119c01a83b918ea13cc1c2402b88ce3d1c7ab91172006397c782401b81160024020800b00c6000c5e2908b0972006c02183b900560e5422b8b2301d5010e2e38f131f563abc0288d668037003400d8002807f1714021806d1aca005c01f401b86ce03a403e807709360044720801b020500fe7d28f110a3e02246b2400b8016003c005808a807717347b6804b1f25002e00680410012000c01d8f551eee3ec416a800b1f5a170c0368d6b03423ea2005cfb105aa018c7aa811d0b8a010c0368fa31ad6144400b80711f52009c00581cf1cae11dc12a81f917d6024c6f4403b807600240588040807700240208003001a00ec266862f00c100ee2e2804300da3d3c7d2851f1ee2359400b80a3004e02ba01bc3b902360e5201ac0630b8e3eac6b38f130a22005c04a40098012022c00740098006003402080091eee018c7aa85c31d5201b47d68d6b04ae3ea4005cf5502c22eec72b4009801a000c02085c31d5201b400490c900c61e242e38f731e26359c12b8281002e00d2004c0030b8601b40068ea900160104864800900c61e242e38eaf1ace2eec24280211ca6009c635400980060034073800914720ed45dd806b09a60eda007ca611f21002e3d8800f0006002c7c5400f80060034020800f0b860184754806d0c5a3e846b28f7104ae005c0318bbb014a3942007cf4f001718b403040038016000c8d48f7a800700fc0058f6b0082003c233800d006e14b48038f8704de01cc26b8f0b06d2018c7a48c87008a392c65d80c315a6442c0bc801d002e3b14268802d1bbe35847c184bf0076095c124834f02d2000c83c87b7171e2adc23f810107a5011626b8f0b00c63d2410784d103162b4c03a910b003a005c7628ddf1ac202d4068815103f900de00786290016003426b803f0082018c2338a9b007212fc5dd84d105c6057c06185051c760bec8858717008a3b12005c041008e00fc027800b001e003401b85c91f56108c729403799fe45e40318273004a1e5402a80372339015638385c90f0243347d54047809e002c007803f001a18a4012838d0082015403186d90102011c1498a73220a03b46794047808e1c1483b85c90155020636c80f90e2e2cb202ac38908ce083c36c8cff22f2084c5c6860f0c1610dc3bb86c513a2136c293404fa236002e006803f001e002c05384670a5a010402787dd04de3db408289bf015a00b47c7404f808200941c6846709ae013c40c80551f5e3c543ec806305aa442c2cd802f1bce026c72a4075824a2fc2027c369004a0e347bc8f090a22018c885802f009e01d43dd8fb88017003401f8467014e003c02080811eda018c314802501663c340058e4d005e2e1c38387d50f4e1d7c3c0808f227e052c35e824d1ce63a540d2400b8db2083c67f8213171a09cc259860f0382) (q (ReplayFast.packedGroup 4 0x3e82006c03300121c2c3ea811100060fe4837847b0041002e0028007001229d43c0875f22e200cc3858023227e09540058afd1b86005401b400b8faa000c1c4827104c20fe4895847b08da141408584a523b1002602b8251000500160028795000d00160028017231a001a002c0072262000c00480050c4e0dac04e40058012001c005805f0066332c38280050f4e418c834917100be119c6b4801900920f9423d8ae71f5e0b5400a85cd22b2379c7d680a1189e0452005c05f00660014834800d00163e0c0bd8f80801700cc02f800520d2002c00d801302f63eaa00dc701209e3ebc00d80671bcd00366b08d6904ae47e40338d1e801718b4066800a8013001c8eb8007001a00bc019805f0e02413c66587a706d646a41cf838d003217342d683e5006a00ec0168009009a00c47d8801b1bd100b60168f168077066c03d8084806b00cc01880a91bcd00be019805f000a41a4382906306d645c46b4804d005e00546b6400d800e00d401d800d095617141fc8386801b00f40068fa0807b00cc66587d507f241bc23d846a8077001c01c85c506d6001c60d825501321734759403982ba306a01bc0651df900d61b5803300be1c14002906320d245c46b485c5013217346b5402f9ac2359401c8d1e801f0db401a4007801e00047b680011c9a) (ReplayFast.packedGroup 3 0x8005000617449064005a43e000e01480072236000c0028007001200948d4400980ce001c8e180058012000c002800b000e00ac00681d300d10016001800b000e0014167838d00620032002c007001600148d7400b8006001c008801f0072003c02b800a80230044003805f14ea1e043af836b22e217247d3804d1f3e0e340188de5002a3eaa008c00723520016003800523360014003800300ce0036019801c800b002400280070006023402f800b94ea1d7c3c091710b923e9a002c011000a00268988006800b00140338002800b001c002800b001229d43af878122e2003482183f9004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31974 : (runProg 6 (evenMask 217) (s31974,get4 s31974 0) p31974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h57 h66 h67 h77 h82 h85 h89 h107 h116 h117 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s31974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,Z7603,(R u1 Z3 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4630,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u118 Z1960 118),Z5977,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 Z2821 119),Z6964,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z281,Z4068,Z281,Z281⟩,⟨Z1376,Z4945,Z1376,Z1376⟩,⟨Z2144,(R (R (R Z6307 u13 13) u77 77) u89 89),Z2144,Z2144⟩,⟨(R Z3099 u116 116),Z7145,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z488,Z4254,Z488,Z488⟩,⟨(R u96 Z1549 96),Z5411,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),(R Z6606 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3321,(R Z7281 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z748 u13 13),Z4450,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R Z1760 u66 66),Z5704,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2456 48),(R Z6807 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3560,(R (R (R Z7447 u13 13) u77 77) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3871,(R (R Z7712 u89 89) u116 116),(R u1 Z43 1)⟩,⟨(R u32 Z1210 32),Z4704,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2009 119),(R Z6046 u82 82),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2876 119),Z7002,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z310,Z4114,Z310,Z310⟩,⟨(R u32 Z1414 32),Z5075,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2177,(R (R Z6345 u13 13) u77 77),Z2177,Z2177⟩,⟨Z3143,(R (R (R Z7188 u13 13) u77 77) u82 82),Z3143,Z3143⟩⟩,⟨⟨Z518,Z4294,Z518,Z518⟩,⟨(R u32 Z1581 32),Z5508,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R Z6717 u82 82),Z2335,Z2335⟩,⟨Z3393,(R (R Z7314 u82 82) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4494,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1826,Z5744,Z1826,Z1826⟩,⟨(R u112 Z2478 112),(R Z6871 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3635,(R (R Z7471 u13 13) u77 77),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z160,Z3974,Z7780,Z160⟩,⟨(R u96 Z1247 96),Z4769,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),(R Z6146 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2973,(R Z7062 u116 116),Z2973,Z2973⟩⟩,⟨⟨Z353,Z4156,Z353,Z353⟩,⟨(R u96 Z1452 96),Z5224,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u107 Z2224 107),Z6418,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3191,(R Z7208 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z587,Z4336,Z587,Z587⟩,⟨(R u32 Z1632 32),Z5600,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z6751,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,(R Z7385 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z989,Z4538,Z989,Z989⟩,⟨(R Z1865 u116 116),Z5788,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6908,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3675,(R (R Z7512 u82 82) u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4020,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1330,Z4855,Z1330,Z1330⟩,⟨(R u112 Z2074 112),Z6221,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u107 Z3031 107),(R (R Z7089 u82 82) u116 116),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z403,Z4210,Z403,Z403⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5342,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2240 107),Z6541,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u119 Z3252 119),Z7248,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z694 u13 13),Z4402,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1656 96),Z5634,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),(R (R Z6783 u13 13) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3496,(R (R Z7416 u13 13) u77 77),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4582,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1922 u117 117),Z5866,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2647,(R (R Z6937 u13 13) u77 77),Z2647,Z2647⟩,⟨Z3755,(R (R Z7540 u82 82) u116 116),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3849,Z7616,(R u65 Z29 65)⟩,⟨(R Z1173 u55 55),Z4644,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u118 Z1967 118),Z5996,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6983 u89 89),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z288,Z4076,Z288,Z288⟩,⟨Z1385,Z4968,Z1385,Z1385⟩,⟨Z2159,(R (R Z6314 u13 13) u77 77),Z2159,Z2159⟩,⟨(R Z3104 u116 116),(R Z7160 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z495,Z4264,Z495,Z495⟩,⟨(R u96 Z1559 96),Z5417,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2303,Z6628,Z2303,Z2303⟩,⟨Z3326,(R (R (R Z7296 u13 13) u77 77) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R Z772 u77 77),Z4462,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1765,Z5712,Z1765,Z1765⟩,⟨(R u48 Z2460 48),Z6815,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3572,(R (R Z7453 u13 13) u77 77),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,Z7734,(R u1 Z90 1)⟩,⟨(R u32 Z1218 32),Z4718,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2015 119),Z6068,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2930 113),(R Z7016 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z329,Z4128,Z329,Z329⟩,⟨(R u32 Z1424 32),Z5095,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2181,(R Z6350 u82 82),Z2181,Z2181⟩,⟨(R Z3153 u117 117),(R (R Z7193 u13 13) u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z4306,(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,⟨(R u96 Z1601 96),Z5539,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u77 77),Z6722,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3412,Z7330,Z3412,Z3412⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4506,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1832,Z5748,Z1832,Z1832⟩,⟨(R u112 Z2482 112),(R Z6887 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3644,(R (R (R Z7477 u13 13) u77 77) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z185,Z3988,Z185,Z185⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4781,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6168,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2991,(R (R (R Z7071 u13 13) u77 77) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z375,Z4164,Z375,Z375⟩,⟨Z1463,Z5240,Z1463,Z1463⟩,⟨(R u107 Z2228 107),(R Z6500 u89 89),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u118 Z3202 118),Z7217,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z593,Z4350,Z593,Z593⟩,⟨(R u96 Z1644 96),Z5610,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R Z6758 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3456,(R (R (R Z7401 u13 13) u77 77) u82 82),Z3456,Z3456⟩⟩,⟨⟨Z993,Z4550,Z993,Z993⟩,⟨Z1871,Z5816,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6915,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3684,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4869,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u43 43),(R (R Z6234 u13 13) u77 77),(R (R (R Z2105 u9 9) u33 33) u43 43),(R (R (R Z2105 u9 9) u33 33) u43 43)⟩,⟨(R u107 Z3041 107),(R Z7101 u116 116),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z441 65),Z4220,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1521 32),Z5368,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z6562,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,Z7254,Z3264,Z3264⟩⟩,⟨⟨Z715,Z4414,Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5645,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2411 48),(R (R Z6790 u13 13) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3517,(R (R Z7422 u13 13) u77 77),Z3517,Z3517⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4594,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1929,Z5870,Z1929,Z1929⟩,⟨(R u118 Z2773 118),(R (R Z6944 u13 13) u77 77),(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3760,(R Z7550 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3860,(R Z7688 u89 89),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u119 Z1192 119),Z4658,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1972,(R Z6008 u116 116),Z1972,Z1972⟩,⟨Z2840,(R Z6989 u89 89),Z2840,Z2840⟩⟩,⟨⟨(R Z295 u66 66),Z4084,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1404,Z5007,Z1404,Z1404⟩,⟨Z2166,(R (R (R Z6325 u13 13) u77 77) u116 116),Z2166,Z2166⟩,⟨Z3115,(R (R Z7173 u13 13) u77 77),Z3115,Z3115⟩⟩,⟨⟨Z504,Z4272,Z504,Z504⟩,⟨Z1572,Z5440,Z1572,Z1572⟩,⟨Z2312,Z6652,Z2312,Z2312⟩,⟨Z3333,(R (R Z7300 u13 13) u77 77),Z3333,Z3333⟩⟩,⟨⟨Z777,Z4470,Z777,Z777⟩,⟨(R (R Z1787 u33 33) u43 43),Z5725,(R (R Z1787 u33 33) u43 43),(R (R Z1787 u33 33) u43 43)⟩,⟨(R u48 Z2465 48),(R Z6830 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3614,(R (R Z7459 u13 13) u77 77),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,Z7745,(R u1 Z100 1)⟩,⟨(R u96 Z1232 96),Z4730,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2020 119),Z6106,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2946,(R (R Z7038 u13 13) u77 77),Z2946,Z2946⟩⟩,⟨⟨Z340,Z4138,Z340,Z340⟩,⟨(R u32 Z1431 32),Z5126,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2185,(R Z6366 u82 82),Z2185,Z2185⟩,⟨Z3158,(R (R Z7199 u13 13) u77 77),Z3158,Z3158⟩⟩,⟨⟨Z550,Z4318,Z550,Z550⟩,⟨(R u96 Z1605 96),Z5583,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z6732,Z2348,Z2348⟩,⟨Z3427,Z7353,Z3427,Z3427⟩⟩,⟨⟨(R u51 Z943 51),Z4514,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1843,Z5752,Z1843,Z1843⟩,⟨(R u112 Z2487 112),Z6892,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3660,(R (R Z7488 u13 13) u77 77),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4000,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1312,Z4802,Z1312,Z1312⟩,⟨(R u112 Z2058 112),Z6183,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2996,(R (R Z7075 u13 13) u77 77),Z2996,Z2996⟩⟩,⟨⟨Z380,Z4178,Z380,Z380⟩,⟨(R u21 Z1477 21),Z5260,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u107 Z2232 107),(R (R Z6512 u89 89) u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3233 u55 55),Z7225,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z605,Z4362,Z605,Z605⟩,⟨(R u96 Z1648 96),Z5622,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R Z6765 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3464,(R (R (R (R Z7405 u13 13) u77 77) u82 82) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z1008,Z4560,Z1008,Z1008⟩,⟨(R (R Z1896 u33 33) u53 53),Z5835,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6921 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3703,(R (R Z7525 u82 82) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z261,Z4046,Z261,Z261⟩,⟨(R Z1359 u82 82),Z4900,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u107 Z2110 107),Z6260,(R u107 Z2110 107),(R u107 Z2110 107)⟩,⟨Z3054,(R Z7125 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z470,Z4228,Z470,Z470⟩,⟨(R u32 Z1531 32),Z5372,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),(R Z6578 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7258,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z720 u77 77),Z4428,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1723,Z5650,Z1723,Z1723⟩,⟨(R u112 Z2430 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3525,(R (R (R Z7437 u13 13) u77 77) u89 89),Z3525,Z3525⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4606,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1951,Z5942,Z1951,Z1951⟩,⟨(R u118 Z2778 118),(R Z6949 u82 82),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3764,(R Z7579 u89 89),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R (R Z7699 u89 89) u116 116),(R u1 Z39 1)⟩,⟨Z1201,Z4670,Z1201,Z1201⟩,⟨(R Z2001 u55 55),Z6035,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2865 u55 55),Z6994,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z300,Z4096,Z300,Z300⟩,⟨(R Z1409 u89 89),Z5053,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2170,(R (R Z6338 u13 13) u77 77),Z2170,Z2170⟩,⟨Z3132,(R Z7182 u116 116),Z3132,Z3132⟩⟩,⟨⟨(R Z510 u66 66),Z4280,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1577 32),Z5491,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,Z6708,Z2327,Z2327⟩,⟨Z3341,(R (R Z7306 u13 13) u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4480,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1819,Z5730,Z1819,Z1819⟩,⟨(R u112 Z2474 112),Z6839,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3618,(R (R Z7465 u13 13) u77 77),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R Z7770 u116 116),(R u1 Z104 1)⟩,⟨(R u96 Z1241 96),Z4751,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,(R (R Z6112 u13 13) u77 77),Z2025,Z2025⟩,⟨Z2965,(R Z7047 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z348 u67 67),Z4148,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1445 96),Z5164,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u107 Z2217 107),(R (R Z6378 u82 82) u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3182 u54 54),(R (R Z7204 u82 82) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z559 u67 67),Z4328,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1624,Z5595,Z1624,Z1624⟩,⟨(R u48 Z2352 48),(R Z6742 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,Z7363,Z3434,Z3434⟩⟩,⟨⟨Z967,Z4522,Z967,Z967⟩,⟨Z1848,Z5781,Z1848,Z1848⟩,⟨(R u113 Z2518 113),(R Z6903 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3668,(R Z7493 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4010,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1317,Z4848,Z1317,Z1317⟩,⟨(R u112 Z2067 112),Z6199,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3006,(R (R Z7081 u13 13) u77 77),Z3006,Z3006⟩⟩,⟨⟨Z389,Z4196,Z389,Z389⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5274,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2236 107),Z6533,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u119 Z3248 119),(R (R Z7242 u89 89) u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z617,Z4382,Z617,Z617⟩,⟨(R u96 Z1652 96),Z5628,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6777,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3489,(R (R (R Z7412 u13 13) u77 77) u89 89),Z3489,Z3489⟩⟩,⟨⟨Z1023,Z4572,Z1023,Z1023⟩,⟨Z1906,Z5850,Z1906,Z1906⟩,⟨(R u51 Z2637 51),Z6930,(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3710,(R Z7532 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z270,Z4060,Z270,Z270⟩,⟨Z1372,Z4914,Z1372,Z1372⟩,⟨Z2134,(R (R Z6297 u13 13) u77 77),Z2134,Z2134⟩,⟨Z3081,Z7138,Z3081,Z3081⟩⟩,⟨⟨Z478,Z4242,Z478,Z478⟩,⟨(R u32 Z1535 32),Z5385,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6596,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7272 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z742,Z4436,Z742,Z742⟩,⟨(R (R Z1737 u33 33) u50 50),Z5671,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R (R Z6800 u82 82) u116 116),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3553,(R (R (R Z7443 u13 13) u77 77) u89 89),Z3553,Z3553⟩⟩,⟨⟨(R u21 Z1101 21),Z4618,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u118 Z1956 118),Z5958,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6957 u82 82),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3828,(R Z7591 u116 116),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,Z7609,(R u1 Z4 1)⟩,⟨Z1148,Z4632,Z1148,Z1148⟩,⟨(R u118 Z1962 118),Z5978,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2822 119),(R Z6965 u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z282,Z4070,Z282,Z282⟩,⟨Z1380,Z4953,Z1380,Z1380⟩,⟨Z2145,(R (R (R Z6308 u13 13) u77 77) u89 89),Z2145,Z2145⟩,⟨(R Z3100 u116 116),(R Z7146 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z489,Z4256,Z489,Z489⟩,⟨(R u96 Z1556 96),Z5412,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),(R Z6608 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3322,Z7291,Z3322,Z3322⟩⟩,⟨⟨Z749,Z4452,Z749,Z749⟩,⟨(R Z1761 u66 66),Z5705,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2457 48),Z6808,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3561,(R (R Z7450 u13 13) u77 77),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3872,(R Z7715 u89 89),(R u1 Z44 1)⟩,⟨(R u32 Z1212 32),Z4706,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,(R Z6048 u82 82),Z2010,Z2010⟩,⟨(R u113 Z2921 113),Z7007,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z316,Z4118,Z316,Z316⟩,⟨(R u32 Z1418 32),Z5081,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2178,(R (R Z6346 u13 13) u77 77),Z2178,Z2178⟩,⟨Z3144,(R (R Z7189 u13 13) u77 77),Z3144,Z3144⟩⟩,⟨⟨Z520,Z4296,Z520,Z520⟩,⟨(R u32 Z1582 32),Z5534,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6718,Z2338,Z2338⟩,⟨Z3394,Z7322,Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4496,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,Z5745,Z1827,Z1827⟩,⟨(R u112 Z2479 112),(R Z6872 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3637,(R (R Z7472 u13 13) u77 77),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z161,Z3978,(R Z7797 u116 116),Z161⟩,⟨Z1255,Z4773,Z1255,Z1255⟩,⟨(R u48 Z2039 48),(R Z6148 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,Z7066,Z2984,Z2984⟩⟩,⟨⟨Z354,Z4158,Z354,Z354⟩,⟨(R u96 Z1456 96),Z5236,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u107 Z2225 107),Z6420,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u118 Z3192 118),(R (R Z7209 u82 82) u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z588,Z4338,Z588,Z588⟩,⟨(R u32 Z1636 32),Z5601,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),(R Z6753 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,(R Z7386 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z990,Z4542,Z990,Z990⟩,⟨Z1866,Z5801,Z1866,Z1866⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6910,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3677,(R (R Z7513 u82 82) u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4022,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1333,Z4857,Z1333,Z1333⟩,⟨(R u112 Z2076 112),Z6224,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3032,(R Z7093 u82 82),Z3032,Z3032⟩⟩,⟨⟨Z404,Z4212,Z404,Z404⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5343,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2241 107),(R Z6546 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u119 Z3254 119),Z7249,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z695 u13 13),Z4404,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1657 96),Z5635,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),(R (R Z6785 u13 13) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3500,(R (R (R Z7417 u13 13) u77 77) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z1040 u116 116),Z4584,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1923 u117 117),Z5867,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2648,(R (R Z6939 u13 13) u77 77),Z2648,Z2648⟩,⟨Z3756,(R Z7543 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,Z7617,(R u65 Z30 65)⟩,⟨(R u119 Z1181 119),Z4646,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1968,Z5998,Z1968,Z1968⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z6984 u89 89),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z289,Z4078,Z289,Z289⟩,⟨Z1394,Z4980,Z1394,Z1394⟩,⟨Z2162,(R (R Z6318 u13 13) u77 77),Z2162,Z2162⟩,⟨Z3105,(R Z7161 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z497,Z4266,Z497,Z497⟩,⟨(R u96 Z1560 96),Z5421,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2306,(R Z6630 u116 116),Z2306,Z2306⟩,⟨Z3327,(R (R Z7297 u13 13) u77 77),Z3327,Z3327⟩⟩,⟨⟨(R Z773 u77 77),Z4464,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u51 Z1771 51),Z5713,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2461 48),Z6816,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3579,(R (R Z7454 u13 13) u77 77),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R Z7735 u116 116),(R u1 Z91 1)⟩,⟨(R u32 Z1219 32),Z4720,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,(R Z6078 u116 116),Z2016,Z2016⟩,⟨(R u113 Z2933 113),Z7019,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,⟨(R u32 Z1425 32),Z5104,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2182,(R Z6351 u82 82),Z2182,Z2182⟩,⟨(R Z3155 u117 117),(R (R Z7194 u13 13) u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u107 Z542 107),Z4310,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u96 Z1602 96),Z5540,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u77 77),Z6724,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3418,Z7331,Z3418,Z3418⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4508,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1834,Z5749,Z1834,Z1834⟩,⟨(R u112 Z2483 112),Z6888,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3651,(R (R (R Z7478 u13 13) u77 77) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z186,Z3990,Z186,Z186⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4786,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),(R (R Z6174 u13 13) u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2993,(R (R Z7072 u13 13) u77 77),Z2993,Z2993⟩⟩,⟨⟨Z377,Z4170,Z377,Z377⟩,⟨Z1466,Z5242,Z1466,Z1466⟩,⟨(R u107 Z2229 107),(R Z6504 u89 89),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u118 Z3204 118),Z7220,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z594,Z4352,Z594,Z594⟩,⟨(R u96 Z1645 96),Z5613,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6761,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3460,(R (R (R Z7402 u13 13) u77 77) u82 82),Z3460,Z3460⟩⟩,⟨⟨Z999,Z4554,Z999,Z999⟩,⟨Z1873,Z5820,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z6917 u13 13) u77 77),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3697,(R Z7522 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4034,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R Z1356 u89 89),Z4875,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R Z6240 u82 82),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57)⟩,⟨(R u107 Z3044 107),(R Z7119 u89 89),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z447 65),Z4222,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1522 32),Z5369,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z6570,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7255,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z716,Z4422,Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5647,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2427 u43 43),(R (R Z6791 u13 13) u77 77),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3521,(R (R (R Z7434 u13 13) u77 77) u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4596,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1931,Z5871,Z1931,Z1931⟩,⟨(R u118 Z2774 118),(R (R Z6945 u13 13) u77 77),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3761,(R (R Z7555 u82 82) u116 116),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7690 u89 89),(R u1 Z36 1)⟩,⟨(R u119 Z1193 119),Z4662,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1977,Z6018,Z1977,Z1977⟩,⟨Z2859,(R Z6990 u89 89),Z2859,Z2859⟩⟩,⟨⟨(R Z296 u66 66),Z4086,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1406,Z5011,Z1406,Z1406⟩,⟨Z2167,(R (R (R Z6326 u13 13) u77 77) u116 116),Z2167,Z2167⟩,⟨Z3121,Z7175,Z3121,Z3121⟩⟩,⟨⟨(R Z506 u66 66),Z4274,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1573 32),Z5441,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2318 u13 13),(R Z6664 u116 116),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3335,(R (R (R Z7301 u13 13) u77 77) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4474,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u107 Z1796 107),Z5727,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u48 Z2471 48),(R (R Z6833 u89 89) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3615,(R (R Z7460 u13 13) u77 77),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R Z7748 u116 116),(R u1 Z101 1)⟩,⟨(R u96 Z1235 96),Z4732,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6108,Z2021,Z2021⟩,⟨Z2958,Z7040,Z2958,Z2958⟩⟩,⟨⟨Z342,Z4140,Z342,Z342⟩,⟨(R u32 Z1432 32),Z5137,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2186,(R Z6368 u82 82),Z2186,Z2186⟩,⟨Z3165,(R (R Z7200 u13 13) u77 77),Z3165,Z3165⟩⟩,⟨⟨(R u107 Z551 107),Z4320,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1606 96),Z5586,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),(R (R Z6733 u13 13) u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3428,Z7354,Z3428,Z3428⟩⟩,⟨⟨(R u51 Z945 51),Z4516,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1844,Z5760,Z1844,Z1844⟩,⟨(R u113 Z2508 113),Z6894,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3661,(R (R Z7490 u82 82) u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4002,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1314,Z4827,Z1314,Z1314⟩,⟨(R u112 Z2061 112),(R Z6192 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2997,(R (R (R Z7076 u13 13) u77 77) u116 116),Z2997,Z2997⟩⟩,⟨⟨Z382,Z4182,Z382,Z382⟩,⟨(R u21 Z1481 21),Z5263,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u107 Z2233 107),(R Z6524 u89 89),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3234,(R Z7238 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z606,Z4370,Z606,Z606⟩,⟨(R u96 Z1649 96),Z5624,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6766,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3465,(R (R (R Z7408 u13 13) u77 77) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z1010,Z4562,Z1010,Z1010⟩,⟨(R (R Z1897 u33 33) u53 53),Z5844,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 Z2633 51),Z6922,(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3704,(R Z7528 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z262,Z4050,Z262,Z262⟩,⟨Z1360,Z4903,Z1360,Z1360⟩,⟨(R u107 Z2113 107),Z6262,(R u107 Z2113 107),(R u107 Z2113 107)⟩,⟨Z3075,(R Z7126 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z471,Z4234,Z471,Z471⟩,⟨(R u32 Z1532 32),Z5379,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6580 u116 116),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7259 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z721 u77 77),Z4430,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5652,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z6796 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3531,(R (R (R (R Z7438 u13 13) u77 77) u89 89) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z1095,Z4610,Z1095,Z1095⟩,⟨(R u118 Z1953 118),Z5954,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2779 118),(R Z6950 u82 82),(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3823,(R (R Z7582 u89 89) u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3868,(R Z7702 u89 89),(R u1 Z40 1)⟩,⟨(R u32 Z1203 32),Z4694,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2002 u55 55),Z6036,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2866 u54 54),Z6998,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z305,Z4102,Z305,Z305⟩,⟨(R Z1410 u89 89),Z5056,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2171,(R (R Z6340 u13 13) u77 77),Z2171,Z2171⟩,⟨Z3134,Z7185,Z3134,Z3134⟩⟩,⟨⟨(R Z511 u66 66),Z4282,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1578 32),Z5492,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,Z6712,Z2329,Z2329⟩,⟨Z3352,(R Z7307 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4482,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1820,Z5735,Z1820,Z1820⟩,⟨(R u112 Z2475 112),(R Z6842 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3619,(R (R Z7466 u13 13) u77 77),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z7773,Z141⟩,⟨(R u96 Z1242 96),Z4757,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,(R Z6114 u82 82),Z2030,Z2030⟩,⟨(R (R Z2967 u50 50) u57 57),Z7050,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4150,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1446 96),Z5189,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u107 Z2218 107),(R (R Z6380 u82 82) u116 116),(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R Z3184 u54 54),(R Z7205 u82 82),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z565,Z4330,Z565,Z565⟩,⟨(R u32 Z1628 32),Z5596,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z6746,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3436,Z7370,Z3436,Z3436⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4526,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1851,Z5782,Z1851,Z1851⟩,⟨(R u113 Z2519 113),Z6904,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3670,(R Z7494 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4012,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1327,Z4850,Z1327,Z1327⟩,⟨(R u112 Z2070 112),Z6205,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z3008 51),(R Z7082 u82 82),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z391,Z4198,Z391,Z391⟩,⟨(R (R Z1514 u85 85) u89 89),Z5309,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u107 Z2237 107),Z6534,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3249,(R Z7245 u89 89),Z3249,Z3249⟩⟩,⟨⟨Z671,Z4386,Z671,Z671⟩,⟨(R u96 Z1653 96),Z5629,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2399,(R (R (R Z6779 u13 13) u77 77) u82 82),Z2399,Z2399⟩,⟨Z3491,(R (R Z7413 u13 13) u77 77),Z3491,Z3491⟩⟩,⟨⟨(R Z1036 u82 82),Z4574,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1912,Z5852,Z1912,Z1912⟩,⟨(R u51 Z2638 51),(R (R (R Z6932 u13 13) u77 77) u82 82),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3733,(R (R Z7533 u82 82) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z275,Z4062,Z275,Z275⟩,⟨Z1373,Z4924,Z1373,Z1373⟩,⟨Z2136,(R (R Z6298 u13 13) u77 77),Z2136,Z2136⟩,⟨Z3082,(R Z7139 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R Z480 u9 9),Z4246,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1546 96),Z5389,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),Z6600,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩,⟨⟨Z744,Z4438,Z744,Z744⟩,⟨Z1749,Z5690,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R Z6803 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3555,(R (R Z7444 u13 13) u77 77),Z3555,Z3555⟩⟩,⟨⟨(R Z1121 u54 54),Z4620,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6960 u89 89),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3829,Z7594,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3847,(R Z7612 u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1159 21),Z4634,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1963,Z5992,Z1963,Z1963⟩,⟨(R u119 Z2823 119),Z6969,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z283,Z4072,Z283,Z283⟩,⟨Z1381,Z4957,Z1381,Z1381⟩,⟨Z2146,(R (R Z6310 u13 13) u77 77),Z2146,Z2146⟩,⟨Z3101,Z7149,Z3101,Z3101⟩⟩,⟨⟨Z491,Z4258,Z491,Z491⟩,⟨(R u96 Z1557 96),Z5414,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z6620,Z2295,Z2295⟩,⟨Z3323,(R (R (R Z7293 u13 13) u77 77) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z770,Z4454,Z770,Z770⟩,⟨(R Z1762 u66 66),Z5706,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2458 48),Z6809,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3564,(R (R Z7451 u13 13) u77 77),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R (R Z7720 u89 89) u116 116),(R u1 Z45 1)⟩,⟨(R u32 Z1215 32),Z4708,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2013 119),Z6063,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u113 Z2924 113),Z7009,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z319,Z4122,Z319,Z319⟩,⟨(R u32 Z1419 32),Z5089,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2179,(R (R Z6347 u13 13) u77 77),Z2179,Z2179⟩,⟨Z3147,(R (R (R Z7191 u13 13) u77 77) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z529,Z4298,Z529,Z529⟩,⟨(R u96 Z1599 96),Z5537,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,(R Z6720 u89 89),Z2342,Z2342⟩,⟨Z3395,Z7325,Z3395,Z3395⟩⟩,⟨⟨Z894,Z4498,Z894,Z894⟩,⟨Z1828,Z5746,Z1828,Z1828⟩,⟨(R u112 Z2480 112),(R Z6873 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3639,(R (R Z7473 u13 13) u77 77),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z164,Z3982,(R Z7805 u116 116),Z164⟩,⟨(R (R Z1275 u9 9) u17 17),Z4775,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2041 48),Z6158,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2985,(R (R (R Z7068 u13 13) u77 77) u82 82),Z2985,Z2985⟩⟩,⟨⟨Z356,Z4160,Z356,Z356⟩,⟨(R u96 Z1457 96),Z5238,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u107 Z2226 107),(R Z6425 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u118 Z3193 118),(R Z7212 u82 82),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z590,Z4342,Z590,Z590⟩,⟨(R u32 Z1642 32),Z5605,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6754,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,(R (R (R Z7398 u13 13) u77 77) u82 82),Z3454,Z3454⟩⟩,⟨⟨Z991,Z4546,Z991,Z991⟩,⟨(R Z1869 u116 116),Z5813,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2556 113),(R Z6911 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3680,(R (R Z7514 u82 82) u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4024,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1352,Z4858,Z1352,Z1352⟩,⟨Z2079,Z6226,Z2079,Z2079⟩,⟨(R u107 Z3035 107),(R Z7096 u89 89),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z405,Z4214,Z405,Z405⟩,⟨Z1519,Z5362,Z1519,Z1519⟩,⟨Z2242,(R Z6548 u116 116),Z2242,Z2242⟩,⟨(R u119 Z3255 119),Z7250,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z697,Z4406,Z697,Z697⟩,⟨(R u96 Z1658 96),Z5636,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),(R (R Z6786 u13 13) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3510,(R (R Z7420 u13 13) u77 77),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4586,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨(R u118 Z2771 118),(R (R (R Z6940 u13 13) u77 77) u116 116),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3758,(R (R Z7546 u82 82) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7620 u116 116),(R u65 Z31 65)⟩,⟨(R u119 Z1184 119),Z4654,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u118 Z1969 118),(R Z6005 u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6985 u89 89),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z293,Z4080,Z293,Z293⟩,⟨Z1395,Z4984,Z1395,Z1395⟩,⟨Z2164,(R (R Z6322 u13 13) u77 77),Z2164,Z2164⟩,⟨Z3108,(R Z7162 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z498,Z4268,Z498,Z498⟩,⟨(R u96 Z1561 96),Z5432,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2307,Z6641,Z2307,Z2307⟩,⟨Z3328,(R (R Z7298 u13 13) u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z774 u77 77),Z4466,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u51 Z1775 51),Z5714,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2462 48),Z6817,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3591,(R (R (R Z7455 u13 13) u77 77) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,Z7738,(R u1 Z92 1)⟩,⟨(R u32 Z1221 32),Z4722,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2017 119),(R Z6080 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2936 113),Z7020,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z335,Z4132,Z335,Z335⟩,⟨(R u32 Z1426 32),Z5116,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,(R (R Z6357 u82 82) u89 89),Z2183,Z2183⟩,⟨(R Z3156 u117 117),(R (R Z7195 u13 13) u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u107 Z545 107),Z4312,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1603 96),Z5541,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u77 77),(R Z6725 u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3420,(R Z7345 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z936,Z4510,Z936,Z936⟩,⟨Z1837,Z5750,Z1837,Z1837⟩,⟨(R u112 Z2484 112),(R Z6890 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3653,(R (R Z7486 u13 13) u77 77),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z187,Z3994,Z187,Z187⟩,⟨Z1307,Z4790,Z1307,Z1307⟩,⟨(R u48 Z2048 48),(R Z6178 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2994,(R (R Z7073 u13 13) u77 77),Z2994,Z2994⟩⟩,⟨⟨Z378,Z4172,Z378,Z378⟩,⟨(R u21 Z1471 21),Z5244,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u107 Z2230 107),(R Z6506 u89 89),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3207,(R Z7221 u116 116),Z3207,Z3207⟩⟩,⟨⟨Z599,Z4354,Z599,Z599⟩,⟨(R u96 Z1646 96),Z5614,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6762,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3462,(R (R (R Z7403 u13 13) u77 77) u82 82),Z3462,Z3462⟩⟩,⟨⟨Z1001,Z4556,Z1001,Z1001⟩,⟨(R Z1893 u33 33),Z5821,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6918 u82 82),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3699,(R Z7523 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z247,Z4038,Z247,Z247⟩,⟨(R (R Z1357 u82 82) u89 89),Z4885,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6244,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3047 u115 115),(R Z7120 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4224,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u32 Z1523 32),Z5370,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z6574,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7256,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z717,Z4424,Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5648,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 (R u107 Z2428 107) 112),(R (R Z6792 u13 13) u77 77),(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3522,(R (R (R Z7435 u13 13) u77 77) u89 89),Z3522,Z3522⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4602,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z1948 u54 54),Z5872,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2775 118),(R Z6946 u82 82),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3762,(R (R Z7556 u82 82) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3862,(R (R Z7691 u89 89) u116 116),(R u1 Z37 1)⟩,⟨(R u119 Z1194 119),Z4666,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1990,Z6020,Z1990,Z1990⟩,⟨(R (R Z2862 u54 54) u55 55),Z6992,(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z4090,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1407 u89 89),Z5022,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2168,(R (R (R Z6328 u13 13) u77 77) u116 116),Z2168,Z2168⟩,⟨(R (R Z3130 u53 53) u57 57),Z7179,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z507 u66 66),Z4276,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1575 32),Z5455,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2319 u13 13),(R Z6668 u116 116),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3337,(R (R Z7304 u13 13) u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4476,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5728,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),(R Z6836 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3616,(R (R Z7461 u13 13) u77 77),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,Z7751,(R u1 Z102 1)⟩,⟨(R u96 Z1236 96),Z4740,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2022 119),(R (R Z6110 u13 13) u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2959,(R Z7042 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z346,Z4142,Z346,Z346⟩,⟨(R u96 Z1440 96),Z5139,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2187,(R Z6370 u82 82),Z2187,Z2187⟩,⟨(R Z3179 u54 54),(R (R Z7201 u13 13) u77 77),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u107 Z554 107),Z4322,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1607 96),Z5590,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z6735,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3432,Z7355,Z3432,Z3432⟩⟩,⟨⟨(R u51 Z954 51),Z4518,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1845,Z5771,Z1845,Z1845⟩,⟨(R u113 Z2509 113),Z6899,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3665,(R Z7491 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4006,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1315,Z4831,Z1315,Z1315⟩,⟨(R u112 Z2064 112),Z6193,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2998,(R (R Z7079 u13 13) u77 77),Z2998,Z2998⟩⟩,⟨⟨Z383,Z4190,Z383,Z383⟩,⟨(R u21 Z1484 21),Z5266,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u107 Z2234 107),(R Z6529 u89 89),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3235 u55 55),(R Z7239 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z614,Z4374,Z614,Z614⟩,⟨(R u96 Z1650 96),Z5625,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R Z6768 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3467,(R (R (R Z7409 u13 13) u77 77) u82 82),Z3467,Z3467⟩⟩,⟨⟨Z1014,Z4564,Z1014,Z1014⟩,⟨Z1899,Z5848,Z1899,Z1899⟩,⟨(R u51 Z2634 51),Z6923,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3706,(R Z7530 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z263,Z4054,Z263,Z263⟩,⟨Z1362,Z4906,Z1362,Z1362⟩,⟨(R u107 Z2122 107),Z6284,(R u107 Z2122 107),(R u107 Z2122 107)⟩,⟨Z3077,Z7130,Z3077,Z3077⟩⟩,⟨⟨Z472,Z4236,Z472,Z472⟩,⟨(R u32 Z1533 32),Z5381,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6592,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7262,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z723,Z4432,Z723,Z723⟩,⟨(R (R Z1735 u33 33) u50 50),Z5655,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R Z6797 u82 82),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3540,(R (R (R Z7441 u13 13) u77 77) u89 89),Z3540,Z3540⟩⟩,⟨⟨(R u21 Z1096 21),Z4614,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1954,Z5955,Z1954,Z1954⟩,⟨(R u118 Z2780 118),(R Z6952 u82 82),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3826,(R Z7585 u89 89),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3869,(R (R Z7706 u89 89) u116 116),(R u1 Z41 1)⟩,⟨(R u32 Z1206 32),Z4698,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,Z6040,Z2004,Z2004⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6999,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z308,Z4106,Z308,Z308⟩,⟨(R Z1412 u89 89),Z5058,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2172,(R (R Z6342 u13 13) u77 77),Z2172,Z2172⟩,⟨Z3135,Z7186,Z3135,Z3135⟩⟩,⟨⟨Z512,Z4286,Z512,Z512⟩,⟨(R u32 Z1579 32),Z5505,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,Z6714,Z2332,Z2332⟩,⟨Z3380,(R (R Z7309 u82 82) u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4484,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1821,Z5736,Z1821,Z1821⟩,⟨(R u112 Z2476 112),(R Z6850 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3620,(R (R Z7467 u13 13) u77 77),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z3885,(R Z7776 u116 116),Z158⟩,⟨(R u96 Z1244 96),Z4761,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z6120,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7051,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z351 u67 67),Z4152,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1450 96),Z5192,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u107 Z2219 107),(R Z6394 u82 82),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u118 Z3189 118),(R Z7206 u82 82),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z567,Z4332,Z567,Z567⟩,⟨(R u32 Z1629 32),Z5597,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),(R (R Z6749 u13 13) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z7374,Z3437,Z3437⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4534,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1857,Z5785,Z1857,Z1857⟩,⟨(R u113 Z2520 113),(R Z6906 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3672,(R (R Z7495 u82 82) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4014,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1328,Z4852,Z1328,Z1328⟩,⟨(R u112 Z2071 112),Z6206,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z3017 51),(R Z7086 u82 82),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z392,Z4202,Z392,Z392⟩,⟨(R (R Z1515 u77 77) u89 89),Z5312,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u107 Z2238 107),Z6535,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3250,(R Z7246 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R Z692 u13 13),Z4390,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1654 96),Z5630,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,(R (R Z6780 u13 13) u77 77),Z2401,Z2401⟩,⟨Z3493,(R (R Z7414 u13 13) u77 77),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4576,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1918 u117 117),Z5864,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2645,(R (R (R Z6935 u13 13) u77 77) u89 89),Z2645,Z2645⟩,⟨Z3735,(R Z7536 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z276,Z4064,Z276,Z276⟩,⟨Z1374,Z4934,Z1374,Z1374⟩,⟨Z2138,(R (R Z6299 u13 13) u77 77),Z2138,Z2138⟩,⟨Z3088,Z7142,Z3088,Z3088⟩⟩,⟨⟨(R Z483 u9 9),Z4248,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1547 96),Z5398,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z6602,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3318,Z7277,Z3318,Z3318⟩⟩,⟨⟨(R Z745 u13 13),Z4442,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1755,Z5691,Z1755,Z1755⟩,⟨(R u112 Z2436 112),(R Z6804 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3557,(R (R Z7445 u13 13) u77 77),Z3557,Z3557⟩⟩,⟨⟨(R u118 Z1137 118),Z4622,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1958 118),(R (R Z5970 u13 13) u77 77),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6961,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3830,Z7595,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3848,Z7615,(R u65 Z28 65)⟩,⟨(R u21 Z1160 21),Z4642,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u118 Z1966 118),Z5994,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 Z2833 119),(R Z6982 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z287,Z4074,Z287,Z287⟩,⟨Z1382,Z4959,Z1382,Z1382⟩,⟨Z2156,(R (R Z6311 u13 13) u77 77),Z2156,Z2156⟩,⟨(R Z3103 u116 116),(R Z7152 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z492,Z4262,Z492,Z492⟩,⟨(R u96 Z1558 96),Z5416,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2300,Z6624,Z2300,Z2300⟩,⟨Z3325,(R (R Z7294 u13 13) u77 77),Z3325,Z3325⟩⟩,⟨⟨(R Z771 u77 77),Z4458,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1763 u66 66),Z5707,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2459 48),(R Z6812 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3566,(R (R Z7452 u13 13) u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R (R Z7721 u89 89) u116 116),(R u1 Z89 1)⟩,⟨(R u32 Z1216 32),Z4710,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z6066,Z2014,Z2014⟩,⟨(R u113 Z2927 113),Z7014,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z320,Z4126,Z320,Z320⟩,⟨(R u32 Z1420 32),Z5091,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2180,(R (R Z6348 u13 13) u77 77),Z2180,Z2180⟩,⟨(R Z3152 u117 117),(R (R Z7192 u13 13) u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z536 u9 9) u43 43),Z4302,(R (R Z536 u9 9) u43 43),(R (R Z536 u9 9) u43 43)⟩,⟨(R u96 Z1600 96),Z5538,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u77 77),Z6721,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3397,(R Z7326 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4502,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1830,Z5747,Z1830,Z1830⟩,⟨(R u112 Z2481 112),(R (R Z6886 u13 13) u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3641,(R (R (R Z7476 u13 13) u77 77) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z184,Z3986,(R Z7820 u116 116),Z184⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4777,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6162,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2988,(R (R Z7069 u13 13) u77 77),Z2988,Z2988⟩⟩,⟨⟨Z359,Z4162,Z359,Z359⟩,⟨(R u96 Z1458 96),Z5239,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u107 Z2227 107),(R Z6426 u116 116),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u118 Z3201 118),(R Z7216 u89 89),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z591,Z4344,Z591,Z591⟩,⟨(R u96 Z1643 96),Z5606,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6755,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3455,(R (R (R (R Z7400 u13 13) u77 77) u82 82) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z992,Z4548,Z992,Z992⟩,⟨(R Z1870 u116 116),Z5815,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6914,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3682,(R (R Z7515 u82 82) u89 89),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1354 u82 82) u89 89),Z4865,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2083,Z6227,Z2083,Z2083⟩,⟨(R u107 Z3037 107),Z7099,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z434 65),Z4216,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1520 32),Z5363,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),Z6557,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3260,(R Z7251 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z714,Z4410,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5644,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2410 48),(R (R (R Z6787 u13 13) u77 77) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3515,(R (R Z7421 u13 13) u77 77),Z3515,Z3515⟩⟩,⟨⟨(R u21 Z1044 21),Z4590,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1925,Z5869,Z1925,Z1925⟩,⟨(R u118 Z2772 118),(R (R Z6943 u13 13) u77 77),(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3759,(R Z7549 u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7621 u116 116),(R u65 Z32 65)⟩,⟨Z1191,Z4656,Z1191,Z1191⟩,⟨(R u118 Z1970 118),(R Z6006 u116 116),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z6986 u89 89) u116 116),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z294 u66 66),Z4082,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1403,Z5001,Z1403,Z1403⟩,⟨Z2165,(R (R Z6324 u13 13) u77 77),Z2165,Z2165⟩,⟨Z3109,Z7170,Z3109,Z3109⟩⟩,⟨⟨Z501,Z4270,Z501,Z501⟩,⟨Z1570,Z5436,Z1570,Z1570⟩,⟨Z2309,Z6646,Z2309,Z2309⟩,⟨Z3331,(R (R Z7299 u13 13) u77 77),Z3331,Z3331⟩⟩,⟨⟨Z775,Z4468,Z775,Z775⟩,⟨(R u51 Z1784 51),Z5720,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2463 48),(R Z6829 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3613,(R (R Z7458 u13 13) u77 77),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,Z7739,(R u1 Z99 1)⟩,⟨(R u96 Z1229 96),Z4726,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2019 119),Z6102,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2942 u89 89),(R Z7024 u116 116),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z336,Z4134,Z336,Z336⟩,⟨(R u32 Z1430 32),Z5120,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2184,(R (R Z6359 u82 82) u89 89),Z2184,Z2184⟩,⟨(R Z3157 u117 117),(R (R (R Z7196 u13 13) u77 77) u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u107 Z548 107),Z4314,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u96 Z1604 96),Z5548,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2347 u77 77),Z6729,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3424,(R (R Z7347 u89 89) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z941,Z4512,Z941,Z941⟩,⟨Z1840,Z5751,Z1840,Z1840⟩,⟨(R u112 Z2485 112),Z6891,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3656,(R (R Z7487 u13 13) u77 77),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3998,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1309,Z4792,Z1309,Z1309⟩,⟨(R u48 Z2050 48),(R Z6180 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2995,(R (R Z7074 u13 13) u77 77),Z2995,Z2995⟩⟩,⟨⟨Z379,Z4174,Z379,Z379⟩,⟨(R u21 Z1475 21),Z5245,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u107 Z2231 107),(R Z6508 u89 89),(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z3211,Z7224,Z3211,Z3211⟩⟩,⟨⟨Z600,Z4358,Z600,Z600⟩,⟨(R u96 Z1647 96),Z5621,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),(R (R Z6764 u13 13) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3463,(R (R (R Z7404 u13 13) u77 77) u82 82),Z3463,Z3463⟩⟩,⟨⟨Z1005,Z4558,Z1005,Z1005⟩,⟨(R (R Z1894 u33 33) u53 53),Z5834,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6919,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3701,(R Z7524 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z256,Z4042,Z256,Z256⟩,⟨(R (R Z1358 u82 82) u89 89),Z4886,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),Z6256,(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57)⟩,⟨Z3052,(R (R Z7122 u89 89) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z459,Z4226,Z459,Z459⟩,⟨(R u32 Z1530 32),Z5371,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z6576,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7257,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z719 u77 77),Z4426,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1712,Z5649,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z6793 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3524,(R (R (R Z7436 u13 13) u77 77) u89 89),Z3524,Z3524⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4604,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z1950 u54 54),(R (R Z5895 u13 13) u77 77),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2776 118),(R (R Z6948 u82 82) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3763,(R Z7578 u89 89),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7697 u89 89),(R u1 Z38 1)⟩,⟨(R Z1195 u85 85),Z4668,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1992,Z6022,Z1992,Z1992⟩,⟨(R (R Z2864 u54 54) u55 55),Z6993,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z299 u66 66),Z4094,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1408 u89 89),Z5028,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2169,(R (R Z6337 u13 13) u77 77),Z2169,Z2169⟩,⟨(R (R Z3131 u53 53) u57 57),Z7180,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z509 u66 66),Z4278,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1576 32),Z5459,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R Z6672 u116 116),Z2326,Z2326⟩,⟨Z3339,(R (R Z7305 u13 13) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4478,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z5729,Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R Z6837 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3617,(R (R (R Z7462 u13 13) u77 77) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R Z7758 u116 116),(R u1 Z103 1)⟩,⟨(R u96 Z1238 96),Z4742,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2023 119),(R (R Z6111 u13 13) u77 77),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2962,Z7044,Z2962,Z2962⟩⟩,⟨⟨(R Z347 u67 67),Z4146,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1444 96),Z5143,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2188,(R (R Z6377 u82 82) u116 116),Z2188,Z2188⟩,⟨Z3181,(R Z7202 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u107 Z557 107),Z4326,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1608 96),Z5591,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z6739,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,Z7361,Z3433,Z3433⟩⟩,⟨⟨(R Z957 u17 17),Z4520,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1846,Z5772,Z1846,Z1846⟩,⟨(R u113 Z2510 113),(R (R Z6902 u13 13) u77 77),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3666,(R Z7492 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,⟨Z1316,Z4834,Z1316,Z1316⟩,⟨(R u112 Z2065 112),Z6198,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R (R Z7080 u13 13) u77 77),Z2999,Z2999⟩⟩,⟨⟨Z386,Z4194,Z386,Z386⟩,⟨(R Z1489 u13 13),Z5267,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u107 Z2235 107),(R Z6532 u89 89),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3236 u55 55),(R Z7241 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z616,Z4378,Z616,Z616⟩,⟨(R u96 Z1651 96),Z5627,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z6773 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3488,(R (R (R Z7410 u13 13) u77 77) u82 82),Z3488,Z3488⟩⟩,⟨⟨Z1021,Z4570,Z1021,Z1021⟩,⟨Z1901,Z5849,Z1901,Z1901⟩,⟨(R u51 Z2636 51),Z6925,(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3708,(R Z7531 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z267,Z4058,Z267,Z267⟩,⟨Z1371,Z4912,Z1371,Z1371⟩,⟨Z2128,(R (R (R Z6294 u13 13) u77 77) u82 82),Z2128,Z2128⟩,⟨Z3078,Z7134,Z3078,Z3078⟩⟩,⟨⟨Z475,Z4238,Z475,Z475⟩,⟨(R u32 Z1534 32),Z5383,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6594,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7266 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z741,Z4434,Z741,Z741⟩,⟨(R (R Z1736 u33 33) u50 50),Z5662,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R Z6798 u82 82),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3543,(R (R (R Z7442 u13 13) u77 77) u89 89),Z3543,Z3543⟩⟩,⟨⟨(R u21 Z1100 21),Z4616,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1955,Z5956,Z1955,Z1955⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6956 u82 82),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3827,Z7590,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3870,(R Z7710 u89 89),(R u1 Z42 1)⟩,⟨(R u32 Z1209 32),Z4702,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2006 119),(R (R Z6042 u13 13) u77 77),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7000,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z309,Z4110,Z309,Z309⟩,⟨Z1413,Z5064,Z1413,Z1413⟩,⟨Z2176,(R (R Z6344 u13 13) u77 77),Z2176,Z2176⟩,⟨Z3141,Z7187,Z3141,Z3141⟩⟩,⟨⟨Z517,Z4288,Z517,Z517⟩,⟨(R u32 Z1580 32),Z5506,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,(R (R Z6716 u13 13) u77 77),Z2333,Z2333⟩,⟨Z3392,(R Z7312 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4486,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1822,Z5743,Z1822,Z1822⟩,⟨(R u112 Z2477 112),Z6860,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3632,(R (R (R Z7468 u13 13) u77 77) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z3886,Z7779,Z159⟩,⟨(R u96 Z1245 96),Z4768,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),(R Z6126 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7053 u13 13) u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z352 u67 67),Z4154,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1451 96),Z5213,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u107 Z2223 107),Z6414,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3190,(R Z7207 u82 82),Z3190,Z3190⟩⟩,⟨⟨Z586,Z4334,Z586,Z586⟩,⟨(R u32 Z1630 32),Z5599,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2361 48),(R Z6750 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,Z7380,Z3439,Z3439⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4536,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1859,Z5786,Z1859,Z1859⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),Z6907,(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3674,(R Z7499 u82 82),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4018,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1329,Z4854,Z1329,Z1329⟩,⟨(R u112 Z2073 112),(R Z6212 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u107 Z3028 107),(R Z7087 u82 82),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z401,Z4206,Z401,Z401⟩,⟨(R (R Z1516 u77 77) u85 85),Z5341,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u107 Z2239 107),Z6536,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u119 Z3251 119),(R Z7247 u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z693 u13 13),Z4394,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1655 96),Z5633,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6782 u13 13) u77 77) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3495,(R (R Z7415 u13 13) u77 77),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4578,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1920 u117 117),Z5865,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2646,(R (R Z6936 u13 13) u77 77),Z2646,Z2646⟩,⟨Z3741,(R Z7537 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z277,Z4066,Z277,Z277⟩,⟨Z1375,Z4935,Z1375,Z1375⟩,⟨Z2139,(R (R (R Z6306 u13 13) u77 77) u89 89),Z2139,Z2139⟩,⟨Z3094,Z7143,Z3094,Z3094⟩⟩,⟨⟨(R Z484 u9 9),Z4250,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1548 96),Z5410,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),Z6604,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3319,(R Z7280 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z747 u13 13),Z4444,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1759,Z5692,Z1759,Z1759⟩,⟨(R u112 Z2437 112),(R Z6805 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3559,(R (R Z7446 u13 13) u77 77),Z3559,Z3559⟩⟩,⟨⟨(R u118 Z1141 118),Z4624,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1959,(R Z5974 u82 82),Z1959,Z1959⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6962,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3831,(R Z7599 u116 116),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31974 ok31974)
