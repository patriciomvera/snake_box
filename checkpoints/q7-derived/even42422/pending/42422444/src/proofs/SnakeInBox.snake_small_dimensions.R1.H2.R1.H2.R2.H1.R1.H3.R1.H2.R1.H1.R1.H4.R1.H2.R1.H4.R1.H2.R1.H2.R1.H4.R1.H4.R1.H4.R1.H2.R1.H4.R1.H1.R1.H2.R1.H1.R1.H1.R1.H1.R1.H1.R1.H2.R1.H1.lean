import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14931 : Store4 := (node (node (node (node (node (lf 2113540) (lf 12819325103) (lf 139104664330421) (lf 981897979403911246)) (node (lf 927837191354310794) (lf 114912858300559) (lf 3211559) (lf 7600815249972386922526)) (node (lf 10551960982613777399830) (lf 1777753) (lf 100066498052112) (lf 130852219371546)) (node (lf 434213) (lf 1597603) (lf 810742501865848876) (lf 434213))) (node (node (lf 11074117765) (lf 1548465) (lf 140204713140443) (lf 1135039058432458864)) (node (lf 10403111059) (lf 5436448785) (lf 3424585) (lf 7896134297435675148328)) (node (lf 810740302977712260) (lf 16711885013) (lf 756694357796782104) (lf 9003083054849314373668)) (node (lf 3825541145) (lf 136354878521512) (lf 837768497676632116) (lf 3825541145))) (node (node (lf 13624270987) (lf 14564270279) (lf 14093884496544365527102) (lf 7822320286348798918672)) (node (lf 963870386017198226) (lf 185823237144659) (lf 3490145) (lf 82472499068936)) (node (lf 11611185293) (lf 120410617757850) (lf 918823944650850332) (lf 137453047332946)) (node (lf 11585104751533025091610) (lf 69826572574799) (lf 119858982576218) (lf 11585104751533025091610))) (node (node (lf 7527046286980775231620) (lf 51132458688525) (lf 3514795) (lf 819742004069253148)) (node (lf 120407060603019) (lf 16376332501) (lf 3449251) (lf 137448483930126)) (node (lf 3288670225) (lf 8523604055) (lf 981874339568369694) (lf 3288670225)) (node (lf 12685107357) (lf 16175194321) (lf 1080966176089964602) (lf 12685107357)))) (node (node (node (lf 1597573) (lf 12819292319) (lf 1135041812513849524) (lf 963886881576763476)) (node (lf 10035389090457605734408) (lf 131405532717255) (lf 3522857) (lf 9297915704756752678942)) (node (lf 105014032031895) (lf 5973401625) (lf 918823943845543952) (lf 137449289236506)) (node (lf 103366442524836) (lf 1958119) (lf 963864889196724268) (lf 103366442524836))) (node (node (lf 40134926016521) (lf 1663171) (lf 9372081034555501134010) (lf 5829855753602429288464)) (node (lf 5704491033) (lf 14027448521) (lf 3457357) (lf 7896161319033439420456)) (node (lf 2408494) (lf 16711884953) (lf 837759151089598488) (lf 1949806)) (node (lf 12416639129) (lf 16846282987) (lf 963869287243235380) (lf 12416639129))) (node (node (lf 24740957921293) (lf 14564270217) (lf 17114808510) (lf 6420178589958019465240)) (node (lf 119307280507017) (lf 120410953375891) (lf 3424613) (lf 8781541966586139164680)) (node (lf 7449468943) (lf 6241869909) (lf 1080953531236483100) (lf 7449468943)) (node (lf 137451705696443) (lf 140203907735759) (lf 138551552819324) (lf 137451705696443))) (node (node (lf 43432789811215) (lf 14027432077) (lf 3457297) (lf 7822176177757792567324)) (node (lf 8043492070650799079562) (lf 5839151127) (lf 3416479) (lf 9002749780780306956310)) (node (lf 11879702697) (lf 8523603999) (lf 783718705078321192) (lf 11879702697)) (node (lf 16980091061) (lf 16846332147) (lf 963880282359513160) (lf 16980091061)))) (node (node (node (lf 1597587) (lf 17114325151) (lf 16712114361) (lf 1135023665269669972)) (node (lf 114908697059465) (lf 936862535504150670) (lf 3506491) (lf 900819992307105832)) (node (lf 104464276209814) (lf 8120901705) (lf 963877532305375248) (lf 130852890460196)) (node (lf 104465954168982) (lf 16711999689) (lf 100067236405294) (lf 104465954168982))) (node (node (lf 756688309946753156) (lf 179226167328839) (lf 14020088513050675216444) (lf 7600743184681767469072)) (node (lf 47830836387863) (lf 16174948557) (lf 3277139) (lf 9298239969427482083368)) (node (lf 11342749833) (lf 67626072694811) (lf 927831143637172248) (lf 137452242026566)) (node (lf 16711622837) (lf 16980517037) (lf 1135006073083625524) (lf 16711622837))) (node (node (lf 95118293082253) (lf 181425459003467) (lf 3227907) (lf 9297942723055982067736)) (node (lf 118759605084296) (lf 1744981) (lf 3408241) (lf 84671925010446)) (node (lf 130853696299150) (lf 8389369941) (lf 810737553727979550) (lf 130853696299150)) (node (lf 4094124085) (lf 9372026984762366017742) (lf 918836589504331834) (lf 4094124085))) (node (node (lf 96217938927759) (lf 52232104534087) (lf 3424537) (lf 1135007172125491228)) (node (lf 10478164998020038606860) (lf 119311441748167) (lf 3383707) (lf 108861718052886)) (node (lf 11879686289) (lf 1777873) (lf 900827139132686376) (lf 11879686289)) (node (lf 9298010295745849426076) (lf 68727597867093) (lf 954875282128011340) (lf 9298010295745849426076)))) (node (node (node (lf 106501) (lf 1564861) (lf 2056315) (lf 1144031964036055126)) (node (lf 936828446616682632) (lf 5436465229) (lf 3522881) (lf 7600959370658021179432)) (node (lf 1351717) (lf 14564384969) (lf 1134996725959720976) (lf 134151425392676)) (node (lf 12752183446) (lf 16711753897) (lf 981880387217866798) (lf 12752183446))) (node (node (lf 9597722763) (lf 48933166964745) (lf 139105067245757) (lf 7822122127965194256400)) (node (lf 118209782161559) (lf 16174948497) (lf 3375457) (lf 9298113886230101524552)) (node (lf 1417261) (lf 120410684874907) (lf 810737553593761820) (lf 137454926381166)) (node (lf 9150418326558640242840) (lf 138554573144236) (lf 112162401181772) (lf 9150418326558640242840))) (node (node (lf 6346382602072256233604) (lf 8634058123378647646346) (lf 3326211) (lf 8855337958876459368472)) (node (lf 1270064576834273307) (lf 134704738771155) (lf 3539313) (lf 1163278)) (node (lf 3288719377) (lf 8389369885) (lf 927831144039825438) (lf 3288719377)) (node (lf 8389107765) (lf 202317723713616) (lf 954865386523361338) (lf 8389107765))) (node (node (lf 783713206245908618) (lf 61028197523471) (lf 3359007) (lf 8855392004271011168284)) (node (lf 103364630364300) (lf 972895731106496662) (lf 756694357259911184) (lf 1261594)) (node (lf 16174686353) (lf 1892547) (lf 963862690173468712) (lf 16174686353)) (node (lf 4228243487) (lf 68727329169461) (lf 1080976071694614604) (lf 4228243487))))) (node (node (node (node (lf 1138821) (lf 12819325087) (lf 1135043461982863572) (lf 1080977171206242382)) (node (lf 10035389073414974177288) (lf 131405666967751) (lf 3309863) (lf 7822176178857304195102)) (node (lf 10551960982613777399822) (lf 5973401685) (lf 107214598701072) (lf 137449289236506)) (node (lf 7852171301) (lf 1089999768120737954) (lf 100067102187564) (lf 7852171301))) (node (node (lf 1122313) (lf 1515697) (lf 140204713140411) (lf 1144046257687216240)) (node (lf 14161207443) (lf 5436416017) (lf 3244363) (lf 8855364989270316662824)) (node (lf 810742502000967812) (lf 14564368537) (lf 783715955561054232) (lf 1622086)) (node (lf 8120639513) (lf 1958123) (lf 900818892459933748) (lf 8120639513))) (node (node (lf 13624369291) (lf 119310502125705) (lf 140204578824383) (lf 9298059812248247402512)) (node (lf 963870386419851410) (lf 185823505580115) (lf 3514795) (lf 9002749773083725561864)) (node (lf 12684992653) (lf 137453652033690) (lf 954852741669879836) (lf 12684992653)) (node (lf 138001394393243) (lf 69826572574767) (lf 131953610481776) (lf 138001394393243))) (node (node (lf 7527046286980976582788) (lf 1495245659191222284) (lf 3547567) (lf 7822131141761518780444)) (node (lf 120409073885339) (lf 1761367) (lf 3219847) (lf 130851414065166)) (node (lf 7583703081) (lf 6376054815) (lf 1080953531370700830) (lf 7583703081)) (node (lf 16980091067) (lf 16175194321) (lf 1116994973108994106) (lf 16980091067)))) (node (node (node (lf 1335435) (lf 17114325175) (lf 8523817047) (lf 981901277938794580)) (node (lf 79724190736521) (lf 113813078204559) (lf 3195187) (lf 7379481348182792060968)) (node (lf 105014032031887) (lf 5973385289) (lf 927831143100301328) (lf 1343524)) (node (lf 1098981675520925860) (lf 1892551) (lf 1080958479508570156) (lf 1098981675520925860))) (node (node (lf 40134926082057) (lf 1728707) (lf 9298289549712696230074) (lf 6420151563962208682000)) (node (lf 5704687641) (lf 16174948559) (lf 3490125) (lf 8855392010868080934952)) (node (lf 1384489) (lf 1794139) (lf 878304192119652376) (lf 1998964)) (node (lf 16711622839) (lf 16040943819) (lf 981883685752750132) (lf 16711622839))) (node (node (lf 42333143965709) (lf 972891882211819656) (lf 17114710206) (lf 7600770210677578252312)) (node (lf 119309428007063) (lf 8929188018558074372242) (lf 3457381) (lf 8781559980984648679432)) (node (lf 131403519221903) (lf 6241869901) (lf 1116982328255512604) (lf 131403519221903)) (node (lf 137451571470490) (lf 140203907735727) (lf 139650191876222) (lf 137451571470490))) (node (node (lf 43433863553039) (lf 114362968260748) (lf 3490065) (lf 7822203199355556839452)) (node (lf 8043618171440365453450) (lf 6376054807) (lf 3473789) (lf 108861718052886)) (node (lf 11879702673) (lf 778333) (lf 100066833752104) (lf 11879702673)) (node (lf 12684992669) (lf 16443662547) (lf 963880284506996808) (lf 12684992669)))) (node (node (node (lf 873787397950750852) (lf 9371806279240076607646) (lf 136905641107641) (lf 1080981569252753494)) (node (lf 114910844559503) (lf 1071971074416656526) (lf 3350935) (lf 954863187835650088)) (node (lf 104464276209806) (lf 5973286937) (lf 981874338628845584) (lf 134151425392676)) (node (lf 12752191671) (lf 16711999657) (lf 837765199141748782) (lf 12752191671))) (node (node (lf 900803498022609028) (lf 1035941177416278210) (lf 1711436586065559612) (lf 7822104113566684741648)) (node (lf 118207768879251) (lf 14027432081) (lf 3342675) (lf 1135020368009855054)) (node (lf 11879653513) (lf 67626072629275) (lf 954852741401444376) (lf 130855440597066)) (node (lf 12416524441) (lf 16174915757) (lf 1144013272338382900) (lf 12416524441))) (node (node (lf 112710479126669) (lf 181425459019851) (lf 3260675) (lf 1080963976328511512)) (node (lf 1269787) (lf 5973385299) (lf 3457393) (lf 90169483231246)) (node (lf 130854635823246) (lf 6241820701) (lf 100066498166814) (lf 130854635823246)) (node (lf 4094124077) (lf 9372026984762366017710) (lf 918841538850160698) (lf 4094124077))) (node (node (lf 113810124972175) (lf 61028197556295) (lf 3244315) (lf 7822338307344378200092)) (node (lf 103914386186381) (lf 119311441748119) (lf 734170311808974864) (lf 115458787917846)) (node (lf 16174686381) (lf 1769680) (lf 918826693899681832) (lf 16174686381)) (node (lf 1564735) (lf 68727597867061) (lf 963882481382768716) (lf 1564735)))) (node (node (node (lf 303109) (lf 1564857) (lf 69827377979451) (lf 1144031966183538774)) (node (lf 936845489248256140) (lf 5436465225) (lf 3547567) (lf 7896107275837910876200)) (node (lf 99517413531813) (lf 16711885015) (lf 1144003925214478352) (lf 8781541981979301953572)) (node (lf 1515577) (lf 136355549855944) (lf 1080959579020197934) (lf 1515577))) (node (node (lf 10403029131) (lf 1477229061188665352) (lf 16980598973) (lf 7379454313390888255504)) (node (lf 118209782210711) (lf 8855378520966094717072) (lf 3408225) (lf 9298113888429124780108)) (node (lf 11879686309) (lf 138003407855771) (lf 100066498150428) (lf 115462009143366)) (node (lf 1531963) (lf 131957100478636) (lf 113261912809550) (lf 1531963))) (node (node (lf 7526974222789667537028) (lf 8634058124478159274122) (lf 3350935) (lf 9298059816646293913624)) (node (lf 102815008792731) (lf 134154915848402) (lf 3252619) (lf 111060204470286)) (node (lf 7583703087) (lf 6376087639) (lf 927848736225869854) (lf 7583703087)) (node (lf 8389107741) (lf 1657386792661942320) (lf 963872585778118714) (lf 8389107741))) (node (node (lf 927828394321764490) (lf 100949364644900102929465358) (lf 3440927) (lf 9298113862040845713436)) (node (lf 12617752716) (lf 118761685926038) (lf 774708755769425936) (lf 108861986488346)) (node (lf 2506804) (lf 1892515) (lf 981877088682983464) (lf 2506804)) (node (lf 8523341871) (lf 139104933028053) (lf 1117004868713644108) (lf 8523341871))))) (node (node (node (node (lf 1204357) (lf 17114325179) (lf 1135043461982863540) (lf 1144027565989544014)) (node (lf 10035389090457605750796) (lf 114912858267791) (lf 3326247) (lf 7895963155152276619294)) (node (lf 10551960982613777367054) (lf 5973401673) (lf 837759150552727568) (lf 111061009776666)) (node (lf 958517) (lf 958501) (lf 837764099630121004) (lf 958517))) (node (node (lf 22541666230281) (lf 104466222612656) (lf 140204578660539) (lf 1135043456478969976)) (node (lf 14161240211) (lf 7583965201) (lf 3342667) (lf 9298086847040151207976)) (node (lf 19730382888) (lf 16711885001) (lf 810737553325326360) (lf 1654858)) (node (lf 12416639157) (lf 2056427) (lf 927840490224205876) (lf 12416639157))) (node (node (lf 909811796654784651) (lf 13490512009) (lf 17114808558) (lf 819740904289173528)) (node (lf 10330573028832560988168) (lf 185823505596499) (lf 3539297) (lf 1114120)) (node (lf 846773498580074636) (lf 137453651968154) (lf 963859940924637212) (lf 846773498580074636)) (node (lf 138001528610971) (lf 62129856700463) (lf 136351656992888) (lf 138001528610971))) (node (node (lf 1171471) (lf 14027432139) (lf 3375377) (lf 819747501627473948)) (node (lf 120409073901723) (lf 5973401623) (lf 3375485) (lf 9003083042754686468110)) (node (lf 7583703057) (lf 8523604047) (lf 1116982328389730334) (lf 7583703057)) (node (lf 12685058221) (lf 1974481) (lf 1135014320964337722) (lf 12685058221)))) (node (node (node (lf 1597579) (lf 12819226783) (lf 1693419988130136120) (lf 1080980469741125716)) (node (lf 97316511015053) (lf 131405532717199) (lf 3277107) (lf 7822203205952626606120)) (node (lf 105014031999119) (lf 8120901717) (lf 954852740864573456) (lf 108862657576996)) (node (lf 134152768102564) (lf 16040911047) (lf 1116987276527599660) (lf 134152768102564))) (node (node (lf 92919001391241) (lf 47834058006599) (lf 9372076526007534436538) (lf 819738704729014288)) (node (lf 5704687645) (lf 14027448465) (lf 3359055) (lf 9298122875837170237480)) (node (lf 2751766537) (lf 67626072694859) (lf 900809545872900120) (lf 2048122)) (node (lf 12416622761) (lf 16846250187) (lf 1080962877555081268) (lf 12416622761))) (node (node (lf 42334217707533) (lf 50033081294923) (lf 3195139) (lf 9297870665461944008728)) (node (lf 118759605084310) (lf 8929206032956583854226) (lf 3285391) (lf 1146892)) (node (lf 104465417232526) (lf 6241869853) (lf 1134996726765027356) (lf 104465417232526)) (node (lf 137451705688218) (lf 132507191861423) (lf 900822190994817082) (lf 137451705688218))) (node (node (lf 43433863667727) (lf 1695823) (lf 3522833) (lf 963870386285101084)) (node (lf 8043618172539877081226) (lf 5839052823) (lf 3539325) (lf 115458787917846)) (node (lf 16174686383) (lf 761937) (lf 837761900606865448) (lf 16174686383)) (node (lf 16980091053) (lf 16846315731) (lf 1080973872671359048) (lf 16980091053)))) (node (node (node (lf 872488965) (lf 466993) (lf 16711884985) (lf 1135024764781297750)) (node (lf 114908697043081) (lf 1071971074416623758) (lf 3473729) (lf 1080963977402253352)) (node (lf 104464276177038) (lf 8120901657) (lf 1080953530431176720) (lf 137449960325156)) (node (lf 104465954168982) (lf 16712081609) (lf 900815593925050414) (lf 104465954168982))) (node (node (lf 900812294115631236) (lf 1035945575462789314) (lf 1711436585662906428) (lf 7895891089861657165840)) (node (lf 100615985504407) (lf 16174948553) (lf 3424599) (lf 1080980471016194132)) (node (lf 12416524425) (lf 104576584825608357357895706) (lf 1080953530968047640) (lf 137452510462026)) (node (lf 16711622825) (lf 16980222125) (lf 102266796531770) (lf 16711622825))) (node (node (lf 112710479093893) (lf 120410416455883) (lf 3293443) (lf 1135007171857055768)) (node (lf 32437673631771) (lf 6241820755) (lf 3482023) (lf 7453223274187839537166)) (node (lf 1450033) (lf 8389369933) (lf 837759151492251678) (lf 1450033)) (node (lf 8389107771) (lf 8855513644349823500462) (lf 927843788759089210) (lf 8389107771))) (node (node (lf 113811198713999) (lf 43435743043599) (lf 3391773) (lf 9298077833243826683932)) (node (lf 10537353356) (lf 119311441649815) (lf 734172510832263184) (lf 134150485868566)) (node (lf 11879653521) (lf 1925351) (lf 927833893154439208) (lf 11879653521)) (node (lf 4228341807) (lf 66528305913909) (lf 963882483530252364) (lf 4228341807)))) (node (node (node (lf 9463472261) (lf 1564849) (lf 69827243499579) (lf 1080983768276009050)) (node (lf 936845489248256136) (lf 7583965263) (lf 3211591) (lf 9298059825442386935848)) (node (lf 99517413499013) (lf 14564384921) (lf 734172511369134104) (lf 9002902910864219226148)) (node (lf 3825639465) (lf 136355549855912) (lf 1144009973803499566) (lf 3825639465))) (node (node (lf 13624254603) (lf 1477229061658451976) (lf 139105000128700) (lf 7600815242275805528080)) (node (lf 819742003801809042) (lf 1728595) (lf 3440993) (lf 76974940848136)) (node (lf 11879686285) (lf 138003407790235) (lf 837759151358033948) (lf 115462277578826)) (node (lf 8254890043) (lf 138554170245292) (lf 116560447692884) (lf 8254890043))) (node (node (lf 7527046280383705464964) (lf 1679437) (lf 3449251) (lf 9298239960631389061144)) (node (lf 120407194837147) (lf 14497259730) (lf 3408249) (lf 130851414065166)) (node (lf 3288703017) (lf 6376087631) (lf 963859941058854942) (lf 3288703017)) (node (lf 12685107381) (lf 202317723467824) (lf 963877535123947578) (lf 12685107381))) (node (node (lf 927837190414786698) (lf 100949364644900102929432590) (lf 3473695) (lf 6420223629252828135454)) (node (lf 1302559) (lf 118761685827734) (lf 783715955024183312) (lf 111061009776666)) (node (lf 2506810) (lf 1925283) (lf 1080956280485314600) (lf 2506810)) (node (lf 8523341855) (lf 139104933028021) (lf 954876381639639118) (lf 8523341855))))) (node (node (node (node (lf 1335429) (lf 12819292335) (lf 1117027414004367540) (lf 963886879429279828)) (node (lf 10035389090457605750792) (lf 131405666967695) (lf 3457321) (lf 8855193846986918133790)) (node (lf 87421577519247) (lf 8120901719) (lf 900809545336029200) (lf 115459056353306)) (node (lf 7852171301) (lf 23891705892) (lf 918828892922937388) (lf 7852171301))) (node (node (lf 40133852274697) (lf 1630403) (lf 9372081034555501134042) (lf 5756068777307456864272)) (node (lf 3557007385) (lf 14027448525) (lf 3391821) (lf 9371873823335123632168)) (node (lf 2408488) (lf 14564270233) (lf 100066498117656) (lf 1720402)) (node (lf 12416639145) (lf 1925323) (lf 954862087988478004) (lf 12416639145))) (node (node (lf 1155085) (lf 14027399305) (lf 140204511707326) (lf 7822122132363240767512)) (node (lf 101715094462601) (lf 120410953392339) (lf 3391845) (lf 130851011411976)) (node (lf 1433647) (lf 1126020317460381850) (lf 963877533110681628) (lf 1433647)) (node (lf 104466222637210) (lf 69826438094895) (lf 138550680248444) (lf 104466222637210))) (node (node (lf 25840603766799) (lf 13758980237) (lf 3408145) (lf 7600815248872875294748)) (node (lf 6862900449933387776138) (lf 5839151175) (lf 3391869) (lf 7748371183765775745046)) (node (lf 11879702701) (lf 6375989279) (lf 1144003926154002462) (lf 11879702701)) (node (lf 12685058205) (lf 1974449) (lf 1144016570873266234) (lf 12685058205)))) (node (node (node (lf 1335443) (lf 17114325167) (lf 16712114393) (lf 1117009266760155220)) (node (lf 114908697059469) (lf 1071971074416656582) (lf 3309875) (lf 9297942731852075089960)) (node (lf 87421510402190) (lf 5973385241) (lf 963859940119330832) (lf 111061680865316)) (node (lf 134153036538020) (lf 16712081639) (lf 810743601377476654) (lf 134153036538020))) (node (node (lf 110511187435657) (lf 179225630408775) (lf 1711436586065756252) (lf 7379382255796850196496)) (node (lf 1237015) (lf 14027432137) (lf 3457359) (lf 9371909852132142661672)) (node (lf 10920724719606218129416) (lf 50033349713947) (lf 900827138058944536) (lf 134153707094086)) (node (lf 12416622745) (lf 16980517069) (lf 1116991674574110772) (lf 12416622745))) (node (node (lf 95117487743115) (lf 181424653697099) (lf 3219847) (lf 7600842268271616311320)) (node (lf 972878684850667656) (lf 8929206034056095482002) (lf 3375473) (lf 82472901722126)) (node (lf 130854635831471) (lf 6241820749) (lf 783715955963707422) (lf 130854635831471)) (node (lf 1548349) (lf 140203773255855) (lf 900827140340645946) (lf 1548349))) (node (node (lf 113809185431691) (lf 44535523139655) (lf 3408153) (lf 1080963976596946972)) (node (lf 1946378253) (lf 103366625961301253300994070) (lf 3359103) (lf 137449020801046)) (node (lf 11879686313) (lf 1585318752055656528) (lf 900812295390167080) (lf 11879686313)) (node (lf 16980091037) (lf 2007157) (lf 1135017070347386952) (lf 16980091037)))) (node (node (node (lf 73733) (lf 1441185969646010416) (lf 136905573990584) (lf 1135024766928781398)) (node (lf 114910844559497) (lf 1712209) (lf 3506497) (lf 1135007172930797608)) (node (lf 1351843) (lf 14564384981) (lf 1116982327450206224) (lf 115459727441956)) (node (lf 12349530262) (lf 16712081577) (lf 927837191689322542) (lf 12349530262))) (node (node (lf 900812294652502148) (lf 1035945575865442498) (lf 16980599029) (lf 9297843639466133225488)) (node (lf 118208171548823) (lf 14027399313) (lf 3391835) (lf 1135023666544738388)) (node (lf 828759099802157192) (lf 138003407855819) (lf 783715955829489692) (lf 137453047332946)) (node (lf 16711622809) (lf 138554573144268) (lf 109963377926216) (lf 16711622809))) (node (node (lf 112711552966797) (lf 8634004080183119200394) (lf 3318163) (lf 7822320290746845429784)) (node (lf 50031738740763) (lf 7852433491) (lf 3506545) (lf 8781388847497343172622)) (node (lf 3288719401) (lf 6241755165) (lf 878304192522305566) (lf 3288719401)) (node (lf 4094074925) (lf 9372022478413690945710) (lf 927848738104918074) (lf 4094074925))) (node (node (lf 113811198828687) (lf 61028197556239) (lf 3473693) (lf 7822347314543632957468)) (node (lf 12617752730) (lf 118761685926086) (lf 734173610343907344) (lf 9003083047152732979222)) (node (lf 16174686377) (lf 1990887) (lf 954855490918711336) (lf 16174686377)) (node (lf 4228341791) (lf 8389566517) (lf 981896879892283468) (lf 4228341791)))) (node (node (node (lf 11074084997) (lf 1548473) (lf 140204713140467) (lf 1117024659922944112)) (node (lf 936845489248239752) (lf 5436448841) (lf 3342663) (lf 7822347321140702724136)) (node (lf 774711505958748292) (lf 14564368585) (lf 734173610880778264) (lf 9002956954059747770404)) (node (lf 3825639449) (lf 131956832010408) (lf 100067639058484) (lf 3825639449))) (node (node (lf 10403045515) (lf 14027399367) (lf 2089087) (lf 8855220860888101011472)) (node (lf 963857191877664914) (lf 50033618231379) (lf 3473761) (lf 8781289765007005958152)) (node (lf 12684992677) (lf 137453652033738) (lf 878304192388087836) (lf 137452510462026)) (node (lf 8254873627) (lf 1957999) (lf 117659959320662) (lf 8254873627))) (node (node (lf 7527046286980976582794) (lf 44535388921869) (lf 3482023) (lf 9372080980121890029592)) (node (lf 120407060603027) (lf 134154915848402) (lf 3424633) (lf 134149948997646)) (node (lf 7583703085) (lf 6376054863) (lf 963877533244899358) (lf 7583703085)) (node (lf 12685107373) (lf 1974511) (lf 981886984287633466) (lf 12685107373))) (node (node (lf 927837191354318991) (lf 131405666967755) (lf 3490079) (lf 7379454321087469649950)) (node (lf 17044242358287) (lf 118211594469526) (lf 810737552788455440) (lf 115459056353306)) (node (lf 1482805) (lf 1990819) (lf 1134999476013858856) (lf 1482805)) (node (lf 12819325111) (lf 136905641074869) (lf 963883583041880142) (lf 12819325111))))))
set_option maxRecDepth 524288 in
private def p14931 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1efe0b5809c8e9f083c223432b88920f420a1c143027a0892162c2890e9e095a118c23106560b1219bc3370f7e1fa412d4813848a08d2408c16d02991ec61d187b0900f0e24403408582ca0212402c15b100911de00e847688630d64218461b86be186a0e6c3a3039919861d186608f7f0eb43df448d87161232219c35908651fde10487f68feb07ac3fa47df87161f7a407c2110891203610881148e9b0c6c3a647b985721ee23dac1b70f69202e0d980cc90130ab404d480787be0e723fec21d04460642042c2a5010a1d943fe411f82ce0532010c0210282047a402c3c507b5200e103814c9003088c1108188890f11c4062443586b210d222cc161004a068422c8487025d00f601e82588eaf0e8c1ef87568fff0f7c1e947fd82ca0f6a077c3a301dd1fee1d3803d04ce0962262c131023d1036262840c8ff30b5c38c47f7817604423bec09b0efa02723fac05701f51d3e3a787c70f111fce11a82a9046d1fc60f281888fdf07b40b381448fdb0964153825a8fd70e941f4843708551fa615383ed09c21f0416647e783ee070424881028fcb053c03c47e382560e823f0c36903fa040a218c1db0861048e0108141024500fe01f8107014211f23efc24504651f7601b80310fb70c6415b83728fb3059415283da8faf089c11483c905560a3a3eac20d0796112a30dc36706ca157c108861a8fa7019c0fc81048fa30a841a78496827f080c089413b827e04ec112440183d210023e7c0410516095a3e6c21102251e6e107879a8f970e341ea47c9854e0a4a3e3c3190ee91f160f080e301ed1f0e0b781df04491f0618b83728f7f0cdc12c47498406039408843a987520e243a447bd841611223ddc329036e03423dcc179013d1ede18c832701811ed619480cc8f670dec1ce47b187120f7c1cd83fd077119861ef8389039a083c1e841cd87120f7c1ea41cb80c2016c0b8809c831f072c10c81cc831b063c10f818c86570cac136825a80c7018c0be46458cc202c432247af858e0d023d6c37d06fe109c072842888ef022c01940f181e21d8c22f84768ef700fc3bd447583b6012c23a447d81f6039a0acc1590206021c22f847c824304ac09047ab87460e0a3d4c59d0782166a3d3c4e709291e963a987650ec51e8e12a833e8f431274093479f802a0002261c3a509851e761d3803d04ce095a3cdc3cf08951e6610681128147028c165444d87da0cec05282cc845f11341174797840e06a40c9424f84e6093a3cac203038d1e4e19d80a509c11e4608b83828f1f07740e3478d867610b23c5c1e502ce08923c4c38d04651e1e0c284ca8f0b0c8c066412182fe048222ec45d08191e0e1ea817900f912360988245073d114e1c5823280c71234229405f80c6000c02f478188521dfe105844a8efb007401b474d8356105a0ccc5bf032f066410d81968c9708fc324c24106e513a61cf839b036a105a270c3ed059d02360468058892311fc24844af895e12ea26ec31b082d13560c981a9017d132e22a848f02f513260e181c50449131e0f780fa898b137427384308987045c3a444ad8c92192a14fc34f053d124e0d684ac88ff130c23f4001892600021c3c4d5070d12be26a84ae8953135425444bd89c212f225ac4e10969128627084a0897f13a425f44b789d212da253c4e9094d0e1e2658386897f131c1c344bd89920e1a1b7c4c506dd12ee25f836e892f12f41b7449589760dba10bc497042d116624a82168003116400044c1835a1d3212bc22904ad0b2e11582ca846b089c11a4233844e08ca166c22b05990b3e11582ce84b708a412d42598452096208fc117023d048e08b8122893707ac2604499842e126c24c477b820e01ea0a9c03f0ef505460a8821d02a5134e152836f097e1354269875288a7114c00044a3865a094e251825289c704a424ec45509051136000849d09c611323bdc10701011de622d81288eef0ae40bc809c8c9f0a9c3274775855e0dca3b9c0b702291006200843c8867076c21947718422112a3b7c0b903521d9a3b6c3190ed70aa41b94769872a0e5c01a429f853e098a234c36f08d204123b3c31d01991d9626b846b898611aa3b1c165054a02123b0c22707160e0a243c4d5090d11c627084708ebf0e8c1e8475d87120e7223ac47501e11d6e0ad83dc8eb302e406741d987e6076225cc36f010a117c25f446988f212e222fc45f08d113c6267847989e211e23abc38907a511b61bd839a809f013c0094121822e0482231c46308d91d5622f84d28913118c244475382ca0a941ee41d983b210d2273c4e909cd1d460b183dc899b00fc07644b1858a000425884cd08a51d3e1c6823685870cb4161474d82de046c09b4237844e08da125c2af049500ee01d805c8e97088c10d814c8c9301ac03486488e930fa41c1464f84aa0a42325c64b00ce193a26fc117026d117622e84de88eb0dbc23a84e90975130602b80f888c31184260836e8957130c25544ef89e213ba3a3c25506811d161d283bc89b705bc0f2811b028912b60f2816f0449122e1d28382890b0ea41c6838288e70f6c10b84d309aa125222bc4cf08a313c425640d980320364000845108e51156000845708a9116e242823108b6127a077c3890705036607780d889030524094444f82f6122c2278481024d1236266848c89470004251845189b611423a1c2730461) (q (ReplayFast.packedGroup 6 0x18c4314806d0c551916322866c85370d7c14d88be8987130c0c4438f871e0e0a33dc07b104201f233ac1850e3d19ce37a82d70de50d5e0c286e886ab0a8c24a434f869e0d541a883530ce90d561a7867306b21aea1a7c34f06aa0d5c33d479980e21e621fec1e907f921be05485a68d4f0d7c1b086a68caf0d3c18584bb09520a7a320c65710de190232bc029004a195a443c8870e550ff60d883fd031501560f38054912b0c6444a48d985620dca420c3e9074a21023afc3890ebd1efe15482b700f51c5e15687be85830b9c160405f80be0ef401d848a8d7b1ddc04e808d85660eea01cc0390119005e00c80170d791c1e1988706842f0dc414841d7825a1c5a0aec15d03ae085a46bc37104d511d614c847491ab0a9c1b948d3843208840a648d181da03a40f080fa8f7f01d43df48cf834a064c10c818a919b091c01948cb81d222ec075424385ea090c11a48c9812201ea1b6c21102210a2e145814482b3019c0fc836b06da0562430c29b10c1231e039880c88af06cc09b4411900a01b40fc841084fb0a741e2880508ae09f23f7c20f089113c61db87ef077512163f084f10fb10b1624282c4918b0c641b948c38fb21d9415241b5836a089221ac1db086923061b2829b08c122fe1ac87a7086522f62078372820707dc08141b7836e0ca406748bb8406045245cc329036e105a430c35f10c121ee18a8460854b0a9443d48b7863a0dca458c1490dc11d7e1ef875e914f0c943b5452d914e14b4279460587da167a20ac5970c060f0c30241ab83561052454c3cb029d10462788104835722a40db81b1036a00c420881ab0b3d00c60038031056e00da454c8a9036a06ac0db88b0916b0dec1f1839e9167148c01284fc9163149c4528025056e1402457c5c30f4a1402456c37d06f60f8c1ea44118822045c1f648ab85560e7a454c1b5035615aa20ac41506e515be013856e8a5b00a429648a7804a00ac28348a58ad600ac2db40b18b7e02c42a945438156029c2a148a386c60da430c48a1822e062243cc00f0016063c1008878902320441e8484b86fe003c425444f8302113a44fc37b046a0bd4415489d8352226e1058192913316fc11685b6912f05a40a64895863620f2449c421076d212e18f831905951e261be837b06e61dd41f083b708420f42141c78905060dca3cbc00f017e1e5c0614625815a02ac28e45b18c4a18441fa85b0835f0dfc08b818d035e212a448c37b064e06cc426488f82de137a431c863022522360f181c88ff3179c1e385928e2f1fe438b488b8792111a444c1bf0df1221e16b872683bf045c0b781de84f7045c0efc1df0289093614c824d04f522160b3814e908f200c2cc4837906e1cda2c3c00f00160774423404b87e21032024c0490096161a441c37b073d22061be8117076e05cc0a2487f80e60f24149487d86ba0cd614c83349003045c400478f84061e3a43dc165010d1216006800b090921e607481e103911b0e3f98372891707bc07b43ed83020614361404f84560fb200ec227003a045c24581310166013c122c2450069049622d812490ef001c0048382898b02fc0d480d08917007c26243ed87da122a3c8c68f0d4a01b434444cb8302132a1d1c3a30f2121d61d2838b0f2121ce09b839e90e304dc1d0486f805618ca436c1b30ecd21ae190841690d30c841654867863a0c8c165486582361022431c2090182043a25bc0c102210cd6126834b092a12dc19a4861845a09f242fc3df07120e7a0cac0b50352065242ec5290a56004a2abc16f028903860b8814481bf038406f80128aab15542ab801290b705ac0a6485983c2071a42bc05301f1065610481948eb30ae442b474183ce062239fc1eb044a05bc0b880308e7b06a43ac47098e0a1c2419783310e7d1c263a0870786661cf2382c7090e0e0cb438242fb85fe0bec18c823290af05e404d4817840e05b4112437787760edc0f6843c86eb0ddc1ba82cd059e0c5c40b485589b60e7a425c84b0805214e155839a90730dfc41c485185620abc23640cb8192032c427c3a1109b0e6c0bb84de909707a40c4441388260ca406080bf109308240c94847831e072410180e8908b07740c4483f86f606b40d883a08b47168c2d2822d0b5113a61bd84e8875b0524394417b871605ea02ac05501f502ce1c580b2866f0eb419b4805853a2012413c043104d208e0218822808308a4020883e86571984195484383be071a420c437084d20fe0bd837b00250a2e08b848a82f70a2c0bd4745886e1d1241ec3df073520ee1c784048f9f0fa43e74827875a209a411c3ad104520e621b8404906f0cbc39a4835886e0eda091c123004205fc095844e9067069c0c9481f82720eea409c49d09011fae21b88330fd51f3e21b8408816720d440981310166207a090c4550906123c090417b84661f3c11b4121824e04840bd47cf8f8e1f3a41ac131048a20d440f42dd85ba101a41ac7b5074120ce2138831840a112a162c3ab058920be0df87148e3b061438e43cf841e0f3c223482d84d20dca415c28506e520a619e87fa904f0cf412c4731837e1cc2412c2030221093e252824e901305d4404471980361c62411c33d04b508c624f84b30461202e405803490430834088481f800a091401b481d862e0b8240dc247006920660f080f6902f1fb41b9481585c20b2a3f4c20d0229) (ReplayFast.packedGroup 6 0x102c2d7412f86fe003c05f88671029046e20585ca81bf0dec11a832706f61b0a051c3b107a5021e043856706fe0df421480a3035611642a940a381461572043c55d0ace021c051c40b0ac9021e2a9800f032e02fc21b88b880ff09fc140815080530c0c01485e880af038c42c4055855a00d2022c4150f520f1c1e286228057091c3dd402986160c143034021850e0dca008c20f040210a2006c3e9086e100c3e781b10c560794450801107d210dc201800d074a0e3a008c00d0f9e18ac1f48437080606c41d283ef08320edc20788d50146004408d83830ec203bc1c88475004210a43b8885508960dcc0a081f3052e00ac17b82fd089a02bc24d81c504fa02a402a84ad008a01fc219821509d600a431640458d66193432e80450ca100ae1f484370f9e0e9420181b1001a046c1c180ef08ea0edc207802106e610ac14b8429089607cc31588d510aa05043b883910146004420c802b00ab07940d881890f76047401a402b87de015401581a100ae01fc05486b680ff076c21984eb09da1d5424c875102ae058431f40578c8a0712015c4ad0056195202ac05501be126a015c02b02c200a42758057086a191a022c367082100ae14c8635060618ca010c3e9086e1f3c20181b10c560084102813a8053117c3aa80870ea200a432c402180421f3c1f48437080606c431583a5076e103c00688d5072a050408d838301de11d41c880a300220fbc420829d00560a5c1b9402b8fea06c41ca81e5083201140b1875100fe136426880650912139c14d84ad0342062408c812f0c8200ac01280570c850a763da87bb006a000c002807d01860a6e10180e50225011632986b5015219ba010c7cf07d210dc20181b10c5600841d283b7081e003446a8141023603bc3b0883110820dcc13282f7089a0b24022813b82761fc203fc29d0ea2135c26884e7086a1acc35b829b061e02a41a988c10cbd01161ca81e50406062403f811d008a004a13ec6b7086613ac3aa87510d6907160e2827d0ce10c3e187830b0cb50a761ee84d709a211ac273829d00ae19c214ec6390c82021a13ec42f00ae0dac33c86770cd6104433141c589d61d543a8866e82830acc1b9411b886e0fa4201800d0f9e18ac0f281b106f6130a051c1e503620e4c261401187d210dc201840f074a0edc00687cf0c5607940d883ef0832028c08d83830ec203bc1c88475028210a44208395038a0dcc14b82b305fa02bc0088203044a055413e869700ae10d4334427d89d61d541ee8694828310643b8885505ee0dcc17e844d052e0acc057849b002300441b5814109a2139c21786a506ce1a220a0c14106ce18f43a986a282831a1c3ad867c8023004433386990c7a1a8c34f86a506b20c2c269401182820044358868f08221a220a0c6830d1a1044355401180ae0044272830b08f219fc34587d30c75046e21b83a5076e0dec3ba839e814700341f4843708060e941f7841901460e441c185750af215fc2bb857d053a0d7c0a040a386f20fa421b87cf074a100c0d8885f08ea18ac1f784190146136c14b811b10aa09f435086850d361aa435683670a0509f613e835f06c61a0213ec69302821a94358869d0d1e1e44116827c8237136c14b849310be0fa421b87cf074a100c0d88475076e18ac1f784190852071428886a70d2e1994348811b0d25144635086af0d361aa435683650a070c2c00844db886e0e941db83e90f9e100c0d8862b004209aa249c85f074a0fa43f540a3886e0e941f487710852210435d80a30e9111d63c0845983fe064a1cac2010f150de61f484370806103c1d283b706ab09941b9429b8cb602a435c42998c6a189c318862f053618da125c35f09ce092a114c841086e0e941f484290f9e18ac20181b1067a132409e88d6838b038c24d41418606004208dc30b117d03f607e82e301f302c4293405786a210ba008c351002100860f281410311004624a84e7085d00363e7862b07d210dc20181b10fe21f3c31581e507d210dc20181b1023605cc11281f3072a0e5c1ef83b3081e003402b822b0022089c1d283ef0832046401080f9038a10a43c087d710aa0bdc3b8808101861d643da822906f20d5429585e50bae173c29f85d306260a6445f43558a060d3c1aa84e7085e17221aac355049607542f743798c360d8c2ad4355849615c422c852e84970c141aa4229869e157c2fa86170c1217fc28885eb0bba151c1b380d5061611d20e2c62b023610dc02b87cf03ca0fa420181b102e608941158229040a0d04420411b87d210dc315822906f20e941db811b10ca00841cf82af04d5046e21b83a5076e0fa4201840f04520de431587cf0362046c0e2839f048e1c7c1f4843708060e941db87cf0c56103c0f2821d105a05120e2c62b086e0e941db83e90806103c3e7882d09b5046e1d283b706f2046c1cf816f026d046e113824a80af1f3c31581e507d210dc20181b1074a1ba41db86f5038a015c41087f080af0794249811b00ad2156107878a90430044006813b004203ec102821101cd015e008800d043a0814108814500ae039a0e2c229074a10dc1f48429038a1c7e0a1826a8deb10dc1d283e908061f3c31586e9076e0abc134837910a91ba61f288bc8d770e9421b83e90852210407283408cdb0f7c225462b8e8a0e9421b83b905620fa445e84028c530ba42df44ad895a))) (q (ReplayFast.packedGroup 6 0xed4214842704060394421430386fe0df43e1816f085207b411242ef810e06ac1b882df082d0bae447839e85bf0df441a42dd86fe0df406e80db0859021e015804b010e06560ca811a845b01dc0a8411b82361712043c37b045a00ac025800f000e1ecc15e80c1119a0df408b837b07360aa41e881f7010e045410d821d026d046e08d85be857b082441941f7841a07da043c00b06f6021c03e429d911e0eea131c00f0016108421180ea845b0adc1cd416d86fe0df406e82bc81e305bc4414049809203c20afc11702ea00b409b407189be0352026c16d029d00ae025877107c6012c1088771005606ac111837b06fa013403282ea809b00ac0d580710c3e057c10f822300961dc41df838106fe0dec026858d0516011c042404d805606ac038861f02be012c3b883bf009a21442fd404d809a0212038c04b04221dc40388371001e0b7412e82ef050e0aec116878909c108b6015815f04c6135c23582dd05de0194181804b0ee20b94143825d045a0efc1b8829705be0c1c02387630c060a741af824c860f09741be811709e10c0e10f8223022e184c3b18047009a05142c442df860e0c3416f860685df012c1088771005606ac111837b06fa0bae0a6808707a90b7613184d7005608b41b8829706fe003c1be82dd0be60c1c1db8421059e17dc1ad846106920b7c2f842dd8356214215ec0db0855098e0af804b0ee20efc13187d90c25098e0af804b0ee200ac1838263077e1f640d588510bf1098e0af802b00961dc410f8223077e098c12e87d9053b0df4449861c84c7097414b837d06b60d2c25d84a9103e0d2c14b838106fe0dec3ec858b0516011c131415f8056012c108877100e2087c11183bf06e20a5c1c0837f06fa0dec287851502be13ec145882d076e1424210851306b60d2c14e84d707b10a760d58517052e21ec279824b836603520afc515077e0a5c1be837b0272057c1dd83db054e0abc26783d50a16141c228874b00ca2182038c2b900e108b6025877107c200ac116800f06fe1084167804b03561dc41b8875d035a0b72116c02b03560dfc20281ad01a900ae0258771077e0844007841903260f8c03882ed07de08b43e684b700ca0a1c1648225053a10e4015837b052e045c157839f026e008c125849b06fa0ee2125c2bd049613d428c850b0a0e0d64218835f060a1e9a125c8c30a92188430185ed06b2092c218422d80961dc410883e300e20dec1be82eb054e0abc42883d5073e05a40a6810704590bae025877105da08441f1837d05d60bbc1128439076d0bbe0b3816f115a0aa445a402b80560aea175c04b05d61dc2176c3e306e20df41bd841709d21d7414e82a902d20f52175c3e305d30df41dd407186fa0dec15682e900e20f52174c37d06f60ab442d83d4849b09341a584ae85cb0a1c005837d06f601f415c83d485930a1c005814b012601f215ec6130a1e18543ec854509a2139c218429d87c6045c1bd875d0736091c09b422d800e045c1bd839f026e1ed401942158016045c0b48137119205320fbc169029d05fe0bf854f00d613da0bfc06d00d213f2080c2b9000e1da206fc00b00f20ab404040b1869a0d2c2a0408785520e6a025c087001e037c02582970202021c1bf800f032e05fc15e879309c20b2c210842503ee02c417582e5042a10642e388bf0a75085607b821f0f0907e61be82a705560eda0fbc1970016154c2da81f70b761e6c15685910a0201e403386ce83ef154c0fb81f90d9e01b410a41f98aa60d8c00580650f7e04142db847b060a08b425a82ee82ff065c1bd804b0fe604040fc817f0dd9085603485910a02083c42d41f986f6012c3f982c90201012e080837f001e0dec10a80c3009607e411a837310ce0a74164c62905da1cea14ec37f001e219c194811706f60a7437383a10256113a14ec2e70de10a660d7840683f3012c0eac32706e5012e1bd804b046a0904361404b842a149c14c85c503460404184855306c6012c2db837b07420e6c0bb80870162003c061811703aa16ec3cd83c90b22112c14a81f90436019409b81050046121c23d41d5845a1bc2025c299010e085420c829d084210941b98301063e149c2e285bd0b8e16d40d181d506a2012a14ec101042a02c400780c301fa17041b9831f0b7a0afc379416b801605aa14cc215020202c400780c305320dca0b5c14f02a205ac03d429986fe003c08b8321081e0b2c0c686730b4e09f60c0835681fb212c1b940b181fa02c428f4215801e08540d480bf032d085644d808683b70c9c06541c191220e82080c087001e066406fc0c3113a02fa06ac37b07420ad43d94087810e037c30c81fd1146003c20c85bf032e02bc05f81a908b2064c2ed8219038216a40e8810101a6035407b8544838306a40c98219114104060808491038106c62f3840b0bc505fe17382e90dd5037e04380df032e046c2e281db036210dc0cb811b0b8a08540bf81b103560dfc1be842708120c8406687c50a4e029c29d4215823617140d58117108a167a0edc0df032e046c2e2837d06fe045c21483fd010e06c41fd87b5032e07162de859f0156149a0d8c1ab032e0dfc00788b9082e03f419082cb025f19cc2de40df86fe003c1be80c3017e06a422c8429086e003c05f88b90186045c467813b01be04bc0b082e702c7060438e4161822e060433a413b8b66) (q (ReplayFast.packedGroup 6 0x200409b4087800e01c4043803303721eb401581c3863606ac18441b980560c6c1b981ab00e20df4108844b04c622d41f1888f077105c6015831b0356045c0c683fd03120ffc3d68219089a0446225828305ed021e01c8071000e00cc043856b02c206b4293853b014e167a043c07106f61f8a038c02b001e002c1be831906e60ad415781db0222021c0dc807101d60eec0ef80d480e3021c088802b06320dcc15a81db06fa002c3b682af06fe045c0388795085a1f34278807c80e30c641b98221043e05c403841b9822204f607a816701f5021e015837d06320dcc15782b5112600ac18c8373055e0ad41be83bb00561db41be837b06320dcc15a83d1010e04440ed838106fe07b4145816f01a90446015837d00160c641b982af056a001c02d83b705de001c005802b06320dcc157805d027a0ad41be83b700b607ac02381db0386044405b82970eda00e41088421044a06e4181811300ca01f40fb83bf060e0c34042861f0a6a180c12685f8861b145c279850b0a12093618a835d04990c1e28980850c390c0e108837d06f6041c08f83d50895056e0ad816509f907c60d581c50055076e0d5802b06320dcc15782b5038b0b7c26e41c380560c641b982af056a045c16f818c832b0c3c1bc41718632091c1b9411180560c641b9823f05f902b61bf837d021e203445d878c809708340a74039805602ec0cb402b80560dcc056804b022200e20b0c37b10990446007837b10920cd201cc04b00560dcc01c8111043208241b6819502360c8407b81f0828716ec2c883c70b95032e1bd80ca807300ac1b9837b0072050c19481da8287003c0258039021202b40b0403980560dcc1bd8039048208d201cc14300560dcc056837f022e05c41938325063e00e40c681890872100a01cc0ad009600e40858191038905c601583730096050c0e18321015a21240b881f18a4e079629d80a90b7900e601c802b001e002c148833d1195070e02581c3015a212408d41c3809600e41bd8211038505c63c9802b06e60c8c1bf8329035e101c056804b109207920a1c0390f2600ac1b980ad00960dfc1bd82dd02ce08440a18329064e0c8c4508235080e05c40c881e58b3e06041834171820e0a4441480fa8287012c16e81670072050c08381708387112c1e4839a82e3012c10880fb008e05c41e4844a82e3012c10880ad032201cc03288ae828702b4025800f101a027e42480c0807302b4025830d021600e404f822506b2112a04fc03900560dcc0f2804b061a042c05688230442059c1318171000e0c94194800b06fa050c46b83b7072e00dc04f88a900f905c6015837303ca0c8402581670072098c0e1811703e200340c6416783de05b201cc04b061a042c41182dd0f5a10ec003802b06e602b41be822502ce00e446b83e70775059e005817102ce01f20f2c04b06a6079421b87ac83cb07941a9837f00960c3408580ad00560dcc2258359044a10e42028403063e1ec20f2c35306fe012c186810b015a0c0c2258359044a07b40f2840486070dec025830d021602b4181836b07390d4e025830d021602b4083819106a6046a1b5c37f06fa0ec40b984c908510d4e08b818d06d60dec015837306a60c9c1cd4353861a012c085837b015a041c0c8802b06e60d4c0e2436b80960c34085844b0faa07321acc00b06fa0dec0a58782861b00ac1b9804b061a20341b580b506b10dae025830d101a0844056800f02c3064c06040ab82c202ac2984161822e05840b1827905ae0e3a13cc11704f209cc0c086d486b30dec007833581821edc19480ca861b012c16e802b06e602b41bf837d061a0394214884906e6065408b811b07fa0c84187859e832b0ca40ca430d801e002c07588cb08b203040ecc329023502b601580ad03aa02b40d9830c81fb14b427c856f0a4102b60d580ad0096086c00784b7034e0dec1d081ab015a012c10d800f043e12dc0d2883900560dcc07e831f01ee0c3c0ec40ad80560dac056800d03af0c7c1b940ad822e06341b5879300560dcc18f81cb072220a4015835906d6012c0d58373015a001c18f83010f26034c005837d08320e4c16e80dd02da0e5402e83bb10fe075c2f885fd10fa182a0ebc30103ae15e42bd8573066a15d21cac3af0f650e4e1c8802b06b20dac02581ab03720dcc0568007001601641c98107032d0e4e111837d04921af21c8c02b06d60dcc18f821f01f60de418f830e86f30de429240ad83560d640dc80ad032d0e3e08b834f83021c820ebc11703ae09241f641d9863e072e44385a6815b06ac1ac87b30096041c057837f0702087c111837b05160dac0158373063e0c04003800b07620ecc0b6834f0396008c0ec85250a6602b428e41d98356066c062846f09ce07641bcc86f0a710766053854b03b2153219ac35f06690dae0d5834d06b306ac0d3835902350d8e1d7839a86b3069c0d6802b06e60d6418f81c486b3086c1bd81ab107a112a1abc5c10b7221f42dd4353863e0e6a1a6c37b07410d26039877c861f18942a18532861b0dec0d583a086170c7c1d04307822e19d43148356838f087c10d837f06fa10a421380e5038d00ae1f2802a810f0dfc1be84290406021a177c2dd0915021e1bf800b06fa10a421380e505361e5403e8221029d00ae025802b010e06ac1b8837d05de0c1c1dc8309886e105a183c37f06fa) (ReplayFast.packedGroup 6 0x4401c802b06fe003c005837d022e0dec09f815102d601ec10c821b0402083c0c5842d011a0dcc3e080ad067603dc1b9831d0329023615c808c828316842d285510b020d9c0e987e6827f00e402c800b0072020408b81258dbe0e1436940ad863a02f417d40218b1e16940368550802300ac01087db002101662a985bb00da1642008c0590042004404a802b06f602b4070839a815b0ec401580590042004404a8373063a0c5c18d805102720652008c37b015a004444780a3043606ac41e804c8023016401080ad0e2e0044047802b06f60932070c31b06e500460088150815b008405680590042014401c802b06f6037c1b9831b07420c7418b84c1032902b61bd87770135028e1bd81c7111d008602c802b000e002c1bd802106360c7418c803301460e841cd888f07620ecc10d805b00af112c02b40a38056021c010401186fe0df41bd811f0022110c1d883d0810f0dec44a4021807200ac171800b06f6021c1d880a3004202b40a3811f0cc210dc136876d05060e7c09580e1024a0e1439740e1824a045c38640ad80560df41bd83d50eda0dcc27482a705bd028e015808707620dec051876d03860e6a051c039001601ec0a88093010e0ec40518045022e1b5c02c8047086e1b940c1818d027d028e04383b106e6028c1da82ba8147021c1b983b1048e0abc051821b0895028e015888f038a1eca010c02100f5021e1b983e5010e016202bc37f06fa109c02b8428810f0df441683b680b300e41bf800b06fa0dec02c83b3076a02b4051808706e607e403d83d50022047a051c087014502b604380590eea02b41bd83b3073d02b608b8059076a0dfc1be81df02de10a40a282190895028e0a0805881370b1c236408780b20ecc043802a80b301641d88173110209ec10c837d06fe19b421440998dc6024e0bf85590a16019c2cb4059805601641b9808786360c64236405985be0dfc1c0837b06fa0edc0f6828b005605bc11184dd01a900f607083b68073016401c837305660adc15c81f108d900e601c803d01ba00ac18e8317022e00340b8403d80560c6418d803d012600e414d837f00160df41bd810f0f9a0bcc214834106c6095a01ec09300720a6c02c802b06fe001c005837d06f60ab41b98071007a043c3cc81130f9a0bcc17a8219085203dc3a382950146018201ec0070056016404982ad00e20dcc01c800b06fa0dec19e80dd0526085c17a88c7010e1fa405683d280730264003802b00b2024c01c82ad00e20dcc0b6837d05ba014c463803d05ea085a04cc007005601640498039055a01c41b9816d001e002c46582f50ff60a42038c373063a026201cc09300720164108802b0ee605b4003809b0eee05e43ee813500e1026e01c809300b2084442d837d06f6059a01cc37d02da0dfc216803906e6016415c82b706f6026c26481c783560e6a04dc2b9056e0dec0ba839e8133026c04c81750fb900e60b682dd012600ac1be837f085a080c3b9830101a600e420c835700560c5c08b822902e306340ca416d81260dfc1be81130f9a080c216416787aa1dc209ec21f0605024e0158093027a0dec13140e1822e07b4070413d80b2059c045802b01260c7418b8117001a063409e819482cf01641bd802b01260c64003831b001611b43dc83a102c2071c17780ad87620ebc030409380b20dcc15b82b9012602440ed4071801e002c11284c902ce03aa02cc16d0056016418e8373016e01c4005837b0736035415583e3046607dc17c807d015905b60158059016e1ed2041c0830f4a119c2f6860d0bf2129c14f413f89fe1e942d640878f5a0dfc1be836d104a10a202cc07100560dfc1be811700b2021c0f3813f03560c6c0b883fd06e61e3c214821108961f341648224827f01c40038033010e04461bd883f109d021e02c807100560dec09f82dd010e1134088816d06e6098e44a87708223084418d8110810f01c401587c1010e05b40d584dc82db0dec1f2839a810f00ac02c80870f8207bc03883fb01f6001c005816d10a201720b6c37b07620e6a09fc0590916021e02c8071000e00cc015837f06fa045c0b68087062e0dcc09f84050356206421482110f9a112c1648137116906e618b81b8827f20740154087800e00cc015837f022e102407b8221043e04dc131405980e2001c005808700b601641d980f181e204fa163c1ab05d507960b7839e82730dfc08b84030319021e08b8139010e06320dcc2c705b5021e09c8071000e00cc0dc811706f6021c1fe83a0810f00ac04381390f1e01c4003803303720dfc005837d085210ac10887cd1106079420187c10f5e0aac158825683cb0c6c225837307960b9209fc00703c904e609f8139000e01c40f2c03303b7045c1bd846d035621ca09fc08700560dfc005837d03b60c5c1b982ab0562095c3d782e1027e101421c8795085a1f343ea807c827f00ac1be800b062e0dcc15882ab04ae1ebc1bf83fb0856109c101813f08960f2c03e41db83b600e40f2424d86e60c6c1d041398446093409c807105ee00ac26e800700660c0e1bd884e849b01c41bd8303049a05bc0b9839e860700e42c142f780560df421b800d0e8a0ee418b88d8849b01c4003803300560e041bf837d022e0dec145827b0432087c21d813708520934131c4dd06990936015800d089622d43e041db8072149a0dcc117035a)))) (q (q (ReplayFast.packedGroup 6 0x12e43b1831108ca178c23c81ab01ea02bc3b340d786fa045c06b40278626009c1b78463054902a6008818f0b6a00440c7807f0b26081c3fb811302d501fe0368011031e003c003800b06fa051c03f87f70102037c03c810f0eda0c7418b885d0bb2044c10c8197113e0bcc147834304b2215c054411386361db41bd88330741043e06f837280ff00440c785b480db00440c781df0b6a065c03f800f037201b40c3876d06f622ac0c3806d00fe003c0a480bd0226087410d876d06e60d2418d810e830f01b403f800f029202f4089821d04361db40038117026e00cc156837305ea0c6c082c10505290526036876d00fe001c0a482ad055600cc44181a709be0874419414980da1db41b982f5063605240d3834c829301b41b9831b062e1db4171807f04da0dfc08b819304320874087877d025606242038187024f116c093410f80fe001c08b837b006621c203fc07f0df1035e02384f080ff01fc06b81c703e200440c781c481af00440bf807f01ae03fc008818f0bbe0dcc03f8011031e0c7419185db0bb20afc39340d78022002c1be83430fd901fe0368011031e0dfc007886706e6035c1a2807f04fe077c0ae859281af01b41bf800f10ce0dcc008818f00160df43f682cd021e05240c080d7080207e206bc5a10aa2035c2d541498022063c08b882f0e2a1c3c19985de80db077c0a4800b06fa01b412b825b04ca03fe008837f001e0d0c433837280db00441a28011029203fc03681a9088a0c744568372835300443f7406d8022063c007800b000e070c2aa806d045216d207fc149001e070c1bf82cf01fe030c0d4800b0022063c00385550f2e064c105806c838700440c781c70bbe0524106810f86fe003c08780b7059d0526008818f06fa0dec0e1821704c603dc1eb81490baa1fe40e385df0e721ccc199870081ef003c1be837b02a203dc4084149842e098c0e1837d06f605241eb823084c7004400787cd04ab1ef405e4149802205240df87350dc222c412a41498dfa1b440a4825584ee165a114c37d06f60544469874b102e0f42036c011031e17541be837b0b260f5c3fc806d0db9085e0e18011031e085c11483450bbd08a6007800b0022063c08780070aaa1754114859300da1b8436883330db508a6008818f045216d210bc10f0022085c12a82290aa6035c381841d0fde172a12ac10f00220df41bd8255037e107436880590f7a0f5c2ce81490e01095608780110dc2065c02c4217838600441a282168463004438081bf0e7108a63fe8802842f065c2e040ff80220d1c0c780ff0bbe0836008870503e31c1c008883681ff00441a381f1037e1cd439b86ef0dc20cbc07f856083e300441a386ff0e061bf4368832d0c0215842e0806d0ffa211a0e1c01100160df412d81c30685079e02280930d7d070e1be800b04ae070c1aa41db913216ea0e1c1c303b6077e008817e83b700440c781970b6902a6054853c83a721a41b9413f800e0dec1cd83a1079a053c09f8032839b004422241c780220d120e2c17f0bbd061e08b818d0022063c0c381630b41070e1bf800f10ce0bcc0dcc863017d06d6102844683470a041b9419d857201f20c5c4c50185061e39886fa830b01cc01940a5814a0612027c0110716013a0c2c04306720dd20c1c449029a0f5a0bfc8890e5905e60c3867482e70a241d581cd0ebe0f7c3f782c5083e0edc132864908a503160d180c482e305bc0da416d85ce08c20aec3ad0db105060ce815c80730b4401c40f583fa03d2014c2d1005104f61c48894820b0e2441e40a1814202fa07bc20d040e02f2056c00706f600cc09f83cd073502ae0d185c481170dec45540538312101a010c149022e1c42008c02100220bda01cc0ab0b620fc42d7402b8402225a010c02b0072014c043802080a7022c1b94039805600e40108053088602b4043837281ab0b3417d40ad815a088c17640ad86e220cc007800b06fa0bb40d980bd015a0a0c17e40ad8eda0c643ed837305fa01ec15a814d0f95014e015805306320dcc1be800b0eda0ad41bd802100721efc1ea874b05d902ae1fc85b081170084008837d06f60f841e8805f854e0eea029c85f0043008402981a700be00ac3a6837b118a0e8202fc02100a6069c015874d01a9015e134805c8043014c3bf8021043a064a010c0ad06fa0dfc029822503fe10a4216820700ae00ac3a680110072001c08b837b08321dbc08280f701f6034c19e833b027a0eec02f82b90fb61f041d084df01160a4c3ef80210156058c2fe8279030a0d3a010c021028104f61bd813c820b06e4082413d8f8e0d8a082c76f032903d61b48104815b014c10c819280af045c46740538022001c00580ad00a603d402e8061055a04f4149882701ee122c10c8056827b00ac05680070022002c02980f500ba0ab41b9831d06361db423b813d015a001c008800b00a603d402e802b055a0dcc18b806101ee11340b3c8870b7904fe03a815081eb03d401580ad00a6004408b813f06e60c5c18e8170827f0df409f414f822e05a409b821b029d03d6029801106fa03d209fc2ab077503d626383bc80a702b401c800f00160a9c0b3805301ea09ac12a88d080a7059c01580ad054e0dcc18e831b0eda001c1bd80530066213c01c800b0436088c3f2813e82cf00ac05682a706e60c7418b811702e104fe13387c8815b) (q (ReplayFast.packedGroup 6 0x17403081b302be01c403a80770b96140401485b706c21f4425082a1023606dc011823c80ef065c2dc4075832e017403081b30f0a16f2038c041033101861a687b500b9015602e806100aa0ca41a6405580ba0184045821b000e0dcc02a80ce80c301740308373065200441bd806d0735018602e81b306e2033202ec07500ba0814045405d80ea01041bd805d00ee0ab411a837d06e6018414a802b0ffd018603a80a9008201c402e811700ee05d409b8061000e061404e811a80eb01c402e811700ee05d409b8061004e0044007800700160df4051819700ea0894053818501da039c3d1873f03de0ef204ec19701f20272053c175022a20240a680c480eb028c03b82ad00e2017408b8175026e0dec0208235004e065c03a80ad0736084c08583df052901d60cb80a300ee0ab41b9805d00c20dec0208235072e0c8420780a700ea1fa407c812e814f009c1be837b04260f4c0858294814701dc156837300c20dec0208011118e022c10580f900da0e6c04ec321081e04ba045c011089101de038805d000e00cc26f821d002208840e487fd02ee055403b8449011620042cf408b8b2216dc29385b50b9614042e182a3033e07d40e883c308e501c602e80410022086c0d581a70892046a030c37b00e2214c1bd837f0082017403081a7035a022c00782cf004e0ce41658235022e0a441b982d90c0a02c410f8027001e001c00580de80c301c4007804106fe0b3c013833900ba0dec11a800702c200cc1cd82ad00c101c602e8041000e0df40d5839700e20a9c15680330539022e020805d06fa008c04581ab072e01c4447805e8117003c020837f059e009c19c837b046a0e6c155806187be0a3a02ec197008201740308073000e00dc031c0f500c501c61bf800f03a5018e07c86c080c3001c01b837b01fa0e841cf82ab00c10176003803700ba03f41bd88830556065c1d08061822e0dcc207818d0c0901761bd8041046a00441be82ad0e2e02743bb821d052a11241e9404186f60104126808b008321b40208007004e0044007800b022e0dec030837305560a9c156803301460e6c02e81ab026e08741108115039211f2030c3170636065c0208117014e018408a8219031206541bf8407004e003c06e82cd02cd0186008837b0636029c0b0839b00da001c0208371006601c409980ad062e065c1bf8117018a06ec03082190312101c21e85bd00721c640314061804e00440078007001608943e181e101d2018432782f10f450316013800f0016039c10980f2814f0c5c18081970022086c0d68449018901060cb80d706f6029c1b9831b0082213a07ac8a50a4d03ce07982248083029c06b804104320dcc18e8477022e06241b98317063a012607d81948083029c1b9831d000e00dc06b8133062e089402081dd03c20652020c0a706e60c740038011089206140248147004e003c2668041009a0ce43ab828e80830044007800706fa0bfc020833e81bf061423b847c81af06ac1bd83a10356086c024814700220dec0d6839b00a2222c1b98301062e031610f801103560dfc203843d0162066c2e285b50b3e172c2de85c703a20fd420d8351081902a605881ff0321012602482e304da1de203bc11702d204fc0d58136809b0bc4415404980ee008c0268065004e034c00880070152164c2ca80490a460614189810f0a9e04f40da859d0fc211ec250823a81630044062404980ca009c0698011000e0c741b9810f05560a9c156810b01ca036c2cd803509fa07242cc8537016206cc3e181cf009102a60038075006621b401a407780ee029e1b8828505f901de0cb8011001e001c1be83730152010417880a7067e01dc2c840c58436087c0e44077802201dc43c40a986e60c5c18e831b06fe045c054404d832e013205fc85306e501360dd80a7009a0c7417e404d817e0dcc14382ab055a001c019837b009a164205fc31b027e1642054c111027e163c2038162814f009c008800f000e0df4020882b05e20cfc0cb84cd00ee1642013c01102fe009a03fc1e9027101e606082bd069901b61e4844480a3002c155819c804f00440c78027101e16d43fb88490152176a013c011031e009c2f387bd0b69009e007800b0022063c036843f0b6a065c028808101be0dcc01385db017e0ca40d84027804e01b41b98011031e0a340e385df05e61c22028c00f001600440c780070aaa01b403285b5032e02bc07a847b08e211fc0fe8027022e081c3cb814b032620cc05c821f035606942b6885d0bc6168418a80c50282029c01285850a7a14140288144804f01b4008818f00f2009c03f85b4804f00440c78445004e176c0d881ab109216d203cc011031e16d4008818f004e176c03c8209088e064c054c1ab036101e601380790123003c26a819680f300440c78027001e002c036837f06f6086c10380df00f2065c05f80ff02be0b3c2ef8091064e0ca41d0409180da068c106407f80160204103816a804f00440c7807f0b2601b41bd80a906e6009c15c82b7012201360a7839e804f00440c780270baa01fc2c9874f0bce01b4032800f000e002c33d807b0a0a04340fb80b7009a15b442e85e1004a0f04461402781520dcc14b8011031e01fc2c9874f0bce01b4032800f000e002c0d1876d055a0aac153822d068a173428285e10ba215542ef816506960da4013852901ae) (ReplayFast.packedGroup 6 0x12c0a68041023604041238045073e04ac014837b046e045c030844f0e35012e0158097000e04cc40d4039855e0eea015c02b0096014c02a802906f600e411b802b022e1ed41b98323064e017c0d780650b3d01560cb802b0096014e0648372809700ac0ea837b00560dcc19481c0808300a4013801106fa0dec0848182807322dc015403780b200a4100804b02d500ae029837d022e00e40d58055006e0e5c02c8137073200ac23b827b077100ae01c80e100b600a41bd8039006e0e5c1be805500560f540208027040a080c0ff8045014203e41b9840f0ded016e02a8039035600dc1cb837d00a61f0c1dc4059802201d201bc055007200a400583730642016402d8081006d016e02c80270022080443c806d01c6065202cc0270022036c0728587032900de007803906e60c6c02a81ab08b203040038059006e22ec031405980ba00e202ac373001e009c005805501d600e402980590356045c3a0832506420dec014823306360dfc08b8409032e016c032c1db02c5016e0cb859e80b3003c18d8027001603b40d5809e80ab00e402a802701ba0dcc1908117032a103c0c640558072038401380a106e60c8402c809c80830fbc01c8053022e063402080550c220fdc2d3405580720fbc0208059022e063416b8179007201640d58055082d01661bf800f01c20b2a02ac02906f60c9418d82330b461cea020c1ab10d500e602a819700720dcc02a80bb00a600441bd880f057a21240d2830b00810156029837f001e045c02a80c106e60c5c201806480ab016401c8055004e0374008880f02361f040ca40598072014c00881390f82203c08d405580720dcc008880f00b2046a01cc05306fe045c02d87c106e6100c0c6803900ce0bcc08b818d00aa072a033c19700a6016c3e0837f0806045c032c18d0072045c0c680550b3d016e01380a1032e0dec07c805300b6009c0508029046e075c37580618052076a02dc02701420dfc201819701f2045c0c6827d0b3d0166014837f001e0dec18b80d480a7014c045805b0052009c02c806100ca019c1b98319063a01a408380f700520dec1be83d702ba1642034c37b00520dfc013800f022e0bec16680dd032a01fc0c481ad0699019e030805b02350196030805b0f82046a030c05300b6064c0d3806106e60c7c1a6406180220dfc10f81a5080e10f202cc05300c2016c013801106fe003c00580e703de10f41b980670f82101c02c81a503250166033831d06020044005800f004e018407381ef087a0fbc01480d30b76149c2e285b50b96154c1b280ab00b2040c22e847a80b3154c01485bb00ca01a402c885b0a01019e048811a80c30044446405386e601840088219087a016c0148027001e002c029831705b201c43ce833f00ce03b2038c061004e014c18b821900b6003c00580fb01ce019e0ff82050235014e0088219087a086c02d837f022e014a030c20900b6084408d8011043210f410d805b06fe045c3e0805280bf0dfc191829880bb0c941b9405b917a045c1fe8011087a07bc1b9832906420652014c027001e00a402e81ab00c2016c033807106fa0aac02f407180c2016c003807100220dec1d881ed087a01cc1b982ad0066026a039c05d0052003c18d841280e307e4030805b00ba06ac0148027001e019e1b9831b013e0282030c8a700b9016e02e83290052009c008800f000e002c1be8073016e0dcc15582a7055a018402d80e703f20eec0f1807080c301741948373054e0aac1be806103d60eea030c05d06520dcc15382ab06fa045c1bd83bb00c207940a2406180ba0ca4039837305560a9c0308029016e0ab414b80b90356011c06880230a02004403383cf00ee05941ee8765011101de30686230bda158c2fc83690cad019e04180790ac6019c2cd407380ba0ca41b98077000e01cc1568035054e0aac14b802900460174057802701a6003c1be81f9077601840f784c702e2011c0f981090f2e030c10580790c26188c2f685630b361454182836100ce0564234407982b60f7426b846b09560224283850d053e142203bc00700e60ab401a82a70556002c1be811700b607e41dd81ed0aad01ce3dd805c80c30a9c155805d00220df40fc83fb06ed0176053805d000e01cc01b813500ee00a41bd8073048601741b8802700f2041c0824039807201842d340798052001c02e8073006e045c095807706f6090c136802706fe003c05080bd05c60c5c17988330432228420381cb024e058a039c07901460174014800f0eee01cc05e834d034e058203cc07706e201740148027001e001c03c831d05ea00cc0548161034e02f40838087052902a602e834c80f301740148027001e029c03c80a0814f01dc02e80cb0051028e02e846c80ef01741bd80be80eb087411081c880e309ec10e81c880bb0aa41b9876d0052009c00783270f6e028408488330052003c3db831f022e01740d2807f031101b600881dd0391017618f837f080e00a4013876d064e0284084800f0f6e00443d9888b1092087c21e804180820174030c0390b620fcc307405d86fe101c02ac11703021c4a020c13b0b5100a60cb80290eda00441bd804102560154192811b00da0e7202ac76b00510106014876d0ad60e6408d82a900220dcc2248117043608741248136805300a40cb805d00aa010415381d906e500a602a8041032e))) (q (ReplayFast.packedGroup 5 0x6c265400b801608d2007c01f02621f7c00e848d048a01bc3ac400b809a08ca003c00b005600441578007056600cc00783711015004601f802906fa002c015824700420aea005c02b00160f8c029800b805600a4013800b06fa0dec01f802d073e0adc157801102a201ec085888507750046014802b007e0dec016839f056e00bc01180110ad222cc01286c6805b00fc017802b029e00b415b8034805b008c2cd800f0052009c0698011001600b427e807d022a111c2a78093008a12142ce4023806200ac0058147005201f40288022806b00ac1bd82b902ea0e6c0d584de806300a40a3802b115a0572017c00f00560dc406781b7049500962228044801f00ac1f2800f00470df4015837b056e045c1cf839b02ea06ac09b8021812a023401582b306fa00f2007c053001e008401582970052009c008800b06fa1dec0a88045004603c4157823f048e095c01786e301260094084850b09f213f428d84f30a2a20140ab836503f60684267847309de073c22081c9037a1412012c029004a165c2b488b30d9209d43654025805201ac2988575004a1b1a017c0530052009c3bd802b004205440078045004603c41238117111e05bc10f81a7028a170c2808047010a164403585ba804700a402980270ef6054400780450042008c003802f00661b1a017c02b06fa00e2016c02b000e086c10e88cd09bd003e00884470422003a011c117005a008c010802b000e002c1748851035604dc110805700220df408b83b907fa10f41fd8048805b0084015837d005a00e407e402d804200ac01880530052009c3bd8151005a042400781e6805b05440148011088e0114363400f804200440078254804300ac014800706fa0dec0108037018e00b415782b1056600d401783d107aa083c10a402f805600b415980210052002c03d815101260ac4020402d804200dc01f800b005200ac01687bf005e00ec0a880930083073402286e2807700a40138011001e001c005837d06f60f441ea88d3041e072408f80e7007603ea016c02900560aec0168882807f0f9401540378042012c01b802b05720dc439e83e3001600a403d801102a2111404986e3005205440a1403780a600dc0a88021005200442228045013200ac1bd82b708da06ac0204037804200ac014802702a61dec0b58037011e086401f4053805200441be837b0655012e007802100560dc40c5404182be0e7a010c02b06e2012c010822301a100860138109020e0534025811708ae02d4008880f0082015402c85910042014c36340598052050a02ac0290286045c35f86d700a704b42b5404b80520dec05b8027021202d4083802b0116) (q (ReplayFast.packedGroup 4 0x1b32000c001003e0482000c6c5001e006c001800107d2089c43a40018006003c08c80070e4e0fbc000849d02e61ca41d3817b09021b62000c72d0d9a1c9419684a3000212c41af84b3094a0b0c12882d305aa097c013400380161b3400b879f09660484391800d05a2000c00280090026008412e8729004a0b0439283370e4d004e1f483a510ee10dc3a2802b023a20ea005c6cd07de046425f8015001608ac1f58023002a11542478723003a004c0bf817c803b1ca400a8001093e1c940168029004a08bc00e835b04be098411c8494801704641f784bd00021c8c396872700161be40178725074e010c0b6402f800212cc16184a305a60b54138826f092d00b639282730e5100ae1d2883480531d0c3944027870e12ea00ec01504a5004e052822b0025002e0df833101b1001e005800680371e1c3954013874e0072007c0150d99001e009800f0026048c00b80068027001c00d870a800f013c0138227071a001c1d183eb0025001e02786d9071600a40158227000d00ae00981250053204c26587108027115424187a1025204ac0a3885f100e1d5c120841704361122007c0b3044e007c0078012800f0fac003400b8716192c005402782ba138a012c001049d001e00387aa8047001c0774021800e0ea2009c0070025007600383828023) (ReplayFast.packedGroup 0 0x221c2c09180010032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14931 : (runProg 6 (evenMask 217) (s14931,get4 s14931 0) p14931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h25 h34 h50 h67 h74 h83 h85 h89 h98 h110 h111 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u10 := (R (R (R (R (R Z7228 u21 21) u34 34) u74 74) u85 85) u98 98)
  have u19 := (R (R (R (R (R Z7568 u21 21) u34 34) u83 83) u85 85) u98 98)
  have u59 := (R (R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98) u123 123)
  have u27 := (R u59 (R u25 (R u19 Z1375 19) 25) 59)
  have good : Claims4 f s14931 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u96 Z1600 96),Z2991,Z4630⟩,⟨(R Z352 u67 67),Z2007,Z3500,Z5200⟩,⟨(R Z747 u16 16),Z2242,(R Z4002 u27 27),(R (R Z7430 u21 21) u85 85)⟩,⟨(R u25 (R u10 Z1315 10) 25),(R u113 Z2520 113),Z4318,(R u25 (R u10 Z1315 10) 25)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1649 96),Z3134,Z4714⟩,⟨(R u65 Z443 65),(R u48 Z2045 48),Z3654,Z5391⟩,⟨(R Z933 u114 114),(R u112 Z2280 112),Z4058,Z7561⟩,⟨(R u32 Z1430 32),(R u116 (R Z2678 u114 114) 116),Z4426,(R u32 Z1430 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u116 Z1852 116),(R Z3235 u64 64),Z4861⟩,⟨(R Z562 u67 67),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3762,(R (R Z6767 u21 21) u85 85)⟩,⟨(R u118 Z1140 118),(R (R Z2343 u110 110) u111 111),Z4154,(R (R Z7753 u34 34) u98 98)⟩,⟨(R Z1490 u21 21),Z2795,(R Z4494 u27 27),(R Z1490 u21 21)⟩⟩,⟨⟨Z298,Z1933,Z3337,(R Z5061 u27 27)⟩,⟨Z653,(R (R (R Z2188 u74 74) u98 98) u110 110),Z3861,(R (R Z7117 u21 21) u85 85)⟩,⟨(R u32 Z1218 32),(R u48 Z2407 48),Z4234,(R u32 Z1218 32)⟩,⟨(R u96 Z1548 96),(R u118 Z2869 118),Z4538,(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1604 96),(R Z2997 u114 114),Z4652⟩,⟨(R Z379 u16 16),Z2015,Z3515,Z5206⟩,⟨Z762,(R u48 Z2249 48),Z4014,(R (R Z7452 u34 34) u98 98)⟩,⟨(R (R Z1354 u74 74) u89 89),(R u116 (R u113 Z2602 113) 116),Z4346,(R (R Z1354 u74 74) u89 89)⟩⟩,⟨⟨Z160,(R u113 (R u65 Z1704 65) 113),Z3153,Z4734⟩,⟨(R u10 Z472 10),(R u112 Z2061 112),Z3675,Z5397⟩,⟨(R (R (R u19 (R (R Z962 u3 3) u17 17) 19) u27 27) u51 51),(R u112 Z2287 112),Z4078,(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1445 96),(R u113 Z2718 113),Z4446,(R u96 Z1445 96)⟩⟩,⟨⟨Z261,(R u116 Z1864 116),(R (R (R Z3260 u111 111) u123 123) u128 128),Z4923⟩,⟨Z600,Z2122,Z3778,Z6852⟩,⟨(R u19 Z1167 19),(R u48 Z2349 48),Z4174,(R u19 Z1167 19)⟩,⟨(R (R Z1514 u85 85) u89 89),Z2821,(R Z4508 u27 27),(R (R Z1514 u85 85) u89 89)⟩⟩,⟨⟨Z309,(R u118 Z1966 118),Z3395,Z5081⟩,⟨Z666,(R u59 Z2205 59),Z3875,Z7317⟩,⟨(R u96 Z1232 96),(R u48 Z2411 48),Z4258,(R u96 Z1232 96)⟩,⟨(R u96 Z1558 96),(R u113 Z2924 113),Z4566,(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1608 96),(R u116 Z3093 116),Z4666⟩,⟨Z386,(R Z2025 u111 111),Z3595,(R Z5353 u27 27)⟩,⟨(R (R Z773 u80 80) u111 111),(R u48 Z2259 48),Z4028,(R (R Z7508 u21 21) u85 85)⟩,⟨(R (R Z1407 u83 83) u89 89),(R u116 Z2662 116),(R Z4374 u27 27),(R (R Z1407 u83 83) u89 89)⟩⟩,⟨⟨(R Z188 u67 67),(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z3181 u64 64),Z4743⟩,⟨Z519,(R u112 Z2070 112),Z3703,Z5413⟩,⟨(R u116 Z1031 116),Z2314,Z4090,(R (R Z7659 u21 21) u85 85)⟩,⟨(R u96 Z1452 96),(R u118 Z2775 118),Z4462,(R u96 Z1452 96)⟩⟩,⟨⟨Z287,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3321,Z4977⟩,⟨(R (R Z617 u74 74) u80 80),Z2136,Z3827,(R (R Z7070 u21 21) u85 85)⟩,⟨(R (R Z1197 u83 83) u85 85),(R u48 Z2360 48),Z4202,(R (R Z1197 u83 83) u85 85)⟩,⟨(R u32 Z1520 32),Z2834,Z4518,(R u32 Z1520 32)⟩⟩,⟨⟨Z334,Z1988,Z3434,(R Z5136 u27 27)⟩,⟨(R Z695 u16 16),Z2217,Z3881,(R (R Z7353 u34 34) u98 98)⟩,⟨(R u96 Z1241 96),(R u112 Z2481 112),Z4276,(R u96 Z1241 96)⟩,⟨Z1570,Z2958,Z4594,Z1570⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R u96 Z1643 96),Z3105,Z4690⟩,⟨(R Z401 u80 80),(R u48 Z2032 48),Z3619,Z5374⟩,⟨Z883,(R u112 Z2273 112),Z4042,(R (R Z7528 u34 34) u98 98)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R u116 Z2674 116),Z4402,(R (R (R Z1412 u83 83) u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z221 65),Z1827,Z3191,Z4761⟩,⟨Z548,(R u112 Z2076 112),Z3758,Z5772⟩,⟨Z1095,Z2339,Z4138,(R (R Z7684 u21 21) u85 85)⟩,⟨Z1463,(R u118 (R Z2782 u114 114) 118),(R Z4478 u27 27),Z1463⟩⟩,⟨⟨Z294,Z1922,Z3327,Z5017⟩,⟨(R (R Z643 u5 5) u9 9),Z2165,Z3832,(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u32 Z1209 32),(R u48 Z2364 48),Z4222,(R u32 Z1209 32)⟩,⟨(R u32 Z1532 32),(R (R (R Z2861 u52 52) u54 54) u64 64),Z4526,(R u32 Z1532 32)⟩⟩,⟨⟨(R Z347 u67 67),Z1996,Z3460,Z5174⟩,⟨(R (R Z721 u80 80) u110 110),(R Z2237 u111 111),Z3986,(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1247 96),(R u113 Z2513 113),Z4290,(R u96 Z1247 96)⟩,⟨(R u32 Z1580 32),Z2965,Z4606,(R u32 Z1580 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1601 96),(R Z2993 u114 114),Z4634⟩,⟨(R Z375 u16 16),Z2009,Z3505,Z5201⟩,⟨(R Z748 u16 16),(R u48 Z2243 48),(R Z4004 u27 27),(R (R Z7433 u21 21) u85 85)⟩,⟨(R u25 Z1316 25),(R (R u113 Z2521 113) u114 114),(R Z4322 u27 27),(R u25 Z1316 25)⟩⟩,⟨⟨Z141,(R u96 Z1652 96),Z3135,Z4718⟩,⟨(R u65 Z447 65),(R u48 Z2048 48),Z3665,Z5393⟩,⟨(R Z934 u114 114),(R u112 Z2281 112),Z4066,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u32 Z1432 32),(R u118 (R u113 Z2708 113) 118),Z4430,(R u32 Z1432 32)⟩⟩,⟨⟨(R u65 Z238 65),Z1853,Z3252,Z4866⟩,⟨(R Z564 u67 67),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3763,Z6803⟩,⟨(R u118 Z1141 118),(R (R Z2344 u110 110) u111 111),Z4162,(R u118 Z1141 118)⟩,⟨Z1502,Z2796,(R Z4498 u27 27),Z1502⟩⟩,⟨⟨Z299,(R (R Z1950 u34 34) u54 54),Z3339,Z5066⟩,⟨Z654,Z2189,Z3868,(R (R Z7133 u34 34) u98 98)⟩,⟨(R u32 Z1219 32),(R u48 Z2408 48),Z4238,(R u32 Z1219 32)⟩,⟨(R u96 Z1549 96),(R u116 Z2872 116),Z4542,(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1605 96),(R u59 Z3005 59),Z4654⟩,⟨Z380,Z2016,Z3555,Z5330⟩,⟨Z764,(R u48 Z2253 48),Z4018,(R (R (R (R Z7502 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R Z1355 u89 89),(R u116 (R u113 Z2604 113) 116),Z4354,(R Z1355 u89 89)⟩⟩,⟨⟨Z161,(R u113 (R u65 Z1705 65) 113),Z3156,Z4737⟩,⟨(R u10 Z475 10),(R u112 Z2064 112),Z3677,Z5399⟩,⟨Z989,Z2295,Z4080,(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1446 96),(R u113 Z2719 113),Z4450,(R u96 Z1446 96)⟩⟩,⟨⟨Z262,(R Z1866 u98 98),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4929⟩,⟨Z601,Z2133,Z3780,Z6859⟩,⟨Z1184,(R u48 Z2350 48),Z4178,Z1184⟩,⟨(R (R Z1517 u85 85) u89 89),Z2822,(R Z4510 u27 27),(R (R Z1517 u85 85) u89 89)⟩⟩,⟨⟨Z310,(R (R Z1972 u98 98) u110 110),Z3397,Z5108⟩,⟨Z669,(R u59 Z2208 59),Z3877,(R (R Z7334 u21 21) u85 85)⟩,⟨(R u96 Z1235 96),(R u48 Z2456 48),(R Z4266 u27 27),(R u96 Z1235 96)⟩,⟨(R u96 Z1559 96),(R u113 Z2927 113),Z4568,(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z1624,Z3094,Z4678⟩,⟨Z389,(R Z2027 u111 111),Z3613,(R Z5356 u27 27)⟩,⟨(R (R Z774 u80 80) u111 111),(R u48 Z2260 48),Z4030,(R (R Z7509 u21 21) u85 85)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R u116 Z2663 116),Z4378,(R (R (R Z1408 u83 83) u89 89) u123 123)⟩⟩,⟨⟨(R Z189 u67 67),(R Z1814 u67 67),(R (R Z3182 u54 54) u64 64),Z4744⟩,⟨Z542,(R u112 Z2071 112),Z3706,(R Z5685 u27 27)⟩,⟨(R u116 Z1034 116),Z2315,Z4094,(R (R Z7663 u21 21) u85 85)⟩,⟨(R u96 Z1456 96),(R u118 Z2776 118),Z4466,(R u96 Z1456 96)⟩⟩,⟨⟨Z288,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3323,(R Z4998 u27 27)⟩,⟨Z618,(R u10 Z2140 10),Z3829,(R (R Z7083 u21 21) u85 85)⟩,⟨(R (R Z1200 u83 83) u85 85),(R u48 Z2361 48),(R Z4206 u27 27),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u32 Z1521 32),Z2835,Z4520,(R u32 Z1521 32)⟩⟩,⟨⟨Z335,Z1989,Z3445,Z5158⟩,⟨Z705,Z2219,Z3974,(R (R Z7355 u34 34) u98 98)⟩,⟨(R u96 Z1242 96),(R (R u112 (R (R (R Z2487 u80 80) u110 110) u111 111) 112) u128 128),Z4278,(R u96 Z1242 96)⟩,⟨Z1572,Z2959,Z4598,Z1572⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u96 Z1644 96),Z3109,Z4692⟩,⟨(R Z403 u80 80),(R u48 Z2035 48),Z3620,Z5376⟩,⟨Z920,(R u112 Z2274 112),Z4046,Z7535⟩,⟨Z1413,(R u116 (R Z2675 u114 114) 116),Z4406,Z1413⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1842 u34 34) u52 52),(R u118 Z3193 118),Z4789⟩,⟨Z557,Z2079,Z3759,Z5800⟩,⟨(R u118 Z1134 118),Z2340,(R Z4142 u27 27),(R (R Z7734 u34 34) u98 98)⟩,⟨Z1466,(R u118 (R Z2783 u114 114) 118),(R Z4482 u27 27),Z1466⟩⟩,⟨⟨Z295,Z1923,Z3328,Z5019⟩,⟨Z647,(R (R Z2183 u98 98) u110 110),Z3854,(R (R Z7110 u21 21) u85 85)⟩,⟨(R u32 Z1210 32),(R u48 Z2402 48),Z4224,(R u32 Z1210 32)⟩,⟨(R u32 Z1535 32),(R (R Z2865 u52 52) u64 64),Z4530,(R u32 Z1535 32)⟩⟩,⟨⟨(R Z348 u67 67),Z2001,Z3463,Z5176⟩,⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R (R Z2238 u111 111) u123 123),Z3990,(R (R Z7425 u21 21) u85 85)⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u27 27) u57 57),(R u113 Z2514 113),Z4294,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u27 27) u57 57)⟩,⟨(R u32 Z1581 32),Z2984,Z4610,(R u32 Z1581 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1602 96),(R Z2994 u114 114),Z4646⟩,⟨(R Z377 u16 16),Z2010,Z3506,Z5202⟩,⟨(R Z749 u16 16),(R u48 Z2247 48),Z4006,(R (R Z7445 u34 34) u98 98)⟩,⟨(R u25 (R u10 Z1317 10) 25),(R u50 (R u49 Z2531 49) 50),Z4326,(R u25 (R u10 Z1317 10) 25)⟩⟩,⟨⟨Z158,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3147,Z4722⟩,⟨(R u65 Z450 65),(R u48 Z2050 48),Z3670,Z5395⟩,⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R u112 Z2285 112),Z4070,(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1440 96),(R u118 (R u113 Z2712 113) 118),Z4438,(R u96 Z1440 96)⟩⟩,⟨⟨(R Z244 u85 85),(R u116 Z1854 116),(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z4909 u27 27)⟩,⟨(R Z590 u16 16),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3764,(R (R (R (R Z6819 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R Z1142 u85 85),(R (R Z2345 u110 110) u111 111),Z4166,(R Z1142 u85 85)⟩,⟨Z1508,Z2797,(R Z4502 u27 27),Z1508⟩⟩,⟨⟨Z300,(R u118 Z1953 118),Z3392,(R Z5076 u27 27)⟩,⟨Z660,(R u59 Z2199 59),Z3873,Z7167⟩,⟨(R u32 Z1221 32),(R u48 Z2409 48),Z4242,(R u32 Z1221 32)⟩,⟨(R u96 Z1556 96),(R u118 (R u116 Z2878 116) 118),Z4548,(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1606 96),(R (R Z3078 u52 52) u64 64),Z4658⟩,⟨Z382,Z2019,Z3559,Z5333⟩,⟨Z767,(R u48 Z2254 48),Z4022,(R (R Z7503 u21 21) u85 85)⟩,⟨(R (R Z1357 u74 74) u89 89),(R u113 Z2613 113),Z4358,(R (R Z1357 u74 74) u89 89)⟩⟩,⟨⟨Z184,Z1770,Z3157,(R Z4739 u27 27)⟩,⟨(R u10 Z478 10),(R u112 Z2065 112),Z3680,Z5406⟩,⟨(R u19 Z992 19),Z2312,Z4082,(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1450 96),(R u113 Z2724 113),Z4454,(R u96 Z1450 96)⟩⟩,⟨⟨Z263,Z1873,Z3319,Z4935⟩,⟨(R (R Z614 u74 74) u80 80),Z2134,Z3823,(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R (R Z1195 u83 83) u85 85),(R u48 Z2352 48),Z4182,(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z1518 u85 85) u89 89),Z2823,Z4514,(R (R Z1518 u85 85) u89 89)⟩⟩,⟨⟨Z320,Z1977,Z3399,(R Z5132 u27 27)⟩,⟨Z670,(R u59 Z2209 59),Z3879,(R (R Z7336 u21 21) u85 85)⟩,⟨(R u96 Z1236 96),(R u48 Z2462 48),Z4270,(R u96 Z1236 96)⟩,⟨(R u96 Z1560 96),(R u113 Z2936 113),Z4574,(R u96 Z1560 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1636 32),(R u116 Z3098 116),Z4686⟩,⟨Z392,(R Z2028 u111 111),Z3617,(R Z5359 u27 27)⟩,⟨(R (R Z775 u80 80) u111 111),(R u48 Z2261 48),Z4034,(R (R Z7511 u21 21) u85 85)⟩,⟨(R (R Z1409 u89 89) u123 123),(R u116 Z2671 116),Z4382,(R (R Z1409 u89 89) u123 123)⟩⟩,⟨⟨(R Z190 u67 67),(R Z1815 u67 67),(R (R Z3184 u54 54) u64 64),Z4745⟩,⟨Z544,(R u112 Z2073 112),Z3719,(R Z5689 u27 27)⟩,⟨(R u116 Z1035 116),Z2319,Z4106,(R (R Z7666 u21 21) u85 85)⟩,⟨(R u96 Z1457 96),(R u118 Z2780 118),(R Z4470 u27 27),(R u96 Z1457 96)⟩⟩,⟨⟨Z291,Z1899,Z3325,(R Z5000 u27 27)⟩,⟨Z621,(R u10 Z2143 10),Z3830,Z7087⟩,⟨Z1201,(R u48 Z2362 48),Z4210,Z1201⟩,⟨(R u32 Z1523 32),Z2836,Z4522,(R u32 Z1523 32)⟩⟩,⟨⟨Z336,Z1990,Z3452,Z5163⟩,⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z2224,Z3978,(R (R Z7359 u34 34) u98 98)⟩,⟨(R u96 Z1244 96),(R u113 Z2511 113),Z4282,(R u96 Z1244 96)⟩,⟨(R u32 Z1574 32),Z2962,Z4600,(R u32 Z1574 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1645 96),Z3121,Z4694⟩,⟨(R Z404 u80 80),(R u48 Z2038 48),Z3644,Z5380⟩,⟨Z926,(R u112 Z2275 112),Z4050,Z7536⟩,⟨(R u32 Z1424 32),(R u116 (R Z2676 u114 114) 116),Z4418,(R u32 Z1424 32)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1844 u34 34) u52 52),(R (R Z3207 u110 110) u128 128),Z4791⟩,⟨(R Z559 u67 67),Z2083,Z3760,(R (R Z6721 u34 34) u98 98)⟩,⟨(R u118 Z1137 118),Z2341,Z4146,(R (R Z7741 u34 34) u98 98)⟩,⟨(R u25 Z1473 25),(R u118 (R Z2785 u114 114) 118),(R Z4486 u27 27),(R u25 Z1473 25)⟩⟩,⟨⟨Z296,Z1924,Z3333,Z5052⟩,⟨Z648,(R (R (R Z2184 u74 74) u98 98) u110 110),Z3859,(R (R Z7114 u21 21) u85 85)⟩,⟨(R u32 Z1212 32),(R u48 Z2403 48),Z4230,(R u32 Z1212 32)⟩,⟨(R u96 Z1546 96),(R (R (R Z2866 u52 52) u54 54) u64 64),Z4532,(R u96 Z1546 96)⟩⟩,⟨⟨(R Z349 u67 67),Z2002,Z3464,Z5194⟩,⟨Z724,(R (R Z2240 u111 111) u123 123),Z3994,(R (R Z7426 u21 21) u85 85)⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u27 27) u57 57),(R u113 Z2517 113),Z4298,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u27 27) u57 57)⟩,⟨(R u32 Z1582 32),Z2985,Z4622,(R u32 Z1582 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1603 96),(R Z2996 u114 114),Z4650⟩,⟨(R Z378 u16 16),Z2013,Z3512,Z5204⟩,⟨Z761,(R u48 Z2248 48),Z4010,(R (R Z7446 u34 34) u98 98)⟩,⟨(R u10 Z1327 10),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z4334,(R u10 Z1327 10)⟩⟩,⟨⟨Z159,(R u113 (R u65 Z1701 65) 113),Z3152,Z4733⟩,⟨(R u10 Z471 10),(R u112 Z2058 112),Z3672,Z5396⟩,⟨(R (R (R u19 (R (R Z960 u3 3) u17 17) 19) u27 27) u51 51),(R u112 Z2286 112),(R Z4074 u27 27),(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1444 96),(R u118 (R u113 Z2713 113) 118),Z4442,(R u96 Z1444 96)⟩⟩,⟨⟨Z247,(R u116 Z1863 116),(R (R Z3259 u123 123) u128 128),Z4914⟩,⟨Z599,Z2110,Z3776,(R (R Z6825 u21 21) u85 85)⟩,⟨Z1148,(R Z2347 u111 111),Z4168,Z1148⟩,⟨(R (R Z1513 u85 85) u89 89),Z2807,(R Z4506 u27 27),(R (R Z1513 u85 85) u89 89)⟩⟩,⟨⟨Z308,(R u118 Z1960 118),Z3393,Z5080⟩,⟨Z665,(R u59 Z2203 59),Z3874,Z7313⟩,⟨(R u96 Z1229 96),(R u48 Z2410 48),Z4250,(R u96 Z1229 96)⟩,⟨(R u96 Z1557 96),(R u118 (R u116 Z2879 116) 118),Z4550,(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1607 96),(R u116 Z3092 116),Z4662⟩,⟨Z383,(R Z2024 u111 111),Z3560,Z5338⟩,⟨(R (R Z772 u80 80) u111 111),(R u48 Z2255 48),Z4026,(R (R Z7504 u21 21) u85 85)⟩,⟨(R (R Z1358 u74 74) u89 89),(R u116 Z2659 116),Z4370,(R (R Z1358 u74 74) u89 89)⟩⟩,⟨⟨Z185,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z3179 u54 54) u64 64),Z4741⟩,⟨Z512,(R u112 Z2067 112),Z3684,Z5407⟩,⟨(R Z1015 u52 52),Z2313,Z4084,(R (R Z7657 u21 21) u85 85)⟩,⟨(R u96 Z1451 96),(R u118 Z2774 118),Z4458,(R u96 Z1451 96)⟩⟩,⟨⟨Z276,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3320,Z4971⟩,⟨(R Z616 u80 80),Z2135,Z3826,(R (R Z7056 u21 21) u85 85)⟩,⟨(R (R Z1196 u83 83) u85 85),(R u48 Z2359 48),Z4198,(R (R Z1196 u83 83) u85 85)⟩,⟨Z1519,Z2833,Z4516,Z1519⟩⟩,⟨⟨Z330,Z1978,Z3433,(R Z5134 u27 27)⟩,⟨(R u10 Z676 10),Z2211,Z3880,(R (R Z7342 u21 21) u85 85)⟩,⟨(R u96 Z1238 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4274,(R u96 Z1238 96)⟩,⟨(R u96 Z1561 96),Z2946,Z4584,(R u96 Z1561 96)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z3101 u123 123) u128 128),Z4688⟩,⟨Z398,Z2030,Z3618,(R Z5361 u27 27)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u112 Z2269 112),Z4038,(R (R Z7524 u34 34) u98 98)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R u116 Z2672 116),Z4390,(R (R (R Z1410 u83 83) u89 89) u123 123)⟩⟩,⟨⟨(R Z191 u67 67),(R Z1817 u67 67),(R u118 Z3189 118),Z4749⟩,⟨Z545,(R u112 Z2074 112),Z3735,(R Z5691 u27 27)⟩,⟨(R Z1036 u83 83),Z2338,Z4134,(R (R Z7672 u21 21) u85 85)⟩,⟨(R u96 Z1458 96),(R u118 (R Z2781 u114 114) 118),(R Z4474 u27 27),(R u96 Z1458 96)⟩⟩,⟨⟨Z293,Z1920,Z3326,Z5014⟩,⟨Z634,(R u10 Z2146 10),Z3831,Z7091⟩,⟨(R u32 Z1206 32),(R u48 Z2363 48),Z4212,(R u32 Z1206 32)⟩,⟨(R u32 Z1530 32),Z2839,Z4524,(R u32 Z1530 32)⟩⟩,⟨⟨Z346,Z1993,Z3455,Z5165⟩,⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R (R Z2236 u111 111) u123 123),Z3982,Z7392⟩,⟨(R u96 Z1245 96),(R u113 Z2512 113),Z4286,(R u96 Z1245 96)⟩,⟨(R u32 Z1575 32),(R u50 Z2964 50),Z4602,(R u32 Z1575 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1648 96),Z3132,Z4710⟩,⟨(R Z405 u80 80),(R u48 Z2041 48),Z3651,Z5390⟩,⟨(R Z932 u114 114),(R u112 Z2279 112),Z4054,Z7549⟩,⟨(R u32 Z1425 32),(R u116 (R Z2677 u114 114) 116),(R Z4422 u27 27),(R u32 Z1425 32)⟩⟩,⟨⟨(R u65 Z231 65),(R u116 Z1850 116),Z3211,Z4822⟩,⟨(R Z560 u67 67),Z2084,Z3761,Z6744⟩,⟨(R u118 Z1139 118),(R (R Z2342 u110 110) u111 111),Z4148,(R (R Z7747 u34 34) u98 98)⟩,⟨(R u25 Z1485 25),Z2787,(R Z4490 u27 27),(R u25 Z1485 25)⟩⟩,⟨⟨Z297,Z1928,Z3335,Z5056⟩,⟨Z651,(R (R Z2185 u74 74) u110 110),Z3860,(R (R Z7115 u21 21) u85 85)⟩,⟨(R u32 Z1216 32),(R u48 Z2406 48),Z4232,(R u32 Z1216 32)⟩,⟨(R u96 Z1547 96),(R u118 (R u116 Z2867 116) 118),Z4534,(R u96 Z1547 96)⟩⟩,⟨⟨(R Z351 u67 67),Z2006,Z3465,Z5198⟩,⟨Z735,(R (R Z2241 u111 111) u123 123),Z3998,(R (R Z7427 u21 21) u85 85)⟩,⟨Z1307,(R u113 Z2519 113),Z4306,Z1307⟩,⟨(R u96 Z1599 96),Z2988,Z4628,(R u96 Z1599 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14931 ok14931)
