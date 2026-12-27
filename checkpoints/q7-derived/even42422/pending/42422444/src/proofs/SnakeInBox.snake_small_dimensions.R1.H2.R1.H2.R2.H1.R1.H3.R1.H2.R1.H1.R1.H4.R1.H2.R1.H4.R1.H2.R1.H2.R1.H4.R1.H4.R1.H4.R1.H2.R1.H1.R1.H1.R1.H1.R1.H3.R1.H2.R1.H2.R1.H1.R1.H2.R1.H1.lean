import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39262 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3490121) (lf 6567788577942053109796) (lf 1204359)) (node (lf 130304007577765) (lf 9371783744745506291740) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486246157188956235) (lf 9150566958536455831630) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1117020816129196200) (lf 134149546344456) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 96217938911367) (lf 3219847) (lf 9224317901636362715206) (lf 96217938911367)) (node (lf 101716973740197) (lf 9298239963929923944478) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9396297740) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 135249325637644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407194820755) (lf 7379409281792660979736) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001394393243) (lf 9297969756748374245422) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 141301337702422) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140467) (lf 8560090969007209201678) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 161631833489447) (lf 9297996766251510611992) (lf 161631833489447) (lf 161631833489447)) (node (lf 1564849) (lf 9371900852629469298742) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 1157540566243360838) (lf 14967070927) (lf 14967070927)) (node (lf 3522833) (lf 16510402630) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4899151881) (lf 3424597) (lf 7748524313849688014884) (lf 4899151881)) (node (lf 11745419407) (lf 6420223629252828135454) (lf 11745419407) (lf 11745419407)) (node (lf 15906480331) (lf 9372026971011221946454) (lf 15906480331) (lf 15906480331)) (node (lf 110016824881924623630434348) (lf 1107975677413720072) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 82209907429036952849072140) (lf 7600743184681767469072) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 9150404808059149271080) (lf 31339772698647) (lf 31339772698647)) (node (lf 981902380739747986) (lf 17248141326) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775538391) (lf 7453376395475658784780) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 103914386186381) (lf 7527028270378879615000) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107771) (lf 8043708253324154880046) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 1157540563290570778) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 11945787414) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 22542605918217) (lf 9150512885654113337368) (lf 22542605918217) (lf 22542605918217)) (node (lf 14228750536) (lf 8043708259921224646714) (lf 14228750536) (lf 14228750536)) (node (lf 729121) (lf 1157552661676752978) (lf 729121) (lf 729121)) (node (lf 3391773) (lf 137454523727976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294652559497) (lf 3260771) (lf 9224434976534976888868) (lf 900812294652559497)) (node (lf 11879686289) (lf 6862999530218191224862) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 134151224172660) (lf 6375989319) (lf 6375989319)) (node (lf 8523751471) (lf 7748542312855034740744) (lf 8523751471) (lf 8523751471))) (node (node (lf 30238650343447) (lf 8855220860888101011472) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161190) (lf 7896134297435675148328) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106587159) (lf 1157562552718147598) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372063017957968232630) (lf 90169483231246) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 86441664369572614550798350) (lf 6862972505321892069400) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091037) (lf 9372026949020989390894) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956382669815962) (lf 1157562554194542628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 137449289236506) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121808009) (lf 6862900449926877265948) (lf 97318121808009) (lf 97318121808009)) (node (lf 127007486173319) (lf 9298276008120105762874) (lf 127007486173319) (lf 127007486173319)) (node (lf 1712289) (lf 1157562559563251828) (lf 1712289) (lf 1712289)) (node (lf 3457321) (lf 1098968476816801814) (lf 3457321) (lf 3457321)))) (node (node (node (lf 918828892453732493) (lf 3457393) (lf 1107994371930243122) (lf 918828892453732493)) (node (lf 133602810945683) (lf 7600959365160463040542) (lf 133602810945683) (lf 133602810945683)) (node (lf 5436465169) (lf 891801246032773128) (lf 5436465169) (lf 5436465169)) (node (lf 9445818463007429755056) (lf 7305550241306580729868) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878685320454280) (lf 6198808653873847435288) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622837) (lf 9372026945722454507560) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 17248632906) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 8559982882616152113166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319069) (lf 9150395792063801491480) (lf 1319069) (lf 1319069)) (node (lf 12819292319) (lf 9372026952319524274228) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 891810593559330866) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 129753513033766) (lf 3318163) (lf 3318163))) (node (node (lf 1523886) (lf 9297933718055750565916) (lf 1523886) (lf 1523886)) (node (lf 13490512009) (lf 9372026963314640552008) (lf 13490512009) (lf 13490512009)) (node (lf 66527500509225) (lf 9224002615577585745928) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 7305649328194964455450) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 303117) (lf 3260747) (lf 8707610890496253411364) (lf 303117)) (node (lf 130303739076749) (lf 8043708243428550230044) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860593524939) (lf 9298239990318203011150) (lf 119860593524939) (lf 119860593524939)) (node (lf 7315742795) (lf 1044909887320145928) (lf 7315742795) (lf 7315742795))) (node (node (lf 783713206245908614) (lf 3375485) (lf 1126035160061395014) (lf 783713206245908614)) (node (lf 134702322573477) (lf 7600842277067709333544) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823505580115) (lf 738678858970333196) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576213) (lf 7453223273088327909388) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 981871590655615122) (lf 7895918115857467949080) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325083) (lf 9150404811357684154414) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978075) (lf 141303082745878) (lf 67626206978075) (lf 67626206978075)) (node (lf 138005018534075) (lf 8560181040999756775438) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 127005338443943) (lf 7896107267041817853976) (lf 127005338443943) (lf 127005338443943)) (node (lf 1548465) (lf 9298140897932261146678) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 1157554859894734918) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 129755928952906) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 8560199067492894195748) (lf 40134926082057)) (node (lf 3288719405) (lf 7379454321087469649950) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871693) (lf 9298239996915272777818) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 8560036922513145774088) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316511015049) (lf 8043483056850111528976) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107957927) (lf 8855274917277769089064) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1157522970298957838) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 9002920912068589207564) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8117414157133615939724) (lf 8043537104443686584344) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 9371873826633658515502) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 1157562553523453978) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067245789) (lf 15570108438) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57727112224777) (lf 8043744270026546003992) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 8043735281518988918842) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 141303754670162) (lf 1827033) (lf 1827033)) (node (lf 3359007) (lf 137455329034356) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5167521805) (lf 3211625) (lf 8560090982201348735014) (lf 5167521805)) (node (lf 16174686353) (lf 8043600158137004769310) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 1157502079175065608) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523472943) (lf 9224281838754483224584) (lf 8523472943) (lf 8523472943))) (node (node (lf 1252030385236410391) (lf 9371864802941729341456) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639543) (lf 8855392010868080934952) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 10335821850) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 111060204470286) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 7822203197156533583896) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 7527091336166825705524) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 1157536166049300518) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 111061680865316) (lf 1056895) (lf 1056895))) (node (node (lf 128104447385737) (lf 7822131141761518780444) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789254) (lf 8043708267617806041160) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1982694) (lf 76974940848136) (lf 1982694) (lf 1982694)) (node (lf 3440941) (lf 1062940778772611094) (lf 3440941) (lf 3440941)))) (node (node (node (lf 25840603766799) (lf 3178869) (lf 1107996570953531442) (lf 25840603766799)) (node (lf 133603213598867) (lf 7896134291938117009438) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436416017) (lf 945844441561317384) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 90169349013516) (lf 16443662515) (lf 16443662515))) (node (node (lf 50029859676187) (lf 6862891440528599253016) (lf 50029859676187) (lf 50029859676187)) (node (lf 9150418326558640242840) (lf 9371765739143089799212) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 15839010924) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 7453223274187839537166) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3020234789) (lf 7600878297068635340824) (lf 3020234789) (lf 3020234789)) (node (lf 17114325151) (lf 8855274924974350483510) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 1157540564901183538) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 108863597101106) (lf 3482023) (lf 3482023))) (node (node (lf 11068532865974057410572) (lf 8043591149838238384156) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 128106595147913) (lf 9371900864724097204300) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 6567680476157833232392) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473729) (lf 8707601877799440515098) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 11208351879) (lf 3457357) (lf 7305712384087305895972) (lf 11208351879)) (node (lf 3288719399) (lf 8855419025868775440412) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 9224065665972369047560) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354310790) (lf 3473789) (lf 1108013065238806602) (lf 927837191354310790)) (node (lf 9002857885867424759972) (lf 9150368779262130241576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211795902611) (lf 1157536164304470028) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641074869) (lf 8560036924712169029644) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1286173) (lf 9297870665461944008728) (lf 1286173) (lf 1286173)) (node (lf 16845856947) (lf 9371783754641110941742) (lf 16845856947) (lf 16845856947)) (node (lf 67626072694811) (lf 17248993302) (lf 67626072694811) (lf 67626072694811)) (node (lf 1135045111048782010) (lf 1107996568537612302) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 127005875364007) (lf 9298059816646293913624) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515681) (lf 9372062982216054931510) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 1126008769299300422) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 127557442535506) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261111943) (lf 3440993) (lf 8560235096289913225252) (lf 110512261111943)) (node (lf 3288670225) (lf 8043555122140730982430) (lf 3288670225) (lf 3288670225)) (node (lf 14832738445) (lf 9372081016405773746266) (lf 14832738445) (lf 14832738445)) (node (lf 138554573168812) (lf 7305712368694143107080) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 7674566190327676371080) (lf 7379409277394614468624) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802505322675) (lf 7600959370658021179432) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368595) (lf 1157540562485264398) (lf 14564368595) (lf 14564368595)) (node (lf 140204310421719) (lf 8707809035685718540300) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 52228882915351) (lf 9371702677753190219800) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107373) (lf 8855401021365870575662) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 1157533966891794468) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513899808129212) (lf 90170288537626) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101716168335525) (lf 9372026936926361485336) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211393167559) (lf 9371909862027747311674) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 141303754850408) (lf 1810649) (lf 1810649)) (node (lf 3162407) (lf 1125984577425457174) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5167620109) (lf 3309933) (lf 8707773021182350671910) (lf 5167620109)) (node (lf 168228903354419) (lf 7600896314765679738910) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609439694991) (lf 17248092168) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386739964330030) (lf 8707908112678497615880) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 10330428900450345598984) (lf 9150512881256066826256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639529) (lf 9298122875837170237480) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 17248321572) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 134149948997646) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627843104910) (lf 9150368770466037219352) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 8043618184630142189620) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1062940782329954342) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 134151425392676) (lf 2105599) (lf 2105599))) (node (node (lf 8560118005452542083208) (lf 9150296715071022415900) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745223) (lf 9371873840927309676616) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 6567671468958578475016) (lf 16577781959) (lf 16577781959)) (node (lf 3195187) (lf 1126008766681628694) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1216014782356914191) (lf 3408249) (lf 7748542346939895201862) (lf 1216014782356914191)) (node (lf 1089973376486105234) (lf 9298086841542593069086) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16174948559) (lf 1098966828892192776) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 111060070252556) (lf 16846315731) (lf 16846315731))) (node (node (lf 1270064576834289691) (lf 8043483061248158040088) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67623924949019) (lf 9371909854331165917228) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 16778535034) (lf 14564384981) (lf 14564384981)) (node (lf 68727731871803) (lf 9002749776382260445198) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 98967590600869) (lf 9150404799263056248856) (lf 98967590600869) (lf 98967590600869)) (node (lf 499769) (lf 9371846809433940754486) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 1157554858552557618) (lf 6376087631) (lf 6376087631)) (node (lf 3211535) (lf 129754318340146) (lf 3211535) (lf 3211535))) (node (node (lf 11879686285) (lf 7379535384781250838556) (lf 11879686285) (lf 11879686285)) (node (lf 14564270217) (lf 9372062994310682837068) (lf 14564270217) (lf 14564270217)) (node (lf 128108608430249) (lf 90169080578056) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162439) (lf 8707610884998695272474) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1122313) (lf 3277139) (lf 8707664933691781955620) (lf 1122313)) (node (lf 11879702695) (lf 9298239962830412316700) (lf 11879702695) (lf 11879702695)) (node (lf 12249124504285802504204) (lf 8855419057754612645974) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68726792233005) (lf 7453223270889304653832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 3383707) (lf 9224435001823744327762) (lf 44531361898505)) (node (lf 1098981675520925860) (lf 9297969753449839362088) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605361377491) (lf 141303754096652) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004367540) (lf 7453286323483111211020) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10478164982626875817996) (lf 6641584554839210524696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1548349) (lf 9298059828740921819182) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 1157516374034399258) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 1126035156303298574) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1035923583082487942) (lf 7822347312344609701912) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 2105505) (lf 9150485882748046737466) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 1157554860163170378) (lf 761945) (lf 761945)) (node (lf 3244315) (lf 137453047332946) (lf 3244315) (lf 3244315)))) (node (node (node (lf 756688309946753158) (lf 3539297) (lf 8707908128071660404772) (lf 756688309946753158)) (node (lf 11879702697) (lf 8043564129339985739806) (lf 11879702697) (lf 11879702697)) (node (lf 5436465223) (lf 9372081032898448162936) (lf 5436465223) (lf 5436465223)) (node (lf 8523751531) (lf 7453376393276635529224) (lf 8523751531) (lf 8523751531))) (node (node (lf 12013756563) (lf 8043492064049366286352) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 9150485872852442087464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449557) (lf 1098966829294845966) (lf 16443449557) (lf 16443449557)) (node (lf 140204310192311) (lf 9224434963340837355532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696838159) (lf 7895981166252251250712) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 9150566940944269787182) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 1157554857613033508) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578889951) (lf 115459056353306) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 128104984289447) (lf 6346391615862070296604) (lf 128104984289447) (lf 128104984289447)) (node (lf 118210990497927) (lf 9371927876426256826426) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777873) (lf 141303754883180) (lf 1777873) (lf 1777873)) (node (lf 3309863) (lf 909817289648668694) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112711552966797) (lf 3309935) (lf 9224434977634488516646) (lf 112711552966797)) (node (lf 100617462112403) (lf 8855274911780210950174) (lf 100617462112403) (lf 100617462112403)) (node (lf 936862535504150670) (lf 747686057956655112) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153054011597586640) (lf 9224434961141814099976) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 119309428007049) (lf 9298275985030361579536) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639129) (lf 9298140890235679752232) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 17248436274) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905775456473) (lf 1062927584632946702) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270365) (lf 7379508360984463310872) (lf 270365) (lf 270365)) (node (lf 12819325103) (lf 8855419039062914973748) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 135251071606822) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 108862791794726) (lf 3187075) (lf 3187075))) (node (node (lf 12483674284) (lf 7379454319987958022172) (lf 12483674284) (lf 12483674284)) (node (lf 12101532535098593320968) (lf 9298122893429356281928) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 135254023749654) (lf 3391797) (lf 3391797)))) (node (node (node (lf 96216999387271) (lf 3506553) (lf 9224281872839343685702) (lf 96216999387271)) (node (lf 64324987412517) (lf 8855419026968287068190) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 1125988426656464904) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 134149814779916) (lf 2007157) (lf 2007157))) (node (node (lf 102814874558611) (lf 6420178589958019465240) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107379) (lf 9372080991117006307372) (lf 12685107379) (lf 12685107379)) (node (lf 14564368585) (lf 141299189956630) (lf 14564368585) (lf 14564368585)) (node (lf 67627146502203) (lf 1107976777328017422) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1368103) (lf 7600896311467144855576) (lf 1368103) (lf 1368103)) (node (lf 1056817) (lf 8855364996966898057270) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 1125997774183022642) (lf 8523604047) (lf 8523604047)) (node (lf 3408145) (lf 115462009143366) (lf 3408145) (lf 3408145))) (node (node (lf 15906218149) (lf 8043618171436002656284) (lf 15906218149) (lf 15906218149)) (node (lf 50033081294923) (lf 9150548944137946316878) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835670185) (lf 111059801817096) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 1107994370319630362) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1196166) (lf 3539273) (lf 7305658340891777351716) (lf 1196166)) (node (lf 130304007577741) (lf 8043681221830785957916) (lf 130304007577741) (lf 130304007577741)) (node (lf 1486246157188972619) (lf 9298140911126400680014) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117024664621220008) (lf 16509894664) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113810124955783) (lf 3244411) (lf 1108015263993659462) (lf 113810124955783)) (node (lf 134702591025331) (lf 9372026940224896368670) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033618231379) (lf 17248124940) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 1125976880844029964) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120409073901723) (lf 7526983234382605828120) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325107) (lf 7379517380278345973806) (lf 12819325107) (lf 12819325107)) (node (lf 16711884953) (lf 127554154201110) (lf 16711884953) (lf 16711884953)) (node (lf 139105067229371) (lf 8707664921597154050062) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 161631833538599) (lf 9371783742546483036184) (lf 161631833538599) (lf 161631833538599)) (node (lf 1564833) (lf 8855401025763917086774) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 1044943976006484038) (lf 17114587355) (lf 17114587355)) (node (lf 3211543) (lf 137452242026566) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4899282953) (lf 3539285) (lf 8560181053094384680996) (lf 4899282953)) (node (lf 12819226767) (lf 6641584558137745408030) (lf 12819226767) (lf 12819226767)) (node (lf 13758980237) (lf 9372062999808240975958) (lf 13758980237) (lf 13758980237)) (node (lf 13429788191944845393964) (lf 9224110701968642834440) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 82209907429036952849072136) (lf 7895891089861657165840) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 9371765736944066543656) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089988771796639890) (lf 141296773808142) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775538359) (lf 7748524300655548481548) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 121506572230797) (lf 7600815246673852039192) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074925) (lf 8855364992568851546158) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 1157552657918656538) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672121417788) (lf 13288128534) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112241189) (lf 9298086838244058185752) (lf 57727112241189) (lf 57727112241189)) (node (lf 1671368) (lf 8855364999165921312826) (lf 1671368) (lf 1671368)) (node (lf 1056849) (lf 1062964971585765458) (lf 1056849) (lf 1056849)) (node (lf 3440925) (lf 134156257230956) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155085) (lf 3309923) (lf 1126035157779693604) (lf 1155085)) (node (lf 16174686381) (lf 8043591150937750011934) (lf 16174686381) (lf 16174686381)) (node (lf 5302181903) (lf 141304022384673) (lf 5302181903) (lf 5302181903)) (node (lf 7583948847) (lf 8560199052099731406856) (lf 7583948847) (lf 7583948847))) (node (node (lf 47830836387863) (lf 9371765723749927010320) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 8855364989270316662824) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 1318934) (lf 52232641470487) (lf 52232641470487)) (node (lf 9150697582724241866934) (lf 91268994875406) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86441664369572614550765582) (lf 7379481339386699038744) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 9298276001523035996206) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1157522971909570598) (lf 1810525) (lf 1810525)) (node (lf 1153061709118423230) (lf 91270471270436) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 128104984289445) (lf 7379409283991684235292) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035945575865450695) (lf 9372062984415078187066) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9445732885817342951584) (lf 137455463571578) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506473) (lf 135250936365078) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112161730035853) (lf 3482023) (lf 9224263847445717893170) (lf 112161730035853)) (node (lf 102816619585683) (lf 8043681222930297585694) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965261) (lf 1157533965012746248) (lf 7583965261) (lf 7583965261)) (node (lf 16577896691) (lf 8707502790911056789516) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878685320454280) (lf 6420169582758764707864) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416524441) (lf 9298275998224501112872) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 14094180434) (lf 8120901719) (lf 8120901719)) (node (lf 9445854496202495295672) (lf 9224065669270903930894) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319065) (lf 6863008534118911098904) (lf 1319065) (lf 1319065)) (node (lf 17114325175) (lf 9372062981116543303732) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 1157533967831318578) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 134151559610406) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 6862972507520915324956) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 9372062992111659581512) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098088) (lf 78074452492296) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375425) (lf 7453223280784909303834) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 9597689991) (lf 3293515) (lf 9002758795676143108132) (lf 9597689991)) (node (lf 130304812884109) (lf 8043735265026314502172) (lf 130304812884109) (lf 130304812884109)) (node (lf 13826097355) (lf 9372026966613175435342) (lf 13826097355) (lf 13826097355)) (node (lf 1007723) (lf 6051225685288554807304) (lf 1007723) (lf 1007723))) (node (node (lf 927828394321764486) (lf 3391869) (lf 1108000970610720842) (lf 927828394321764486)) (node (lf 134702591025317) (lf 7895990182247599030312) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505596499) (lf 1157515273583230988) (lf 185823505596499) (lf 185823505596499)) (node (lf 134706483601589) (lf 7748371178268217606156) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 981886983952629915) (lf 8043492068447412797464) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845889723) (lf 9297978763947629002798) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 134151224066070) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052860663513306) (lf 8707754993589701623822) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 100616656707719) (lf 8043681219631762702360) (lf 100616656707719) (lf 100616656707719)) (node (lf 1548449) (lf 9150666024534118629430) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 1157559257941311558) (lf 14967038111) (lf 14967038111)) (node (lf 3375385) (lf 134153975529546) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 8707773020082839044132) (lf 92918464454791)) (node (lf 3288719377) (lf 7895963155152276619294) (lf 3288719377) (lf 3288719377)) (node (lf 15906513101) (lf 9372026973210245202010) (lf 15906513101) (lf 15906513101)) (node (lf 132507057627309) (lf 8707610875103090622472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059465) (lf 6198817656675055681552) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669491) (lf 9150422822457658785832) (lf 135802102669491) (lf 135802102669491)) (node (lf 1531274456747122770) (lf 891801246435426318) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 136905775440087) (lf 1107996568403394572) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 990895282853224588) (lf 8855193843688383250456) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8389107757) (lf 9150539919346505515054) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 1157516374705487908) (lf 122610245001371) (lf 122610245001371)) (node (lf 139104664527037) (lf 15838576662) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 89464347826477860678582280) (lf 9150548914451132366872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179225630408775) (lf 8043744288718243676218) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 1157562557281550418) (lf 1827025) (lf 1827025)) (node (lf 3490079) (lf 16779231354) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3342697) (lf 8707664934791293583398) (lf 24740957921293)) (node (lf 1466419) (lf 9371765731446508404766) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 725157614459142152) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740367212622) (lf 8707809033486695284744) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 1252047977422454807) (lf 7896134284241535614992) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825639449) (lf 8043744278822639026216) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 17248239642) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710125199416) (lf 115458251046926) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 855771900802187406) (lf 7895990173451506008088) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228309039) (lf 8855256909476329340980) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 1157540564095877158) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 115459727441956) (lf 1056893) (lf 1056893))) (node (node (lf 6789194545579406164104) (lf 7895918118056491204636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575865442438) (lf 8855365006862502707272) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577798375) (lf 630578716099051528) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 1125991174495322134) (lf 3457325) (lf 3457325)))) (node (node (node (lf 43432789811215) (lf 3277173) (lf 9224281861844227407922) (lf 43432789811215)) (node (lf 837769598330101906) (lf 8043708244528061857822) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965201) (lf 1157540562082611208) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 91268860657676) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738724379) (lf 7379400274593406222360) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 17248911468) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 7748371179367729233934) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3557105701) (lf 7822239225953552613400) (lf 3557105701) (lf 3557105701)) (node (lf 9371806279240076607646) (lf 9297996782744185028662) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 1044932980890206258) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 111062620389426) (lf 3514795) (lf 3514795))) (node (node (lf 11068532865973856010252) (lf 6863008536317934354460) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638077641) (lf 9371909871923351961676) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404841) (lf 8707502788712033533960) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506497) (lf 1107975678621679642) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 13355835527) (lf 3490125) (lf 7453286336677250744356) (lf 13355835527)) (node (lf 4228243495) (lf 9150566931048665137180) (lf 4228243495) (lf 4228243495)) (node (lf 59928551710733) (lf 9298239993616737894484) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 6125057697579801018376) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 3506557) (lf 1108015264262094922) (lf 1187857)) (node (lf 1098981675520925874) (lf 9297942731852075089960) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 133605361361107) (lf 1157552656979132428) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664330421) (lf 8707610877302113878028) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 33537051025421) (lf 9371657641756916432920) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001260109979) (lf 7600959373956556062766) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072629275) (lf 137449758998550) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052310303523002) (lf 9224281842053018107918) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 127005338427527) (lf 9371846792941266337816) (lf 127005338427527) (lf 127005338427527)) (node (lf 2105529) (lf 9372080996614564446262) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 1157562556476244038) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 129756465823826) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 8707809048879858073636) (lf 110511187435657)) (node (lf 7583703081) (lf 6862972508620426952734) (lf 7583703081) (lf 7583703081)) (node (lf 15906480269) (lf 9298276037806919712880) (lf 15906480269) (lf 15906480269)) (node (lf 131957301805228) (lf 7453286321284087955464) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7674638256168252850316) (lf 7526983229984559317008) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135801968418983) (lf 7822320299542938452008) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771155) (lf 1157552657113350158) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805995245751) (lf 9002956940865608237068) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 34636696870927) (lf 6420241640352802766872) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107357) (lf 9150548926545760272430) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 1157536165915082788) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872510601273245884) (lf 91269800181786) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 92919941079177) (lf 9372062965723380514840) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007486189767) (lf 8855419042361449857082) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 1126027460996972648) (lf 1810641) (lf 1810641)) (node (lf 3211559) (lf 747687700647411734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 95118293082253) (lf 3211631) (lf 1107996570148225062) (lf 95118293082253)) (node (lf 168229171789875) (lf 7822257243650597011486) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609439662223) (lf 88519813021704) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 9003056017858387312648) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774806) (lf 8855401004873196158992) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8120639513) (lf 9371909852132142661672) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 11141390374) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 16509943822) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 999903581619609742) (lf 9297942723055982067736) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341871) (lf 9298059832039456702516) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1157554857747251238) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 16510124068) (lf 2105597) (lf 2105597))) (node (node (lf 8560118009301034123400) (lf 9297870667660967264284) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 8043744296414825070664) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 7305541231908302716936) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 1062960569982205974) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1216014783430656015) (lf 3424633) (lf 8560199086184591867974) (lf 1216014783430656015)) (node (lf 1089973376620322962) (lf 9371873817837565493278) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027448465) (lf 1157559253780561928) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 115458116829196) (lf 16846315699) (lf 16846315699))) (node (node (lf 87421711769747) (lf 9371648634557661675544) (lf 87421711769747) (lf 87421711769747)) (node (lf 11584834534455804051482) (lf 9372026947921477763116) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384969) (lf 17249026170) (lf 14564384969) (lf 14564384969)) (node (lf 69827243630683) (lf 1107975677816373262) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 11544101029) (lf 9297978751853001097240) (lf 11544101029) (lf 11544101029)) (node (lf 499761) (lf 9371864823832450269238) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 1157559256599134258) (lf 8523604059) (lf 8523604059)) (node (lf 3244303) (lf 16510238770) (lf 3244303) (lf 3244303))) (node (node (lf 15906250925) (lf 7527109337371195686940) (lf 15906250925) (lf 15906250925)) (node (lf 15638012041) (lf 9372081008709192351820) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803273) (lf 91268592222216) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211591) (lf 1107976778133323802) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1677860873) (lf 3293523) (lf 1107983375874277412) (lf 1677860873)) (node (lf 11879702671) (lf 9372026939125384740892) (lf 11879702671) (lf 11879702671)) (node (lf 14027432139) (lf 9298140915524447191126) (lf 14027432139) (lf 14027432139)) (node (lf 13429788193594314408012) (lf 7748371176069194350600) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 44531361882121) (lf 3506559) (lf 1126035160866701394) (lf 44531361882121)) (node (lf 1499191) (lf 7379517376979811090472) (lf 1499191) (lf 1499191)) (node (lf 120410953375891) (lf 1125988426924900364) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513849524) (lf 7748434228663000907788) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164998020239958042) (lf 6715371531134182948888) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094124085) (lf 9371846805035894243374) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 1157522971104264218) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 10334978070) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1035927981128999046) (lf 7896134288639582126104) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 9445588753034933305504) (lf 8043699252721969889338) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 1157559258209747018) (lf 761937) (lf 761937)) (node (lf 3277083) (lf 129757942218856) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900803498022609030) (lf 3162467) (lf 9003056033251550101540) (lf 900803498022609030)) (node (lf 11879702673) (lf 8855220868584682405918) (lf 11879702673) (lf 11879702673)) (node (lf 5302214727) (lf 88520082333708) (lf 5302214727) (lf 5302214727)) (node (lf 7584178255) (lf 8707754990291166740488) (lf 7584178255) (lf 7584178255))) (node (node (lf 14161240211) (lf 8855148803294062952464) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287311026) (lf 9298059825442386935848) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16443482325) (lf 1157559254183215118) (lf 16443482325) (lf 16443482325)) (node (lf 135805189939383) (lf 1126035156169080844) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 52228882882575) (lf 9371720692151699734552) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091061) (lf 9371927869829187059758) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 1157559255659610148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578889919) (lf 127553684439066) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 101716168335497) (lf 6420178592157042720796) (lf 101716168335497) (lf 101716168335497)) (node (lf 127007083520135) (lf 9150666026733141884986) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105561) (lf 1126029660020228204) (lf 2105561) (lf 2105561)) (node (lf 3326247) (lf 945846087204503574) (lf 3326247) (lf 3326247)))) (node (node (node (lf 94568470151309) (lf 3342703) (lf 1126035157913911334) (lf 94568470151309)) (node (lf 133602945179827) (lf 9150422816960100646942) (lf 133602945179827) (lf 133602945179827)) (node (lf 999913480378728590) (lf 1157516372826439688) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011597586608) (lf 1126035155900645384) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 101165808427144) (lf 9372062961325334003728) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711622839) (lf 9371927866530652176424) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 13288874054) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775456441) (lf 135249459855374) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270361) (lf 7600869289869380583448) (lf 270361) (lf 270361)) (node (lf 12819325087) (lf 9371927873127721943092) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 141303754309670) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 111061815083046) (lf 3219847) (lf 3219847))) (node (node (lf 12483674284) (lf 8043537106642709839900) (lf 12483674284) (lf 12483674284)) (node (lf 14027399367) (lf 9371909869724328706120) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 8707493781512778776584) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 1126029657402867734) (lf 3424565) (lf 3424565)))) (node (node (node (lf 113809185431687) (lf 3539321) (lf 8707809067571555745862) (lf 113809185431687)) (node (lf 11363464596172608782372) (lf 9150566932148176764958) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948553) (lf 1157562552315494408) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 16509927436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120407060603027) (lf 6641539518842936737816) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001394393267) (lf 7600869301964008489006) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885013) (lf 108862456250390) (lf 16711885013) (lf 16711885013)) (node (lf 13946306041455445885018) (lf 7305712371992677990414) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 30239724216359) (lf 7896044216647034552344) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 9150512902146787754038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 1157562555134066738) (lf 6375989279) (lf 6375989279)) (node (lf 3440913) (lf 127556637229126) (lf 3440913) (lf 3440913))) (node (node (lf 12684992653) (lf 8855274910680699322396) (lf 12684992653) (lf 12684992653)) (node (lf 58829979639883) (lf 9298122896727891165262) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465800) (lf 115457848393736) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3342663) (lf 9224263834251578359834) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 106505) (lf 3195211) (lf 7453232293481722200100) (lf 106505)) (node (lf 103915460010125) (lf 8043699236229295472668) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 9371927887421373104206) (lf 120410416455883) (lf 120410416455883)) (node (lf 893035) (lf 137448081276936) (lf 893035) (lf 893035))) (node (node (lf 113811198697607) (lf 3277179) (lf 9224434995226674561094) (lf 113811198697607)) (node (lf 103915996995749) (lf 9372080983420424912926) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522266157846528083) (lf 141296639590412) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641320661) (lf 7748326142271943819276) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 120409073868947) (lf 7600770210677578252312) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 7600878309163263246382) (lf 105015911276699) (lf 105015911276699)) (node (lf 9150562459341049888920) (lf 141302814277654) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067032763) (lf 1107983374397882382) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100617059377319) (lf 7600959361861928157208) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105535) (lf 9298122883533751631926) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 1157552660871446598) (lf 14967070879) (lf 14967070879)) (node (lf 3227927) (lf 115462277578826) (lf 3227927) (lf 3227927)))) (node (node (node (lf 22541666230281) (lf 3359063) (lf 9224263839749136498724) (lf 22541666230281)) (node (lf 105015105872015) (lf 6715371534432717832222) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629963) (lf 9372081014206750490710) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429788193594314162220) (lf 6567788562548890320904) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 82209907429036952849055752) (lf 5829873768000938803216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307581975) (lf 7379535391378320605224) (lf 34638307581975) (lf 34638307581975)) (node (lf 1089990970819895442) (lf 1157509776159227918) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672231) (lf 7748542315054057996300) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 846764701413228684) (lf 7822176175558769311768) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4094074909) (lf 9150512897748741242926) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 1157554856941944858) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792886373586534460) (lf 13556596758) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727649128487) (lf 9371873814539030609944) (lf 57727649128487) (lf 57727649128487)) (node (lf 1736904) (lf 9298086856935755857978) (lf 1736904) (lf 1736904)) (node (lf 106390194915959185433296928) (lf 1157554860700041298) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 16510713964) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1946296333) (lf 3342691) (lf 7305712385186817523750) (lf 1946296333)) (node (lf 11879653521) (lf 6863008537417445982238) (lf 11879653521) (lf 11879653521)) (node (lf 6375989263) (lf 137449759055994) (lf 6375989263) (lf 6375989263)) (node (lf 8523702351) (lf 8707773004689676255240) (lf 8523702351) (lf 8523702351))) (node (node (lf 47832447000599) (lf 8043618164838932889616) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 9150512894450206359592) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 2105366) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957162926262) (lf 97866064740366) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 122606218076303) (lf 7527055291976643887128) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341815) (lf 9372062977818008420398) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 891803996489564198) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708849987774) (lf 97867541135396) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 101716168319113) (lf 7526983236581629083676) (lf 101716168319113) (lf 101716168319113)) (node (lf 963883583378350214) (lf 9372080998813587701818) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2900074) (lf 141304023400570) (lf 2900074) (lf 2900074)) (node (lf 3522857) (lf 1125990074983677974) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918828892453732493) (lf 3506545) (lf 7748542335944778924082) (lf 918828892453732493)) (node (lf 133603213631667) (lf 8043699237328807100446) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 909815644542287880) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 9395421196) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 6641530511643681980440) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 9372062974519473537064) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 17248698450) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 6567779558648170446862) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 7379517368183718068248) (lf 1319057) (lf 1319057)) (node (lf 12819226783) (lf 9372080995515052818484) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 1157536166854606898) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 16510140454) (lf 3416479) (lf 3416479))) (node (node (lf 59926403915789) (lf 8043564128240474112028) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 9372081006510169096264) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 5682236760618164142088) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408193) (lf 7748371185964799000602) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 11208302727) (lf 3342667) (lf 1107976778804412452) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 8043744272225569259548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14631403723) (lf 9298276019115222040654) (lf 14631403723) (lf 14631403723)) (node (lf 876619) (lf 7748326140072920563720) (lf 876619) (lf 876619))) (node (node (lf 927837190414786694) (lf 3416479) (lf 9224317903835385970762) (lf 927837190414786694)) (node (lf 134702859460773) (lf 8043564134837543878696) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953392339) (lf 1157522970164740108) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 1107975677682155532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983818403986) (lf 8855148807692109463576) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001528610971) (lf 8043618181331607306286) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694859) (lf 141303619682326) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052860663513274) (lf 9224263827654508593166) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 127004935774343) (lf 8855337958876459368472) (lf 127004935774343) (lf 127004935774343)) (node (lf 2105533) (lf 9298239977124063477814) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 135253219090502) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 16510435402) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110510650499207) (lf 3375457) (lf 1107996570014007332) (lf 110510650499207)) (node (lf 3288702993) (lf 8043537107742221467678) (lf 3288702993) (lf 3288702993)) (node (lf 14027432077) (lf 9298276025712291807322) (lf 14027432077) (lf 14027432077)) (node (lf 139104127393965) (lf 9002758780282980319240) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697043081) (lf 6715326490739862650896) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669479) (lf 9297996775047603634216) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262711230546) (lf 1157533965415399438) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775440055) (lf 9224281840953506480140) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 17044242358287) (lf 9150341748868272947224) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107741) (lf 9298113871936450363438) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356763) (lf 801730902282879012) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445872513900345131196) (lf 2015254) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 89464347826477860678565896) (lf 9371909843336049639448) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 179226167279687) (lf 8855401027962940342330) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 1157554862176436328) (lf 2105567) (lf 2105567)) (node (lf 3178789) (lf 738675003700232214) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42333143965709) (lf 3178861) (lf 8560181054193896308774) (lf 42333143965709)) (node (lf 32439284441139) (lf 7379535385880762466334) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439695047) (lf 1157503178686709768) (lf 122609439695047) (lf 122609439695047)) (node (lf 1648386740367212590) (lf 9002956938666584981512) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 1252047979033116695) (lf 8043708236831480463376) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639541) (lf 8855401018067335692328) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 11007172644) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710125068344) (lf 127552879132686) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 999887088878043278) (lf 8043564126041450856472) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4228309023) (lf 9297978767246163886132) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1044926383820439590) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 127554355527716) (lf 1056889) (lf 1056889))) (node (node (lf 8560118009301034123428) (lf 8043492070646436053020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 9150512912042392404040) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 5682227753418909384712) (lf 15638257863) (lf 15638257863)) (node (lf 3506477) (lf 135251876003862) (lf 3506477) (lf 3506477)))) (node (node (node (lf 43433863553039) (lf 3252619) (lf 1108000969000108082) (lf 43433863553039)) (node (lf 1089973376620331187) (lf 8855364983772758523934) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448525) (lf 1157552656710696968) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 97865930522636) (lf 16577880275) (lf 16577880275))) (node (node (lf 50031738740763) (lf 7600761203478323494936) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064487963) (lf 9371864818334892130348) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 17248977012) (lf 5973286937) (lf 5973286937)) (node (lf 68727732002907) (lf 8560027918612425900046) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1315079681447624741) (lf 7896026202248525037592) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 516153) (lf 8855337975369133785142) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 1157552659529269298) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 115460666966066) (lf 3547567) (lf 3547567))) (node (node (lf 90673421238059478307602444) (lf 8043600157037493141532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399305) (lf 9372026965513663807564) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915977) (lf 1107963582785634312) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 9224110711864247484442) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13356032135) (lf 3195219) (lf 7748434241857140441124) (lf 13356032135)) (node (lf 3154436111) (lf 9298140883638609985564) (lf 3154436111) (lf 3154436111)) (node (lf 12249052440094493458444) (lf 9372026969911710318676) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727060930605) (lf 6567779555349635563528) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9346855575561) (lf 3539325) (lf 9224434997425697816650) (lf 9346855575561)) (node (lf 1098979476296319140) (lf 9371729708147047514152) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120410819158163) (lf 1157554856002420748) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863572) (lf 1107976777193799692) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 51129237069837) (lf 6346436649659320827928) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845856923) (lf 8855337970971087274030) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357961290) (lf 141304022384662) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 8707908115977032499214) (lf 2072701) (lf 2072701))) (node (node (lf 819750800968704134) (lf 7600977376260437671960) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1450145) (lf 8043681238323460374586) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 1157540566511796298) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 134154512400466) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 1108000968060583972) (lf 110512261177481)) (node (lf 7583703057) (lf 7379481342685233922078) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132620) (lf 9372063014101892137072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 138554371571884) (lf 7748434226463977652232) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7674638256168252850312) (lf 7600770206279531741200) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 7896107275837910876200) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804051) (lf 1062938032275816462) (lf 14832804051) (lf 14832804051)) (node (lf 140204310323415) (lf 1108000966449971212) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 52228882915343) (lf 7379472332187444281368) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091067) (lf 9371909855430677545006) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 1157540563961659428) (lf 138003407790235) (lf 138003407790235)) (node (lf 2089087) (lf 108861986488346) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402149) (lf 9372080980121890029592) (lf 128104447402149) (lf 128104447402149)) (node (lf 113812943986823) (lf 9150566947541339553850) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105565) (lf 1157562558757945448) (lf 2105565) (lf 2105565)) (node (lf 3227943) (lf 801730896981164054) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112710479126669) (lf 3244399) (lf 1108000968194801702) (lf 112710479126669)) (node (lf 168229171806259) (lf 7896044219945569435678) (lf 168229171806259) (lf 168229171806259)) (node (lf 999913480378728646) (lf 141296371154952) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7584194665) (lf 9224416946743304585224) (lf 7584194665) (lf 7584194665))) (node (node (lf 84628054252200188107210760) (lf 9298239956233342550032) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639157) (lf 8855419032465845207080) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 17248337958) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554777) (lf 137448483930126) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1318945) (lf 9371729699350954491928) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 9371864822732938641460) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 1098969579348983846) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 137449960325156) (lf 2105593) (lf 2105593))) (node (node (lf 8560118009301034107016) (lf 9371657643955939688476) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874249) (lf 8855401035659521736776) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 135253486813206) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1216014783430770703) (lf 3449251) (lf 8707773038774536716358) (lf 1216014783430770703)) (node (lf 1482805) (lf 8043735266125826129950) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 135250735857672) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 127552744914956) (lf 16309182643) (lf 16309182643))) (node (node (lf 102815008792731) (lf 6198817661073102192664) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751533025091634) (lf 9298276000423524368428) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885015) (lf 141298250317846) (lf 16711885015) (lf 16711885015)) (node (lf 69827243630651) (lf 9224110705267177717774) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 12080971941) (lf 9371765728147973521432) (lf 12080971941) (lf 12080971941)) (node (lf 466993) (lf 7896134305132256542774) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 135251876913202) (lf 6376087583) (lf 6376087583)) (node (lf 3293455) (lf 137450899849266) (lf 3293455) (lf 3293455))) (node (node (lf 12684992677) (lf 7822257242551085383708) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769480) (lf 8043744299713359953998) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 97865662087176) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227975) (lf 7453376403172240179226) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 2751602697) (lf 3342675) (lf 9224173767756588924964) (lf 2751602697)) (node (lf 97318524477583) (lf 9372080982320913285148) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 9371927891819419615318) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788193594314407980) (lf 8707601867903835865096) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 82208726765350394861289480) (lf 3539327) (lf 1126035162611531884) (lf 82208726765350394861289480)) (node (lf 31339772796967) (lf 7600878305864728363048) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361344659) (lf 1157562552583929868) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982617780) (lf 1107983374263664652) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 85837127663781805736280076) (lf 6862945483724127797272) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 9371864819434403758126) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439131) (lf 1157533966220705818) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 11006148630) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1035927981531652230) (lf 8043708241229526974488) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295867593) (lf 9371864826031473524794) (lf 14295867593) (lf 14295867593)) (node (lf 1056861) (lf 141303754604618) (lf 1056861) (lf 1056861)) (node (lf 3293467) (lf 134155988795496) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900812294115631238) (lf 3195235) (lf 1108013062688669732) (lf 900812294115631238)) (node (lf 16174686383) (lf 9371729702649489375262) (lf 16174686383) (lf 16174686383)) (node (lf 43435743043599) (lf 1319041) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584178223) (lf 1107994369111670792) (lf 7584178223) (lf 7584178223))) (node (node (lf 14161436819) (lf 7895963147455695224848) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685277862) (lf 9371846801737359360040) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1098999269854716114) (lf 141303754113038) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957968363734) (lf 9529638926) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 52231030431767) (lf 6641611576436974796824) (lf 52231030431767) (lf 52231030431767)) (node (lf 12684992669) (lf 9150666020136072118318) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 141303754293284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204310257855) (lf 129752707727386) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 128105521160359) (lf 6641539521041959993372) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023109831) (lf 9298239979323086733370) (lf 127008023109831) (lf 127008023109831)) (node (lf 1777825) (lf 1157562559026380908) (lf 1777825) (lf 1777825)) (node (lf 3408169) (lf 1044925280483049494) (lf 3408169) (lf 3408169)))) (node (node (node (lf 112160656195725) (lf 3408241) (lf 7453376416366379712562) (lf 112160656195725)) (node (lf 102816485367955) (lf 9297996769550045495326) (lf 102816485367955) (lf 102816485367955)) (node (lf 999913480378695822) (lf 801729253485199368) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153054011597390000) (lf 78074720927756) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 118757994471560) (lf 9372080975723843518480) (lf 118757994471560) (lf 118757994471560)) (node (lf 12416622761) (lf 9150666016837537234984) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101254) (lf 17248600134) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905641238745) (lf 1125977980355657742) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270353) (lf 7896017195049270280216) (lf 270353) (lf 270353)) (node (lf 17114325179) (lf 9150666023434607001652) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 1125991177113255974) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 115459861659686) (lf 3252619) (lf 3252619))) (node (node (lf 1425580) (lf 6862963500321660567580) (lf 1425580) (lf 1425580)) (node (lf 14564270279) (lf 8855419050058031251528) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 9002641686692668473352) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 6125057707475405668378) (lf 3359031) (lf 3359031)))) (node (node (node (lf 96217938927759) (lf 3187075) (lf 9002956972751445442630) (lf 96217938927759)) (node (lf 11363716799950966136882) (lf 9298140884738121613342) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027399313) (lf 9395511308) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 137448349712396) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120409073885339) (lf 6715326495137909162008) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 7822230230848925761582) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 141300532297750) (lf 14564368537) (lf 14564368537)) (node (lf 13946297033705294348346) (lf 7453286324582622838798) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1324087980348211239) (lf 8043618169236979400728) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564861) (lf 9298086854736732602422) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 909835987185123398) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 129755660517446) (lf 3457297) (lf 3457297))) (node (node (lf 15906349229) (lf 9150422815860589019164) (lf 15906349229) (lf 15906349229)) (node (lf 12175328519692063703115) (lf 9371909873022863589454) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1117024664621465768) (lf 127552476479496) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424585) (lf 9224434971037418749978) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 303113) (lf 3244363) (lf 7748380198661611896868) (lf 303113)) (node (lf 130304812884133) (lf 9371864809538799108124) (lf 130304812884133) (lf 130304812884133)) (node (lf 119860593524939) (lf 9150666037728258162766) (lf 119860593524939) (lf 119860593524939)) (node (lf 8255283307) (lf 891787497707847688) (lf 8255283307) (lf 8255283307))) (node (node (lf 113811198828687) (lf 3309947) (lf 1108019662040236102) (lf 113811198828687)) (node (lf 134702859460787) (lf 7379481348182792060968) (lf 134702859460787) (lf 134702859460787)) (node (lf 185823237144659) (lf 1157509776025010188) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641320629) (lf 7305649320498383061004) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 837756402579759250) (lf 7822131139562495524888) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001528610995) (lf 8855256906177794457646) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794139) (lf 129753177489430) (lf 1794139) (lf 1794139)) (node (lf 140204578660539) (lf 9224173755661961019406) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 96218610196615) (lf 7822320290746845429784) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548473) (lf 9371909859828724056118) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 1062958374515998790) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 127556905664586) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 7748542328248197529636) (lf 40133852274697)) (node (lf 855780697969049742) (lf 6862945487022662680606) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849485) (lf 9150666044325327929434) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104396091597) (lf 7453232278088559411208) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79724190736521) (lf 6862891436130552741904) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437260579666835849238) (lf 8043618178033072422952) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1089990970954113170) (lf 1157516373229092878) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672215) (lf 8560199054298754662412) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 990895282853224602) (lf 7895963151853741735960) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107765) (lf 9298086850338686091310) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 141303754211354) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067245805) (lf 14093533206) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112241161) (lf 7896161310237346398232) (lf 57727112241161) (lf 57727112241161)) (node (lf 1736908) (lf 9371873833230728282170) (lf 1736908) (lf 1736908)) (node (lf 1827037) (lf 1157559258746617938) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 137454792163436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 3020038157) (lf 3178857) (lf 7748434242956652068902) (lf 3020038157)) (node (lf 16174686377) (lf 7600878300367170224158) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300615) (lf 725156514947497992) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523702319) (lf 1107996568134959112) (lf 8523702319) (lf 8523702319))) (node (node (lf 47832447049751) (lf 7600959357463881646096) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 9298086847040151207976) (lf 3825655833) (lf 3825655833)) (node (lf 12617996333166656897094) (lf 10805788698) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9372058511608756486326) (lf 108861181181966) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 122608365592731) (lf 7600842268271616311320) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 9372080992216517935150) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 1157533967026012198) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 108862657576996) (lf 2105473) (lf 2105473))) (node (node (lf 128105521160357) (lf 7600770212876601507868) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035941177416278150) (lf 9371864833728054919240) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1990887) (lf 5239505895649074839560) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 1044926379994693654) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1171471) (lf 3539313) (lf 8707773027779420438578) (lf 1171471)) (node (lf 133602945163411) (lf 9371864810638310735902) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965257) (lf 1157536164036034568) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 84671790792716) (lf 16443662547) (lf 16443662547))) (node (node (lf 32437673631771) (lf 6715317487938654404632) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 9372080988917983051816) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 17248878696) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979499) (lf 7305649321597894688782) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1351717) (lf 7527091320773662916632) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 8043618185729653817398) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 945853789087875122) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 137450094542886) (lf 3449251) (lf 3449251))) (node (node (lf 11068316686594672459788) (lf 6862999529118679597084) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119310502125705) (lf 9371873843126332932172) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803303) (lf 6051171642093026263048) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 8560027925209495666714) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 13355786375) (lf 3391821) (lf 9224119724561060380708) (lf 13355786375)) (node (lf 1433647) (lf 9371909845535072895004) (lf 1433647) (lf 1433647)) (node (lf 14631420107) (lf 9372062995410194464846) (lf 14631420107) (lf 14631420107)) (node (lf 8255266891) (lf 8707556831907562078216) (lf 8255266891) (lf 8255266891))) (node (node (lf 927837191354318991) (lf 3441021) (lf 8707908148962381332554) (lf 927837191354318991)) (node (lf 846777897163571364) (lf 8855220874082240544808) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 133605092925651) (lf 1157533965281181708) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028021) (lf 7453232280287582666764) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 981886983952621714) (lf 9150296712871999160344) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12550824091) (lf 9297996778346138517550) (lf 12550824091) (lf 12550824091)) (node (lf 50033349713947) (lf 16510099478) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052860663316666) (lf 8707773007988211138574) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 100617059360903) (lf 9150485864056349065240) (lf 100617059360903) (lf 100617059360903)) (node (lf 1515697) (lf 9372026953419035902006) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 141303754571846) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 137452510462026) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001325703) (lf 3408225) (lf 9224281854147646013476) (lf 92919001325703)) (node (lf 7583703085) (lf 6862963501421172195358) (lf 7583703085) (lf 7583703085)) (node (lf 15906611405) (lf 9372063002007264231514) (lf 15906611405) (lf 15906611405)) (node (lf 138554573168844) (lf 9224119709167897591816) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 6493974569610265067656) (lf 6862900443329807499280) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015642841255) (lf 9371783751342576058408) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531287651155116117) (lf 1157536164438687758) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 136905775308983) (lf 8560235083095773691916) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696870935) (lf 9297915701458217795608) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107381) (lf 8043744282121173909550) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 1157522971775352868) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 16778215446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 97318121824421) (lf 9298140881439586730008) (lf 97318121824421) (lf 97318121824421)) (node (lf 179226167328839) (lf 9298122885732774887482) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 1157559260223012968) (lf 1826977) (lf 1826977)) (node (lf 3195173) (lf 135250265194518) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42334217707533) (lf 3244397) (lf 8707755006783841157158) (lf 42334217707533)) (node (lf 1378133375436881971) (lf 7527109338470707314718) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 113813078204559) (lf 10805641224) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648379043382935598) (lf 9224317867551502254088) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 31337759301641) (lf 8855364976076177129488) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825541145) (lf 9150548923247225389096) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 11006910500) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070709319761976) (lf 129751902421006) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 999903581619609754) (lf 8855220865286147522584) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523341879) (lf 9371765743541136310324) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1157552658723962918) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 129753378816036) (lf 1056881) (lf 1056881))) (node (node (lf 8560081976655523119240) (lf 8855148809891132719132) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874311) (lf 9298086864632337252424) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 6124949611188743929864) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 909835981346619414) (lf 3162419) (lf 3162419)))) (node (node (node (lf 43433863667727) (lf 3375481) (lf 9224317890641246437426) (lf 43433863667727)) (node (lf 1089971177462849682) (lf 9150512888952648220702) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027448521) (lf 1157554855733985288) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 1270046982769180699) (lf 7895909108658213191704) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67624059232283) (lf 7896134299634698403884) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 2105590) (lf 8120901657) (lf 8120901657)) (node (lf 68727732002875) (lf 8707601871202370748430) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 99517413531813) (lf 8043600154838469885976) (lf 99517413531813) (lf 99517413531813)) (node (lf 516145) (lf 9150485880549023481910) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 1062947379399721010) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 127555295051826) (lf 3383707) (lf 3383707))) (node (node (lf 11879686309) (lf 9371765730346996776988) (lf 11879686309) (lf 11879686309)) (node (lf 15638143177) (lf 9298276018015710412876) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 9126985736) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 7305658335394219212826) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 891803995215036551) (lf 3227987) (lf 8560090981101837107236) (lf 891803995215036551)) (node (lf 4228243471) (lf 9371927859933582409756) (lf 4228243471) (lf 4228243471)) (node (lf 100344827939109294114947084) (lf 9372081013107238862932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 7305649318299359805448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854089) (lf 3359103) (lf 1126035160329830474) (lf 26939175854089)) (node (lf 1098981675319574692) (lf 7379508369780556333096) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 133604958691475) (lf 1157559254048997388) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863540) (lf 7305712370893166362636) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10478020867438799962124) (lf 6420223625954293252120) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9224227824150620029082) (lf 9150485876150976970798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 1157515274522755098) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 9224434964440348983310) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1035927981531660455) (lf 9371864807339775852568) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 2105521) (lf 8855337977568157040698) (lf 2105521) (lf 2105521)) (node (lf 1056863) (lf 1157552661139882058) (lf 1056863) (lf 1056863)) (node (lf 3195163) (lf 16510500946) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 9224317882944665042980) (lf 110512261243017)) (node (lf 11879702701) (lf 7600842271570151194654) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 9224173752363426136072) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7674638256168252833928) (lf 7895918111459421437968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 855785096552530086) (lf 8855337967672552390696) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16443416787) (lf 1157554856136638478) (lf 16443416787) (lf 16443416787)) (node (lf 140204310323383) (lf 9224317869750525509644) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 52231030431771) (lf 7600833261072361553944) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058221) (lf 8855419035764380090414) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 1157552658589745188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889002893577273406) (lf 111061009776666) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 97318121824393) (lf 6198817663272125448220) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023060679) (lf 9298140900131284402234) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810593) (lf 1157559260491448428) (lf 1810593) (lf 1810593)) (node (lf 3260711) (lf 891802890870751254) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112711552868493) (lf 3285391) (lf 1108015261846175782) (lf 112711552868493)) (node (lf 102816619602099) (lf 8043618172535514284062) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 725164211529007112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 1108015259832909832) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10330573028833030774792) (lf 9372026932528314974224) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416639145) (lf 9150566937645734903848) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 11946696754) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554745) (lf 738668406630432782) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270367) (lf 6715425574329711493144) (lf 270367) (lf 270367)) (node (lf 12819325111) (lf 9298086853637220974644) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 1157559255793827878) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 97867675353126) (lf 2105585) (lf 2105585))) (node (node (lf 12550791341) (lf 6862945485923151052828) (lf 12550791341) (lf 12550791341)) (node (lf 99135754527527676485877768) (lf 9150548940839411433544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1108013067185733798) (lf 7748263089678137262088) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3326259) (lf 1126010965704917014) (lf 3326259) (lf 3326259)))) (node (node (node (lf 87420906365063) (lf 3473785) (lf 1107996572295708742) (lf 87420906365063)) (node (lf 33538661834789) (lf 8043744273325080887326) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 141303754063880) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056519836713138) (lf 129751768203276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 120407194837147) (lf 6346391613663047041048) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 9372062976718496792620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 141298384551958) (lf 14564384921) (lf 14564384921)) (node (lf 69827243499579) (lf 7748380186566983991310) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12081004709) (lf 7379535382582227583000) (lf 12081004709) (lf 12081004709)) (node (lf 1056825) (lf 8043708257722201391158) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 141303754407986) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 111063962566726) (lf 3375377) (lf 3375377))) (node (node (lf 11611185293) (lf 7896044218846057807900) (lf 11611185293) (lf 11611185293)) (node (lf 1663051) (lf 8855401038958056620110) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 108860778528776) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260743) (lf 7748524308352129875994) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 4899086345) (lf 3391829) (lf 7453376408669798318116) (lf 4899086345)) (node (lf 12819226791) (lf 6346436652957855711262) (lf 12819226791) (lf 12819226791)) (node (lf 14832738507) (lf 9150666042126304673878) (lf 14832738507) (lf 14832738507)) (node (lf 13429734148749316948012) (lf 9002749773083725561864) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 82209907356971112272592904) (lf 5829855753602429288464) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796951) (lf 8855256902879259574312) (lf 31339772796951) (lf 31339772796951)) (node (lf 1089990970954121427) (lf 10805690382) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672243) (lf 9224173754562449391628) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10478164998020239958028) (lf 7379454317788934766616) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094124061) (lf 7896134300734210031662) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139083) (lf 1157536165243994138) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 11140382742) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1384489) (lf 8855364980474223640600) (lf 1384489) (lf 1384489)) (node (lf 14228750536) (lf 7896134307331279798330) (lf 14228750536) (lf 14228750536)) (node (lf 1056857) (lf 1157562556744679498) (lf 1056857) (lf 1056857)) (node (lf 3375389) (lf 16510681192) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294652502150) (lf 3228003) (lf 9224416962136467374116) (lf 900812294652502150)) (node (lf 11879686313) (lf 6715425577628246376478) (lf 11879686313) (lf 11879686313)) (node (lf 5302214671) (lf 141303082745889) (lf 5302214671) (lf 5302214671)) (node (lf 8523751503) (lf 9224263824355973709832) (lf 8523751503) (lf 8523751503))) (node (node (lf 115460667555987) (lf 8043564121643404345360) (lf 115460667555987) (lf 115460667555987)) (node (lf 1107989974287311014) (lf 9371864816135868874792) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 1125988427059118094) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 84671925010446) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 86441664369572614550798358) (lf 6715398552731947221016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091053) (lf 9298239972726016966702) (lf 16980091053) (lf 16980091053)) (node (lf 9224362949183415074970) (lf 1125990077601628196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118619870) (lf 16510042138) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 128104447402121) (lf 6715326497336932417564) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211393151111) (lf 9372026955618059157562) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105553) (lf 141303754948724) (lf 2105553) (lf 2105553)) (node (lf 3424553) (lf 1062939679260966934) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112161729937549) (lf 3441009) (lf 9002902918560800620594) (lf 112161729937549)) (node (lf 133603213615283) (lf 9371783745845017919518) (lf 133603213615283) (lf 133603213615283)) (node (lf 999912930287337614) (lf 1157522969896304648) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011328954544) (lf 6051171644292049518604) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118759605141657) (lf 5829873772398985314328) (lf 118759605141657) (lf 118759605141657)) (node (lf 12416622745) (lf 9298239969427482083368) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 13557309514) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 6051225688587089690638) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319071) (lf 8043591147639215128600) (lf 1319071) (lf 1319071)) (node (lf 12819292335) (lf 9298239976024551850036) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 1157562554328760358) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 127554489745446) (lf 3285391) (lf 3285391))) (node (node (lf 1523884) (lf 8043555121041219354652) (lf 1523884) (lf 1523884)) (node (lf 15638012103) (lf 9298239987019668127816) (lf 15638012103) (lf 15638012103)) (node (lf 62129453998121) (lf 1107962483273990152) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 6567779565245240213530) (lf 3359035) (lf 3359035)))) (node (node (node (lf 113811198713999) (lf 3195259) (lf 1108000970342285382) (lf 113811198713999)) (node (lf 11363716799950966136868) (lf 9371927861033094037534) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 10805673996) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 909804095509020684) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008776339) (lf 6862900447727854010392) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845873339) (lf 9150395804158429397038) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 141300800765974) (lf 16711885001) (lf 16711885001)) (node (lf 13946306040904549089338) (lf 7748434229762512535566) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 161631296618535) (lf 9150422813661565763608) (lf 161631296618535) (lf 161631296618535)) (node (lf 1564857) (lf 9371873831031705026614) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 1157536168196784198) (lf 14967070935) (lf 14967070935)) (node (lf 3490065) (lf 134153707094086) (lf 3490065) (lf 3490065))) (node (node (lf 15906218125) (lf 9297996768450533867548) (lf 15906218125) (lf 15906218125)) (node (lf 1486246156383649867) (lf 8855419053356566134862) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1080992019110232232) (lf 129751499767816) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457353) (lf 1108019659087446042) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p39262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x454c8a391450c1e10028a2d14500b5454e3038622a2a3044404981e300b5453e15082a506f5453633785c8a29709cc33786731f55452643e884ca28f108c02e5145a0ce082480951438eb2213430d5141a20205fa89fc83d0b8944f605e8e72a27712242634b498f0e1d7c3db817e95571f643ed87650ece1f943d1837b0b3b167408f417d82fa03243db8aa990ae1e1a080c5ad07320e14080814e8df31d5c3a98751168e2d043098b1c8deb16d42d680bd017214ea377c5bf07320e5c02b80b28ddb1d4c3a886ed0dde1bd437c8c30954b1d5c3aa8aab154a176c55446f38cda2d22376c7530ea21bcc5dc86ed17891bce37986e7176d44e605e8002a23b44741d5513790561fe23b1c7bb09161d8c40e51358016022a899c7ad0f6144c6001800b03a5307e3ab8755183d44be201912da17e0eaa895c7630f7544a63dd9127875e44963b187faa24704b407880750f2e44864408770a1fb10f487e4b4b9696060a88fc17f223b1fe441587b8a2370f341d151198eae1d542ef85e11715445e88483ae983f177c2f08c1ea22b0ebc888c48b22131fcc4408814a1fb1824867480790da201a31dc7530ea218ec884870aa1db18142e250d58c0a428a69cc4bd17012fbe1ef84d68c7718ec5f785c90cd619cc6bb4d358ce617225f7c7530ea2171c386831117dd304e21183a6981b1d5c3a9911497df18ec66c4b6382fe067c0b9463b8776141c3a987512216171c38682eb0c76236c6724af78c9219045bc48db8b8e092c3aa875307260e3446d848b091212fc254869515ee09543e8875b0f6636fc2e58181033e43f469d4af78eaa1d4414d86c11b7d236e2e387550ea61d442dd85b5102a206c3ad87610fe61f5412a8253053609d434b8dbf0ba21b046c584bf2221236625f848a8c8b19f433d825321da122231ec82b103518ee2da85ad0a720bac125838d070a34d433c850702f21d5c3aa87530ea20e5c1c988d90fa61f543af87611082206c24485c50c0a19145f78c35187218ec31e8681181e2d145b1840503ae089c03f82910c5e2fc486a8af711b6013c64a4bef8c8a19e43a9875107260e3433f867b05262d92322c6790eae1d4c1c9838d0c7219145f7867f0cf60a4c5af4bef89521d5c3aa8c0715eb10141d348d9870a0bac2da85ad0a72141c0bc87570eaa1d4c3a8839704a643946099117223230cc61c86410c7e2d0c60681d7044e01fc202863115ea23645f7804f0c2e325486a8d38a23319fc889510da21a171288bc68122271714244910d9082206642b8818982709d43ab87550ea61d443028c13222618f488b910d1689445e33c87530ea216ec2da867f0cfa12f460b51138eae1d543a98751186a19f461b4c138c0a19e43ab87530b7616d431c8647222619fc33e84bd1825444e13a87570eaa1d4c59e910d83ae18c40bb8d389a6b19e42e387570eaa1d4c3a88da90ba2172c6c08da1221a0a6c36084bf22261fcc3ad87d1107a43942e28d350c0a369488ac1f90c61444e2dd85b522230eb41e6910f897a0e92886c7570ea6095485187d10c0a1d6c6d287b30c6207e40c081a31a69442e2e491098cd633ba883c3df0bf5440e2e2883d0eb607843d99102a20b1d5c3a990f2a207083c0c151018b8a1ecc440883ca1e7108431750ef89160954876c81b10561f5286fc21503050eee33883bb0b91437621d8d8ea147171486e825496931d543a88393070a0adc35f43bb8ea61d44338870d0a5e0c4428387571692359430683bb1ae2434c31743bb9aca183428385c5107e438c3ae8411100e428c1d183a707762d3624a8002969319c429787530ea21c34188850721da0bac87790f322022d24338852f0ea61d4438683110a0e43b417590ef04ea0bac0ba819f03022d2e3d9875b0fa209525a4c6710a5e1d4c3a8870d0622437c28390ed0c2216d42df817905d643bc8798435071a0e4c1c2829322020adc3ab875316922d2c3098b4ca2030a8c2978507220143de15190f6a20333fc64290ff8826438a87ec29302e9437e3aa875321bd093e127818321f7429c3e850f7a1ee093a87cc25121ef1f443ad87b3030143d61518d10a1e71d543a98393071a07dc0bb90df052543be30290e721de36fc6cd81790eae16fc2d68397072617442e584551b16073469d8daf0876195456150f190821712877c5c510821d7c3e990e519a143b63ab875321da366431881f903fe34cc0048c908f5b21f43d650ed8eae1d4c30690c7082218bc67550d58b6a0e641c681f721a943ae87290e9a1ba1712873c7550ea60e4c1c6828f0d2d439613c8252a1c7182486350e1a152201a86fc4b70d29437642090db90ae1f4a86cc02d0169435e053800b011943560938062a1a7104486350d18eaa1d4c1448696a19f430420150cd8b8a10ec42190cb88064326415880aa18f430420050c58eb61ecc0bf50c38026000a69dcd3b034636ba56ec7570eaa1d445728add0c822a42860d0b1100d42fe8598804a17b1d543a884d30d7942ee3ab8751166e2cec31f8402a173002c00150b78b8a0ebc85ac83d216722043f950b18eba42be41f85c495f71d543a98afb164a19f459350ad980a19045ff50ab89b21af2854c86d107d429e44087b2a14b10ec1d74b5d8eae1d542f085df16b9428e6b28d630c1a10ec20150a18eaa1d4c3a886c104ae1a5a84fc5d30d7d) (ReplayFast.packedGroup 6 0x7447a801f12020e141c0837d06861b9447d8325233a07542fc890f059a131c555827f122219e433f872f0ac6241a8cec1112337024c8a9519989ce1544257881f10421d943b388710f461b441b8811ea2ff0b348b04ea58032006c8b381110036007447a86e50126001c8a98ea503f6016a752cccd19a20e6c11f824700ca23dc486843108663d3c398919899170a8409680e5003e006c00e8067000a001c00c8ea519160dfc8b4917f11ea39a40d88e6aa33318544885197843e0782645c0190036459c003800502ba007475280970542322c73e8e6b043e465618581e0a3270c1c15791918ce609ca645c12d1915463e3d287690f96079a8c6c5f90dc545ee63f839a991745b447a8c8b11ee0ca48628c831cd231fc73581af07360cec48885570ebf079c08f875f0f9543160bb8e68991708fc6418e6918fe07d41cd4c89847e0cdc0b78c8b19120e6a752c111025a039400f801b003a025c0ae809300ce001400380191d4a45ec02d805d218a0b0c1bf8387072645a48bf88f505ba0b5c47d88fd064a45d48aa81d703fe23e41a584c71556244413f8679222145d61929174a18b024c088805b0002019c8b390c507020e0c06d88f503ee072c0ea821f0b9e06748c5c35703c1431607281f103f607dc86281cb03aa173c69f85c90ce202fa69fcd3f1a820e6a8c4c16310fe16ec1cd51878bf21a528c2c11f04fe1e8c8c1c8750fb545ee1508111025a039400f801b003a025c0498067000a001c00c805b03ee45ec1bf916922fe23d40018f551e8606347a991818cd617228bfc39122fb0b8c8b1517b8222024c02d81f703f607fc0f8805d01ca0574033916722fa0d0c1c1838501b623d44808003039607542fc818b031a243c47e82c9098e45ec488517da18a072c0ea85cf22da240400185f90316061c48788fd146a0b241a584c712221d4c8bdc56722221cc48b5c6650b91459e072806702be052c072916701d645aa8bcc16f066e0a428bbc31f05860b7c17182d9144628948bac24d068a2aac13d51738b9e17228b8c33722df08fc1cd516d82c6036a8b5c38300ce05341b285a90b0a163c43f894d00da26728b4c15f0295459e1c18067029a0d6c1b285a90b1e21fc8b2c97900da25028b1ca2922b7140406e5155944e0b8c47f51518f4e0dec3b587eaa277334c66a839aa223159c3994abb925e2d2455d50c5a18a052c1cd88f50b7621fa862c15f02c623d275bc015000528d651a8b4911f13a96088812d0126001c02d805d03fe07dc2088f4f1eaa0bd4211820f1e92182421f88249a5b17542e44b4982c61404070487f82c60382426c15f06b6052a412c07507fe1dc63b8888110091ede2e985d10f0f005c00146fb900e205a310c0051cd9130e2cb87f4854304b415084c3003a006c00291511cd9130e15084c30c42007c002913d1cf619bc37d85c88eb3429c40246fb800a174473784c522220eb2310c01d003604b415084c3042a1882312c5d10b91188600286210cde39ea310c17d053609cc17590c4898f0cb48b044c38542007409680050a0e130c2888513227a05e403380050032131c2078437042a1eda2cec0750f6a165e4368772898f3aac2638ea48987141c150812d00ce130c2878005227a007400d81790032165c18882f52296083c14d817c8b2f3aec2638eb6898704b400e8005042a05fc3da875d0ee601d421b840f1ce10a8610a82a08983130c26085a4898f19b40018017082b134c25343fb817a3d2a17ac31103c10a86088812d003a024c00382f5054205fc3da875d0ee601d41fd86050f0d0a8600e812d0f6e04440498007054210fc3c342a1803a0a84426875908290a86150832d025a001c002815d012e007400d817d22b604440499154854b17441e542a185ea152c003800502ba025c00e801b025a05f48ad82a50542044404c809322c2167408f876f0f421e9441287650ed21f94408914f0e9e131c0bf87b10f6a1d643ae884d0ee601d41fc83fb0c4a1e1a263c01d025a1edc3a7859f0b2e007400d812d0132024c002800707f210543ac884d0c421e1c2638b490195131e21e850f098d10563d8817e87f30fe420a42f582ba025c00e801b025a05f4696809305ea1bec3dbc0750ee61d743da817e85eb0a941258111000a001c0bf87b30eb61e5c078831f0b3a1dbc3ef82f50c0e183c3c3c05b00ba07dc0ff842320551bee00e812d0df60c7c86246fb803a04b469686fb21891d7e43187a48df700140ae8097003a006c0be859d0ede20943ef82a1054a458412582f5088a110c0bf87b30f6e1d6c3af881510fe1e1c37d80cb0e920dec3f287650f42047c2cc85512275431686280f08b3b1e7c3f1859ca2c31d2c2ab837b023e1f948afc88d0f4145761bd886110c61fa28adc32903ce1f1c3e587650ed21f943d2859d8b3a453a696c2151a5945461519150a2b303c43cd875f1012100a8a8c0c90f0e1d7c3db8180a28b21b44414d2d825a4544088801b003a024c003817d054634b48a2832d22b2016c0fb81ff2031456600e817f01261ec43ac884d0c0a45568aa805ca2af0f7c1e150c5a18a1e5a8aac4110c4534b6696915383ee016a8a2c01d003604b40be82a505464544088809702ba00148a787e30fca1dbc3b287df0f42047c2a585550aae05fc04980070f621ecc3ac875b109a1e5c40280f105ea)) (q (ReplayFast.packedGroup 6 0x24c0338005000e00648b481530b4e16a42d585ad0b0a162c2c785910f2e03cc07a812106720e6c640891f126224a449389230e92120c0368925122e08dc8a5d17d0255320619c839b22e226be11c81d88d831b042e386c493070a8c7b242a584e6452c33486730dee1bac39789ae8243057409089191262248c48e80030e9201b413d89171236063c15b82bf0cde09c2090c1210e92257c1528992824305740909167236a260c8db412182ba019c09082391446459413d8c8b13060adc0c58002930709c4337800303160afa090c39b024223966408e68854b17e48c683f50dc2198c2e886c7054a005413882b68f2f019c0af81530b22162c2c285ad0b4e15b43c180c90036007404c815d000a1e5c47288e1126224a449387490a96120c08c89250f3e1e843b78765104e20bc2d284c109c6145c49686e50dee1ba4348891d125e0cbc39748e5800e001404b801b01921e0c3cb88e500ce057c0a985ad22e2077a4c0c15d199e28846458117069e0a7c8a8497f8bf246341fa86e10d0e25862e886c691cb019c0af81530b1e16b40ae832f073608fc11c8a2111ca239e194918f022d2396499806d126d1e5e033815f02a616442c585850ada1e0c064801f0036007404b809902ba001400380192376257c472891911c224b44948927064a1e5a472c01b0f06019c0af81530b22006400380050132025c00e801f019246ec4af858b0b0a16b42b6916902ba024c8d991bf0172239c472495f8e921d344d948e7a36e0782472d0c522de0c64472833f12be09ec4ba897111ce25cc1a4917e92bf23a44bf896313062604166834f22c123964af88e512ba25843cbc54b022e138c3cb51c18eda20e28dfc007000a024c033916902be054c2d691b30b0a04328ddc06702be054c2c8858b0b0a16b42d3856d02ba46ec48c88e1126224a44938325022e1d242a5879f0f42120c3b78765124a209c41784c10a2e1b9437b86e9123a24bc19a91bd8d1a1cba8ddc06702be054c2c8858f0b1616142d685ab0b5245a40ae80932366043400080b9054a459c4c991b723731d248da51b7830a0ada152c5f907ea0a9437051b592ca256413d8976a367057c862823f06620e6a862c05b21891e0e0af806700321e0c1bf81530b5203728d8c76710e546be08c87978b4a1e84446882e8f07057c06d44838a8a120a3add151022d131e1bd81e70fca0a8644687c68193007c00d801d012e02640ae8067000e039409682a101920dfc1c3839122d2131c46f88f505ba0b5c17288fb11fa243c3a6827b01de1e5c3ad87830196049c2a1c5430abe15944858907090715bc241517d873a017a13dc34504f5131e1c8801922f9052e3a6827f098e1f62064c2a1025a039400d801922da052c46f816101920df409391ad8aca15a41d351ab88ea1172255c1610ad20164094448389c2120c2d284ab235320bc8d3c88d103d20d63b588350b4946961ac91a511fd0dae2c6836aa34b0d0c1af836711fa244c8d1c74904f50326096801b0032001c0028099012e007407282a122da052c46f816111ea032419c81270aca15a42b58c891206244447b832b0f993d461da80168f931d4c3aa87571222243c486854f065619ec2738615095e07b441088750f9132266448059074d032600c8007000a057404c8097003a006c00f80e5025a0a848b6814b120223d446f88fb0192469418c8389067a0d0447b89110f9a240c1ce89070d0205dc0ea91a31ea146960b08127073615a42b5823f1206244447b83270f99468e2fc869c9027137c27f84f9121e241c166867f0a9e1f2a3e6c5530c3207b420c87cd106e204a8d0c7e3233f226444b40c9800e1d1c3a887530eaa244c488890f064e19f4166827f0fb21d943f2837b06920d3c07780c90f2e46764408782a3331d1c3a887530eaa244c488890f06a645de19382cd143f19f450f414b8032006c07282a122da019c0af814b029a0d941be85a70b1e049c5105167928601b44c247dba06e143c817427b86360b14126837b0fb609ea752c88d0fb1333e4aa806d1349322e49f806d12d132060018a251557074c00a83f4944b06d41ef8786944724f4036895a9443238c03688ec943f09fc1bd87db8fb222343f247cb8e9a12bc40f84c78eca21c436642a1825a039400d801d012e05740338005000e322c37282a105860dfc1c39169098e23d416e82d711f623f4192917522aa0c5c125827b0fb62aac3b3834b0f9223e40f3875f83ae23da263c38706fe0b0c16f82e305b245dc5138a2514460c5c192824b04f61f6c555876706961f2451081e703ae287a150cc8b0dca0a84096801f0036007404b815d000a001c00c916722da23d448084c7190639a46408c7f1cd606bc0da8ccf07363a9447d816f11ee0ca43e589070aa21d7a3e5c329073a240c2aa811f0f4a1da43e581ed0c22186448886930e593a961a183251d4a241c2a8811f0f421d943f2837b058a0b3447e890f056a13fc3704ea5864a0d0c27c839d1206155408f87a10eca1f941bd82c5059a23f448782b50dc1333e0fa8177050a0cbc73682f111fd1e664368798898f006400d9167025a007c003800502ba0074645916d120223d404b8ea506860df41c0919f233a072c0ea8ccf05320a3c2ec85f90cf20abc48788fd0592466426389070d2624428cfc019000e00140ae80970036) (q (ReplayFast.packedGroup 6 0x13e425e5171a2e224ba8cdc23f233543de08b8275104e03dc00e809300ce001400391bb072a0e5c11f805b1cd206bc57a8e6b02160bac87b830f1cd946ee8cd805b190631fc1cd832f15ea042a8d9c4f9074d466e0b7833722d1438e2bf85c2991708e46458003030e072a862c5ad0b5e0e6a674c66b0575045e41382a501ee006c04b815d00ce001400391b3022e0e0c1c2835906be23b257ac46f237908162c0846f2341045e8d98007000a024c1528827022e431411f80b901ee006c04b815d00ce46dc1028c8318fe0e6c19888ed821646ec8bd806b11da11bc57a4205847e006c04b815d0126019c00280070032017423a81d70216141c8dd806b11da160420284572336104411f8209040a33a41cd8ce121c633aa674cce921c6337a476c8ed12b625e43cb8968a377237c47e88ff0f2e23ea330c7570cc146ce00c8007000a024c1528827022e431400080f7003e006c0339171125e11bc8dd8383070a46cc66791be95eb160457a51b380ce024c07b8827054a006400d801f22e224bc237805d2366024c03380f7104e0a9400c8007000a431400d801f22e224bc18491bb88de08fc00291bb190631fc1cd8331237f042c8dec58122f62bd657a8782a37711bc11f805d231f463c8d9c10b235716048d0c40508b5466e1ef81d4a31f001c198917fa2a645a28b8c06d00d628d208bc2a5104e03dc064801b012e001400c9171022e0d640834ccf860a0d5c7368517054639ac4a38e7a822f0e141c180670212041c1ae811708de45d42c084570a422bd657a84f90b85045e08b8749199d45c641380f7000a001c8b8517b8ab2156c1d351718126041c8628331047e45a48cd8c8322f545a66688ccd0735288e23a91750b02101422b4a2186ce0d641af91aa928f174c0ce492f920a01a44a34117868605745108a23125e0c9408b84ff0f4245c43b282cd22cf1f941bd516586ce0d641af918f235505f6151817d00d625a2645ca250006061c0e949818caa193a49fc0c712d124be1c28381068605745108a23064a045c3d087650fca0dec16282cd191645c42fc86e1056a074a413c0c9000a001c260478388de45fc2e1451791fa01a449f44c181263cc48a98e66854b00648b6412383960754090c5cf033903de064801f0036007404b809902ba019c002800702be1e0c07b82c306fe45a40a9856d0b0a162c2c78591024203d40798123123e24c4494891d0e920d2437b82a505aa246418d83a18e6e46841bd42a592621d244938483124a1bdc1a4891b04f61cdc48c889705c21dbc496882d09c60e742d285471241048e1c7837f00ce0b7416b82e512be048c001829f830e089a091c15d1446322c13d91648243019c0af837f02a616442c585850b4e15b41c9838702ba048447089311252249c3a4854b09060464492879f0f421dbc3b28827105e169426084e30a2e24b437286e9237a24ba090c06702be0dfc0a985910b16024c16b82e50d820b748628f5303ee39ea07bc78302be007c00d801d00ce04841b2829f01ee247c48b806d1246163c237814d01e6260207bc29f02420da41b2836106b60e141be83430f06057c00f801b012e02640ae8067000e048c2c7814d01e603dc640899312ee250c4b291ab13161d2437b85730742459c2e184df2366263c16482a50e6e225c3b787e310de0dec366831d0cf245e449a51b389f613d44c384831311459e2388641131945460b781d4874315942b483a0990311bc4c0d17508b9048e14f812106fa057c09185a7028e049a091c01b0f0604841b2800702ba025c1ad916506c2322c1b48ccf0e9209ec511801f22ce00641c0829f070a057c0498067000a053407980f7024613cc27f86c111ca260402c81d893033a3417bc16f03b1048e049806705ee048c3db847511c91ede36087b70d7e19b400183b909b123967a98e7b02de017a091c5c30246239217bc5f9231a074c37086910d0e174c0ce86c70772129426c429f82420da41b2836106b60e141a1878302be032400f801b003a025c0ae80051302247c4708931123a246c48b8749063e01b408b89230f3e1e842c7846f0ede1d943ef87e506f60b2414f892d05ee13fc37b86eb0b8624a42ae892e930304841b4836506c20d6c1c2838106fa0d0c3c1815f0192007c00d809702ba019c00280191902463c4c0858f22a205324c0c36906ca0d841ad838507020d0c4c0518f91d6264c4bb89650e920c7c08b879f0f421dbc3b287df0fca0dec164829f131e0bdc37286f70dd6262c4c8868f0aba1cba8a8c093000a454427984ff0d820f748c78e7aa2a311bc0498005000e00642e191b322a2000405c916f052617c42fc91b98cc61afa8d9c46f01260014003801922a202e4147816f00b639ea4c0c15d0126322c8b38ccf22ca28843a4831f022e26043d087650fca0dec16491710bf207540b7805b09fe46341448e6ca2e326840368950990304841b4836506c20d6c1c283810f06007c00d809702ba019c0028007190246ac2c79170a35746e44c9517182be0534237917107ba11728c7d1ab00b945fe1ee8456a2eb0ed4001517188de024c00280070032170c8b8800122de0f7c22e516f88de45bc1fa517188de45428b7c3b3033a074a8a8c10d0ab601744724c8182ba322c8b28a2114461e5e162917482431e0c0af801f0036007404b809902ba) (ReplayFast.packedGroup 6 0xb163ad82a511f21d6c48482a5121e1d34237833902c20dac4858483120e1594162812b0a07466c8be436b82c2239a162c46f02c215942e1856d06d50a9623781610eaa46344bf86910b1a05f61d385690b85032e00c8007000a026404b801b003e03dc06480db02ba019c0658139027601ac0be850309be16ec27984ff09f2238c3c18827047205843f2896d1356269c162874d0cfe09ec0a5897b06320a923f2c0c712e225ac3a682cd0cfe120c3e5896f0a9a08144b347839336209c49f4503847223ac281846f0f061d6c41381610fca25b44d5874d04f625ec199835911f20e6a3f2c0c712e21f9447688f98ea21b0467748ed82c20e6c1b3835912ea258c182896f11cf157c8df47e5859a1d3418c834106f625cc3f2867d0eca1f6413f4503847205844138969058a23b428189a10e9a09ec4bc833307361d4c47389a291db0d9c1ac89a5234625e2475c95b0eb6238e4ae80c712ae209e1af88e28f0711bc11c87550bf2463428181170dc20fd4331836706be25820bec06902c205740339171127a05f426f85a90b6216ec27984ff09f2252c4a889490e9a0b3433f84830f9625342a6894505cf10143c1417d88de01a409d813902ba019c0be89510e9a0b343ad894b018e145c41382e70ea6254c473c327143d0b9e0b082e70b85209e2af8565129a120c4a442e789c60b343a685810b1a25344aa830512820b9c11f82471266253c191837b0fca1f9c3b287670f8e21cc0f687858caa1b3a182c2cd0e9a0c123adc46f0b0e0ec422e417d80d204ec09c816102ba019c3aa85f9231a045c37086791296031c57a8517129a1aa44aa874909062524346875b12a5032e00c80070132025c00d801f01ee032406d815d00ce23ec0be820f0472469447188fd0196140c48740cb8192058407b801b012e0574003874d059a09ec41388ff00ea0ccc3b9839b0eba1d4c3c2891101960c9c33e84e30295238e11c88e1830a089a413c74d02c209ec47f83330736204e3a8875712261e7e31f890c8a0705843aa85f90736075419e817682fb23ec0b0815d00ce45c451a817d09be16c427984ff09f2204c484890f120e24443a682cd0cfe120c1a087cb1216049c2a680fb1446240a0bec8fb233211bc0b081171212140c3cf890f0e9a05f23cfc5f9231a1b8433c86a915ea244c48587490ae60d4c24189070d1a24443adc3270a921ba42a1c7370e42225c44c88888a07045c48488fb11fa140c487874d04f623fc2a1856d866611bc0b081270b8603e42c691750d820fd45128f528a0711bc2fc83f5076a0ecc8b7819d047e05dc0e844c18956240a0bec17d0a86170a0bec2cd0e9a15b42c0858d1216244c1a9817d05ce23fc182c31b0dee0e82173c16106660d5c1cd417d848e1904486411788de05842c391ad0b85036e0b080da819303dc064801f0036007404b815d000a045c16184c1060a247c51489d905be0b9c09c8a9702fa2ae2182c2c305ba0b8c1728959120223ac182898e8983045c16180f70192006c00e809702ba001400c84c10a0623d44708069027201ac48b89230f2e1d6c18f8329123a075c48a479788de0e4c1c7874d0e9e24b4495868b8be6197a281c39122b5130608b839307220b0c07b80c90036025c0ae8067000a001c16e82d705c60b9426085030f2e39a434581768f2f0b8c16b82dd07260e440ae809300ce016c345c1d711d9140e0ae85170a0601a41a588df11f605f4487450391f2238c49e8951060b04e40bec3250e9a1d6a08cc06d00d623e208bc0f70192007c00d801d013205740028019022e046448f8a2913b221fc09d84df09fa140c5598ab90aa21d348d74119822e03dc064801b003a025c0ae809300ce00140038019169223d44708069027204ec0358917124604640be8c831cd231fc0ba817315ea0cdc11b810b054b0d641cd417d800e001400c8b4911ea2384491811908de01740be8919054a0e0c1c2835906be042c48d85810ab6031c2e184f3124d0a9602d8337046e001c8bf417d91c20014003817d06b20d7c48e8797123505f602d823700ba463c4914119998e3cc46658cc902ea05cc57a8237066e24a41cd854b06ce0d6408c8931123a1e7c37b876f112e1cda08bc0f70192007c00d809702ba024c0028007054a209c08b890111d601a409c894302fa320c7348c7f060a0df48b243058472239c1cd81f5126905f6003805b02fa02e4345830514411a2e4758005000e466c0eb91b712b225dc3cb896482fb016c0eb8106822f209c15280f70036024c0338005022e43dc1c18385060a05f457a810b06b2333c000810882fb045c04980f7104e43dc18282a5003e006c00c917106b2042c0838005000e39a48bd80190036007c07b917106be0d9c107838507060df400e8001017202ec1498e6d1ce605f473581b503121a2c1d38475237a13cc1ee8e6f098a110c4cd468b800a1a2c34886bf1cf50c161be805b02de0a3c18280b9020d46fe2c085c2a1ef045c15280f7003e006c0498005000e006487b919b00b6320c63f9171237e08e41cd51bf8032006c00f80f7054a43dc8b8820f022e001c0028093104e466c02d8e69003a0cbc142828d021639b48db817d1cd6061c0c481b5237e02ec08351bfa2f631fc6418e7323760e9c23a91bd09e60f7473784c5121201ac4cd51bd8b860fd42bf83caa377)))) (q (q (ReplayFast.packedGroup 6 0x24b40638483123624a416a89190cfe1f2c2a682e71241045e237839302c2159427c85c306d616342c389291262249c063891b05b60b544968919060a247434582a50631005e06d82c302ba024c03382dd05ae0b9408b8209027204ec035818b12ca26144ac898f018e1d344c491b5002e0a9418c898709ce19fc0a58327132215ac13d43198aca09ea152c0f9000509ee1c3850283170b9416b82dd0586062c152827b0eb6150c4ae89ab09ce19fc0a5832312720c6c0eb897a84f70b9416b82dd0586256c4b489a113321d34273867f04f6052c4bc832303ae24da152c4bf018e150c4b4895712e2139c33f87cb08de1d342a685792356259a0c5c2e505ae0b741c382a506321d6c4b6895d13561d3413d818b12f50c6617282d705ba0e1c4ad896913421d3413d818b12f10a9627c856505ca0b5c16e8393070e0584063896912ae25c4237836b0b8625bc2c68975060a062c4b1420985ca0b5c16e82c302ba240447d88fd121e1d3413d91550412241c273867f02960c8c3af4209870e024c0c5c56502c204ac0eb917c822f0b5c06d80670232145c497811700d2031c4a1875b1295045e06d8119125e0b5c28b82e505ba0e4c1c382c302ba240447d890f0e9a09ec8aa818b120e139c33f814b064623dc08b84f31212120c3e5890b0a9a03f4260411788de045c1b589090906242a0c5c119125e0b5c172839300ce159427c81170ad9036e0b082e305b2062c06d8a9b018e2ad427b80dc83170b8c0b0916281b705848ad40cb819203dc00f801b003a025c04c815d0126019c00280070032032c06d88f5123e01a409c813b00d6245c491818b054a1d1c3a98755157624b41048343124908263ab892b190633441ce8173124208243098cea854b0a9418c892502fa16c42798927018e120c48d89290f92000c345c18f1ea10c6619c846f02c2159427c85c30256161c49380c712360d7c1cd823722f9062e48c818b0e8e1d4c3aa8abb22ee24b20c5c919123e11bc152818b124a05f426f85a909e613fc493892d09060b3433f89290f9615348d08920858b19bc15b417d924a11bc1b5817d1252120c493418b923e13e40c542a58e9a0a94496417d88de05842c3817c854b11bc3a7892b047a1a2a0c5c91f08de05842b285c30b0e249c063891b06be062c1cd82370aca05848a5418b923e0c6419e8341122a2aec3e6839d1241032e064816101ee007c00d8097013205740498067000a001c00c80db019624040348139027601ac4a189850472062c19c82c507360a941b3835906be137c2d8899312ee2594063898909e2261c49e898b0f92000c00bc3bf030e005a281c161024d0b163ab898d0ea626441c28c83233624d402f8615086633aa152c339047205841cd836706b20d7c4c9897712ca031c4c48587054a263c281898709ce24f44c582c506d5140e0b085650b86138623683a2854b0a941d242c588da0e9a152c33902c21594348812705261b7c05c82058cde09ca0c5c23902c22564510818b07361d1c3a98755132245dc4c7418b944208e4199834113221d2c47091b48197006400380050132025c00d801f01ee032406d816102ba024c03380cb06720a9409c813b00d60b1426f85b10b7613cc27f84f9031608e43c1839b06ce0d641af86c10a8613844d6897b127a08144d444e186ce0d7c360895f0af2081610288e4831701a40ae806722e2252c4a88949018e1d3428b8483129a1f240c542c580d604ec09c815d0126019c16284e10e8e1d4c3aa85030f0a1d6c4d089a313320d0e27383428f0b209c3aa88f88a8725ac06389a68a070e142818c8289c308e419c816107360d9c1ac835f09c2257c2a1875b134a25e44b489a1059224cc4cc84e7127a26742af857f0b8611d423d8995133e15342d2882f10621d943b3880f10e61e1420c45438672058411c839b06ce0d641af84e112be1e0c237836b0a8615e44d589ad12f6269c4d484e7127915e6063896b090625ba2a1c33902c21594093812b11c6043a270d18d0d221f9433c868f0eb6268c4d2897913321d2c2a142c5827601a40ae809300ce45c43ad894b018e145c473894909c20b143a387530eaa254c4a883438cf6153c2d291a9095d0b16237836b129a120c3a5874d12a62544347918c854b05740498067058a0a942d884f309fe13e4484890f120e1d34241890312150a964138343120a1d6c15288f91212243c3a6846f04720ce40b0839b06d60d9c48586c1090623ac48343439026209c11c833902c20e6c1a1836706b2244c47f8579121a24444878933120e139c3cf893d1216157c871493d8e92151437b88ed8b4a23b439b4933867205842b288eb024e04ac47187b70afe043a471c0b911c524463a4918d0d2219e434789071222150e19086eb0a9e150a486c33902c208e41cd836712261d2441389090fca1b0447589070906242c2af89038f92322a3cfc47b0f3d23b68cf882c91d70e7447247e5847217e48c686870dc2074c0c486c6858b0574049806722e20b142d485b109e613fc27c8909121e241c3a68483121632043e4c33902c203ec09342c588de1d6c48482c50fca243c3a688e7120e120c485836b070a1f2464488f691cf0ce40b085650256239c0c5d1750006062c00b48e784b2238e147816f22f91f962378755231a1a441b5868f120e242c488874b0905) (q (ReplayFast.packedGroup 6 0x1dec4f78053118608d4052454f80861d443ab8b8f0eaa2e4403e8b710bb613ac3a98b930e8e209c2a786131186015c5b944af85a612ba3cbc7510eae2e3c3aa8b9100fa2dc43adc5db19cd12be06f897480fb16fc3ad80190b7601f41fa85d90ea21d5c5c784af16e6118c3a98b930c26154c3aa8b910e8e0e4c1c688e70086106440788110eca1da442e88910cae0dcc11782330e4a2ba455186790cfa1e5a03ec4830ea21d5c5c78753172612bc5b98613187e118c2a9875b00321d545c88747072e0e4c1ef87cd1b5a177455181d503a617540ce88e7008610643e5880f0eca20bc2d2807d0a8707dc02f407d8ea216fc1cc8397016a01fc03e854291cf1d442578b730eb600642df8399072e02dc47588c28f9b1d443ab8b8f0ea62e4c2578b730c261d6c00c84830b5a0e641cb8393071a0e1400983b902a646246848b871496030c4ba44af873a1d443ab8b8f095e2a8c3ad80190ea62e4c2dd83990726239c30a87cd15d1239e3a9875117261d545c88b810cf6120c4738db6895f120c2578cea91cf120c3aa87530d2a207e3318db88f971d6c00c87510eaa2e442dd8399072613bc3e5454f8ea61d445c9832d0aae1d5c5c7846b046a05743aa8b910e8e0e64368887110e61d943b387a10ef620c408e80a10b4a039409a8067003a292a257c7510ea62e4c47d875517221d1c1ce8b810cf6139c2a788e70bb21b444388765103e12ba473c7530ea22e4c1ce8b810eaa2e4433d8757171e1d6c00c861515d20e5c1c981d502de1a7432a8dae8eb7120c3a8875517221d5c5c7875317260e5c1c988e70bb21774551875b18de075430a861315d22dcc0b7839d169e1a7433e8c728eb71d443ab8b8f0eaa2e4447385dd15461d4c5c988f7006e00d44ba88c302b611ac3ad8b730aa6184c4758043014a1de43b2880f083123ae3a88757171e1d4c5c986130906325402689068eb71d443ab8b8f0eaa2e4447385dd154600d4461803712ea23e447b88eb073a23f43ad8ae90096241e26089ee8eb71d443ab8b8f0eaa2e442ee8aa309061d4c1cb838d041a1d6c481c16f0d3923f63a9875117261d545c88b810cf6120c3ab8b8f072e0e3464a8c970c2a1a74574816f041923ae3a88757171e11ac3aa8b9109de056c3a98b93008602943bc877b0efa1d943b387690f421f1c3c787e91066035409e89ef00b22ba430a832b03d104f63a9875117261d1c2d68399070a155c19685a5023a0dec09e80e5029e292a473c8fb11d6239a47dc7510eaa2e442dd839907260b4c47c87ca91cf1d443aa8b911702139c3a98b930cf61d5c5c788e70c262dcc30a8ae909061d1c1cb838d0da221cc3b3877b11f631b43cf8c73118608d434e869511ca171c106816f0bf923ee3a8875517222e042738753172619ec3a386d110ee1da43e088730ece1dec3ab8b8f11ce184c5b9861515d2120c1cb838d11ee239410683f302ce36bc0d6869d02de2a8a472c04300ae230c0ae88e491cf120c47348f985a20b4c551803712e923de1198235154600d446148eb89061d443ab8b8f0ea62e4c1ce8b730c26239e63783f31b59239623580a489071d443aa8b910eae1d4c317848309ce13ac5c0839d16e1238e2898d9491c308d423586568adb0c9c392448389061d5c3a9862f0c621d442da8399071a23842b689ef00b204aa2b6c56d0c221d443aa8b910eae2e3c3a98b930e8e16ec1cc83930aae0cb4392882711160dd416882d30eca2a8c4ba885d01c6195c01b846716e123863a8875517221d4c5c985bb0b6a19e433d8d38904f0cb42ab86d10e4a1f964388785911a222a241c7570ea618bc318856d0c221d443aa8b91171e2e4c3a385b507320e343c28aa305a208cc3f288270da221c443987650ece222c42f86570b3611ac39288c3065a015c24148278ea21d545c884ef1027137c4ba47e58ea61d443aa8b9117260e4c1c686790cfa2d3c60682988f9b1e7c46180250f97038c4ba479f8b7e0e641cb8057016d1e163ab87530c62078c2b68755072e0e4c1c68385033e1e1433386970b9209d40b78ce70b9e172c69e913b02da44cc0c047858ea21d5c3a9863107260e343c287978d162d3a3cac507097e129a3c2c7510eaa2e443a9875f17251e0e1ce86948ebf19f4676456d8ea21d5c5c787551722176c5b887530ada18bc1ce875b8ea61d445c9875517222e0433d8cec8d1705bc14c45798eda1e522b6c7570ea618bc3188751171e1d545c885db16e217745518393071a0e7434a869d0cd205bc147454d9b6a365c2868da08a872dfc2bd8a4a8a2f457c43844df8b760e641c980de898316d41cc838d0255120e09589ee87770e341c2863b062d0b0e33882c2862719cc18980b904e50dae0d18ae0868710ec6c943238cd2434218cc00518dd0c16082800285cf44040c142c38ea61d441dd870a84f71eec89283ac84130a8c5a5418b8176000a0bec7570ea618ba0a5c7510b1a170a09dc5f50dc5048e11f816f0245045e11f816f039503de07b8321063a278207bc9dd065627fa06dc74d09c615bc2d240cb89c61d34164834b01930dec3678099a3621f9a04bc5ad08b900761c285ad02a1005e00f801b003a025c04c815d00ce001c00c80f70192058406582c30726036c00b88f5123e01a409c813b00d6245c4918797022e24940be84df0b5216c427984ff124e) (ReplayFast.packedGroup 6 0x32c3a987570bfa171c34b828f0ea22fb455f823317e2176433c802f0e8e048c26f899709de1b4443987670fce056c0008bf311ca185457685b5073201f413981d7061e2c74093834b140e0cb41bd41238196239c02987510eae1d4c3aa85ad07320e4c1c683850006048c2fe85c70b961a5c147825909be02e403e8997029e299c0608d108247014c3a8875717da1d4c5f988e50c2a2bb400180cb11ce0e341cb87ff0eaa16fc2da8399072623dc33480b90d2e049c12c805d07460fcc05a81cb0442048a47bc02f0196239c33c80530ea21d4c1c685d90eaa2fc43a385bb0b5a0e641c9828f0d2e198c33383a307be0fcc26b80e317d6265c271815b0da221e43b5879311d601f406280d291d70e4c1c282ba859b0c5c0f0402f80a61d443aa8bf107260e3416882cd05922afc5aa807d005e000c12c828e91cf239c12580530ea21d4c5f9838d019617643aa8bf10e8e0e4c26f8299132e2d5427782d311d512be2df8399072e0e4c01584af039523ae33e832704fa1f6636887d9111a21c2017c7550ea22fc42dd839305a6265c017887e91cf1d443a98bf300a61d545f88393071a0a443af8b5491cb05f467548c387e60e8a445c7570eaa173c0df85fc8fff1d440be875717da1d4c5f9838d072e014c106888a8edb1db43c040cb8eaa1d445f8875717da032c55f84c18bba339a241c02518d9032e02987550ea22fc43ab8bed01960e5c1c981d509061d6c5e3448382fa0e341cb8053041a1d4402180190ffe1d545f8875717da1d1c01a80371192265c0ae823508d6029427782d30ef61d9c43986cc8197014c0be87510eaa2fc43a98bf30eae2fb41cb839315da18546d685db0bba2f1c55f81d5006a23242418a0700be1302029c05302e607dc0654543a16a1712029c17d0ea21d545f8875317e61d5c5f680530cfa2d540b7888a80a7032c02181670eaa1d445f8875317e6150c4648053140e018c2ab832d02de2d5416681592309014e065817d0ea21d4c5f9875717da014c445caed0c2a33aa2a1c0930a86032e0be87510eae2fb4065865519d51ef62df85bb072e0e4c0188aaa8df300540e942178b7e0e641cb8035016d032e3a885b507320e3410b80cb0256281a10bc6f919ce207c3a8817d0eaa2fc43a98bf30eae16fc2dd85b507320e5c1c98abf0c06085c33d8be9097a0fcc05b80e31192265c0128c5b18de0b0c38b8c7a8ef31d4c3a88d711a861c5c6bd870d062a18ea10bcce70eae1d543a88bf1157e0b44301881f02ce085a37ccce7103e1d440b3875517e21d5c2da8399071a19e40958a0701962afc30182d1042f1d443a98bf3071a16d41cc812b140e0cb42ab81590b760e4c46188c9042e00643bc42178eae1d445f6846b04661d4c5f98747072e0e140d687bd0f7e1d943b3888b0ef61f9c39280a306f6019c10b82270df1230e3ab875117da08cc3aa8bf10e8e16fc1cc8397016e006401981ad132e1f04277876910ee1b42065c75101962d54673817d0ea62fcc3ab8bed0b7e0e641cb816f03922bb405b84831191207e3ab87550b9e06d42fe40cb82fa1d543a88bf10ea62fcc13a867d019636dc40f869681971d543a8875304ea339c3ab8bed0b7e0e641cb8393070a230c19186970b8e198c33385fd0bf607240da80b70572232403e815d046a1d4c3aa87510eae2fb45f9861515da0c9c5f885bb0b5a35dc1268b9d03ae1be40658bef17d5230e67387550ea22fc43a98bf30cfa230c2e58dbe91871d543a88bf10ea62fcc33e8c9719ce1d5c2fe81c91123001463948618fa6094a41dc83b0b89217e2e290e107fd217664980091a6d1de60128778902702ec25e47ff8eaa1d445f8875317e60e4c1c686790cfa0a645aa47cd8f4222343c647cb963a01b45f347978ed221823bcc0e3132d12be00880b4890704440f186150096019464a422f8da20f6443b88630ffd07b60088002827b0e5c1c9913080fb1d5c3aa87530ea21d1c5c98b8f172201f45b8846709d6176c09e8ae9045e185432b885f0ece1ff41ec81ed00861d4426f897500fa2dc42df8399072e006401380b7118507b63a88757171e01f45b884670eaa2e442ed8753172604f457486150e8e08bc32b885d0eca1f1c25784831b6e19f45a7832b07260e340f68167053104f63a884af0eae2e3c3aa8b9100fa2dc42ed84830ea62e4c1c9838d0f9619f45a7813d16e6184c6d682990eae1d540b78602827b1d443aa8b9109be25d4169815b00fa2dc42758757171e119c3cb87cd0086016402b89ef118608d447287790ef61df43b287670ed21e843c787e9106604f406a47cd8f2e1d443aa8b910ea62e4c3e5867d169e137c4ba82d30eae2e3c03e8b710bb613ac2338483072e0e34106816702de0f645518803046606b43e2c76d0f891f2e3a887551722137c4ba82d3095e1d5c5c7807d16e2176c275846709061d4c5c987471b6e1b44309887716e61da43ff83d90f2f1d4426f897500fa2dc400c80270f3e230a2a7c1c902e512be3a88757171e1d545c8807d16e2176c27584670ea62e4c3a385bb07320e4c33c854f15d208bc30a865710be1d9c43984af0da1153e3cb87550ea61d5c03e85fb0b8e1a5c2e786030cf2120c3a8839707260e3408b816f0032083440980430ea21d5c5c78755172201f45b885db09d6119c3a382d30da221cc3b3854f02b6))) (q (ReplayFast.packedGroup 6 0x1d543a891b88a2f1d543a984b70cce1a52263c7510eae047454184df136201f406080530ba63442114c7530ea21d5c61b832b023a2a0c0298755186a137c4d882d302b6010c3a3818516820d4411484c6879f0dec06a87e706d721d43c7411d80ee047400182f38b5a0e641c280b9029d047603b80030ea21d5c1c285ad0732053c0728755186a137c4d882d309de056c0218753186e1d1c0798a1b013a155c1968679023a145c366409d8ea61d443ab8c370eaa30d41c9838d052602720f5ca1b0aae185c3e680d283cf1f9c1bd40f58b5a0e641c2814e81e716d41cc838d01e6049a029c0770ea21d5c26f89b10b5a0e641c9838d070a014c00182f303d6079c07a829283cf1d5c3aa87530ea216ec2d68393070a0c8c0f382b70d2a01f40628c21092213643ff84da83d71d5c3aa87530ea22d840f587530ea21d5c61b87550ebe30d2179c7510eae137c4d8805300ee000c3a98c370eaa30d40a08b610cfa33b426f80530ea21d5c4d88077000605043aa875303d71a5c0f3c7570ea216ec2d68393070a198c33382bf09b624420a0c7570ea216b41cc8393071a0e1414780f584b202e403e814f01822a0a04fc0c100f902763af8b6080a70e5c1c280f5044e01dc02987510eaa1d5c61a84df13620b4c277815b00860e5c1c98067013e006405380d511ae00e401d878f07d21d9c0e6877b03ee02741168af2813f014c3ab8755013e04e62e69106813f315467b87570ea20e5c1c98d0503a6027a07accf70ea21d543ab8c3509be26c4169815b00861d4c61b87471682085410982111946050407a816703ee2bcc19584c6813f069c570405380ee1d443aa8757186a137c4d882d309de056c3a98c370e8e16ec2da8393071a04e400c80d500061e4c3b5887900a6176436886790cf619f460a8b61097a015605e829280a71d443aa8757186a137c4d882d309de056c09c801901aa1e3c3b388310f1a1d943e387a10b5a0e141cc809f02a62a0c6518cfd19ee0e5c1c98d0500a607341b58cf480a71d443aa8757186a137c4d884ef02b6010c3a98c370e8e059c0fb8af30656079c0f5822d034a014c46b8ae1005e00d402a8be114360f3c2ab811d026a169209cc385013e0e5c1138138813f33dc67e82f3041e027c07a81f702e6067c0bf87b50eba21543268605181a342204fc06700ee1d443aa8757186a137c4d882d309de056c0218019014e035446b803900761e3c0cf83cd0ece05fc3bd87b9013e1d8423087f907550bce3a887571682050409c409981320dea0a0c0670ea21d543ab8c3509be26c416984ef02b6010c00c80a701aa235c3c7822b0ece1dec04e413981ea07dc0ee40f598aa33dc3ab8751072e0e4c0e58cf503422b8203bc7510eae03d426f89b1027201dc541807b181615ec03c8b4106a2004c0058011122a17640338755186a0b4c277815b00861d4c61b87470b6a0e641c686cf10de21c43b787650f521e840a080e5024e286c2ab861682731d443aa8757186a0b4c27787470b7e16b41cc839707260e1405a800d005a00ac0a984af0c062a0c6828cb3018204e4096807d1a461b3c15b886f0ede1f7c12587530ea21d5c61b830f177e0c84179490f872e0e1414f47d980021d5c3a887550b5a0e641cb8393070a004c00a815303a62a0c2e6890f0bf630848ba80c3181601ac65140f58ea21d5c46b80f50fb211942308469005e302c5f0800122ea16fc2d6842308a903d63a887550eae30d426f89b105a613bc0ad8747072e0e4c1158231045a2d045708af3030e03d406b87930ed621e40fb81cd1237176436747d98ea21d5c46b8755186a137c4d882d309de010c3a98c37072e0e4c48c8019004e00945f08ae10f7a176448d81cb01ea2bcc02f87d90cf60e7460a47d98ea61d443ab8c370656059c3aa8c3509be26c416984ef00861d1c36888710eca1f1c0f340f580320e4c1cb87510eae0094570891b0396059c0138be10f7a17643aa8c3505a613bc3a98c370e8e03d408b8b610cfa1f6413f491b8eae1d442d68399070a00440c38ca102a62d040348a8281eb1d4c3a88757186e16d41cc8393071a0cb4193832114362d845df8127022e03d40088187150632840348b409233056c06b80a5122f1e3c43a877a922b16fc2dd83970726074c1fa802892271d5c3a885bb0b5a0e4c1c284dd057e244661080c500f9243e3ab87510b7e0e641cb83bf001e0ee460580b517c2235c013806b18991f7644c87dc921b13146104907906e1e4a47ecd850876365a30bc32d023d15b633e856c895f1d5c3a884af0bb6185a257c7570ea212bc5f048fb872e0e4c8a844838bba120a47cc5a511ef1e3c43a88308ed31da43be48e791321ea2472c0d70f9a047a464c2f121451ffe3aa87510ba21afa1a5c393070a0ada029c7570ea61d44029834b186d1f2e05b88d68c2f178457044af8bba2af21a5c61715f1014e3ab875100a5048e1cb8393071a0e14006918880531d5c3aa86030ea230d44d88ae117c217840148c6c819735dc87a8d5a80a7184c30c8af2805f00bc47386790ffe010c06585d900a61d543a88bf10eae2fb43a385bf0b5a0e5c1c9812309be265c0ad84ef0da221cc3b3877b069612bc464823508d60294050801900ce072c00a818708ba1f2a1a5c0cb0eae1d541c983850bfa173c2e582bf071a0e4c02988e70eaa) (q (ReplayFast.packedGroup 6 0x16d41cc812b0726037c04f82c901ea039408d42c98ea61d440948c248237056c3a3811a813f00a43aa87530ea21d1c49d88f3136626d44d6832b0aae0b2430a84e3013d046e2ab832d0e4a046c3d3c893069720dc3d340779aee43bc6d4402f81ea01dc191802f069601f404180ca82030f8401f402f81ea01dc0fc83230baa04040178003017609743e3c6630b91097601487530ea216ec2d6839907260e1426d8db901be0aec309807d184a26d4094c0c51a2104062ea83230eaa1d4c2dd85ad07260e1428b85c90cc6136c15d83c903360e744814077871a1d543a985bb0b5a0e4c03b81290baa172433386630cd20a3c080869c82530e4c1c281290cd202e418785c904e6174415f41298eaa1d4c2dd85ad07260e341a5828f01061a7434b85c70cce04061ce84db079103d63aa8753071a0e1407a8101062e19a434b825d0005040633285c90c760e341cb8393070a175489d40f58b6a0e341cc81290ea61d443e587c703be03d408e8d290f9a07e40808a1d142e1bc4500411d823a285c50080ed13a91f3664380091a2d04063e587c7020207840ef80290ea216fc2da8399072e0e341c28435041a1e8400e8227103e04743e68d24823b047452f80e917711f3632a8d22820316d41c68399025200a43ab87530ea200bc206862f0fb233ac30987cd02011f6601487530ea2287450b8a010de2184c6de47cd986203ac5e247cb8ea61d44332870c8f8f16d42d6853b0cce1d543a98b4d0d291f0637a80028f43113c207478f81da34a23b7c7530ea21c3a3b3c5bb07321d961c980df007515c68ae865683d70f8401e414180521d543a88bc30bba2aba08ec0eb01ce29fa041c6630ffd01de1cb838d0105014e22d83c680531d5c3a885b507320e3402980290256286a014c0530ea21d5c2df8399072e01dc05b88d7005200bc0268c82810705f410640298ea21d543ab8c35072e0e141c6839300ee46244d885bf0732014c05b88d70ea630dc041811d0cf619f460a8b61073a2f8401480271892012c3458af2823b33b4041c5bf00a6020c2da84350c221d443aa8757186a0e5c1c2838d072601dc8c489b105a613bc3a98c37065a155c3a38679013f0504392409d8452065203bc7510eae006403b8c1509be26c43a98c370aae0cb404f8755186a13bc04e41019a3e104c643409f8eae1d442dd85ad07320e4c1c280e5029e2a0c07481eb185501de04187530ea21d5c61b832d0aae1d5461a87470b6a16b41cc83850cf6139c03b80e5029e2a0c0748c2b0a7a14e437284810e42223c3b38821095901de3a887550eae30d43a98c37065a155c2dd8399072601dc273809d82b20b4c06b87cd0235020e08e809d0eae1d440418c2b0a62331404f87570ea216ec2d6839907260e14001800b001e054c26c8a831842030c03b409f8a6a1d5c3a885bb07320e4c1c286f50202037c541809f1361047604e87570ea2020c6158535198a0e5c1c9838d070a46244d8811d0dea0404541809f8182030c03e8c21057608a404f411d8eae1d4404e8cc5010630ac2988571023a000a2b8c7570ea216fc1cb839900a602dc46b8571008a31222b8c7570ea202740728755186a0e5c1c2838d072646244d882d309de16fc1cc8053016e235c3a98c37065a155c0ac8747004a046c57087a10eca21c448d87bd000504763a88757072e0e141c68393231226c42df839900a602dc46b85bb0b5a2f8401480270fb231ac26c890d18c5020e04e87510eae16ec2d68399070a04742b885750ade302c5418c2102a6020c227818b09b1047604e80e500a61d5c3a885bb07320e4c06f811d190508a61c98385056e174c15d409d80a61d5c3a885ad07320e140a78a83013a30ac0748575190e137c08ec9b10ea21d543ab8c3505a613bc3a98c37065a155c0ac80530e8e16fc1cc839702361e843b2878d105e035c2d2801901361f2a04ecccb013a04720f5c1eb00ed047608e800283d71d443ab83850b5a33141cc814f150616ec06180c1184201f424684db0d76027a0a0c7e50d9902763a88757070a16b46628399029e2a0c0738bbf071a027418b852f017d02763ab87510b760e641c9826300fa037c04e411d8ea21d5c1c285ad0732053c5418cc5025a32843ab8751072e0e4c1c683850016004c00891891362245406180c11226308403e85cb013f1acc2e4409d818226c203bc0df1361014e3a987510eae30dc3aa8c350086137c4d8815b09de0b4c02981eb00a61d443ab811d150601dc26f89b102b616d41cc838d024e0394152809d00062efc44480fb068e1dbc61587a90aea04fa04ec7530ea21d5c61b8755186a027c5b0867d064e01dc3a382a500062efc07d8c2b0a921bc439040538ea61d443ab8755013e047454184df13620e4c1c280c30182308403e805305761acc34b809c80a71d5c3a884df1362047454180c31842014c03b85bb0b5a1dac89c84da813f1d443ab807709be26c411480530ed6027c19180030282344204fc2290ea21d5c08e8a8300ee137c4d8878f0006096404f8d0c8f1f08a43a8875700ee1d4c61b8755186a16ec2da867b182a44e425e476b8eaa1d442e982b30ec319bc35f475f90c61f02114c22907260e34147875d83ee05ca263c15b11c908a63a88757023a2a0c26f89b107260e34147829302ce05bc579822900fa03042638d110af7) (ReplayFast.packedGroup 6 0xa45f285db19ce1d5404a87570245015616881ac80670254019802f0ea61d441cc85bf0b7616d41cb8393071a024c46e80b501660f8402a41238b9a17ea02ac3a5074612f402b800300aa05da049c09502460f841cc8123012600cc2dd8764824702543a98751073216ec1c980e3136a08bc021812317ca31440128ae707be0a7e0178ced0ea61d443aa8c390b7616d41cb8393071a33bc0e985d10ed60a4c5b2867f182e12f4119c66d2179048e3a8875307320e4c2dd80e3136a1d5461c8123005108be64182c918a1048e277846b046a05742ed8027014a0f643c087ef10050256650809519b903ce01487530ea208cc11a8ae7006a237204ac7530ea216fc2d6844308ba3042019c5ad070a00cc006800f0b7e0e5c22e822701e500ce3a9875100662f941cc85bf0b7616b41cb8393070a02d446e8095002a03840a989b5150a009c6268069044e2d1a04ac0290ea61d443aa8c3900662f942ed85bf0b5a048c6598d85012a365c22b843d1821048e2df839700661d5c3aa85ad070a180c22e829f01e71d4c3a88c1108ce00a204ac7510ea616fc1cb8399016a23740148755187200cc5f285db196631b404a83a30846324a019c3f90ea61d440198c1080f720dc3bf4079873216fc1cb90d8806700043a9875100521d542dd85ad072e0e143218b47044e048c0c7800d002a26d45c987b7006500be3a987510eaa30e401487470cf200bc2ec80f309be26d40ad82d309de1b4443988750ef608bc021807900f6237411a846b014a009c0128be515ce0fe4608890f08cd0fe62df85ad076a117203dc7570eaa0e642df8397016a00b4015860280f308bc02187530ea21d5461c867901e6137c4da82d3005e17643a384ef0da221cc43a877b02b600a403382a511ba01e403d8b470c863042152c23508d60282117c7530ea21d5461c867901e6137c4da82d3005e17643a384ef0da221cc43a877b02b600a41cc85b507260e340958a1d0252237411a846b045e0a9403380110142028c025804d004e009457c8bf317ca2b9c08b839d0d390a963a8875301e604a446e83f90549119e3218b4687f3320c164c09519410a963a8875301e604a446e8c51045f00a411a87470ea61d443aa8c390cf203cc26f89b505a600bc2ec84ef0da221cc43a846b0ef6056c1cc85bf0b5a0e5c1c28019001e003400580a302a611741138a85182201bc5a34129873216fc1cb80b7001602ca079c02f01e60fcc3a987510252137c4da412981e61d543a9875117ca006433c8c3900521d1c169822e81e703cc01783df0ea61d443aa8399072616ec07189b5005e16b428b84d9025219a434b813f05922e4c12c8002827f1d543a885cb0d7904a62dd85ad09b21d543a887d901f6049e33186bc81f71d4c3a88393070a1e9a079c7530ea21d541cc83930b76038c4da802f0eae16b41cb83850c0617ec2e585cd0b9e072c19182b9172600ce26e82c8805f1d4c3a88755187200a4017875b17c900be3a987510eaa30e41cc83930b7604fc07189b509de0b4c019838d0b6a00bc0958043024e19e401487470b7e0fd428b800301e603ec05c8a85186204a433185d10d9a1a5435e8871073a0ec44468bf31822203c231854707f104fe019838d0b6a0e64017812701ca19e43a987510eaa30e401487470b7616b41c9801900060a9405d80f301f62f145428c3101be0d1c0ab8575136a0b4c27786cd10de22643d4822f027e2f9406183e108cd00ce33c87530ea21d5461c80290e8e137c4da82d3006600643ff8033001e1d4c3a88755187200a42dd85ad0062145c57384d90bba1f9212ecd05098a3682019c7510ea6137c4da8755187200a41cc85bf0b760e5c12e8be50f7a0fd45738013090602d446e402f8ea61d443aa8c3900520e642df8397005e137c4da803304ba1b2c5f280b70f7a23742418ae680671d4c3a887551872137c4da82d3143a19e40148747003200cc3ffc22f17c91b2e3a88753005e0e642df85bb072e09745f283f50d96004c05a805c805f1d443a9802f04ba2f92260c0df1369097601487530ea21d543ad8c38805f1d443a9825d16ca28743aa8c39005216fc2dd803307ea00bc365806311f6130457346cb8a2e1d543a987510b6a16b41ce84230d2a19946728cf319c214dc2868c3080671d4c3a88755187200cc16882d315ce00dc4da4033803219e43a987510eaa30e43a38033136a13bc36687530ea21d5461c84ef02b221e441b879301ad119e26c8c24806700640ac86790ea61d443aa8c3900521d1c019803711ba2b9c11a846b0bba36c4365866310e61a5443a839d0ef62fcc02680a4845f119c2ed84eb045d09763aa875304ea1a5c33186690a2e1a743a88c390052339c2ed8be5073a2fcc0be825c8f4f0aec3d347e59b0a368468284c518491f7e33390e68fb31d543a987510b7616b426c822917261f3636082c88f4f0b245c945f18cc6138e2e585c8865717c42e441298ea61d442dd85ad07260e1426d82bb184a01f40638d1081eb155c30b87a70e4900be017807d07260e1407a811b0576198c11485c8823702e4001409f87c20e8a017c0f5031600ba041c30f04e500be14d808307320e4c2dd80df071a16d4095802f0cf200a43a885ad09b6027c164832b0c2a046c0948a0e86571d440948af082370a6c04185bb0b5a136c33c802f071a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0a3fcc4bf121a353c6b687f905d62d2c12a864312af449c3eb493b9abe36d44a9890c922b1d543a88915071a0e142e5839707261aec49d913b070a16b41cc814f071a0c5c0ef87570ea6254c4ab8d6d12b2256c4ae8bbd12aa1ba424d8bb292bb1d5c3a987ff0dd630a424d813d101e204a4adc6551ae230340ff8d2f001232324accd6d1a36077c3ab87530ea20e5c1c9838d005219546b8862f181a12ac0e6811d095e126c4074957854633124aac755027a203c55289390bbe17745cc49539af60a8c68a493b871a0e1418b87f91abe350c68c860b11911fe603e84bf03c2083c3ab875303061ee441587f9075e0eb421b843b0c7e0f345b48b8d0dd636d46cf890d081e126c09e49358ea616ec2d68393070a0ae46c7893b09ae032c49a8b85070a0e4c15c807d1b8a356c6bb8da912a201f43ab87550ea6083c32081e1171a2e2c17588db8dd2236a49dcd8f0b7e16ec2d6893b017613744918455129d25463758b4a929f0e141c982b9019601f43a98dc51ab635dc6ce843b12861bac5be493b9276253610780cb1b8a356c6bb8d2705e22d2a49dc38507260ae42dd85ad071a078418b80bb09ba032c49185bf0b5a115403e875715ee24ea4a2c5bf0b5a0e5c1c28ca7044e11744a2494b92261b024a1c757128525160f082eb195208a44a24949981e2c943208c0691af1d5c3a888d7163d25163ab8ca30546250e5a58af700f9250610782e6927f083c5a5493d84521364360491b895e246c32089338eae24ca49dcb0521ba367249cc4af0eae1d5440986eb154a2eec2f08b9690271d5c3aa8753102524de3ab875302f6190456f86e915a9248649084af0dd223dc46e49359b5213146884933959a307c5ea4921924223de6d48d11098a363a257c7550ea200a425788f70bbe2f8a490c7571242363c6d4848b102a22043f983af075a18fc60f8acc926333dc2628d4a925b060c3dc87bb10561f843fc885b0756193c2ed85df15b9246e3ab8755123524964958925167924ae2ee85df162d24a63a98751152a2a4c3748a8c924f2cf454789258bc22c52491c5c70a62129a490c7550ea200a461185dd15a5247e202862e91b7191446d491d8eae1d4c32a90f31b79246e5998a8b0bba2cc248ac2290d8124462e885c70eaa1d442dd85ad0d82244413949138536428a488c0bd09b1243e886848a921b1d5c3aa890d22322db42ee8b6e8ec71d8c0c1490d8eae1d5454f8aa10bb62a6a481d101030123ee5618ac50bb62ac247bc7550ea212bc57248f38546428a472c7570eaa2c9459185db162523763a98ad1183e2f6246bcbfd0c822fda460c8050ca2214e4408852917f44a40c1488d8bb62b3a439cdbf0a2e36a2438cc1b0dd63072418c8450b89208625f83ae902730cc56f85e117bd203e2df85bb0465200e3a9807d16ce1ba45b547ff8dee1bc401747e58f9a30143ecc6eb18051f363a9875117422e9c3748ba48f7b03a457547b78c7e23040358a3a8c93104442f46438c92190c01447a98f5222e403788be8f5301ac0368a388f4f1d5c3a88a7314da190451b4793887e217a3c0c5db18011dfe289860f218d1df62e290b507551d965898bd10c822f2a3adc159059e035a365c027045a012c48c46898d121722349c2410165139e306864f07fe432442c44c18b061d12241c4750ab6170a233c47d0165118e34985630e5d0fe63a982e10d1e1b7a095c16102550b4633782c9817a129a14fc32d0e4509ee33584e2827f169c2d58434824713cc2c3846f0b8503ee1c7837f0baa089a079c15d009a155408f40db82b20ca4025811e806f09e47b4403585a613bc2d288f701a500ce335870c805f00bc0018037072600cc0088035012a1d5c3aa838501b60a6c15f85cb0cde17f42fd813f033e0f3425f8cd519ba038e13d818081b71d443a98399072600cc2dd800b01c226d401a80950eaa2e4c3e687550ea216ec2d684d909ba19d42e586be806f1d443a98399072600cc2dd800b01c226d40088035012a17643aa8c390b5a0e1415b8b93006e031461284d909ba172c379403789de0b4c0ad874701a61e4c41b88790d9d00be01a802f0ea61d443aa8c39073216ec1c9838d006e33b41f980e3136a036c60b867f16ca0a4c12c82f3172633140608a8481b700bc2dd85b5097a125c05e8491027e03ea01bc035005e1d4c3a887570eaa0e642dd85b507260e942fd84bd0b9602f424880fb098100d601980670ea61d443aa8c39005216fc2dd812301b6305c2738ce70bb617745f28ae707ea00d401b801901e623744da815d08d6028c169877d10c61e4406b42338006002c1fa40db99ce048c0198067005e1d4c3a88755187200a42df85bb0b6a176c2ee8be515ce0fd41ce8031006a00640798bf300062374231815d01461e043f78839097a124424a8c251862151c06d41238066004c0018233024600bc2dd85b5017a443a119c1230066004c01785bb0b6a0e94001881300521d4c3a8875518722f942ed803300260e4c1c6838504660eec18b8d4f0baa08842e48ce9033908ce6918d6d00661d4c3a88bc505e236d431d8d4f027308840f041238ea21d4c3aa8c390052339c2ee8ae707c20a7a04ac7570eaa04e2049c5d1046500ce04a809307be024c01980950ea61d443aa8c3900520e5c1c98ce70bba2b9c1f081d481271d4c3a887551872) (ReplayFast.packedGroup 6 0x16d42d6853d08aa35fc289824d0c7e1e045e441a58dfe082467785cb04b202f4407813d0902171c3ab87550ea61d1c1cc85ad070a12ac6218d5f1b6a12bc42284bf0d762444486814f1a2a0d3c3cf83f7123a204c28a824d091a04a434a8dbd1b82181438d87191052083c496843908821cdc44b8899105a1f8c2d2914f07a2069455b492d875e193c42ec95b0fe920a64098757124e05ec56e867b159114562a485730a2a1cdc414883711351e7e407813d0b7e16b41cb8393071a0e1422a879f0006075c005817318f6001c69f48458b9602f440783990b6a16b41c282d10a7a053c8828dbd0c0a1d443aa86c1053624b2255c2090dfe096405e8cef0b9616d42d684ab0a7a2114246880f074904a63ab87530c5e18c40ff840503ae04a2422c507017a172c3aa8751073216b41c286c10536053c48f8d4f126e083c0c187bb0fc2211449e81df10ba43b46d6493d8b96171c3ab875305d642840eb8daf0c6224a46d649378a0e172c2e387570ea607740f082eb214236bc4948dad0c5e07fc2028129812204a404749298c161c5c87686fd228a20fa48fc5cb101e04f449b891f1252171c3ab87532142075c6ab86311aa6195438b88129253203c09e89390caa44146a9491f8b96203c09e84af0b8e1d5c3a981e12142355c49489270c7e1954472891f1aa524a6407813d095e1d5c3a9864110261c5c6a989290c5d24de2e5880f0ea21d54360829b0c1624b64a083a3125310143cf492583ae18c2255ccef04b20b4425f84ab0c16103c21b90b690bb30340ff885c8ef312bc49b890c8957096405e8cef05a212fc2e5880f027a1de447e84af0c7e0934374881284b333bc2e587570ea616d42d6853b04b2364c6a38d851b0234743058511095604f4407824d0caa36243188c0d03fe34c40048c8e89571d543a885bb0b5a1364360829b04c6440a12cc5ad0b6a14ec67785cb04b204f42558d5f1b5624942628d14924b172c6da880f0b7616b426c891b895e1d543a886c112660a6c320863f117d12ae2dd85ad09b212aa46ec65517fd1f66494892b124d1bb6257890d0c8224dc1268d4b0a223462255c5cb101e04f43aa87510d820a6c376840f081a10dc25581e110c2083c498825d12be255449c87ff0bb624f2255c7510eaa1b0414d85cb0b8e095c85087d91262182c12e89410c160e142d68399029e0e340ee892d09561d543a888dd124a190401784af185e246c5ad49258eae1d543a98c29049a2d64613891b8cfa36ba46ec8dd095e348c2888da091bb1d5c3a986410dd2204c5408a1901d2348a3ecc7510eaa1b0414d85cb0eae1d4c3ec820f03ae18c445f8d4f1aa6195449947d98eae1d4448d8d231b4214445978c1d0c823062376c3850b5a0e640a785bf08aa1f6449888dd041e1bb40c187bb0fc2216c3dc882b1016182c3aa895f124a193c2ed85df158923762df85ad08aa1e7a3b2c7570ea21d923ecc5bf0b5a11543ec895d11fa23742578c1f0dd22b2a4aec7530ea22fec5fe86e917e91e7e0ee8091011e002c3cf83a28fb31d4c3a88bdb17a61ba45ec42598b5a16d429d8cef0b8e1d543a987510b761364360829b04c609640f08697041e12f43ec840f086e25744af8d5f126221824afd11d030525761e683a490c31d4c3a888610ffe2ec43748bae8fb316ec2d684d90b6a14ec2df84550fb236ac68a8d9f098a0d0c30690b68fb3257449881830f761f8442d86510ddb10ec6ca84c519fd194637687530ca21f343ff87d892bb1d5c3a888610ffe2ec45d6863f173d256e436885492b3021400149158eae1d446ce8da90876143448a49458c1e433a49ec5df15ad24ee03e863f170524966918d9710e3183c28984028dff08242df85ad072e0e146608ca7195a32f42e5822708ba32cc0f0830f194a2494283887105d6182c2e58cb30eae1d543a886c10536171441e883f110221b43f987b31106060c0c086ff0c8619041d589358bc2301a492c7570ea2103c657843b0a2624568568b2090e312fc0f082eb0c161d5c3aa85070b8a20f441f888110da1fcc3d98883075e0eb437f86430c7e2cf42f0817e90c31d4c3a8887117551fe637f90b1110508264a28935041208a23efc60b0b891de630590b6849b1d5c3aa8bdd184e178456a42298eaa1d442dd85ad127908262e5824d1a8e36146b18209017608a409e880f121a0a8c67e42099b26358c6a3838d070a0c5c68e81e105e2083c1048cfc849b172c2e387570eaa1d4c3a88915017604f440782290d8212fc49d87f90c161de46a78d43095e249412682eb0fbe204c49381d70c62354c38b85c51aae210434b885704ea2182493c7570eaa249a3efcd430c7e19541d78d530fe6303444087df1a561f448728d56849b04f44078d4f095e350c3a98393071a255449c824d0dd619546a98c0d0fbe0a445a98b5d1531249630584bf0c8642da3bcc0bb101e04f42e387570ea624946b684af12b225744ad81d70c6235c432a88130ef2257c6b9495b8eae1d540ee895b124d25760ef895b1271249605d880f027a1d5c3a982a31a0a12bc4ac895d124a075c3188d090caa204c38b8d0d12bf05cc3ef49258eae1d544af8531124a24a24afc5bf0b5a115467f843b11c9257609e880f054634140ef89390caa342460681ff19ea002464249598eae16fc2d68643126e05ec320853108aa)) (q (ReplayFast.packedGroup 6 0x16fc094806708ba0e6400e8229017a01e43b2878f1a4622343d340798b5a16fc094806708ba0e6400e800300f222141e08a371a4622360968d04910b0e640948067003a1d5c3a884430f6e347467e812d147912be0f0812900ce16fc2d688851a8e356c2e5845d113212bc1e683ab0fe62204402883d112e0784094806707320c3c44648cb8a62103a44bc897062a1f7c6af48978b8e1d4c3a8838d070a0c5c385885b0a0e35243068402911b007468c87a7025a33da442c2150251216e11485c70ea61d44422c52f0e151bfe42b888487831d5c3aa8a89164a177459142f380522d142ee8a9484530bcc25f82290baa0e5c2e6839307821bfc0e9800f07c20f1237fc2290ba20e142ea86ff0252019c1cb822703c20bac3ec8d5b1aee032c5a547d9842a356a37fc3c10252019c11485d5070a0e5c11381e10ba217342da85ad0fb20c3c29d840f1ab60854446843f1b390f060948067045217541c28397044e07742e683990b7e0e4c1d983c10dfe07340e981f701661d9a37fc12900ce08a42ea8385072e089c2e885cd1ab608543b28db0860b0e642d6838502a50bce11485d10b7616b426d82f30252019c11485d5070a0e5c11387570ea2190c42d42f38252019c11485d5070a0e5c11385d10b7616b417983050252019c1cb83990b7e17541c2822703ba17341c981cd03ee02cc0e9800f07661d9a179c12900ce08a42ea8385072e089c2e885bb0b5a0bcc182c4db11ad0bce2e885cd07660ef437f42298b5a04a403382290ea2171c3a982f30e1a0c542da870b0a72174c2dd84d70732007447b85ad0b7e04a4033845d0816174c3ab8753060a075c31888450886363a3c7c4431b090c16094806703ba225c377878f14d201a446542f38452174c47b822905e607840c9818903be16ec2d685d309ae173c2da83050a6e16b42df812900ce117420586ff0252019c37783990b7e16ec1c983f501be00e2414c7570eaa1d4c3a88b9f17ee2ff45fc8bfb158217743758db4860b21846e242f38452174c47b82f3071a0e1418b85bb0b5a08a42e984d70b7e04a4033845d0eae1d4c414819303ae18c44228803060a103a37fc6ff1b6121164868db890530bcc1c68385062e16ec2d682290ba6135c2df812900ce11740ee88d71006102c20786ef0206225c3c7c06d00de22da179c5bb0b5a08a42e984d70b7e04a4033845d0b8e1f6441481e1032209cc05c86f505e6103c40188f7173e29a43c0878f17e920a63ec85ad0452174c2df812900ce11742e787570ea616d4187853b081e200c414884503ae18c46d88dc51b7212ac46e48458ea61d445948b2716421ba46e248298b5a16d429d87570ea2371425590ac8453236c41482288ecb1d5442244af80ce0e141cb82270b5a16fc22e87570eaa353c44c8765095e23ec320893491f71d5c3aa88fa91b704a40338385072e089c2d685bf08ba20a43aa87530ea2078417588fd1b1e356c6e28443042a2ca45928b271aee236c6d448fd8252019c1c28397044e23f40f04911833e4502486c7570ea62fdc5fd861515dd23f6414831511c70eec6ad48998886351a44bc7570ea22c7c42dcb310c7e2cd2414c5ad0b76136409488290b5a16fc033845d0b6a1f641c28397044e0784187853b081e200c2e387550ea21b04850885b04ae225c5908afb0956370244bc897042a351a44bc215126122362d685b50a761d5c3aa8b23164a2c8454484ab0bba36d242dc5ad0b7e019c22e880311ad2116493892b1522176c54348299b1e04a403385bf0b6a16b41cb83850fb2371422e822703c20c3c29d840f12291e063a987510b6a16b45fe8bfb12ba1bac29d830f173d1bfe3aa87810dfd200e21f84431afd1f662e387530ea21e7e188870c8f031d544998c1f11191de630690cc8dff24cc5eb85dd156904a609485d319dd19461c283930572032c4868db0895712ac4718d20895714442868d1e88831d543a88029185e177456d44398b6a16b429e8343817614da168c0cb19e6093640187ff0ea601f440186eb171104a6126812884bb1d5c3a9802918521bac5d9424d8ba233ba104c7570ea600a43748c088253171c3a9875102521c3418a863b19a9069630290f082531d4c2df85ad04121bfc67785cb02520c3c05c81e1027a203c1268d931b0a12bc4aa89390dd618fc0d28455010e12ac087424d84121bfc6778129061e244435d829b03c2083c2e580b9101e04f41268d5f1b6a34540c1891b0f7213144158dab1016248c1688d9f0a0e0d0c3068438849b082437f8cef02520c3c48886bb0536078410785cb0172203c1268d4f03061ee43dd882b0fc2202c40d885b0882248c6d0825d10c21456283848a8883182c0f0820f0b7e16b422a88fd1b2e1944283843987fa096620883a2849b0c3c48886bb0b9602e4407813d03c21d4c2df85ad095e255449c86eb0c7e069422a8087123e043a0d2cac70bbe2f3a094c2090dfe33bc2e585c70eaa1d4c1cc85ad070a096405e813d101e06946c98d471b0a093421c850709560bac220848d029e1a540944441873216b41c2814f088112ae407813d1b0a12bc6a387570ea6255449c86eb0c7e19546c4862f181a101469881a3158d110628385c705d64284094c1291b1624a46c444398b96361405e880f05a2103c35d877912b21d543ec424d895e34746c987550b7e) (q (ReplayFast.packedGroup 6 0x12742e4409d812e16fc2d684551ab602743f288830c1636c46ce90c108060ffc104841102fa0b0a09ec60b10b6367204ec0970f0216fc2d684551ab61b941cc85bb0b6a0e341c28675017a027426e84a70a7a07b40a981070256220c09e83bb110b07fc0ef4883900610ec65748618b7e16b446587e508b9216e4ae83af0a0e1f7a41fc6ed0f01027605e86750b7616d42d6830f01391e0647b87810de61eec407c5ad0b7e1f9422e840f0a0e36a465e880b888644523f2c01d11d61f623efd0bf08051e0600e85c90de61eec2dd85ad09ae1b942df87df03c2088422e88f70dca32f422187808fbf00742df85b50b5a0c3c132853b081e11743ecc221002206723ddc5bb0b5a135c2df845511ee16d42d686e50a6e257421d8d9c8de7356c04bc179003a025c3dd86f30d891f3631d8033862a1d4c3a880328f4f1f343ff87a68f77025c00e914c827b00a43ab875302791ede38b8dae8f4f1d4c3a887e48f3f00a41ddcdb1058719546dc413d97461bac6044097812e0eec05d8179003a16fc2d685c90cea0b0c465845d027a203c32842c3812e0b0c6e28d8f0c16367421d878f8b8a20f4421888110561fcc40587738756446c20883fe87771dcc1dd863b03c2083c3c7860b1b891e3e0bc85c5107a22043d980cb03051dce04b86ed803a097e33a85c8813b14f404e4097812e097c0f0820f1b1e05e4065838507260ae42dd85ad09ae23dc3ab86ec84bf097c0368dc50b5a05e404b81e1070a0e5c11380b9027a16ec26b880f124236c212fc09700da16b42da853b0b76135c6e288f710c1025e04b825e8ddb24ec3b9425f82f2363c1c2839305720bac12f8d770196250a12fc179070a0e4c15c85bb0b5a135c3ab8437019623dc3b9807d0c822e0a04bcd8f0b5a16d4036830f0a7600742e482690b7e025c12f840f03ba256422e425f8eae1d4c04b863100da0c3c00e85c904be09a433482eb02f20e5c1c28dc50f1e12ac1078227027a05c430585c5107a20fc440886d0f66220c0bf86fd1a761c5c6dc40978b5a16d4036830f0a7600742e4826504d205e42df81d70f3e22043f9878f081e10dc04b83ab027a0f346d88dc50dda1d923cfc06d107a1f7c6e2478f8b5a16d429d85bf08aa24546e2477592ae0952362c01d0eaa1d442dd85ad07260e1415b84d90d891dce06588f7117d1bbe13c816c864700742e442298b3a060a0c6c82b0ee904a633790aa80db1d4c3a886730f3d00c6288848a803b08a400e83930baa01b41cb85cd03a6003c0e680030176174419180cb070a04a4033822703c2303417583bb1aa643546a1401d806201b40c4818d045207840c5812906460e341c2831710b6200c2d685bf0252019c018845d00da06242e9801c80f3254c6af4031864608a409480670b7e16b41cb838508ba089c0f080311006226446583ba806304a40338385072e089c0f085ad0b7e1174114803100f2232c18a85cb0252019c1c28397044e01b40cf87530ea21f646ad8d9d1b8a2ca4593817f0c161ba4182c7bb08061f844064079870a0c8c01885cb0252019c1cb822711c60782018c12900ce0e141cb822703c207742d685bf08ba0c8c03682290b8e1d5c3aa87530ea20e641c981cd03a60c1460681f702de02cc34b86ef077602ec4658003006208545948b271646239403c46ef80ce0e141cb82270eae353c6a98d570f4e195457d8069119d0c16094806706090c8e0368229017a0c8c0c68002803b0e64033801d0f4e349c0968d10864708a405e806d072e0e4c19185cd03a612be0078002864704a40338385072e089c0ee85ad0b7e1174191880308161bbc25781e1061e2212191c4af0252019c1c28397044e07742d685bf08ba01b40cf87570ea22ca459183230b96356c31c9140864704a40338385072e089c11480bd00da0e4c0e681d3064605bc57d80031b5e00c447244af8c860e640948067070a0e5c11381e1061e00740ee85ad0b7e117411480bd00da1d5c3aa83930fb2172c0e681d303ee02cc00184af00621dcc10a8d4e8ee71dcc03488c70bb6233a3b9ca6d0bb62982257ca6f00d2234204ec4dd094d01e63c78d4e80db01e42e785d31b6201e42ea85ad0b7e04a4033845d0ba608a4036820f1b1e110c17983cd095e0eac05d87f51a22349c436812d0ee601d2037c423081501b603780790baa173c2df85bb00da0fd4006809c80df01e42ea85ad0b7e04a4033845d0ba6173c11480bd095e36c46c7844305e501b61cc812900ce08a403c85d50b5a16fc22e82f31006232c00e840b0eae07743b286ef00da01bc45d88b10bbe22aa257c5d50b9e16fc2dd83f50783003400140798252019c1cb8385044e01e2179c75711f60bcc2f085dd17950bce3ab8755180e177c5e64079845204a403387570eaa1d441cc81dd00f217342e88d5b1b6208543b283b3078210fc6ce840b11961bbc00e87b705e501e609480670b7e16b425780791ab6172c22e88990782353a03cc4af03c208a409480670eae1d543a987510b7e16b4161807907761174465880316520f045938b230f1e172c3018d8f1b8a36741e686390dd244ba3c7c129100608a416187550ea2175c6c28db51b2e18e43748403100a22043f987b3075e437c25f829b0d8101e611482c3025212bc0f087570eaa0c3c03c85cb0c06363c6e283cd0886182c3be40798b5a) (ReplayFast.packedGroup 6 0x1d163a887448dc31d5437046df8eaa1b7a0a6c15f029905460af81508e871d443a147418ea21d0239fc7510e7d1cc63a987308e5f1d4c397472d8ea61cb22bdc01d0af51ebe2af87c88f4f06ac1bd87e70e1321d43df46ed86f616948e087ec89af143c201449d879a0eaa22fc7e306f511661bd87ef0fd90eee0d189028733029c02f42d1814e022a166c5c5107a210444088570f661f4c0c0816b04a108262e290a910a9025e22f85ab08b101de03b809702530074362409780ee0074249809681c318343028d98812f363c04b820901c201dc2d685bf059a11742058397103e10841c68129070a232c18b84d703bd03860948393070a0aec070413d8c1a0ffa070c097041216b42df82cd08ba0e642dd838509ba054c4418dc51b3a3444305813d07760e642dd83930dda0314063888b01c22412166c209003a0e4c1c287d905760824008913900ed08266c780770b7e16b41cb838d070a1274094820908ba089c46582cc841301dc24e81290412232c1c68385062e25340f04209870a04a424e8077071a0b44298831703c20214104800285a316ec2d684dd093a01dc2068129012e00743ab8755071a0e141688317017612841ce85fa85a304a41c2839305720b4237ac20f03c11bce14981768ddf199c2e446ed8ea601f45be86e916ed12762df85ad08aa04a44a742c3819601f2094c6ed00ef00743aa87510b7616b403b849d1b1e04a444c81290b5a0b0c2df845d112d04a61618077012e04a400e82210272077437787090b911bbe40f8397071a103421084d788460832161c0970252207c2d6807700da00743ab87550b6a1f9444182c30a720c543e581df03c617ec2fe83cd033e35dc6df8d3d0dde0eac85987ae858704a403b806d0fca220c2df85ad08aa1d4c3a8870f062a20a2148d0a31ad104a66c7807700da025c00e87570eaa356c2fd85fd079a067c47b80cb01c501de04b87570ea616fc2d68393071a01dc6c984d70252358c161881f1a621bcc37a845d081617c42108d8b0522362413c8717005e2d7c31f8b568deb01dc3798cad1b02135c0948d631b26025c3aa87530b7e16d42d684551afe14dc28688030f4e300460182eb0c8a17c46c546f385861bcc26b42c38586135e6c780778b7e16b403b84d70de6117437a840b012e108440f8129003a1d5c3aa87510b7616b41cb8393071a0e1426c86c10bfa46dc211820d03b91bd62da85ad0a6e16fc03b84d70de611740948097003a1d5c3aa87510b760e4c1c284d90d8217ec2fe83cd236e1bd46d58d151106131446b46f58eaa1d442dd85ad09b21b042df845d0252220c46b87a707560bac3f988810fa21bd46b484c519f11bce04b881f025216fc2d68397071a0e1411080110272077418b86f308aa441410684230006041420646f380221bcc3ba46f58536095226bc2c300ef01dc26b87bb11ee203a26bc09700ee207c2d685bf09ae11741cc85b5072e0e341c287bb0816103c29d86f5061e077c210820d00b2054c08344d7803a01dc00887d902721f94131800280ef371440d838507260ae42dd85ad09ae1d4c06588f700fa2e1437586e900ed206e3dd85ad012e00743ab87550b6a0e4c1c683851036103c29d86f5061e077c15f85fd0b9209ac334868a903710dc6e2860b11ee42da3ddc7bb1b89025e04b8cdc90171084205477584420044048409d8c16110c85b4097813a007404b86c58cda172204bc09d003a1d543a885bb0b5a025c24ec66b2155025e3628097097e16b42df845d093a36ac6608443222a0ebc28387f3110220f42e2860d081e367a24ec5ad0b7e1174305849d081e141c2e2883d1086220441587f310360ebc221848b196112763058883216d025e04e80970b5a16fc362845d093a103c28387751b56345466084c510151dd604e87550ea216b42df845d08161b0414d8129072e0e34305877521461714175884103c2077c42b81850fa6094413a8421084605d410647758c1621142218ca8893b1d443aa86c10b5a16fc22e81290b6a14dc441877505d61e9c6d58d15098a127446b47818a0e103a04bc5ad0b7e1b1422e809d0252025c1cb83851abe350c6a58227194e182c22181e105d61e0425f91150a0e14342078d488f031d543a8894a8d8b0274094801d071a0e143c086c5044200443ec81e105d60c5c44684370ee92236207810301211dd614d888d1b5635ec68a84c50ee9223614d860b214621166b48cf9107f131485b4781813a04a42df85ad071a0e1422a86c5044200440f08091062e1bce07f80028d8b0274161c6c5025300743aa87510b7616b4094409d8ea61d4441f86f3013a19c4422409d8de61e0441f809d012e16fc2d6838d070a0b0c6af46f38de6223444cc4431979223641f888d112f103c2838da911ee4452379c7810de522363c085ad0b7e1174379c7e50de5218611087d903c2098c0f6483f813a007441f84931b8920fe3c08097013a356c3a987510fca220c6e2883f062a1c3c2838d9d10b71834867483f812e356c3c087e5110636a46ce8d270c1a143c86748298b5a16d429c85bb09ae23dc5fa8da91b3a143c6934781813a01b46e2449d830a20a2249c6710b910eee28390ce813b16fc2d6838d070a1b943c0809d0de620fc161c861062e0784110845d081e082400e85bf0b76000c00685c907ea124c1d24209803a)))) (q (q (ReplayFast.packedGroup 6 0x56a03cc7530eae18bc21080790cd6056e0ad860d0c16367a0adc7530eae18bc219842105861d5c3a98631192207e40048d3280f31d4c3ab862f084201e432184110572191c0ad42c38ea61d5c31780790c86192215cc393070a0ae4161415b90be367203cc15b00f219bc3348dbe80f3056c03b801d00f226841c98385091e198c15d448f80ee007403c80150b7616d42a683c9074a123c25e454d8ea61d5c3178433192e01dc1f0889082b7007403b8079002a06644d087570ea618c431787550cf233bc33786b30f660f241ce815b16862c0433f8b2c82b7056c4f78b2a82b719ec3408afe80f31d4c3ab862f00ee01e40ad8971012601dc3a885b50b5a108404a85371676153404a87550ea22d140148397072625424b8c7550ea201e45a2802900ee0e5c1c980951b6225462ee85db152a25c458d407980f2056e3358d5b0c76032e18a81e080f301e43378dc500f219bc33a8da90ea61d5c31785b50b5a182c2108d9d0a6e14342e290c902b501e61c98385056e1d4c3ab862f00ee1d543a885b50b5a032c04986630d822544503807914022cfc3748b37084214da500c079097e00743ab87550ea618fc5008b43164e0ec42fd8b190bb6353c68282a31ad9280631f87550b6a16b43748a0116722c942028536940f35cc68682a31aad2806374867b140235a4242863d0c71280637486451a020a8c6a54951803a1d5c3aa875316122c1c585863f160a0ec42fd8b030bb636d46d08daf1ada1ba432240cb8ea6032c58580cb1b8a35dc4a88d5a93ab1acc4ea4217803a113c0468217078d27be33e8afc93c30c3c0f049d98c1a217a31cc6390b891916375864493ab16ec2d68393070a0aec33a84da936b10ec306877c936744b41ff49b1836626a24d6c6430eae1d543a88b3d0c7e2d124d5c429081526a600681988ecb1d9432182f2934f0b6c37049a58ab214f24d1c23d0cb9268600a819c933f0d940a8499d89f213c41e1499987ba0e924cbc655123e187a4cac6710a6602ec2524993879a17fa4c8c0910116263e11d80b6931b10ec1ff498b9a0a340c1cd49898e42261e3c29166928707241f4894302e60f1c12188f68c33078c0bb8275082218644c2c3a709521a0a4bfc533017624524bdc389071e0a4a4bcc33b052525de0a7809092eb0cdc11b839a92e706cc0b9497187c2074a4b6c4fd01bd25ae121865c92cf09d40ba4965a15e171440391370ee5258e0e4817492b3173c4ac49618e361524376495d88e20f1a4acc1b50331255e16e81d292ab42bc2e288070c7a0ffc2438437097e0f124a9c28904dd20ce28790af0b8a201c31e8832929f071c4a6c28b02e9252e23c8692928707241f485fe928302f4139493d8ce2129425184c90a4924ee388870d06c6130249cc7130e160cd43994937837e00fa49ac2db0dbd20de05e82708ee710f43b942c1893e12fc41b42bd85820dfc15e4933896e0e92498c1a7030124be25a83a6925b12d4420492b800e37ca493c2e50dbd149628d85250b85248e1ef83a29243104404f491fa29220ea48ec5630e21246e25b83a6922b19c4253490d84ea094247ec43b10bd23ee23b865c91ef11c432e48e58df61222471c0071bed238632a85e491bb0fcc1d248db800e38c246bc4a90911234600a8898919f0f841d248c787b60f1a45dc5cd07be0f1a455c543214922662e688988f571eac1bd489987be0f2244bc3a5095220aa446c5430759222e1d283a309e215842e14883834e4502440c4a9074921f60d0914090eb141c200486d87a60eb2435c41109520e9a415c82b0b8921a61d183a7079a12a41d68863a212121a42bc2d70575215628790c690870c04421484f851606c40ba4849886e217a423c41310bd211623c80b490870c341cd456b8e0217221a0c56b068204aa3e7c7e50f9d210621883a6907b0d840a94839800a39d241bc3a5079a0eb2419c80f080612fc21b83ca905f143c1e383c9086e12fc20186fb101d20b605c8270905718f42434829879a0962413c3e1001e00ea40dc41307fd204612a880d8fae2032407c50f0915200e21e83ae8d971e5c3e9415b8c1a42ea0acc4690d9500d60ad803481eb056407a48018e96209a3fec15922c1046608c892e8eb713a43ad429f8e960a7a2b6c74d0ad9185e0ac861682771d5409d47f385ae46da39bc75523191b463a686d08d9f1d34367411f82b2047a38fc7490e6d1b363a686cc82bb1d2c38f40a582ba0292050c15d0141195e3a7865681af056c06b40d382b6034a068c15b01a103560ad80d48e431d2c39047258e961c9238ec74b0e391c8e3a587228fc320dc40047ab906e1eaa3ebc7e10fad1e263f087888f3b20ac3ce47ef90c620423f6c8750ff91fae42b886a8f37215c3cd47e990da213a3f3c88110911f9643e88688fc721f442345c5908617122d2c8390b491f4e41985a48f9720bc2d247c9905a16921bdc7eb06f5055e3f4837a81470574051414382ae050a260c7510981118e3a984628d270594349446782ca119a152c15d05491efe3a788e0822f0b7408b47bb8ea644423d9c2dd22f102de0b280b68163059405840af82ca02ba05ac165016902ce0b280b2824b0584092415382be054a0a7c15f029d197e3ab865e8cbb1d5c32e465b8eae196a32cc7570cb103760b180dc81bf058c06f47338ea61cca371c7550dc5) (q (ReplayFast.packedGroup 6 0x1b400a8d5a80db01e403b8179005216fc2d6839707260e14007801302a602d40e9806d076a0ee41628209197a05e4162824d0956069c63b44ab94562b0403588bc849b0e4c1c28179057e16ec43f824d1a22031c0628c77034e23d2126c7570eaa10fc5bc8a9d0bba2dea104c179058a36c2036c179005200cc0368093058a12fc1048dad1b421f343048db50a1a122c40b880704b21002104c17900da0b141df8129872e0e4c00781d30ec901b6009802900da0efc6d88129087e32f2036c0130b5a00742df845b0785014e1518250805301dc0148033003a16fc2da85ad002a014c1f0809f078e10d422d80a70ecd014e04a8d9700a600cc6cc86050052005400e8c6721e220ec86d87e311c2067c0d4819b1a66367414d876b02ea24346b2402980ee09340098029041e00cc6cc801d0eae1d5403685fb078e365c21b80e18c0a0822036c029006636643028077041e352400e87570eaa45040cf85fd1b2e069c1f08c66805301dc04a8d9700a635240198d990eae1d4c2da85ad07260e1467f84ab0caa00a45ef80e1056e0afc03680931b3e14dc3748bdc81c31d5c5b682a31aca03846ce44ab89560ec46ce82c5803a1d543a88393070a1b0416286bc8957093400985ad070a02440a7800301fe0782104c209130109366a4824d1b3e1f346ce424d995e12ac6b286e51a9216d42d68393070a33fc15b82a3135a14dc12682eb13ab09543e890a721bd26b64d68076895701dc25589ad812636724b3cbb701ce2852255c5b500da16b429b8d9f195e00cc6cc801d0ea60e140a98cff12ce0c3c68f84ab025a29f438b8d9b12e319a42e449678b6a01b42d685371b3e1d4c3a889511a3e12ac0968a7f14fa1bac52b49518172043a492c1a3124318248a0491f8a26431a3b2c01d078e1dbc3b24913802a066a3dbd0db04a11d860ef840d0e8f0bac28386fc8df309d4254869c8c7700a401786550f6d178622787748a2f440486f44eb80ea06342e244df831a01d2242c53108190f5652a8a45018a23fa179c6e914bd05f6304885e828310f44d9405380a601da093c0150791038600e87550ea21d82029c12719e605f4070860512a2014c1e685bf0b5a247c0a0845b00261d5c3aa8655003a16d42d690af227e256c3f389810bc6083c0cf80cb033218ec29c8d191a96143c613417d803a17243358d9c8253176409482f281c30f3400e817d002a0f1c019801d0b7e16b4036851708b604e46b8819d01c20bac489417d8066354c3e68db880a7049c24286f900a6141c49281270c0a1be403b80530bb20f341cb83931b3e357c2e290c902fa04a40e9843712420ffa0becc430bb600a42b983cd0e8e05f42a483d518f6003c26f803e87ab13ac2f083d5106a450444d83530e3d249600e87530ea21724387866b062a18ec6ad44858066007424247ff842a450237cc077079a007400a83c70792145c0ce89d50b91145e2df85ad0442116a247c00d036600fa029c1270066007402984859b7a1724019866b1b71014e2ed83cd0c0a014c3ff4129803a0e5c1c9812880a718141e68259218e014a094c3c7001e1be2029c1271b3e176c1e683a5095204a46cd851721e2014c6ca4129895200743aa87510cf219f46ce866b0d7e1af425f81291b2a443424241298eae1d4c3a88393071a12343878b5904ae0a4a093c3cd091e00a40948607124a1ba438b8829074a259c87888190952145c09384bf090a431c6ca4127803a1d543a88127091221ca4b3d0c71b3524960948607091e0f343ffc83b2292096430d44398dca1d5c3a9838d070a02ec05e8439062e30a43ff8bbc8cff013c46a46458016062a094c48f00661d5c3a98d990c8a19fc614850d1b4a04a46dc467f8dca00cc6dc85b50b5a14dc1e6801d0eaa1d4433686bd12e20e92322c0331b32183c2478029003a1d543a886e900ee19fc6dc80931b4a20c487887d7103219146b8866f11b21af2322c6e90dd600cc3aa87530c8a094c6db82750cc61a5a33fc07700661b943ab87550b6a16b46138537012636e2247c67f079a176c32a80770c1e00cc00e85bf0b5a050422d8013079212fc87888191b72024c15c8da4828300740a0848e923f007421b81411359204e48f86228cff00cc32a8d9883d7003c0f545df834605fa0bec3cd0eaa1d4c40985df0bb62b8a0a0c76f078d00ce0198079812a01da019c03319cd014e40c848880672494442910502fa00cc33f8c0d0bb2014c0a0896680a7303403b910500f200742df85ad072e0e4c0e681d50442061c1f08052806701dc04985b50b5a14dc019853892e316d42d6848d0a6d05f60be8433181a34f40048c9892cf259c6a0484ba256212a4b3c00919392546338832292930c544424441833e259a0a0c94902821ffc220492580f21d5c3a9892492931d5c3aa875312921ffc3748bbd1782177455649498ea609744a485dd15b21bac55349498eaa1d4c61686eb1769218e43183ae912304b403a44998796126420747b3a26e0eaa3b7c397070a004c00a82268cff01e43ab8753124a1dba324c21502fd191e00783c880f301e4191464383fe07722a6c7850f95123e4d687570eaa1d444a442c3a256060a15cc50d091501e603b80950ea61d5c00e8079002a06644d08631072e0e4c0fc81d507c227541e4415ba1d2094203cc7530eae18bc21080790ce6) (ReplayFast.packedGroup 6 0x281c1978a1a94330cbc50c4a1f862a043250ec1df03ba286e1ac8a19847201da50bc5690255283e2b2812a940f05dc16e8172940307140b949ef838a05d24eac1f70eba0b740bb4651802a19424dcc47b0cbd26b60d989a68fe31fc43f188e0934f05cc19b8174934306d40b9499b802a0f2a4c4c1f503bd25d6236845a927b13d437149358b1a1d0a486c58d0e89242600681bb032923d62ea89a091df143424548eb8bf2075246cc1e10662077246ac1bf13511bee2798104880710fc201448b88061bec24548bd934e1a8c2e440fd85fe077a030c1ff110a018419980fd0a05222e20f83dd00f121fe2ea801503c206640ee835710e70b5c3cf484383c21e7c0ee481f86c2205e2c581528f83100c3b880748f3f08fc19880768f13462c0ca475780221d5a3b7c16502c600343b7478182be058418781068edf06cc01c476b82ca057c3abc22101111d5626291148ea705940af81631336228c03589088e6f19d425146f98c6218cc19d85670e5d1ace238823d0cbd19462ea83c68c7718d4311c6310bc311dc32f45c3819a0ebc2dfc7890ff516ee27885b58b0e01e22d6c67304e1040e1ad85850206053a2d0c28904d915ee339826e8a4b029c1cc805d09330cf42814489816e120e11d81dc873724d435186ad0b910e5e27a86e0872713c424684da871b16642cf85a10dd60d244c442a185ca1cda0f4c2a103d10e160f081dd066209041064323867e18b439843198a5e1032173c43307450a5e0ee835903bd0a562ad856109490996031805d048202d200ec01d12e908be00e888a842f007449e41cb803a1492091c01d1085041600e8482812b0074091407d803a2bd203cc01d0b8501de00e839a80670a5c1c38294805f197c32c823d005307cc0ee401d80520074885402980520c8c1cb8385020a01dc01982270b6a00bc33a85ad13c214ec0f08269081e45d42dd8669221d00ce017802900ee113c00987c1081d00be08280790066182c191802f1ae2354c04a866d1b4a072c89f85c5214e18f486f807d196d072e01982a31a1102560198db8805f01dc04a802e80fb01dc014801d089e004c2bd402f80fa1204191802f0cee08bc03c80330c1600a43aa87530f3e36c432a90af106217143f491450fae18f413286eb0dd2094c37c8488805f0c8c331822f020a01e4305802f0e2e072c31d86eb140e428a0e5c1051aae01e403b860b005200743ab8755072e0e4c2fe85fb07d2067c0e59141041e08540ee8cbb03ee004c10b402f803a1d5c3aa83190bfa067c173802f020a01e430580291aae42bc3f4914522821904132431980f2182c01482e71b5e195441d90af2292451413242e7820a01e403b860b00520e5c1c2883b22920b9c0f18623082210342058507089e24a411382eb03c10b9e0828077005201e41cb838503be077417582271252113c3c0422f820a01e403b860b064600a400e87570eaa350c6bb86631ae61c5c85787e9228a08bc2fd8d6d0caa099630e861b03c610443b0422f879a08bc1f08c5e845f02546b681a7087101f6191807d1ad219b46bb407d80ee0074014822f089e0c8c0098499020a352c18c80790c161d5c1c98385056e01f457b82e6845f041403b8029064600743ab8755072e0e4c1c68385044e0784175831704ca08bc33688cb000645d400785fb03a61942117c397070a041411381e105d608ba18cc2a31a01099605d822f9a9632c468082a313a9041601483230b7e07740f08077002a00740ce826500060e141c6831701fe17840828033072e08344d88319103e066447586b307920f341c986630526067c03c860b0ede1dac11784391ad90c6601983191929041603b8015003a16fc0ce8323005207841328003070a0e3418b81050f9b108c20645bf8b7e33ba3b2c96714f916fe3b283230cc616fc3b7c0790e2e33b22dfc3230cc616fc676476b8646198c67645bf8646198c3b5876504420e4c1c6829319b208be03b87570ea616fc1cb8393071a0e143b7827922d2207c0ba817719ce06cc0fb8655016a08bc46a476f8eae1d4c5af8655012a339a3b3c0e913fd1d960198cea8ea32c3c58886e91619024e21188c280f301e46da80770052024c208840b089e330421b80331b7a181400e85c9106242bc3eb895b1302083c10a81e11abe0bac00a819d0536099412a8d7a812701dc04980951b69024e0198dbd00ee181404987510ede265c0f181dc812701dc0498dc48ea300cc6de802900ee181400e8dab215e17144cb895b0c7a078c0ee820f130210dc2bdc40f0796141c46c44ab8afa0d544764439a27e1f9c47043fd939603044774029803a33bc8c08028877f281453280e717350b1605d853302110a464dc8a3101d628ba12ec0a7007500a60148cf280db0c540ef402980ee025403b8029012600cc6dc80770052024c240806d10e509360d3817e80db1c5c014824d00da195421c8002849b01dc01480931b6100a612e8da100521434307824d1b410976014825d0a1a339212ec5b50dca16b429b80290c1e01b401987570ea60b146d28655000609746148da905d61c5c6d3857b0536098c14842c58052183c126c07700da00a400e90f1215e444c40c8807091612fc1e5843710d60ff2104c403086e23641e54129887626ca036c07700da00743ab8755002a082416283bf077217ec0948d4e8413))) (q (ReplayFast.packedGroup 6 0x59c4758a028e3300941188ac101ad19ee2db838b02c2032450a87310e66199433c815f139a0d1c0b288a9058617041ca8a1305a613bc33d8661142208d42358719063a0c6c17689df13d217243e489db004a17743688d6b10ee0a243b4820d008602923e4c391072a05bc0e6818903c11c660b08165115208d427782d30e9a19e40aa845910f6207a367ca370e6119ee2db838b0e621ccc332871302bb16bc1c185f10e8903260af8161139a0d1c0b288a90586170419087c9142605742ec88e909de0b4c3a581550191057616984ef0e9605840b288a902aa17041ca8661142208d422c837b10f6241c367889502c20e542e086611422033c0af85db14061c640ae87230cf6154c505839d077d1c660b083950b821984508887b02ca22a423584ef05a61d2c0af89cd02aa1c642d28b278262034a38cc4ef0e32207a485c5c1072a1972474c22d046a277c4b58a108f931c540b082c3019e17041ca87c90e1e36ec47486611b66195450848e9819e05840b288a902be27343ee8c79004e009450185f913b51f760b281630fba23a42fc803891d305940b1803a8fbb002c65f812d1a251f262d783830e8a1c540af8161139a0b0c067869f0d5227b406087111a25033e2d783830dca1d0c06747ab82ca057c457823514b11e9e0af816114b603a44fe476782be05843b3475182be05840b188e901d223fa373ca1301ce29ea22fc0e70aae29f2161c15f02c2058c48580e711e10a9e2e083950bea1982067c5b707161b94398815f02c204745928b2313f22edc2ab832d14ae15f41aa816312fa059446287490b5e05542e083950cba2ecc320823508d618fc3a88ba1054e115422d806705861f4c3e486ed0ed2239c05180cf02850b0e27284ed17560ec45ca42a78b6e0e2c3728731164a2c8c2e083950cba2ecc31f8165118a08d4320815f14ae05844fc8bb70aae0cb4373857d06aa058c4be874902aa0e0c16186790f56089c0bc87a7154e06145b380c1058e117c3ee82a68f4f08d401282cf08b21e9c44a86550e491eae0b288c50b820e5432e8bb3046a05844fc832d02c625f40af8a5702aa019c56382210f562ca432a88312256060c6a685f11ab10b0e2db838b0dca1cc45928b231742059446285c1072a19745d9823502be295c0b089f9176e0cb4373857d06aa058c4be87490b5e0554593845d00ce08843d58b290e2e20c41618d549653361c6a888bf0186341a3d5c0c1058e1eac0a14b27889e2c9c38b8cb5025a341a593ccb9025a342a592c15f02c21bdc37587649647057c0b086e90ecf1d9c52e4b1f884601bc2068aa100fa0e8a58ec2d5057d2c6e552807896330d9c11385d30e892c5e11b820c8abf157c28144998abe126258ac22103312c4e02c8a1696230b8434886e2961f090405b4b0b897212ec03c4b09884210323e0c43f042a1f02583c3c908de0f2a582c337051d2c0e335871296031034236840e95ff1994393871095fb156c21a4afb88e2197a323c3e10c8d2be618781de95ef0a24334869a95eb088c10d807695e71a54170869a95e302e4577c27105aa09ca07cc0f900c51026211840890e70d5c0bb887302e916ee21d90a5217e21c214ac46d0ce20a5433889150b761292576c4b107492ba6302883a95cf202c2c0840c95cb19943938ae38e221c341b384c095c30df41858a5f14712b7e4ad898095bb17341ef85fe95b712741d14ad982ca058402e4ad78c16450256ac28902e92b4e1758252932f18144cb4ad182be058c48280c514d12b3e26282a321dd2b361e6819f0c012b2e0b2815f22692b260b2816300712b1e0b2815f0026113c0454ac5879a00ea3c0c0b90f012b0e38b881295830dac0f34abf865a1c8255ec5bd0b5e174c2ea84dc95771b4c3004ab98ce60bec3864ab785ba0b540cd4ab5820e157c0954ab387d2003c1e346878bfa17fc27f82e10d0e1b7c3378292914722dc06088a2956300fc01c84f308fa01e24c6c60d1319245e16984ef01aa245c0514aaf80d20d440a14aad85ae08e40c281d2903f0b4c3664151817a19d40a8884d04e5054633a80bd06c2207c0a88585094d2aae21183a2954b13e427883c884c309840bb4aa38b4e16cc22d4207840e080403b44638676118a550c44f08152a7e1d88a2f074615841d2495d9372257432f4a9d847a1acc4dc86509537174c8c04a99898a121a54bc24102e52a5623e80b49527160422e4a91836600342e7895902ea25cc42cc19b06be0b5400e44df89be2162233c00d08ce0b7c0ba448f83ee077a233c03908ce123a547c72d0e66169c2ae87450e252a06540843f08864172546c3690b220542545c55d0e612a26398869a94db07bc5364a8783ae2682542c1df03c207d40f78a83843e01da540cefb08763bf2537c1b505c205d2536c1f50b9e06d40eb819706ae05d416a807694c307dc5304a6783f218ca4a1c5cd0392003c0b981f9128529860ee81df052e28623a0c5830e0e1d0252fc36706ba0782525c4ff09f60e9251ec35f231528ee1b3890c94731c3c51bc7130cca1cca51ac33503bd28ae515840a946315fc03c84f309e20e92517c0950b0e0e94278807894570e9c20683a309f216042ac846f00f12896205840f078e0f2c37dc57f0df5187e32a861e944707e431a4a1983ee1d744ea8a1902ed28862a687209437077c0ee817302ee) (q (ReplayFast.packedGroup 6 0xe2c2e085b7072a1d3c3a4874b14b2047452e866102ba1cca042c15f019205844e080550ea2033c2de839109d213942768a5314aa2934353811d02861eac30a80850dc21b8c58886af0d1a29045228767064e0b2c1a787fc810b050c3d5815f14b21a9c1538165115e0e2c2db83950706058c2ec85f9144e009416780a50ef61c240d581790c8218fc5198a51044e021451c803918f118560af8165115e05844e0804d073a293a0a1c5c1072a050a153c15f02ca22bc2e0839508d611a452c8a4d028717cc330404380aa057c0b080c91382152c0b288af0ea205542e08395106a1f2c2d288930f86457c3b685790086296433082a70be6289c52682cf0f91010e02a815f02c203244e0854b02ca22bc3a880cf0b7a0e441c585b70ca608d40a186790e661b8c36f87670bb2172c14f86130c2a293c148861714a6010c52082cb0f920e74526404382be05944578391071619ec02180a5004a0a640b78a268cf70e2c1ca820d02de0e742ff461782be0594457816113820e2c1ca86810c2e2904021820d02ce05bc5138025059e06b20a1c15f02ca22bc0b089c1071616dc55f8a5d0e661a3c52082cb11d103260a185b707161b3c0b2816100aa03a4453890b13f611ac11a815f028604743a480c90aea1d4406781550ece1c3c2a48dbb0caa36cc33d87a705a613bc37688350e3621e4368467b82ca058445387dd18f2009c01289f10bf2275a0a1c16100aa03a42e08395028619744fd436f8036028a0a1c05501d205840a189e30192059445385750ea216bc1c585b707061d143a1867b0cd61e9c277875b0a9227fc399867906de207c35a86b710de27dc4f588e7018e2aba0a1c0c900aa15d407487510b5e05841c585b7072a0e0c3a287430cd619ec3d384ef0eb615244ff87330cf20dbc40f86b516321adc43789f700ce27ac47380c702851d6e02a875109de0b4c0b2816101d2229c235874f0aea05541c585b7106a21e436686790e661c4233dc5af07061d140b2816101d2229c23582350e9e15d43a8839102aa0e2c2db83950d521a9c4f589f701820b1c68384e50caa262c36987331a1625843b3436f82c20e2c2db85490a8a27fc4fa86890e6503260b2816100aa03a4453875102be0dbc1aa8133025e0d3408e89eb12161aa44fd87a708d6006c48b405580aa17041ca867b02c601544be80c9176a13bc169875b02c227e40b288c502be295c1c88155071616dc1ca823508d612ac4b387310e66199444d8137064a0ca40898b5115d6246400c8025154e05bc08b917303a9226e0b1897d02ca23140af8a5702c20d54099812f06a20d3408e8917161a2d9c0ae8019004a2ab45534137826e11ac11a86ed06f6045403d8907054a04b40694137846a04da255c23509de0b4c19684ab026f04dc098837b120e034a255c32d0aae11ac11a84ef05a61bb4097803481931d6c02a816312fa05844fc8165118a057c52b80cf0b7a05541c585b7113a032416782c705962a9c5b38b51054e1aa45d9811d08d615f444d87330542259c5ca855709da12aa44dc16312fa05844fc815f14ae055433c86910d1e2ea44b3855109d228823adc0550b820e543a7867b8cba2eca064c055145a2274064816312fa05844fc8165118a057c52b80cf0b7a0e440aa838b0b6e0e541bd916703ce01ec48388770f0a1c245ca889b154e00943ad8ba90cf61ccc37189670bb217cc2ab829f035a2ecc0b3846b0c2a029457580430419226e02a8a2d113a03240b288c5019e0a9c44d846b176528b60af8a5702c20d541a6811d0d522d9a44ec16100aa27e40af8a57071616dc192832d16a228dc4b3489b82c625f40b089f902ca23140af8a570b7a05541bd9167120e1e1443b8b95054219ec5d4855109d22c9c3764877920e13b43e4467b8cf21a344b385570e4103260b288c5046208d455382a717650156067816502be05540b082c30192039c18f88b900aa16542cf84e909ca13b42778a7514ee298c53d867b0d4e047438c875f08b208c411a8a2d10ee29e23afc5bd02be0b3c1658a2d14861a441504719913a1c7a353c5af07061a9c3a2467b82be05841a28349149209fe354811c80ab057c06480e702ca22e418f82c302aa058413f8a2d004a08c4167867b023a242c53c874f08d61c641a28a490d5229ec2ee8919059e08c4012815f02c20e2c1ca804300960a4406b820d0f22059c3af80548e330b3c38c467b85860b3c0b2815f01ce22e418f81550e920d2438c427f82be0324073816511720b0c067815502c20e2c2db867b04fe0db416382d30596292453d8a43054e29e423586a9023a284c3578a770aee1c7c44d883508be28de347873294271aa42de83f90e1e370a354c5af07061aa43a2427f8192039c0af816104fe0d141a48a49023a284c50ac5af0706282a509c5af071616dc1c187310e661d1435b916a94171d143a188eb8cd61c4213fc0c901ce05940af88b90b820e5413f82350cba29e213fc1550192039c33d831f03ce0dac161827f01ad23a600d80d690ef17041ca85f70cc11f2601380d68cf7057c3a7874d14f20a9c53d427f8192057c07382c302ca006c45c40c985860e440b2815f02aa05841c585b7072a273445483470192285439986790cf61a3c34689e914160c6c16584e9187a1c644ed82a7142208d40f3836b2306035c13f8019004e) (ReplayFast.packedGroup 6 0x13bc3a680db02260594462815f14ae18540aa8161071616dc0ac8bb3095608d42358137176e0d54099812f06a20d34397811d122e2c3438d8701003200940138aa7172a0cac556415982be295c30a85af02c217041ca838302b20d5408e865f0e8609ec3a2415982c625f407986e709de036c069811302ca231402181550b820e5407ac0f5023f176432f40f58e9a184440086d1176e21ec3148459045a2baa079c0db01a6044c0b288c502c625f430a80430c2216f41c88155145a03cc62086e30bb215c45d9813b0be62a9c020802518e103ce30a8a2d01b6034c0898165118a058c4be815f14ae010c308815502c22bfc31f811d0e921f245d98235026e11642cc84e9112a2ea4392868d176d036e069811302ca23140b1897d02be295c30a80430c2205540b08377058e0b4c165871b0dce2d44354811d0afa036c34786910eb62ea42ab84e90e4a03d4449804b009a20d457583bf08d618ac5d940db82c625f416986e7058e1c6c2de839a81a7058c4be85bd0cf2034c16382d30e360e6c37340d382ca23140798aeb045a044c0b1897d0c2a0554069859f0b3213bc06d86e7069628b41bd40d382ca23140798aeb02c625f430a815f02c205645ca80d30aaa15441df839d1751034e0b288c502c625f40798aeb02b22e54025822d0cf2044c0af8a570c2a16f40aa80db098e1e8c1a5802506d62a9c06982a1025e1b9c3a6837a81e719e40b288c50b7a0e441c5811f0eb603cc1188235154e2ecc09d86e70cfa1a2c5a840f3823e1d6c2ab8165118a057c52b80430c2216bc2e082a5176618ac5cd8465009a03cc3b487ef0142105c033806b064903ce0b288c50086047c3ad82a5176618ac5cd81130f4a03ca152c5570e96044c0b288c502c625f40af8a570c2a010c30885bd072205540b084ab08d61b9c3718a2d0bb21efc43288670f2e01ec22c87dd058e2a9c38d82a10d522e5408e84ed0afa1f4a08fc11302ca231402186290c5a2ecc5cd804d0aaa0a943d2811e854b0594462846b008618442d785c10ed21fbc152841700ce10fc192c3f708b62e82089c61500860dc41b9832902260c941968aeb16a22edc3148bb310460594462846b02c625f402186110b7a029448c807b09d213bc4328ba90dce195c2ec8b10904705944628163003625f22a6c72508ca15322b8c23508d615c23e5c16102ca22a44fc8615008608b411a89df0c521ff238ec66919ad1b2e3138b228af311ac36587be8137057c0b0861500862bfc43784ad01d218fc08e85730e920594457854b0ea219e40aa868d0d1e294c04d8a40895b1854437875100862bfc33c861102ca057c0aa8161114e270431f8575023a1d2438e868d0d1e27d44f38545013713a41658cf10a26144466f84ad0c82208c8d38c7f0af21f2c04d80d68e3b057c0b089c106aa15d43b38b230a921c740ae888890df010c57f861502be058431f811d0dee33c213ec15f02c218540218aff0c7e04744e68347058619e40aa82ef164a0bc434789e90596459c752827c8ffb057c0b08a1101ce29e23e4c7650f911f7601282cf014a044c22c47c98b7a0e443708165118a058c4be85f50be62a9c020802518e91d962e083950da6197a373c6150dce2ed23adc61502be05843b2472183f2076a373c15f02c21b9a38dc61502be05845b38a4501d227aa384c83b0fca1a0a367c5d30b911a06388870f0cd6243231cc6390c9d19ee0b2815f14d623340348b20882b19b420a464d817a172455e84a68c8310a4206463f8b5e0e0c3a1461782ca058402d461582be05840858cc68c271b4c2fd42f38da617f20a1c8530c99010e0b0815f0216010c66340cf8a1a431a064c607158502163a1805580aa1bc43758a7e80ab0bcc52b404382be058402a804301da03ac48589cf02c6237c2d783830192050c04287450d6a17c435b89cb137e031468386551a0502160a18679019202140b08055008603b40b2815f01d6229448589cf08d608d43a7816311be033c0aa838b0b6e047451c83490e6236ec4e986550a920c843908db3112622542e785cd106a11646ae8d9109ca13b416782c701c5050e06485c7010a058402a804301da05940af80eb114a242c4e7846b0e9e058c46f80cf0b7a0e441c585b70e66050c4e98711023a15246dd83490caa0c9c6d984ef0b961b7c4e840c9810a058402a804301da05940af80eb114a242c4e7846b0e9e058c46f80cf071616dc064873313a615240a1811d0e1e0d246dd8613138a0c9c27484ed13920e361ce89c2864f0554476415da33e1c7a0a1c5b707161ccc50a40c9810a058402a804301da05940af80eb114a242c4e7846b046a1d3c0b188df019e055433c80c913a615241908721112620d427484e509de27244e589d10d221a9c4de811d05960e32064c5b7071645ac398408580aa010c076816102be03ac2d783830ade15cc4e580850239010e0b2815f0b820e5406488af008611ac32e8a58808701543a880430f4e13bc0aa815f02c203244e0854b0286057408e85730c29057602a875100861e9c27782d30286057c0b080c91382152c0b288af02aa057419385a48c2b16941698165115e0c9e00d82a78af2035a0aec05502be03242b78a550b5e0e0c042c7450d6a1ac42e440438286057c064805502c20a9c04280430ade15cc52a86a70239050e0af80c902c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ec2f989f101af13b41ec40d3872216f403284ad0dc6176430a816502be05840b180ed114a237c4db82cf0462009406989cf0be6270c276846901e61f0c0d580f501461dec1b580d681eb05e40af8161072a0e0c0338215044e26ea079c16102ca057c452846902c6237c27685af0b8201ec3f080a307ae019c1d4844308ba271a069c15f02c6058430a806501da237c0b288a5004a08c416780430c2211ac3df886510ce01ec3e280a5001206b2034c61500ca01ac1c885bd095a1b8c2ec80430c2201a415080f302ca05843a888a713f6034c4f840f3872216f403284ad0dc6176430a80430c2205940af816102c603b445288df139e270c069c46b0f7e13b401388650fc20f62035c15f02c21e9c07689d080d301942de839102c201a44fe84ad027501a603286150b7a0e440af816101da2744437813a80cb18542de839102ca058403289f9115201a4118823513b61ff403586e7027617d43b286e080d7010c03280690c2a05844fc8165115208d43fe806b0f961d6c11689df0c5628142a984650462276c11589e506ea0de40af89cd02c623c4308839102aa0e0c27780d301aa0304061813113da283441a81850fe6224c15f856d13d2096c35d85c881a7019403487cb0eb605840b288a9045a277c021861513f208d43fe862b140a154c1b986110f1a1e14069872281b704b409a88f901a901ae0b08165115208c44ed816311e217041ca802701ea280a034c15f02c201944e6816311e2059445489f90c2a0e441c5839500d603cc033812d00d227940ab811506e20c74176831b13be27a406d86e709de04cc06a8019004a009c4ed8a0302de075414c871d065504ce0b0806500d603cc033815f139a0594454806913ca055c4fc8615023a04cc09a834702ba1e2a08ac15f02c21854032806b01e6019c4e68165115201a44f28157023a1d240998135025a27e41a3816311e2055409b81590dce04541d0415989de0b4c1e741578b5e0e541c18b190ad61d0a09bc16100ca05944548163003623c2099c16102ca0194454815f139a03cc30a812d00d627e41a3816311e205541c585b70dca0bbc397863f023a1d2413e86e709de0b4c0f3836b00360352079c06b01e6058403289f90c2a057c4e6834702c623c40b288a902aa0e2c2db81330dca0bbc397863f023a1d2413e86e705a6055c3b4836e82670584032816311e20594454801b00d603cc0b0806513f2057c4e6834702ca22a402185bd07220554051807b026604dc37386df022a0fe457f89e9188a0c6c1bd413782c2059403288a901e6028c03d89f902be27341a3816311e216f42d7839102aa0e0c3a682d3122e0dec06080c3063627b450689e905760afc26d825b0c9904ce0b0816500ca22a407980a30eee467c03d89f902be27341a3816311e2185409986e7122e0304061813113da283438f86b9023904ce035816100ca27e40af89cd068e055408a813706f60c6c4f480db0d3e04ca09bc1610c2a057c3a48c45023a1c04099c6a50b9104560b1816100ca23c416382cb13da27a435480da80d703cc0b0806513f218540af89cd068e059445481150b26034c50a811d00d604cc051815d0eed04ce0b1816111e2059400d88a880d7057c0b08615022a01943ad8553077e27340b288a9008616bc2e0806700d62824210845a822b1d6c08a80d38dca16bc1c1815f02c218543ad806501a627e208ac16100ca27e4190874b02be27341a3816311e21854021861102aa1c8c4448895233e116416382d313da1b9c354811d0afa1c7a079c16100ca27e40af89cd068e058c478816511521854021861102aa0e542d1859b08ca11ac23083bf0ffa282431586270eb603dc0798723112a116416782d313b61b9c2fa8afa81e718542d7815f02c20e0c37280d38dd602163a1811c80cb185406980e701e60194042815f02c20d2408e83451492044e2d783830e861d1435b918080cb05940af861501a6039c45c804302c21d3c3a587fd14fa189c3148a6500ca013461d40f382ca057c30a80d301ce22e402185af02c20e0c116823505221ff43148a0b02ca057c30a80d301ce22e411a87fd0086058411682910c56299402686290eb61c3c02a8885193502160af861501a6039c18f82c302aa05841c585b7010a165427284e909de13b453b8a750dce298c353875f023a116438c86e5164a1a34397408582be185406980e70586010c3088161010a0b1c16982cb14921b9c52186a9023a036c3ad845f164a0a7c444919f0e3e15dc53b86af1425036e2de838b0b6e0fe43478b030e5d02160b2815f0c2a034c07388b9063e0b0c0aa816122ce0dec43b8a6301b6021407986ed0aaa15441df839d14e903ce30a80d301ce057c0798a6281eb17dc32f40f380ce057c30a80d301ce16bc0b085c107061114535845d07620ecc53b8577023a1d0c3a2866b014315ac388408582aa034c18f916701b6116444a81570ed205940af861501ce22e402186110b5e05841c181150142164c025804d05220efc316875b0e461b9404240db82ca057c30a80d301ce22e418f80430c220584232846b077e1ff43158291009607a2069c615008605940af815502c217041ca816314ae25f4462811301a6036c07986e70e9a13bc0998aff0c7e04741aa813701ea2eca08ac1570dda1da408a80a08267058c4be80f30dce) (ReplayFast.packedGroup 6 0x3ac0af816302c203b446f82d302ca22943a680430c22055401a85470a8a27144e486270c5a273c148831d009715c42ed838c806b010c30a8065004a03ac0768027069215cc37b804d02be058c0b088df09de1d34193402782c205940af88a508ca11ac4e28627139d0096032815f02c21854021802515fe009c074863f023a15cc0b288af0a9619e4026875109de1d340aa803508ca20d443c881e806b019430a802701d2057c0b08043004a2bfc31f811d0ae6152c33c804d0ea20b4c277874d0c2217041ca8a4f006a012c3138767023e2002025c15f02ca22bc0aa8a5908d601aa01ac15f02ca006c45740278c2a01943a8816502c2229c00d815f02c21854021802515fe18fc08e8065138215d40b288a70cf201343a882d309de1d343088155004e013c4fd803506e608b44ee862b0c5227cc2a68766806b05840aa875102ca229c0af89c10aea013c4fd83550096119401a86cb13e5013e11a846b0095009e30a8043004a2bfc032850919e10096026861500ca1d4416984ef0e9a010c0b2815502c2009c2ba80e9114e00944fd823508d6013c4ee8055009615242a387670c5a27ca02ac16100ca185401380e902ca229c00d8750809f019430a802701d21d4403d80430c2a0194027802701d205842a389f30a8a27d40b288a7004a27ec2358235009a1d4416984ef0c22015409680d50f221da402380a480f705840b2801b114d01560b28161114e11ac11a80a300f621943df85db073a27c2027c16502c2019430a802701d2229c01289fb08d608d42ba804d0ea20b4c277874d02aa16943b6801b01b6028a012c16100ca185401380e90aea01343a884ef0e9a010c30885af02be05541c180d1004a275c02a87d3106a1fbc44980d313ba013c4f98627014202143b340d381a205843088391071618a43b3856d0d16279a027c16502c2229c02784188143034430881610c56189c07b87230ecd01560328615004e03a40b0802513ae0594453846913e217dc02a40258086185403280e901a205940b088a70aea01343a882d309de1d342d7815f02aa0e0c050846513e6189c3b38025010b1b943748084804b03a40b08165114e05543a8857501a2028423289f30c4e1d9c31580f7004a08c430880350e4604bc447836b01a903460b085490a8e1d9c31389f281430094118804b81b616943b680a2806b05940b088a70c2205542cd846513e618ac31380f70ece116444a8722804f1854032804302ca057c0b088af1382009c08e803501a611942358a4f14b218ac31382910e1e012c2198c9a804f057c0138a2702ca22bc02680650c2a010c2d78383014211942358a4f14b21d143a1862711d502863a8815f02ca22bc01281611382152c16984ef0e9a18442d78155071616dc1c182a7112a219c2d2850b053e1d9c397870100d2296402a85c90b961d12034c5dd0f7d009e0af8165115e185402181610b820e5401387ab045a0a443158a4f08ca00d4050865e804f01940af81611382152c0b288af009a18543a882d309de1d34021861102aa01a408e8573004e293406880d3006a11942358461149e2964528862b0c4e1acc148876714660ca43918353130d00d630a806502be058408e80d30ae627042a5804d0ea213bc3a680430c2216f42d7839102aa0e2c2db838302c620d4449829f0ece1cbc58187130ce619c401a82bb09b60f52069c38b0b6e1b943978b2281a3057c0b288af02aa17642fb80d0804f009c234806b854e1692034c06502be05844e0854b02ca22bc02686150ea20b4c277874d008618440aa806900d6176405080d18af22962050c5af070617ac3a291810e8501ae0af8165115e17041ca806b0cbe2962035c5af072205541ca838308d6169415387450e86006433586cf03a501a60af80650b5e0e0c2b78a550e8a1d0c35886b5014101562e083950cbd01360328615008618442de839102ca057c0aa816102c601a4074854b01d622bc47f8a5b009a015415086e3027629342ec806b14b213b43a787bf10ca21dc41a82c70ae609fc38d4055809a019430a806901d2057c0758a5b0b820e5402a87ab013717d432f40558cf201a430a806501d603a40af8a5b01361d9c196854b008618443928889233e058457f863f023a2c8c2b9805506da1c7a02ac67900d2185403280eb01d2057c52d809b0ece0cb42a580430c221c9444a889302c22bfc31f811d0e9201340aa845900aa0d3c38d405582be058c47f8165115e16f41c88877149a17e437086ad11790136032861500d203a40af80eb14b6010c0b08a27009a2bfc31f809b023a2c8c678404d8c2a019403480eb02c6057c07488ff02ca22bc012823114b6010c30885bd0722058436f86e30b9601ac06880a5009601341488a4f0c5a17243b3869f0d461a84335805507aa344a068c15f02ca22bc1c885bd0dc601ac2ec816311fe0094118877b00f61fb4432865714b217cc06b8a4c80d711ac2348a590be62932034c0650c2a010c30885bd072205940b0806b095a1b8c03480d30ea2229c06880f308d611a44fd85f313e103ce0b28161114e275c012823101e6028a068c16502c2229c4eb8025059e057c4e083910b7a1b8c2ec8611025a03d44fd87bf10ca241c06840f582ca058c2f9804118a503ce0b28161114e275c0128231072216f437185d90ef601ec3f688650cae)) (q (ReplayFast.packedGroup 6 0x1aa609691588d4f2984351c1f70c2d1a7e0fa828d02ed1a363b5822102751a2e151815b08820602133c69b0d2a0b841cb42618002099c13081f501411a1e7d782a31fe51a0e38a82750d3519f62e8918080eb085403a4657865e0a4a326c599042a181456f87b48b43190c2d088848c7f04b421f85b48c53182c84c46278ede313a026c60500991856306883088a7114c22580788c27135422983ca8a13142412a4085810a00f22fac60d0be710fc86745dd8a6a1032192c21906490a7e51d8535053d0c9610f83248bb7195478445b5842a137a2d1c5a31e69137e30284de8b4b16947a244df89be26022d2c0b91e61168e05c8f688b430bac49f459fa20216622cdc44f158e28922ccc2a321bd1656207859508150d8e36183631269165620286510df603ca266c4cd079103de07b810a8b273dc405e8f928afb3dac05e8f848af3182441545779e4e02f4790457581723c6a2b9c4c5121d15c607280be85b70b6c371456f86b6053a2b6c43d0fbe200a026c655009915ae7dd80bb1f59155e30488308aab3d7405d8f328aa7031c03a44ed89da3cea2a8cf8501763cda2a6c0bb1e95152e78d80bb1e4d152609688248a8f44dc1c645458b1e053a2a0c0091cd914fe1c6910915311456151827f8f721f5413f450b80a643ec244450981e21e743ea425d89f213f412e424f8546093a280c535081d13be107895e89db02ec7c84071877e04b403844e98c0e1712272c20f01950b2621b82c88913068c24444c785460334554919d0fee205416344ad814e00e2255c0a700b501c6261807089130a8c0c0446b855a0672234c7fb103a0b1a233c199033a0b5c0ea44658c0a182c82044618e2e19545af445f8c0a3d8222cc7f10755111617890ea88730bc430390ea8833001c6fd4417800e37e203dc0a7000201ea1fcc31103bd0fa61e9877c87b31314287911480f7097403d803c86f70dec01c404d8c9e01342ef43d78f761c421eac0a70736161404543cf85661f621cdc00107350efe26283ae8593131416443a1898a445c54c439b814e435c045839386ca053a1c6c4c507590dee8b680df0a0200f21bcc05b00be15a4281437780ee43142de84d886eb16044d24373897e03ca1b8c40f081615fc2ad853a86df016c422806286db0b84371436b8c1a22aa1aac32f01a10d4e3f5868286a31c5c3038708869f0acc0cb434d866e0cbc0ef434b8e2e1bf21a4c35f00390d1e1ab8076868b067442b8198867b003449b432d8666140a194c40f160216d2192c077055a0c92193c00d03350c960dd819a829b16140a64323801a062a190c6050c163c5a16cc2d901bd0c7e1b28152863b18142e2431b847602d2105c3670e85080e105820300ed0b8e05e82e285e7078c17581de85df1f3c34142ed8a1e1002171c2b304dd0b4e05e826e859f0c4444242cb8ab2158420642c98a0e4452163c3af058710dc28a840e854f0c4405242958a5e0c6414a840e854b003c1f483c880a709e402942a1861e20b214fc3150e2509fe118825484fb09f430786071e1d09f678986091e2d08d6286860f222508c60c182eb0de908b60fd80fc84571bec20741e98b5214ea0f3c60d0f8107462e38686839f181421c41ad8366119a0d5c359143105761ed888a80d311b4034415988422b9a0abc21f0f1105565878488827721fc47a41378b96184a09ac5cb05e504ce0088b14826319d4164412f83a20e3c0e7412787de2bb208fc1f9143504762bf8392822b19a42d04113861e2542080c00f0201009e1ae802681ef0cf458940f589f62c42079c5d5133503ae2e68ab281d3175409340db8ede2a4206bc0bd0e6d03561ae874081a7159c19140d18cea2502052c675106d028e0fc81768143066c0ce81b1035e2a0a042c03b00f70b8c06f406b867e158c398406988de0e8a032c443042a22fa02ac2f915e9013e2a085a70a7d01364ad87b4809715743974043866a1c0c397403588360e8c237840a804f1c1c2c18742804b16bc0af81610706185401a811d1416057c0b08615006a0474032802501da03ac02180270ade272c025856b0c7d012e2d783830d6a1d12021c6e50c7d009e30a8065004a03ac076815f02c2009c01a811d068a044c4df402782be058430a804d00ca0094075816301da237c16984ef02ca22943a680430c220554027805505220c7401385490a8e15144e989c51392189c02589ce804f2254308815f02aa05842d28723004e274a02ac16102ca057c452815500aa1694232846b138a18ac4e7405582be0584034404f809a1854032802501d6057c0b1816101da237c1698165114a1d34021815500aa0a4402780698a92151c4e9862d1389013e30a816102be019401280ed02aa01343a680eb02ca22940b188df05a601541488035023a13bc02186110b5e0e441ca8383009e274c01387d30f2e18a44e782350af201a437685d9136e0c6c3a18745137a1c040b785c90ba6073202ac31d045a1162027c04d0c2a019401280eb02be058c0b080ed11be0b4c2778165114a1d34021861102aa0c843918459112608d41168835139e0a44232862b138900d6026861500ca0094075815f02c6058407688df05a613bc0b288a50e9a010c30881550dee15cc1a4803513a6152419087231126225441a845908ca11ac11689c5139e18ac1484035804a0d24032804d0c2a) (q (ReplayFast.packedGroup 6 0x206e8c08d351ae9203e047800b0fab05940b183f300751f46306887c8ec707e40b945098c12206a047c959011d0c16339831104e5081618880d0811f05940af875718b21424047831105ea02f401282050a0e14bc63283050ec63182047cc5302be14240b2875718b216bc2e08c5d0546023c283852f18ca0c1463089410ec705940af875718b2083c0c187b90c1a10ec86545158b5e05940af85c111d10c160b2815f0026022c0448437041e18341828182811f314c0b2815f0eae316462e82a30a12009417582550fa242cc853808f18c2004c49f8088811f05940af8183041e02240478001086e208448a450998a605940af875718b20e441c1816318d2145401282eb06220c5415b8c5d18ae0a8c12a87d70a1231945638c61098a11a2284c2550faa18f4287880f0a12030c4b7451582ca057c3ab8c5918a6141c3b187810a6a317463288f9000223fc30690cb0a291d8e2838c6902ca057c3ab8c5918a616bc1c8838b0b6e0e541c18539158e31841bb876305d60c445678c5c8ec7314c5638c61098a05940af875718b2141c0f0820f12b610dc04580010ec60816629829b054631d41028c5c92b7314c0b2815f02c2058c45f88a307fa01144ad8c4692c31824366416d834605b24adc16502c2451a4acc005000e05940b08c7f22a633324a9c43f09af183426b495188ba103a4a0c455011d23c64788c4e927b313c0038ccc926f10841d14935887a43f4867860f1b7504a630681289233069c0e749178ba245aa486c3df0749038e0b28163007200ec0cf83cd01c5242e0b28163007200ec1f9890a8ea716bc2e0845702be241c3a98b75018229a2485c39102ca0e540b1819f03a62b1407149078886241c6be47a982be2b44523467b82ca057c3d4867a920f10ec21f8caa91ff05940af8437087e022c62548f98b5e057c0b085b70212041c18a853691e3001463f48ed8ba24532475c5af02ca057c2e0801111d3115404548e78112023c0098454841318f486480010411237e337826e919b08fc0e948c58cd2254a45ec561097922e60d8828102e9136e2c384da915f292c37041c183822a5c02048ab9136037a454c1750f3e05da1aac2b306aa0b8a2b1c58302610d3e2e9834e8a371cb4399851b0ac6219a1cbc675017a0e5c17180f5051224f406b43978dc20e5c27d84a2914f066c11c819c913b0b7c169489b89ee13f4251489589fa0b62449c66f213e211427a836c911f091405b45ad86761cba17dc2fb0b591d964478ff50eca41c2447c88f2102144c7fb488f8a1e14347fd488b83ee0762444c1ef10ff07040b947e18cd20a243f0487b867204aa1a3c2d5068d0d2616a83f906920bd243cc5cd0b9121de3ed8fed1fca14347f147db8fb6144c288902690e72c6c22e486f8606465a433c675017a1292194c2cb0651219623889a290bb156c202853c90b30a0415582d2904b209402748578c5625aa422c66f0566174c363483781a22c7405241e98ab207a425e4835a2f614ea416c0b9029d209629d88238ab6102a40fc0d104e619cc02748158b621372401c1f5050a05da400c1af0fd91516044854501190b4e33a82d28ffb00440ca47f388fe197a281c5650a051fc61c485028fdf0c3c0ec47ed83de05ca3f0c87304e11f7633380010f7e128a3e9c66709491f3e319862f067e158c39747cb8cce12dc25147c98b8e103425284a70ac20ca627883288f8b1564278857f00f11efe3df83a48f872c040a5840e8f831bec20f8095081d1efe1d386fb09490a7e14f85008f7717443e343258ba60c923c2c00d0f0909862e382608d97003436541ad871e06b21e7c5d3079d184e009861285c719b417142a58b9a0a921ecc43d07b11ed600a85d50d951eae15187a783f21d060bb874102e51dae3ec8133027208941ab88568e9f0a8c118468d802a1a32235c7270e1508962e9801104421dac2358224864f11ec4b541bf8b9e06fc1934225826608841128842808707e40ef86330c621094021459b8026166a327c64f0e9d1e9639386348f47260442e83aa8f2f10dc431474fa166429c1d5874f02fd1e463028fa48f0b26b43b781b312e607bc3c2478d8c0a3e223c5c6052105089615a822503391e2623b87768f0b055c03b477d879a0e323bdc6010eef091c32e474b8c1a3c4a2b9c5110ae51bf60ff874a8d73173c35c434b8c0e0d2a341d0db0dfe094c34186fc8edb198c36747698cde138a3b3c4c50a1a10ec88a47658a2241e23afc60b20390a7e14f80ca8eb7182c81741fd83fa0bf40ef47518562045231dc5890e7d13062e3872715fe1c3431d838109811d3e0cf89928e9710a431a474983fe221432084290e0a18d23a0c275033e43e239bc3690e891c9630590968ca72b940f0464f8ca6193a391c7270d351c7e30590588de7047c0fc838b07221bca38ec12d01e11b36306860b21290bb628788e505d9026604c86cc8e3716243a147198546415237bc6f71ead1c2676280b91d7d1c1e79d80b91edd1c0e13c815a86c70d8c35e47019f5e02e47e646f781723cca376c31700491b2e3b786ca84572b1c227822b154108c641890a3225608c2373c6d30d791b4628984008d2f1b4c0bb806b8d3201ac34b46cb935a26c40d98973033605d411b835f156e01da35cc959036a05d442c81728d632adc00e468ba2021a2a356c51305e2) (ReplayFast.packedGroup 6 0x433a2dec5bd094516fe000808c82ff44a40bf401b80361f822dec01b0f7d16de00d86b08653006c19445af80361f0a2cac01b0fb914fe00d87c88693006c1a4453980361f121a3c01b068d145600d88a889df006c3e0449b803621ca130c01b04c1120e00d86b888af006c2ca432580360c92229c01b08a50a5600d82948407006c10143ff80362c2a050c01b01410ff600d8b1e80ab006c02a43b380362a12103c01b040d047e00d811e872b006c558439180362bd21c5c01b0df50e0e00d8a9e86ef006c53643438036210a19ec01b14390b1600d879e856f006c51841ab803606aa117c01b145d085e00d8a1a82bb006c0ae41cb8036289209dc01b027506fe00d8a2a803b006c00e4185803608ba0b2c01b042d058e00d81ca8247006c09141058036041204ac01b012901f600d807c8297006c0a54079803601e203bc01b00ed05861ed841b0745057e00d8013078a1f142074119884200044059175074503c621083a681df090c4dc40e3837e225419e40cd80ae2c3a061c17302ea0e8c1d2862b0bfe180c2e584fb0d220b8436f40c18402091c0b9408f81661a4c24140518c1a2152024c5d3229901162e69156808719c424f4039887621c2012c50d0801008624a83a68037006c0b08165228e2b640108045001a058c2e08433008600e40c28827011e0e0c012839105760a6c20885af0b6e23ac64f8a9b08ae241c4b083ff1012436c0248323068614dc175867b04aa0ecc6bc4049804a05840b2801b228e16bc1c585b7070614f43764043808a0594010815f003605848a380430eae327c01285bd0b5e0e441c583950706058c413804906ee137424d832315361bb2024c9070b5e170422d8cc302c61ea43a980c70185010e0218020804b00840b081650036451c2d7815f0b821e0402880250eae0c4430b8c9f03ae030447a8457009103063c08051004a0084131804280a3008400d816102ca451c2d785b70a7202f4021c3c1008900860b081650036451c2d783910b6e0e541c1804300ce008415b87810182009429e822705e900860228021000205840b2801b228e01443c080c1103e0092060c78102c2059400d91470086019c2d785c102c6011441384570c2e16dc0eb83110a7a0126024867a80a30114010800102c2059400d91470086330c0af8051025a331c08482c50a0e0302061c0c312d10306047816302ca0114413804300362b64219893519b50146047816102ca006c8a3804300ce16bc2e08163008a209c22b8cc302be334c66d805119ad023e0b081650036451c66f4051887a0a8c523404982c2059400d914719be331c2898cf0804300841c88165072a058c01c87d503990116010893c8087006c0b08165228e16bc2db8c9f0c2e010c02281d7004a0d0c29e40458b5e05940af85c111cd0086351801b8036206c478816502c60fcc0e480408037330c0b281631036006c63f8005189e209c3b78cdb19a6012401084bf008a327c02880c100c90116669816302ca209c66d8cc30016023c07180bd0546335a010c005189e1dbc669816302ca209c66d8cc302be008402280c300a2002c01d83cd0116022421b84ee811f002c0478ac880a3336c2d7816502be17041ca838302c6327c113845d088604644504045800a313c3b78cd302c60594413804519b501260028c4f0ede334c0b18165104e336c66185bd0b5e338c26c84c500420116485800b00ca327a010ccc302ca057c0b08163018e0ff402288a2803f12a429f401b8092006c63f8c4f02ca058c413803b0016336c64f84430b5e170422e816502be05844e380451169006e0af81630042006c00f89008093206c0668c7f198616f40b2815f02c217040028049073a014407780f107ea1dbc66b851519a503c60b28163104103be1c883830c4e0ada028c4bf198605940b180d7189e338c41384c519b501260b2815f02c201444528049138901460b2815f00a2011445940cd879a206c66185bd0b5e05940af816318fe001440785bf189e209c26c8cdb017a19d41d687f50fee1e6455480cd053609cc1758781198e03c4077850700a20114252839d116516fe002816502c616fc410c827189d16fe1e68cc30b7a17041fa876f19ae336c66982a3075a16fc066481b999a002463f480f82ca057c0b087a3916e01144e54515854626fc02288ac858b057c0b082c511f10ece0af81610a0e143408480bb1acd0d0e2d7815f02c216dc0128343020d093e30788ee811f0e441ca9130804305940af81631162008444f404382ca058c047800b1596010c12783b30075093e0b2815f011e002c04485c1072a203c32f820f159610dc3ab839102c62b2428a819f039a00ec1e6824f0f46206c6d18d511b0e341c88f83be903707e421086328f47206c0bf87b90f6244dc3f183ab11c2360a127c80f011e0594005816302be1d5c1c883951592073401d83cd21721454044820f159610dc18c852f017a108401282eb03ae05dc13a824f1ac235ac3d18d6e849f20846a8824f1a0d20861c8838b072a0e0c4108cfb0f46262a410c24f103735146a687a38c0a1e8a021c165011e058c413881b02ca057c047800b011217041ca880f0cbe083c56584370eae0e445648515230207348b585c9008620846a680e11aa1208604781650016058c0af803b079a02241078acb086e343c151895f1b19)))) (q (q (ReplayFast.packedGroup 6 0xe3c1c3820d126b21f40ef49158a3201e2453c8a704e523be2ad813f0a79198621a86610ac22372376c559154a1bb2475c0150baa238632383e111aa23841e348d580d2231a040c53301011f7e30687de918307d447548ab8cea22aa459c43f1181033e30780ce82bf113c0af48938566224a31bc63702ed217605d88b28ddb0054376439791720e5a382c2dd0e091b9e05c899a8cbb198c37340838172020a19ac3350cb91cde2ad88ee8d87173c46a46bf8b221cda309c5d10c25162636185890d7d209e10c8028902f2a74394463782e60e9c1d184630bee18da3d2c8170745160600083938b9a0e4a09bc3a30b9624d409b86d30b561dea14bc0010122022c14b8827131d10164c58538852f000449d8990847708ec14b8226872b156c2c084050a6e02ec42e40b1807601e427b80b3016209141ca40378f4a417c01b9010904f11e41d147a59e8e09e47bf478187da10ac1d1476f82c62452296c52d00f11ce61b383590e191c4638885830e191c8e294840e8e0b08fc8a845e7817e42e2235c73908d506a63b781a90f01090e121865e8137199439387230d2a0b8404d833703e601dc185870d03c20d9c00e44c1904e197a06ac63108ee1c1204dc6650b921c9c31886650d2a179c04d87110e1a1a9406a409b86221c8c33287270d2a0cbc170828f0f4a199439386950c6211dc04d817281ab0354260451f8b02147c2238078939f174426983c292b3256429380788c3f181430f49cd87e20ade1d284fd007508be0df841b083e0adc117840e9397009c4e547df88761f7c85249cb85a619d409880d712c21b1c2e580f4914315fc26e85b10a790d261028349054d0ad618789e11142077a156c2b5055a01da143c283050e01da177c27905de43924e4c421236624da4e3c00111c20f224e2c6050c163e9a4e1c5d10d89215e23b88569383104c4cb49bf879a073a4dec60515d219548a149bb8cda129a24dc59b023205845848159101603c42ac849a936f230c46e83f30a9e258c0e48057136301044d1c2df12d906ae44281ab0c85267e05c866f061e096a421c4fb1085266e187826a911f002c0538544902f1d8c2fb8a66819b033444787f388fa0e8a394c0150baa0662061c1c907e6030a317c5cd07be17ec27d890c8b1f1c9c394843487270f7c2c740ef8e4e0e8c3d280ef0c5d023604583930119020618a80cb0006043c0408365102d06a60d081a91ebd092612487f293270024733476f9bfa1dbc6f84705848e197a32ec705151511fe23f82490cb9262e2d585b909b1261e04a83a293030c744bec43b226e43244b7c98d12d3104456d4967883601e2391c6650e45258606880270d81257e10a80e088d7199423547d3896e1f4a4adc15907fe1124405471b8d861afc1ae871a914f229c0ce8ab7101d256625384a5128b133c24cc4b500f1017602e849900bd250623a8434927f171c34c493d87b601e249dc46f08fa022a49ac3a5026e11dc1ff467b8892102a2c7c3c9078e19ec47044db8792136c1e3431f8b1e021c18f488188ee061240dc0bb0a4e206a1c6c38d079a220454c45c18c1e1702489c479013d242e2b0807880ff11cc03f49078b8e063e0cd81750332063c0b941978ba606c41568196920302f400d48ff901e05da47cc43f01c123d6140801c91831834460840291e344dc864877290471614478853b009e021c41144038c1a100a478c585133d22de33988b686d30da45464347865e0d1a477c58108da01e2475c1ef14be01da474c4ff0dbd239e11c838f07020d0a470c587030903ae15288dd013e03ac27885610b0e19ec03c44e187be1734269866d07920f0c000890d09c2129a1abc35702ee05d416b82c48dcf172c37340e387e6038c46e48ab915613f416c889c918b10cc46148b78622096e138825b04e522d633684a5094614642658078916714c4211841b083e12c403c831b0b6f163c465431b821e04241998a1680ff01fc18d425b85aa07840ef8a3d0039095e12b825b127500fe01f896d0749063e0c781910b6d22c60bb8a070472203a1c1c65101d211b41c1476183c61d82410c10910420432314c6050c5122b629a8a1e915310f40be48a582620ca443348a388260322450c0b904e22bc400e43138ce60c4c1a482a0913f08ec54a489585ae01da04dc24701350c9600683248f8313cc1d887c090fb0c5c1ac81dc8e5b1cb419f8a3490e7144c4a2486f866a01da00dc01b11890cc61988855861601da2fbc2470bee26e2421c3ef0749209e36e807890430d6c0a9481f88ea01e2066c4790199206e33684d1094d203e197835900ed1f8600a85d50332244c0ba81730b6f0d7c2db47dd90162c2403e89368fab12c403c47c98a0214d418a86808f8b200403b830907651f0e10b81f5100221bc45c8076876b0ed43e0c46f07e91efe03e840c8f53108c0df4595896e16523cfc38906fa089c0ec4797810e078446c83168f033d0c0d38f4c8edf068c6f9475385463cb237dc51f08191bb62ea80f3160e160403c459d825a1672270c5810ab212c4229807900fa138235cc5c709451ac62c2858b02610da62c88369044a1d12351c60b0a2d1a4e0f8821903b1050e32a8143227d06ee609806f09521e5a0dbc1b7037601da33dc46d0c570fac1d1437589460dd425346278cce12dc2de4617874610b40c245c18a1a) (q (ReplayFast.packedGroup 6 0x1b6e0089138836f087c0db439988660e622e0c4bf0a0e1f7a1e4c01509c20f221b9c97714c50d5621f85c0857317041b982b8869f02f4159835501a209cc18186db00ee20dc0dc834e85f70acc18242a785f60a9c12b820495172a74889446f951611ba54ec4a921a60e9a54cc43b0b81291e1ff869493e30e9425c807a925f19b42d885a90a7a27c2237c46f1e71160e53184d30cda105425184b10b062692237c6c51e7d0f2653184d30cda27ac1e48b0707960b6c0b18a47125e11ba54bc29b1205160e2c182da952b13e4042445988761162548cedf2172382a545cf3f1e6e46045418f409513004c1c94a85887620fa44bc3cd112d1c6e36c88bc84e719bc38d827291af206446b86828c9f214c3274a83819e21ac11a4a7f94fa2372493c20f03b118be56e91070c5e249a470c00f11c10596515816494c7298c39b4a7d895208d24ddc9bb079129ee15289bb897e0ae24c5c01313760f22432c4bf14291ca6304890283430684481438387060e8a300c4c50c0113664c584d90309180621988688983005445d88d10b0e0f7c2ea872915ba180411e886508e213041ff842f073d151e2a3831c914f19bc15988a686e710dc1b9498581921c5c208898494f3131444b44d58ba20f8400784d491ab174400084d58792235426a818494ef16e421a4a75803a078202ac0550a370c0c28d49b7888608540bf49a392c623744d181c911860fcc06189b7027e1f54536c4790081272e09889cb01a1299e33684e2875b42cc85383ad159a0602532c5952271097e2ea825e8e6f1654421891b13d61cdc1e54a6389a6133c26484b7146228ac03c49bb93760f1a530c4530789297616983570149296e10a8ad694b31824878498f87e2263a50eca1d0931295e25b891b074a10441e6812889f313f427c803a94ab19c421a84b7096216bc49c490b88da242a529ce691cea39b4735850b1cf1294655a810e949f1d4c7b949bb8992114a3a6ce310546381a13bc2a3137502663a6827904ee02624ddd129030112962198524865319b42528329137509361e9911d049920a64cb8829039d1af60fc81de8c6f07e431b42db8d7a0b6c3634a218712089a45ac66d116a148c252498786ba1d0a23dc47b126d1fce1788252809743cc584804b0c65102625a8987081228e43f9805c881312d420449878a6210260988987081127de19b8299071e0832237c46f02951ae622489f680970cfc02544079442101a32dc9370cb5066635c8198949b13e427980d69493169c2d484bc92b31efc20543c3884a10321bac4b5128a1dbc4ac83750785288625883dd073d101e0b08407089a288224ac4950749291e33685d108da105424f839d138d1f562b087d4948b058c0214a338b8e24fc370838705c22a2249fc5c7127e28cc34a4a4380260f12520c675017a096a51dc00f078928e62588424946f1e842c28297218528960698a250e6128d67be8f830e2e3dfa519c33b0e61210e25b8667093d195e4218a2689e305dc50386568637108c05d831a893313c424c43438686077446c83810419099e8c382668a7f133c264851f0a7e0f6c1d1453f899e132428f8945074d101e0b08425080d0b1633a82c4867b02ec29f42c584b627fc17c8303058a0cf2518c66704ce159c48d481f896e246c496881f074928be21683a2886312d42184a2d87be185a505c5b30b7228b2425c84b141528b625e8a2b87b60e920f2d08f20520794753422b82c2004c3d0844f0456057c2bf853500de233c44e4a278b9a0f7c3bd498f87da01e24bbc3df1265259e58b81e09283246c4a0893289df246c2778932913b023405b898f070225da29cc5cd22d5147e20f896685b3102c28f840c81bf0b6444e80de876303c421081610a72101c1d88936944b0cec0bb4a21925e01e250fc4b7013528761f683a2943710bc4974a19885618aa50ac98d217e42923d9c31d08861eca1f2c5cd160e0f941e4453f8a6214fa509c009000a37c2137c29904dd2456139832f04dd10962918914883b109420e80789423380c0038f52941b39940048f1c8f7b002473540e78522039c3de4a0b834e17921f2c3e500f106be0d781b100ed256e21089c916120e9c8bd895b097922f61d288bd0745203e2d585a7086a1cc429487128d9b0c0c03b46b1817a0a5210dc6050d99007610d8223003a203c0ef456f8d6215ba504c0770722002c054c0a90a8920de10c82f900ed1bb600a86ec84e309c4139883705aa0df414c4a058a4614643ea80d69407001c6ed451b85f200a403b42fb817a146c19d82fa93a708544e948a7914e09ba437c35910dd07ee0fd879e9297015c4a5462d867e18b458b49ff85ae0b7416949f980de11244fc44d989e613624f1c38113c526a60db89a88e0b1c1413749fd85d6141c38e457b85f615ec154807693f70fec80a49f998262aac03782cb09f227de228807893eb304c2118495081927ce7a685cb1ea527c625989ed8996127a4f5c3dd09920f224f4c2a313cf440449849e5800e37a24f1c2450a89276e00380091ba113361ee84cc828718140a149d793ae41bc289906493af143c288906a886310c41cf49d38b3a16624e8c32d0b6602d24cdc001014e223c1ad808885db104417640a1855a0282275c12d09d5264652f87428f1318043c485fa8207103c3ba810302711dee3bd85fa9277) (ReplayFast.packedGroup 6 0x2b67688ecd0a163af2016c0ad075200b40bc8786815b00ec2f3802d000e37dc0568dfd069237d400185951bde142c70040ad8b9a19c427083df02ca12dc258862f06ea11dc491402d8fe2179c338863f127222fc21e8009049603940bc802d025a0a8c2e184bf0946129c3e584b102c6294c056842d00b900b65068003005a1f2479548bf92a63c8c45f8f2c92a712bc7bd80030a1616547bf49398fe218fc2f386711232138c7964919887e274a45fc4d30ba2191a3f8c63f007612bc39c8f768c7f179c01d87f10ce23dac0048e6d000600b47908f711ee6138c31f8f6e8fe30d242f3c5e70fe23b2a394c2a30e511fc62f387f11167001c6f147f18bce00ec3f88ec9115b143c3bc47ff8c122a2a016c1ff08660b9c016805e8c033b3c3008ebc8fe3179c3e6c4af1d8d1c9e45b8ec48bcf001c2f387271bf51f2630489648e4f1c9c2f3803b0f923e1421e89d31e4d1f262578f788e4f179c45b8f6c8bcf178c2f3872700761ce23d6c44313a51ce622189d31e491c9e01d87268987085444884c3077d1c9e45b8f6a8df7001c0048dd91b96142c6ee46c9800e380a329c70d0aba1cca327c609059918e674c8ea71d52142c73f45e7916e178c2f3803b0c7219f40048ea120e641740d1821522823f3c30282a30b4241d231cc03b0012001c2f390770c72001c10a84af1c8639140d180d88c73391c1f0862d85ce39c22f3c03b0bc6001c13d907701d6391a2f1c50f12a6085421f860d100a432445988530c7116d61f082e68a53172c55d42ed888608543274095813e233c25482ec810f18343ff403b807614bc3e6803b00b319c42978319081e14a420f849f012a0e9201ec3d3123100ee01d8f4b010e01640438179007a14bc3388319081e2c043d08451092616d413d8127121516d62eb87d513da147a02cc5350bba140402c80b4807b021c01e803b001227e47424087877a02d401e899280b30c54065806d010e016408544bd8bba22b402c806c807700ec4fc84bc80fb01f455544bd877a00ee05a84bd00763cc22cdc7350bc61b2436044c78546131445f44bd8076264c05ac5dd0842107c05a446d8bba1404226815d083e10842368535138e23541d285c707fe0f5e1eb8938816b14d42ee80cb00da2b8405a43e780123a5a05ac62d0f9100ee01d89f9090200ec072803d016a092c2f3833e854b13ec25e403b807a3b04152803b016a00f43ee84c70cd6138c7df895f1f790a9601e8f5280770ef401e81791e8e05840478211067e0f74075800f0075084655882a4816b00f47a2821113f202d219fca131cd102d610880b507ce19cc1d481790b920cfc2eb422b800a3a3205ac211007a02d41159010816b08444fc8179016a194c2cd43e7807a1764339821284230ef410843d1888616d214ec437107d084e4f985c8842300f40bc87271e8902d601e8f4680af015c1f3403d807a27e401e80e5084601bc034840d0df601744b3809984ca1fc405a403d957a002404c803d042205e41258abe842309ec1088eb4807b2af40048099007a0ea40bc8213053a39b419fd1810d62256c19f429d8bae34d474e421384f6084474d8673155a00d439c42118a5e0c64093841f0d72103a0b6c605112e073a04cc48100122af401e8ac118fa256c73b8ab71cea068c32a860515d2073c8a082310f5a1f8c1e8820f0426084414e85e303ba02640f1816c95830024736848100122af469a895b067e39ea55fce730a5e13bc5298e64957b00f40048ab91cba1f7473a895f1ced2ae60048ab784f639ea263c4c5025a131a52ac0091cb9257e221895e8a53106c2b084210a5e295201ec03d07fa2ada1f3c23b03b900f601e800905b3001c6e4414b8b9a16e424d8656807b2adc0a5848102f2039401e859b0ca602fc861403d956e2ac401e82a58a3e0b6206cc605228100f655b8179001e16e41f3808f054a00ee01d803d01b2239c0e642a587ce003c15284f7007508ae3d08529089e2a84009822b02ba0f1255bc009156627e47374ab3877a1efa4b3c423081a1bec294898f15551c9e33987268f7f0024737433f8b8e0c441fc8967069a0cfc55c86b78d6e09b239cc40d0df60e8c29483ef00f11c9e18883f905ea08dc113837d06fe28f439c896704da1c9c14c43bd9556108c3df806e8297052c55983bc8ca717442e3831107f20bd455682371542089c07d837d147a259c136865305312ace1fe8aa8941328241c89194956311343914aad86220fe417a862d15c50ef67bc814b955a052c18c852f0b8e103c58083bd089a1f5424f414b8a5e052c277c4ef1085052e29787cd029614bc2e381790bae0c645808b09083e295449c86b5093d0f5e3a2837d06ba0f5a0a5c52f0b8e0c642078b011612049c20f814b1271242e48584dd14892ab62499181155a41fa557c0071c692ab61fe8007001223846eb4aa9801239ca143c5c70322087c143826c954f3fac2e98fdc92df10ec4b74aa583c610444cb4a858c1a2a1254fc3d3136911be79b846f1e7e174454f4a75896e233a49ac0d31269015602a8a7501492a8e79b846f0b9a2a7e3c78f348b831f2c2e087d28f1f10ec306878e953b035c2e0886691bf0acc46f827301ea0e941d3847509fe0fd24bbc2db1546052a16bc65109b6161c2dc845a857704cc3ec82d7147a0aea41bc0150266088447089e308cd))) (q (ReplayFast.packedGroup 6 0x187a193c087091244ac30a42778dae1a620bfc007010e05b4016877102f9020605d8080811742e46fb408782da09740168087011600240038f6f1eda02ec7368df5045a24b40538a09071a14941bc837f0b2610440f1888f041e177c3d891490c3d022e043800102da09740168673017202f400480071f2244f46fd80a706220bd4167820f0b26013421b839b07aa022c2c8871282fb42e46fd416d873205f4193816c82fb0e640b6817d04ba00ec13b84c5094e11bc065820f0e0e068c21d817e894f0e6413b84c5098605b213bc17d007609dc23785a3017219f47b9439982da097401d827708de032c1078f29034618348a042778b6a05b601d816d1e4a0a8c1cc827704fd0e6601d8007094d0e360ff839882db00ec1c681a30012001c79284a7098a3dac1888e71110a05b47c444a7894e3e32166c4c5112e151a0bec17d059a145c0d184f88a2f05f401690b9010e097400480071bb2382415185a10c9e3942166c17d005a42e4043824b0012001c00180131ba61d342d082cd0c1238ea27cc03b0c1a1de48a0850f041e032c23743a1a17237f21c6c25d00763e1a13bd1370c7a0e3212ec27707420974193c2a30c1a0b3212ec00700120c9c01680011cca37bc05388dd07e60974042407b84ba01ea13bc4f9064e00b428b84f904ee3db228bc1270012001c73685171be913e6016832704ee000405e8009000e39cc6fd80a711ba0fcc27c807a8a2f0fcc03d427787420c9c01d85170a521314263846f0172032c107827711ba12a421d88628a530c9c13d85811f01145e193827b07421c044568726898f1314261c50f0fbd0e8601d83a0864f0c9c13d86c8864f42e401641358a520c9c09a43758c0a424a13bc7d11be905f6003803b02ca00b206cc5cd01b105ae3028e4482cb42e46fc40d987be20ba043c02d000e22dc85c8df480cb0fcc09b402d807600b42378065010e036476480b9001239741ba89492256155c76740d9810e00ec016846f00ca02ec00480071cba3b2c75e8ec91bc6179c46e84c50c0212a42bc4087807600b4237806502ca05ac0be80d91292021c7948f9b0546182428b40d99f0e032c4a481a3041e03647c4417d81721c1c7b580cb1292068c10789211ee105ae0b2803b005a11bc03280bb0002001c0b585511bf60e4c46188c51ef210444548f9282d702e4003817d00020e4c1d08649087a152415184c5077e09dc3fb816b0f6d0e8613d8f8c82fb00047b58df50726230c46285a3082222a47b8416580762ae41d0406580760594003806502fa000c1258ec91bc6167475e84c306ea02b489585951d96155c30044c387e623142e18ecf1d96182453c417d94aa019601d802d08de059403284c302fa15dc26380811f223c9c4a484891f261ee430488f0898f00240408e7289870594032803b005a11bc0be83a1098610f4065820f098e2524794895f1e55130e1d089491f0e257c7c443a1801239c40048e75010f068c043417d82ca0194003803b005a11bc0be80030986032c4a4820f000e05e41d0800f1bde06a43948dfe87433dec4928f7c82fb001c0048e6f095e3722032c165007600b4237873900ca020413d8f9680cb001c55c8065087a05f44a4827b0f92395a0bec8c311ba231420884a9074205f479540658c5a0a8c26280648e73001c39c87cd0b9a460470147cd84f638f239cc0eb0c9309ec7c0462d84f63f52272c7b909ca060a2cecec7095e378a2bbc0811f09130e6fc84af1eed0206040897e82cb0594762803b005a11bc0b2800700123dac7368df501962524257820f1ee23da4304843d098601347b744c391e209ec3dc8a4f0305059601d802d062611ba016c03b005a059426184810ce202f431685770c9216741ba80ad0f72287c48d84b7226e432476784110582182443a46498e723b22316c4c302ca00ec32480070f5a18b46f18ec714ea02b2316c9190c591eb67928f771f0e37e42858a751f15192601684c3017a12040b2803b0aef15f476285771edd16762ce81a30c1a19243c3c8f10f71167648c8f2889871674765803b02ca16d4261459d805a03942ce8771849602fa316cf230cfa3cb22f1c64f1f35167601d802d02ca130c2f18f910aef15dc0d1843f042a167432445e3807605942f184c28b6b1834028c50f222621ac02844c389863b2422182151f0e01342ef8f890f7244dc1d583cd001218b2261cec9042a001c0048f771f0e068c8a086051f1239c42da8df8894f3ddc26a8df882cb00b4000803b02f2129c05e81650986002400387710f0e39746f1812707e60e8c02b80848f0f24642a4477187522a047628f211bea0fcc1d18215082222443b8898c8987059401684a7017a130c39389190b023b1a393c00107263c8a261c00107263da20b2c02d094e120401d81651d923c943d6857c894f00b401d84a709861c9c765850f0fbe13142a444d78876135a393cec90987039426180be8a9309ec79644c38496001c261843d0bc637ec79388c3042a18342088548898715f479284430985129e253863f800e179e6f180eb1d8d04f621f813c894f00b401d81650b02178c7bc416580020e4c7bb402d800e059401685e7007600246f18ec91cba129c76285c30c4e02b22e1c8c3024e104421688650edd129e125872682cb001c0b243759d7a3b142448ecc82cb00b46f1802d0f99) (q (ReplayFast.packedGroup 6 0x105a1e4c15d015a0f221dbca63096e1f2c2c984c9099e0edc03c861514650f261d480070f5a3daa13ec1610a7e2814098415d82ba09f429f8407138603a4806427d815a401481683c9049105760ae853f080e108c07489c300123a520aec0ad02ba09248298249015a001c4758e4682bb02b413e90530ba2134c323841481e7298c25b893307ba28ca074c0e901e611340ae44318baa238420b4415800e389a200c9291ffd0f8e22383e30ca10ee631d85630e7d0e3629888a4857f002474f426f8c161d3a12fc4bf0941053647485fc815b02b40a680bd07ee12bc1c682490dbd053605683e504be02b452e8285017a19d42de814d0a0607dc3ae9153048a0dba12fc0ad07ca097a132c2bf04dd097e0a683f7015a1ca412f8a65071a092423783b90262035c2838559134a16ac13882eb065a0994208843304361004404879b0e3a1dfc7974271817a19d413843b9899e132405680bd00060ee42188a2f00f1097e12f80ac87b70f6c51743cb825a144c0f3438d869202b20a6c0ad001e44e2056c0ad029a1744249414d829a3dca19fcdf5000e3d120a6c14d071a0cfc356438d8d4e02b40a6827d1e3a00b478f414d815a19c40a6833f1a5a0b6434c860d0d150cfe00783e1119e12c4042891305b702cc1c7824512da040216cc33f14260b620a6c6a7142202b416d82bd07ee19c40078a75031600cc0a6846f13060e34761802d1d810e360968a3f12320d8e7a182791ec50b6e056827d8ce234b20a6ca8d029a213438940ad87ee02b4124c66d09a6174427087370492160c000848d160e25dc1e542498ba2134c39b84e10cda02ec20a84a30a4e12c422c82db07b6273c3a1836306fe1b8a0bec9030882056a056c2491d7a0924056800f07c2233c04f84b1082205f404284790aee21241e240ad815a092413e8f050c921a2a13ec0ad04920fdc39c81ab125a09f4022874b0baa00543f0838313d6062c0cf83cd07b601e426780f3086e1bb41c68f188e97092477c473984921b446f640ad84921ce453a80eb11d63be476080ad1d891ce612487299bc6001c76047278e4e001c0048dc68e4f379c0028e5e8493092479646ad9bde195e0028e648c4318846fa42499ee6195c12486ad001e0a8c1f088cf013e12c4042894b0e811ab612486570d5a1c1c151864e8e0f3814380c0051cf91ab612486570c1e1a2a124c65707ee1ab4007894314ea0f843da88cf013e12d425880850492252c23c817709e2280403c82930df207ec09f46ad9f56195c30786df035624b40228f650baa00543f0838313d6062c0cf83cd07b601e426780f3086e1ab4376cf3d039e3cea022c3930b2a011236fce030da3001473d46999cd600146f946579e5a195c7b9860d0b3d195e32b901b0cae3dd41fb8657000e37d400786968caf195c7aa83f7201a005434bc18b0bea144c2374661802a3d0a32bc6570cb623ac7b3465b800e381232bc3f70c1e1b24007818b08de04b41788513087e4562327c1f70e8119261fb860f04fa1eac78345a382ea23340bb40d583f21e9406a87628a971d6486f4075887e01d21f2c675056905f61fb860f0e9501160be857b0b460f9402244718c12183c84e43e588e2139219dc5b10b5213241f2425785520abc2a580770676095a317c80100ee0a1417c80a48c5b0c3c089880315691856215839e8c03083c47c43c389620f0a2f1c4770cc1170e331869682fb14fc0be439b8b4e0e6a143c219050d0d3e2e7834e822325641d140e78222039a2d1c5b90cad164e25b8a308097108402545918472278a1e4c5d5079115ee2e6862e8af3106c1d34577896225122abc9b90cb515462b38a24863714c418d454ba32615ea2a4c9610261151e05e88aa8a53174c4534525884218d2162c0bd0589147620f83a6899b1754376448d8ba21332202c48d0809145e30786d0805b059c016450b85e22044438417d89c217340be862f099e13e20bec59502f913e61ef8881124513962e6862f144e23dc1c786de894f0a6419b879e856b020c15a835f13c1122641e8106873702f428e839b10cd116603c80bb0a3a12841cdc56510410e3628990ce82fb226445d84b7099e28ac22d407382ca00b40be825d202a430c7758fbb087e085401685990f7206340398017095e386a0bec02d2042059412e90150c1a05f470d90b91dd623c485c8eeb0f7216647dd417d8876069c1e98005049a11640be8e8a84bb22dc0b2c165007600b47a4417d841e190c8194165805a05f40b2416d8352240a0b2c02d02ca1e3c7db416582da00b47dd802d2042059412582a3017e25f4272417f8896231a0b2c165005a05f633e8f5282cb00b478e816502db2a140168f4682cb00b44fd40878c0a0b3203dc00100f502063068094805b00ec12e80811f0e0204003808702da097401683a11f22001c00480bb1e5239d46fe82a3125a149421985e28103001c0b6802d007602047c2817d017605920bec03b005a09740b68087000e02040b28009000e3e143388f250f5a39c420b850b091224b47c587b90a4a12dc4f89137085a0b041f881628103001c004808702da00b40bf808102fa03942a5850b091237ec7398f950f7227c489b90c907c225bc7bc43278b2a38020bfc17f000e002401683271cca3cb46f7822d014e0e34496867d06f23cac2928f2303c610441ccc97d10a2) (ReplayFast.packedGroup 6 0x3c720d3c1e1070a0c0c2a24047807612043ee8283034e10dc221837100de102c76b8eef1cbe104420d84c50caa265c047802f008e234a0d3c1a712be20fc76b41a79f7e3fa4288875480fb3d0c01e807d2022405c2408fb5034e256c1669018834f3b943ee895f203101f603e899f2079044e20880c880fb02e403e90b9133e27841079141034e388203ec03b15f2278415a82370cd2089c2ab837d06ca012c58b811300fa01ba01ec03d1e9104be4258930807b04bc7a183d1071a404480b824d1dca02ec29890b91612385401e9018881313a470e43d1a02a0f1e4cf9034825f04bc7a443c5842a110c275412f9e8604bc80890211fc20f14773803b204a3edc85786a30f320a6c06889fd11490f1605e90b91c2e0ed40028e86876b108c2048c12868312dc2bc88b4825f3d2c7a1812f1e8909362219017042a093470a895f20320bf6210878107860e9a15cc423081a19ec51c83a6825f02f4097800284fb1ae420e840a825f165409787dd007609f47f3903f1dda40e4221821509d206344488fbc84fb00ec13e82839dea3fb47e29041025a0f4213ec27d1dae257c7df427d8506110c10a895f04fa3fa2141cef105fa3bba097c00b025e002c15c859500760a0c81f903b20720bf60d287170dfe29043a388a48507002c15c859500760a0c7118e1f037a387215cc80b13920ed449b428387a60ae414181a707a629042b78a29227e240c85980c710d90ae60d381cf050624dc7df4283801629341fa841b0cf509f652088a505d6141c891427188860854126425585560a0c16941bd8caa1c5c4de90f1215e104437f87e90ec2187207dc0070372047433e90f110320fdc12580fb057238120dcc00707ee092c07d8e028247160426081bd0372048c086810f06821afc38741cd805e18ca0bfc0091bad04760228f4b000e0fdc12580fb023905b617e81d8823b01146fd407b80f6047426a9068823b011403d84d5089a41b203dc00f00e60f841d283a30ac205b2039c0fb00e60f84007800311aa40b2039c17f02f203ac1f0807301f63cdc007804500060e8c1d2827d0ac22a547c2807b011e10d40fe8a0f023a110203dc07b00ad05fe07d817e830b002473840fb81f60f841d283a30ac2003c0b6c11f0d4e112a07dc44d01f50476007800307c20e9425483a304fa158446a84b907fe114c0a283c5097e0474243810b103a0bac3eb875304a903ee1f0800f04e205e4039846f074a027c2b0804509aa05b430680fb217209f403d84350c1a428c175800f07c20e9485c807b013e09f4208885f218e10dc28383c5030a051408581fd141d03ee02284d502da03ac470809f21460bac0f081df046e03ec4a581cd03d50b6e1f0800f0972021423c82da81030f8400780450c8e02041e3427184e211361f083a509520e8c007860d08222552225c43504fb16e423c808484e301144758f5c8493059400140cf8826033a058c39103c102062c384db0b7213dc2d880b080e701cc7b583e100e60394040824904fa02341d284d5205a00b4392827084fb135413e4441801218e213ec07301d6092413e8441205a181408f9092888300b48488f11212e0e0e0d18a5a84fb01cc1f08081074a12a413e8073010209241f083a509520e0c1f083a5095223842e3809f001e20c441591130fae12fc28383c512ea163438982eb0616094c816827513de14521c1c02d04fb444c288909684e300b425491130a223e3a124c07302ff23ac7ad40ab80123a3a040c073008a1354845407381020f8407280450156183403983a3082202343c98efe80e703ac02280ab0c1a23ac04f9047082201cc4eb90c6815703940bf8249011b0f841d283a30ac2003c08f86a7086a04fc22580ab011909260bf860d008a0f841c183a3082209241f083a30822135442f868b087e3b6a124cef7087e27620bfc8eb07c201140bf83a309aa10443bf909a82ff03ac02280730cfa4152039c073005a40c20b6c7191fb101164e18045002644e40bf80450d1a004c0b68393049209c4310417f82da092419f416d888205b40bf8f2c84e3062c0fb817304fa05da0bfc2a30c9e05fa0b6c44102da3cb415185a102ff092436f416d82fe01141388f2d0882113422082a3043605b2226c02d1ea51106022868d1ec910be3069050882b18343ad416d808a0dcc124816c880f181438f43c9800e38aa1dbc9971d210dce2ea82ba84e3113c465827086771a9c34c4249808a004c1f090b9119e12d4258849114c105fe2e68373008a004c19d85cd02fe0f7c44c88bb0aee0e7c124898a84e30114009844f02c209c43d083fd0a46227213ec59112ad099615188c8849310bc272417f802605fa022c04504e2270c20384230dbd057602c8706815b07740ef8359144221f2022c045015a3c92079c1cf1fa50116056804511da3e32022c045049202b47c64045815a011433884931a5a1744829906905461e9c3c6868a808b0114079840704e2108c393404582ba01140798407138609f401d842108ca3f0c2cf901a81e702b47a4804582ba00b41328407138609f42118421083e09c402280f30df6276a138c4070a7e05841f08a3b074a11343ea4265879219d443c80ad02ba00b412483c9005a02f41db80bd0cea05e4138830305f209944ff844101ae151c20a44418992037c20ac101082d0f2605683c901d6))))) (q (q (q (ReplayFast.packedGroup 6 0xb62037c92d086607fc442832d00c5012e03780711e92005c33683a9045606ec02584e305e611942e2913707560f3402e8085078200a403e823c810b00044fa83a5006a12c4047808480fb19b41e083291eaa141c178823b04de3c72038cf49002e19b424083a9045606ec10984e3044a119401490f1025e436c7aa807105e21fcc8518f1d05460d8a038c56b0e9e3f72037c071205a005c1d4804b08ca069c80d81e905e63fac037800113ea044402e893b0836023c1bd834300fa08c4806407d831217242e28497226e12741d2406f830601741e0900c80bb0b64211806f081a01742398519013101c6816807d002e084c2328071203608c6072818280fb40b400b821308ca01c480d804f00fa1a1c1184265852a27d402c41bb896e011c27785c90a3a15e41a081bb092907a602381e884bf10b4315424d89a2101430b423d9dbe3eb47f38fe90886193455385c8846f403c1518fc4825f19b4271806704560ca485c8507046e04bc178823b068208f44798fbe847b24a44798fc08477402449490f1201612dc341412f95223eb47f38fdd025e3fa211bd041201e3f14711903f025f0a8c097422b817614c4194404b808e012a109c04716120564210825f0a3209f425883ef073d07a625b866709de14741d285790b9206ee291807909fe24fa0d3c53111961214580845d0b6e0c6a0c1d0431fd609947e1408789ea24fa03ec0bb0a8601f2038c017205a4034027c011027208843b581dd11b20cf42e7831706fe0e040ab835b03aa08340538756807b08b419281e1061626a2018c64103fe10a4321823b00c1005e11b8017075200f405c8f1d010e11bc0388097091a00c48138eeb0c1a1074096889100ea083c80382f50fb6013c2b68a6b097e0da442290348063123426283bf09861fd43fb8ee90b2e20644488031041e0bd48174071807a0fec01e80b9010e11bc78e83a9098a01c426180290ed202e423784c5098640b2038c221079e0bd40384087807a0fec10283f71e3a00f41d480870222108c0c183890052176410982690991060e08884230092060c3398aac830701242328ef3059a0932043c20507ee02e400083a913f2134c0d380290bb227cc69a897108ca0a744fc840f03d2208c46e8296807b405401e901308763ed41df87f5100e135c2d2403da02a081478e80872031005e11b803d002e22dc80a4017846e00f445b8237007a005c2209012802f00ec23c90011fbe0f0470a8fb50306005c7724183807607b4800403d830640dc80a860b007a409c7dd822b1dd606ec80383cb206a11bc337808305361e1c86f422ba04e10ec81b90b91c360f1c237800500723a2c40290c921660eac1e682e709d240ca097c655025d00f60c190370c1640541d483f7007a06ee0249034807b00f43b49034830706ec0c187671ea9060e0c181bb047a08ac33782c90752138c01442c9830606ec11e822b079e19bc159848d010621dc3aa423da03a1d9c809422b8376060c03841bb8926060e1d483f7097a060c0dd80290ed23d120ddc76d044a13020c1c4bd098a11a489582c9090e06ec80d9043201a060c7f5822b0a2238843aa90b908863bca0c1c9e115f2083c58b8183069a08f2164cb090592202a243c4870979134e09c822100220c3c0d344bd87ee0ea47e184bd0052172c8a68fb4897b3f0c0248fb4845706ec1154237846e12f43c79026897b3c745428f48846f3d4c11b803b15363d0a11bcf4b1e3a081425e8465098a08dc166809d1ddd12f610284651ea6089425e90070e9e3c7225ec4bd1e39133e37488d68993078458b81de870b02b458b820d03c20e0418b40898002088409c8385011216fc07f835b0f2d130626082f3886e110c205840f10163bd477884110a0e0bcc777412f87a604ba25ec4bd086e13063aa85071612119441f44bd898a103c405850708ca243a25dc60d12c912ce21982e703fe190c44f805e89273f1454c8fb88097202c0ac804b08f611721c4c37d0712089c46c42f392520bcc06444918cc61b54523448d8876110c7744071a0861d9c81640178886005c038448783da1314821809d1de511e625e80b488b3108c037840d00d22a4a0aac44902a90be68b985cf05f219da229c40b081e14ac28f444d801a14a2225c29b128d10161f584988213101426e858b0211044e0f1811288832a147da441d8b2e44843fa88050ee50f4621083188333011c210880b16120564025802108f6109422e8a3900220e7c1f787c10bee1acc0cc43af897212ec1ff86b90e450be62dc83ef0dba1dea121cb090096148423d855704860e243978524850702ec29887d2803f2aac60983cd003d01962e583f31186019438d878884ab174c46f420592b61f72023c421123500a60149013008e401420a86050ce640ac2e482cf0bae3a240028e190f02097433980bd040a16f435d84b10edd00a60148046847b0a6c37340299e8600ec3af8465047a19a401482b508422c240ac853b05960e9a11ec03b04be1192014c8a50a46290417c8303017a19d42e485d704aa01dc01481f3047a18cc20e8a4d0966226c36a84cb0a09097e025847b005d093603387dd1e9d01f629888cb090a10dc42e825f075d011e7a4803d1e8601f40239023007640fc7f385731f79011e0238f46846f3f141669040808f3d0c03e803d0902011c4ad8f4f059a) (ReplayFast.packedGroup 6 0x2ec11081e111b2077418580a883ab236c808412187ce4042027c089008a013c7b4804b07ee02240f680bb08de013c043c0851ee9013e04481ed017608840148011009e04e446c831706fe0e040ab81d51336063404481ed017604e411088d9062e0d6c3ba843700960fdc439846e809f012c1fb808903da02ec2378221005200442e781210d860d1414d83610eea10dc285865a8097013c043804b0442190c0c2404b8112013c04380450095021e04480d90112011417e8198809f02240228087009e08ac0f6804b04620222115c087009e02240f680bb08de0114240804b043620c43eb857d04f21fcc84b404f8cf2013a043c0871f16013e0448045009e19c42978319081e2c04228890b0b620f5a043c1ed01120114043822b009608c605d822103ba236409c830b0152105a025c04b203d08ae06c8088810f022402782bb0b9e199c25b80870946127c1d380bb0ab614f42d48a32810f12dc2c980871465013e0278088845301ec19f421d8012280a106c009000e3752054c99b01520832109cf91132e3e4a044c0890442032c0f682f5017d0826306837482d718340b540a98022087405441f182c601447ea4163898a1714415913702c507ae0048e7682ff001c0bf41338876211a07fc43b0a1102261128f97011217540f6801111d616041108133106e119c122823f0eae03fc0ec419591d60cfa066c0071c6d02260f68089032a03341e780b908de07ac2888a8b1f1907ae04481ed032a02e423780cd079e014484b40cd844202e4008821b02720774321851b0606098c2a287fd121203320f3d05d1506418a0cac1950ed6174c7c041958112065454181a7950a3cba0cac2251f19058e254877d074902260b181ed12b602220c6c0091cf902264fc808883031834305908c82b30884008818110c2171c2e7813903ba23641818545048201dc15489090e0a06520a6c0091cf5031626290f1107e206416140ad829a17fa04cc5cf05f202562dc86d907de1dea047c50310cd00a6014804502bd00a67a580ad0052097405680290ce6057c6968f4280fb175469a4029811e00a403e846f082a0564062815f012a05e404c8f54811f3d2403ec0c502be058403e800f07c20ff40478a95074905660568f4300923d4a08cd0c902790316014815f023211bc20a801302b23d547a985d1105e0f8406282d882b33d2408cc09d031100a605681590232057c0c688e11eaa00a428687291e3a10fc0f38403049e031c2a5402982be04640c680ad02be05e40148f4882b3171c15a411982323d0a014c30f071200a457c81e107fa2c5a08cc0ad01723adc0af402982c204641d880f102b22264014418d8026046c0564181844227820b1c9f9040a134a080c671096e246c1d283ed07e2058c52284d10d6a207c2c7870a815b005c0c080ac81b327e402c40ad815a03640af807b001e0f8404e816107fa084404782b681b30cfc0af8101034e02b406c81eb03e218347a18215031907c633e8ef283d714e450583df00e2243445e84fb144d03660af8101015a069c06c8ec100e23d347a786010275048e8dd83a6823b00542ea8817048e257206cc0150baa047430683f707be234445d80d9097e161c516843708de13e422d848b0bf6282c28386d30245069e056815f0d1a3d0c0098248831b06a48a040ad802e02b40c0c0451e8d03e602281a6815b057c0c0807b01f206340f88389015a01ec0b087dd07fa24ec58b808f068607aa0f8c457088e17541f089c70781063604e807a83030cfc0f8815f01f201f443b818100e206347a441f1867e057c07c8189030203e40af81891eaa2a0c7a4418d8ffe3d3a0c4c44f0f422a841b8882514860e746098a3683030474813407d802e01f207cc0f902be01d603d809d00e903e6080815f067e3d5416c811d0a1a3c7407c8f4303021ca420187590b3103e6080815f067e04747aa850d05b218342ea801501f2000c0388209063a3d3a0c0c11d0c1a2a240c080c503123882062ca7d018906263068f431f8627a481e4181a01e388c11b89e7207d03e600a839300061754110837308ce031446a869303e20e7407c415f802e3d1a080cf490f520b62062c3a513322104309893c813b0f84467816102bd01f616c83fd1e8d01d6007816107c20ff41d283a3152a0b6c05988bd048a13f4080402987fe090a011c3b1161213340784017802e012c1a480170052012c05e85c10752008c1fb8097153a19d42a3807d025e05442378075007216ec40284bf214e02744e5829b018a3d0c1e58ec0818b3b5c86f8fb2813b3bcc7e183cb201902663948f4307963c7203ac43b1dea3cbc807812d042a01d448282290b2e03143fa90a480fb005c014804b017a008c1e0807c8053005c02580bd116e00a202ac4e9031a1a8c2a9809c8053008c00b804b0cea092c1d48a6500aa00a4093812f00ba10548028fb91dd20f14237405d914a148c28f811080ab012c00b80bd0752017404c902c8047005c025818907ee0f94237843b017a07b485c88b71e863d5401c85bb100a432425f8f532166429c4e582ab07560a6c02a8181004610220c4c017009602f485c8f49076a0b620c1c527091104be18782a115e2129a04cc0bd069e113412a405d878207b40d3805c810b144c3bc404b802e012c3c782651e91012e3c7804a80fb12ec39440718966)) (q (ReplayFast.packedGroup 6 0x183c842419d8b52114422940999ff63ec404c8ffc803b00740ee419ba12e181c8494199a0ea181c83c4191a18608ca0c4ce4b1bae393472788a31c81061613f84c5009100fe0e483f3001600fa0c1c4130efd060610a888282ff067c0a8c17502e609d40f18984829707bc18480768237083c5b14111918a082204ac5cb012903d6022818881e319b40dd408d813a0232037c06f05a5038e0c28f4881af16a424840a5917218ba04bc0b90c5902263df8f468103002c256407d835a008a027c04f0045012e025802280e30224011406387be052c45e40498c7a44dc163403d886622140ff83a700c618d42b283330e5d008e0148023007a01c405e844d00921ca2038c007009200f401180bd078237b2037c0d701ea1522024c023007a012405e8007078237ba024c03d0046012415989cb09a20acc06880bd05c60bec1a789870c4e224a024c023007a0f9401e804500e2025c024802302a211bc09680bd00de0ee404084bf01ae04c428380071f5601f421e860d22b229cc17586eb014a118c5384081825a01140038fab00fa10f42898a69114229aa03ec3c11c8d01be05e83050622095c10c81db03e601ba038c03d00460e34011803d0d62008c01e80bd008a01c400383c10332395a038c03d0046290417588a50a0e02f4038807d0e3a1e74003888700060f041a5832680fb03ec2004071808a00240bf4047808e10841d387cf08f60f0a037c0bd0c4e0a9a024c03d004601f402483f7007a11bc306807100de01147e885130be501be024803d004601c433a806f01060acc19186c880df0fdc23780bd008a10fc3068007010201bc17580d105660f0471e4081817a0114844844d1c7d01f633a80bd061e020c150839b15e20abc03e8183021901f619c80770d2621ea038c023069200f2024c023007a012405e8045000e0f0471c4049817a0114004800707820ed46e9403d80e200f403e8ecb00460124038803d010101f603e80230496038c769844d1d7a3b24263870881c7008c024808180fa02040718209029902060118049033900f6038807d001200f400683a90046116489e8002807b01c400487dd007a02041d48459018a3992040c3bd036d01f620c872900fa0124011407d80fa02040038e471532396a040c00700120ea422c8dde80fb001c01e8023062611bc07884b302d607c201ec03d004501c60388f791566008c471800d023611bc7bb850f0bea3b1a038c07100460124040841880e3005401180490baa001c004807d02360204038846f039620cc20b407187fa372201ec03d040a01c2040c0150baa02041f0864707fa0b5a05ac58502a501c63398d3506221ea417a83f913ee0644136403d9a6a0c4414382f48047008c01e801680df144c354403d80461e3c01e8a55077a3b2201ec02300e200f403780b507ee038c104820d12c902d601e854080df00f40048e6d077a3daa01ec03d0f1e008a01ec071022202d4011803d01c600340c2832308de3c947c78f8700de04b430582f108863e2426f90a31f1a083c225403d80e202d40c2803d1f19044608880b500e2008c0cd818112ca3e120cdc0e3033608c4104822c8463066c0718209043608760b18f24833708740c28231033622b42374231830a08b610d8964843b08740a6819d05ce0f344da421d81c600240ce8781043a3aaa01ec5d30079044603880e3016a008c0888a9b033a08263c0821c83fb18343c6419d841225947c641119536053205ac071004602d4132800d031600241d487dd08b203ec0db8e671cf211140c640b5833a02d403880230eda00243ee83a908b206dc088841101c607f411681631d5e3ac47598717137908b60048e6483fb0ea422c818c836f18143058eb8833b008c1d48459029902d603880b5001a02fc001419b83fa209c2e982ad001a066c0db819c823b10f428440b5823a02d210ec43303990836306820c839b07fc0e6420d8c0a419a08ec665023906561b587950ef105fe22c8eba823b1b3c14f40b5816a1d242ee84270a0214d4116831515c21ccc34040fb84ca07a2078c007001205fc6ea83d91b95026630280c480e710f443840718046001c16c80711bfe0ef44c08416804700a40118ec7004601cc0ca80f101323ddc7c1800d0d2d03c6078802300e63de41aa8f7681e306540118f82819b12dc60940998046238a039c02308b21efc011c09900e60654011807b13c9008e01182311e01008e1f185d507be2344011849b09c61a843bd409980e60114066807b155e01cc04c80cd00e601ec00383551c6503361fe88eb13b502660ca8073013201ec066409987fa0afa011c0150baa01141ef80230132136a039c0f1023a065403980070012083407d860f1bc212cc72c420d9c8a12cc10641cb8c161834724411d81e2001c039860501f637e2078c3fd01e203ac16c40f1832a17540e588e10baa047407883fd043903c621080f121e61a243e741cb8baa238400380150baa04ec0e5820f086e03846fe422b884217720cac22b1ed208ac0ca4231802a175409d81cb0936083c21b80e11e0508ae014822b04622a6c7c04231953606e42ea8431000205840e5821107ba271a115c22b1d6e3d1a115ceb70782238a054c5cf0ddd013e02585d30d8a0222025c089008a013c0f6804b005202ec00387bf1bee24b425280a880971e3c02540a98112) (q (ReplayFast.packedGroup 6 0x1ae476789d31e55086e0ae821703c606fc20882370192086c10e8f91008307244b183f300560b8416f860308fe010210ec1b7037d086e10b81e3037e104402c89971f42299c7d541c188361f54127415d846e04540df821703c61044064815d007d01460e080511eee009c11380d51ef9014602881c10436047c3c6821c8437009c10d80d504632a14795421b8c12058c10d405180a2009c7bb82270de63df2113c0271ed21824105c68b1e4501460e0802700a2082c06a8f888417009c7b58611041501460e0802700a2089c11880d583f2028c06180d5140e25e2118c60d0d163caa113c6090d16086e2e28e65219203fa028c0271eda01443798f7080a3009c0e089a31ede39b42098051087619540f184e709e2249a0e0c1c1004e04b2103c20b1ed507060fc8115004e081c13781f90382082e3c6868b1e490706304868b215e201c32b81c0840f3dac0e5cf691cda04ce3068132838303fc6e440519ed63da473680511edd06ee41c8dfc812b011404a857a836f2a9410b419b882206fa0ccc4a906a1060e05d853110ba1282096c4f103bd010e02283a5074e04fc23a8afd086a20540214095812a0f7c45e412992ae025e1c7897b0b45009e013809706221af2092c1291cf104561118e76813300146fb4097804e0c444018097022a0bd41af822d112a2b5204bc0270ce6200c18881bb0132025c3a28a8f0e21025e01380971a6902661b382f4812f0c44339880307f20bd40dd81cb11ea1ada047c30705624642046d0b91d9101a60cf882880a3104c1cc403f848637ea013c179004e19a414485c901460a24334803f15aa05dc2f7806a807f0144144866915aa00fc0bb4051851219a4051888904ae05dc0fa806b00ee070418187510dc100fe2d182e500d500ae01f8248804f047c01380691112095c40180770606077c0f186a700a2049408d836514be28f41c8820f005608bc0df80b30492252c046822f0d4e023c31481b7064208c404b812d0f1613143d140978c160262047cf9710761f948a0819f02ea09d40479083210e2614844408f818a3cb2046c66f030501a6353802700d20924046802b012e01440348889011d025e1f0809f119e22f42b08a76811f00ac047817909b2025c337822704160c0c1af81838d82098c1364097812e066c0c1876515163dda04bc19b1ef2025c2e2418382c63cb204bcf8511e23b2a046c2571112200c03b830303c101a612b8803072200ac028808d011e01a400590b9012220b41ad81e080a322241878097100627840ef836511ea27bc03b4027804e014208dc80303ba07840f786cc804f1a9c01387690dbd009e01386a7036e18141114027804e08bc353817902360dfc51e8a5f0b46098c36086de8237083c10b88f5122205d2013c22f042e07bc40181e1060601dc140817505ca0d5c0df841f004e1a9c36f40278d82264401385a90b5d014608d86a70056023c0cc81770436081c142803903120142034c06908a9014611c805103050666015808f040e07d401c81890332086c11cc005048a39c20ccc02b011e081c0fa80390312060c0b5805180a237e20c1cf371c22383c0678dcc82371a9c08d802b037e104410b81e30486393472580c91c9d046e13c81830d4e00ac12a907120f60664751823921fe078c3b288310fde44ac08d41838d4e00ac0c1827c847341c483d907d1d46228c8404189861e09fa0c1c02b02f206240b9895704721fbc1218e411bae392c72781831c1909fe05c810c831300ac0c4427d831205da13cc02b0d4e086c8578807048639046eb80ff1c9506260f18243031109be6fb8269800a39ba091c1230745098e525836c838316c427d873115ed02ce007816107c2027446788bd139a13f40e080b284bb144479b4257850227ba0e3c281038e05d212ac5cd15120f7c4868923117a29244ba899c848b01447334131826239c2111c0051bfd081e8bd8536826300146fc408f949204fc1d34039941e285c1d3402b8cea0ad41a4802b14ba09d4480808f008a00e433a80bd0b7a12a412a402b805604c401cc675017a00e42de41318cea02f40ca8f3680570d240154129800a3802015c675017a16f40158039914a00d451c402b920200ac04780391f523e2c3078e791f46104c48f4039811e297413a802b00723e3c73e8fa7082604a450a83cd097e0e8c4778130811f2974480867503f2172431b87630df203042f585e0807319d405e85bd09520d447c4851308761f7c01c84bf100a04c485988ef15b5020e03b820710fd00ae33a802b061e200c4ea8083111608b41af8076805702f452e82850502023c0fb875d0006454c015824500ee0dbc18182231115023e2af808e84ab3dfc7bb8f7d146a0d4c52c424f874e0e941f8851e826b072409a854e849307242a7896307e6230c46e894b1361091e05d862684870014739423f943e08fa120c23b07e908fe33284b712360e9402c813f08ea2bf421a858f108616c434a84dd0da60fd211ec5510f0508ee2d484f30a7a210a11bc421037d08ce47b88fb081508c6302860b1fb5066e238819a845b07bc4d7817284331be432f85e10b6616b4511420d8722052e0f0814b03b908260f7807683e713144db41f18d4a1c320edc60d11f902c619880b0839719ac185873b0377194c3894185854606120d6c517101a1fca0ccc1990c12) (ReplayFast.packedGroup 6 0x4e40b5807d83661e140ba807d05aa08843fe4139900207e40ee81df150e04e443781b102e20a2c10c413983f2188c51140a5814a060405580310306101c0b581b3001a26b43c2818b00fa04e40ab83168307047c01840a5830202ac52082c5060600c40528763080d0606005803082fb0b2c152417b824e147c4614031816205ec055860b0c0a00a40c680311f4d05ee05581318c1a182c7c740b180e2008c11286db009502ae05880ab0262008a055c0b1028e06c43b180b1015600340b5c6051bfd02ae058816b0155051e400814682d7200410b814906620eca0a4c00315361f0c13281b1120e0a7c05f4133836604cc3c2817504420b5448440b181560524058845e8293002c01d40b181560454058412980c6057a08ac7dd05fa256a058c0ab0e92047c0948e12815702ac0588114828f04d41d940b1815602c4099814703621d8c0b54147815602c40998801026a051c390816a828f200409fc21f131201da09ac2ff10a904ce3c286a700f902c605581331002088409c81dd03f202c40b58909068e27ba099c0ab022b002c08f81148157040430680ab02623d6a055c02900c61834011811500520b3c055413180e208941a4804a825300246e741158c0a10ba085c94b06f504160058101805a00a207bc0eb013203d6016865a81af075c4588172814738a40028e9080db177429a8501062a032c036831f01ed018e0318167009d018e7ab8061814e018403187bb0cfa028a031c0a700c601ec495406380c2029c2e8816702c21f1c01984d500c619f406b40638ba21f1c022806281af1cb40b383630cb2035c1e480071c52118471740d7800e38b202fc1ff08660b9c0e6847d00bd029e05380b31eb5033e080916a81671ea43de40a78f1e3d62051c03d0f79027e03d807f800e3892030c16700963d92018c6430dfa10a432089ab0aba018401880a700fd02760758e028133002c014408b81163b1a046c08d1bf10256286825c812300b40af406b805a002c0af405184ea066201cc00b05b100760c68f5480171a9c08f800b00a2025404e800b00a2025404f8051012a002c00e802782c2041200ec095001601443dd80a30f223e7c70181811da5002e00e809500a205740f1800b037e104420d81311f3e265c7d2401d8dbe002e04a8051004e002c7b88f7d01f606147c9400b80160254028815d03ea02cc4448077147a23040f181350cc6009c11781bf003a026401c86c108221b5428f8091138a033c10989971f4201ac79d40cf932e3dba035d0f11026144417884cf0ff1002e04a805102f217c40358f7d1f3637fc138800b1d9d01ae04a805100d617c40df82170822078c06780050305033e4cb8dfc80d7025402885f102f201aa051caa101ea1544067409f9562058404f401d842e07d40f781bf083602cc46083310e1a203c051400b842e07d40f781bf083e106c33184e3003a01ac2a880b301ae01dc005851e813f08441ff8998813b027c467809d05b5041643c890d0d0a289a070cf01132e3c0a067c21703ea06fc20d819d041a0ffc28f828b14961a7200ec663037e106c1d7801d051609da048c52b028e0c24085400b80161ae40a48391012101ae0df841b0aa2035c10b81f503de08bc03583f505160e9446080770d2228f436040a387fe093a04cc0b30cce246c25b8059038215442918695108613444574095823e009c10386a7012900963078024812b009c04a807b027e045404c804500a2001401f80cf1c0a245c36f40998c121a2c732409580a202547be8a5704623e4a04ac051014603847378095013103860518105027e014404a8129007d028e304813f041604fc0998e7501c2028a082c13f00a2199c0828627123612dc05d8411074a11d421a8afd0ace210c34d86950b2609d4355916b02f63cd40d68f8282f7295c028413f8d4e009c7b980510cc6189401381cb1ee101ae331817700d6168a098c54f0392258c46e83f312d604c209bc627123612dc49680bb085a09041d2406b8dae01aa098c6910c050416333891b096e049c09f83a511ba041411f823d10861b4c26e401d803a07bc4738172803b0074058c1f50161007600e817682531b7c028894f0cc604dc2e5827b0da60fac2e1823d051a0e9c43483ff097e162432e829b0e7a08243a040e18c1244fc0be90b30fce214c14d90a50876195425f80e10c9605ec2cd40b3838a2532051c6090d163a0204ac8890392258c46188dd07e61a442f1860280a31a9c02880a3008a06fc10b80b3046e104442b81e3012a04544cb81ba81471a9c051412583ee06ac3ae83db02ee1ddc4bd809512ad028e0928051004e01ec0bc80a302290496028802700f604c40288125004e01ec304868b0d590496028802700f61882051c1f900f6011412a80a3025205ca028c6a7024a086c028822702ba078c3088125037e010420889971ef5089e092826e8437047c7be4125824a01420aec88903ba077c50088fe824b06fc10b82370822078c0ae8fa3024a01044cb8f9c82bb08dc013815d04363dc40c2c1851e55086e0ae8237037e085c0f18411043601041138185132e3ca2113c2370082009c10e8f6e843706fc208821703c603243838183043609ec36f421b932e00146fe41839cf609ec4cb8e7482bb06fc20f8237045e009c0ae821b1f263dc40c181c11e7a16a4291840f086e)))) (q (q (ReplayFast.packedGroup 6 0x286421580ef0245010e09183a70ab2247201dc4c5039900ae00e8f63008602f4142885900563d7c01d80571ec2014445b8f6680af01dc0228f59008e020c10080c11eb637cc319843b07a610440fb403b803a3d8c0228f59017a0ac4047806f1ece12fc028836b1ec2011c7ad402b808619b405e85bd10b2172c01d802b056237cc068835d0d8e093406540438cda138c00e8f631eae01147ac8f5f025e055489b87e500ae0a4c16e80431be60f4c1d58a9f08863d6c76180d9008e3d9c0a88f6080870b7402187631ec1010e50381e3003a3d8c0228f590396436c336827500863d9c1328f5b041227040408e6a80af00747b18f57008a3d640e590db025e43243368275070e0ce419b809700ae3d840218f6704ca3d6c10480ff095639aa02bc01d070e035404b404389020d443f984a90aaa16f201dc28500ee070c3f6402f808a26544bf810f09621372010c04f1ead0076532801d0dca199c25b8595008a00ec07d802112661f2c42183a70176156c031823b02be016408f8551005e23bc34a85f90eb9008648d803b0042299400e86e50cce12dc02280570086169c2d5893300c6057c08f8551086a099c3ae405789e624ca021c021008a137201dc045096e05e401788dd0016057c01086c8805f008433380450bae1722010c24714ce12dc532801d0dca03c449789330cce01140178021097e134440f803b15e61a5434d86ab0d5e09d448d8411071625042b480430fb2015c0af846f051e2c14031837d065e053c0ec80e7041e022400e8667096e0b043fa87fb100e44ac28b85df03c9015e532801d096e01140058f5b041a41140d68fee8087011400e86e501e224cc497802109a2246c23a83f50822199c25b802f103e00ec34d8af3079a29942ca80cd00860a3c0058f5b027e05047ac4043866e0cbc3cf403b9236159c4a04021805e007437280f1096e29943338595008a1f2c42183a7072a45ec010813707aa033401d8731066a07ea01dcaf30d361ebc02b86a7160a016a017c01d0dca299433384b7074e047c017803b15e61a6c582863080771cac49a401d8c4e007401d8667096e165402280bd074a246c021804f00b311d4241884f07ea1b2c4b985d301a622bc34a4043896e0e9405d8043007616c411d4043807607a200ec01d1ece00ee00e859500b203b448d8043019a00ec7ad40cd804625cc0d9884f021500ee00e80ed008600ec02280cd1eb1010e25b83a507da0fc45228595008a033c26e80430b16161c16840cd896e0e941e6891b0822050202cc0cd00b103b607e86a70421039e073829113ba03b44ef421194ca04a6022812881fb011411f401d803a0114035401d808a3e0c52b8f8f019a0072010c0bb11de008200ec00b0039010e25b8059143e010a067c3a507e20fb407e80ce841b0e941e6819c805f11dc017420b9e12265c785404787a2011a0a2d17b0a59043e05d8527028a043a104c4bb1d8500c6018874e840f00c41764203806210720ffc0310775068601881a083fb00c41f441f7806226ca0efc0311025056e018815a83bb00c487541d38062444a0e6c031105505060188140839700c487841c9806242ba0e2c03122b10706018861a837b00c430e40258a1a239401240c5806203120b1c03102c506ee0188702821b00c48744107806220c2061c0c30081014633a8a5d00a216f205ac10d016a041a0d7c0630357005c801419d806222320ccc0311205063601891408317080c319408185be0b740404183806244fa0aac031107504be01885c481bf0a0c0aa40db8062036c764843b063a217c89b896881b7036c76880e502aa00a40668a5481b7036c014805d01be10e476240df80763b5206dc03b1daa00c402e883b0fca002c7618717025e037c17889291d9a141c4de861901b5037e06f8f00825f06d40a840df806206f206dc0c90822103202ec0df0ed200ec022805d01b6061478640db80ba0fdc06f818301b611bc3bf84111185036e06f818301b63b0c0058a650cea04ba0c2c675017a065202ecec90306037c46e84b100b9036e06d8022830706140c18ec2830b037c33a91728307002c01480071bd9037e76981831d86002c01480df03463b3206fc03103063b0c54b806f0996037c26882d303063b0c00580bd0cea2454532829913fe16f43948499096a263c5368a1c830702f401d8023072e3b4c2e982b304e505560058ec30cce00ec02286270002120c09f84b712360e9423a83f50b62292c11d8237047904fe0058ec3109e1e1209ac11f004504c60da876281fb246c0e0842509a2210a01dc03b008a3b1a01dc78f04ca3b22018c60d006204c40c2803b0306401435380fc807700ec05881f90d4e20040c28031140e04fc09a8154827f200409f8720830b08dc01d41838062001c04c4181844207720aac0050c163ab204bc5a3012e0a4c0e989a68197006434c403b83fa27140368155019600ec05889c5028e0e1c4008031003205c60fb848f06de27441bc41558076271454d86d10061032e01d80b1138a07f40a3837f0062006411080110d4e032c08181550a8900ee22f8031000e002c0fe803b08c905ae24180708263001c01840fd800a3a3a055c1dd03be03f41ac81af02e500c605580310261029635380b0806302943538030814b02940c08df3022a060405280ab080d029605280ab00e2) (q (ReplayFast.packedGroup 6 0xbc0f18216805f00ac57491490caa187c0de84110de200bc1d3403b82ee05d40f18068806f029c012c02500ce016c1518198804b01640158481001605e404d8001035202640d180751ef5007e02c802b090215c2000c001072600940438f590056016c0128087003e2a147ad401f806e0094043801e806f00ac02d8163018600041c98025010e01640319002803f1a64015801f00b5009601280010726002c01d80371e8d00ee015805b098a067201bc0370952237402d80010726019c15181a11bed00de000839300763e042e5810d00b2016c01d8f8100ce0a8c00582510f8e00da012c00b079a0e94254803b00020e4c0128aab011100961d284a9007600041c98f7700560e94254803b074610440008393020a00947c1403b80b600ec015408780561204000816a80cf026c000806707260164048808703a9024600080670726021c050802b00b22374254809101364114808905d005a08d483140918056016c0b187a900ce00041c9808700b20482033c06700b23dba043c05b0056028400580590002019c82483930121019e015848100b2021c03380710106026c8304067810e019c015805b00b202460b19044810f019c01584810122081408f8071010d02460338059012e024404a4087810e3d6a048c09700b2019c825809f012e024204fc21d1eb5026e02d81630055025e0158481012d02460338087805616d437b406780b600ac0b1802b0902002c0b2805900ce079c00580590452019e005805900ce021c80887a90a81021e005802900b2135404840678016019c014805907fa276a033c00b00b20752015c0590056019c04d80450016057c2a087a90056002c04d804502be00ac016809b017611bc033804500b23da4043857c80cf00ac018805a809f00040c7402b80b2026c033809f0056013c0548059009e047c09980831f4a380c18e83d3153e44dc3d983ab1f1a3b4c21b81028153000424180831f3d00ae054809b00ce027c2aa8f43015a3d9c02d802b01663d6a015c6a71eca1a6417e802b1ec205dc0ba896303c6067c4148f5e81670bc4289843b0b760714063850a815b09943c78f5a815301647ab80a180b2013c0998059014a188204fc0451eb23d1c0418f80813701647b6809b013e016c02c80bf01ca0a8c2a681ff037613b47ca85f11f2d026e04d8f5c813f026c0058f5c813701c47cb80838002020a04bc07100b202fc3f081b100d50256031900080ff066c1db8e9280b7016c792878f00fd024652781fe80ff01fc0058f1f0d4e04cc356408f83ea05b203fc02900b2016c0038f2300f637ba035c21703ea1f1202dcf2d046e01fc03580450002057c02d8f1f0107174c048407f80b601fc54d8f1e80ff016c035807f0002020c04780911f91023e02d806b00fe000404780919002085c0fa80a0811f3f2c3e381bf042e044c7b1408380b601ac03f85d30b9602060df8fc9036e3f1a03fc0711f6501ae02d806780b2018a02dc00b0f52283202cc07f00b2016c04085b51e49016e02d87690f52019c02c80091d01016e02c8f2900fe019c0b380bd00b6081402f806b0105016e033805b034601fc02c808f09520e941e68091010216d40794091811e12a41d283cd00ce016c0d187a9039e07aa047c06700b601fc016805901221ea40478082812301fc033805b005a016405c808103a616d404a8fd6811f074c28880091d05020e02c8574810302e4237407f817a016479340678052002c02dc05900ce3c7a02cc059001600a403f805b017a1ea4554405980b6019c02c407f80ce016c03f800b00b101fe02d80bd00fe3e1405e805b0f1e3de203fc0bd00b600a420c84d51f2d01be059802880d716d4071405b80b601ac037800b0b6a3e343d4814d005101be03580671ec901ae0b1806b00ce23b47ac406b82c6002c2da88ed02be1efc3d48f7680cf02f40008071100222e4130880300ee0c0c157821f02ae0bdc136405b82c6016c05c8f3e80b702e44768f3480b302f47ae405783f2060409a4051900204c411980431341012e0da85cf026220040a38a6f046617f201ac03515361a9c03e86de806b085c11b8801046600d4021c5cf036a17f41bb8a6f076500d6353807d006a1db436f4035806a06fc11780e90d4e01f40338033008616a41fa88bc808720d44a84033837e08bc07482370d4e01f44008265003a08cc019804b0d4e110c134804280971a9c021800504d207f473a4043842e078c0df8411046e37fc4cb81df1ca61c5c72a40338b9e02a40da85fd14ce29bc056402f8952074a010c01114a202d40a985a70255005e00b80330626047c025822b005e3d6c02181b900423d62021c0330626047c025822b005e008404f90448067047c014402f823e0402010c11f0752024400b8313023e012c7b240178cfa0c4c08f804b00ae005c04d84b9005e01441ff814508d5005e189811f002e00b40108313023e012c017866b002e00b47b181dd05d6010c21987bc805f0c4c08f804b0456011400e8671132a14cc4bf85c9095201640198645005e1ad4035801716061c2c7b182eb0e2a0bbc03f4033820a08247ad402f803a047c18980330ce217244ca84b1143625fc05d80450096191401784dd01ba042415e8301061a16ac095843305ce064419585e90bda0ba40c5404b9536012a02cc04500af01ac7ac40518b66) (ReplayFast.packedGroup 6 0x34007c04f1d990036022800700c2003446180930822076c02d400d808a001c030801d0002002c700872903960ae486d8def1bf2014c0c28df48013001c022800911c61ea425d8df880130074000802d007a0114004800d1ef63df4461809309d2104408c8f76801b00b40048215088600347cd80551e51003610a801d1186024c20884bb1f163e2406481690319002610a80451f423e0c797812704be024c221892d00f23e3c7d5881b0406224455140058002002c014802d0bb2001402280090066000c0068f831daa110c10a8111009a3e9a006c009000a00040058029006600040d181ff14b6017476282a31d7900260028001001600a400381a30bb20b6407a801d00be38046ff8717137e09644de40058002002c0148007034600141d480590086007c52d80f4800b00040058029000e001447180f508322a6420b80c51bdd0016000800b005200b401980051d8e3b547658ebd1532131409780491d910016000800b0052068c01680051f323e0c0f98f2e800b000400583830051000e000800b05b200a4019800914aa39d410a81a303190006001800f0036004400b8015001a047c3538023004207d4012837f0002001454d86de804b008c017800e8047006c0078017001a1a9c175802303ae009c01b8024804f06c445c817504ea041c3eb82530c410096008800f002e006c00686a7023e00540018147000b001413740238046003c00d880102ee281c197807706060a4a011c00f002e0034008801b1002213c011802700ee0c240b8801d0049009e34f801a804b005c007800d002a09bc01f81630d59008e007801b109e00ba010c0170036003c0b9818703b10046008800e800b008400287011ce2021473340218392201c01082231bc604746fc40219b9a37546f080731b8d006e007802300a204a4038400f801e006c7ae400f801e058c78f400f9eb2005c007802112561982010c03b1eb1006e00d80451eb1006e00d801d1ec5006e0018f5b00360084012846f010a012c7b340258cea19e418782a100560a640018f5b08760ce40c4850710b5008602281af0037006c3388f670d4e19b433a80031eb619e4096811f03c6415c4518e948037000c02b8f5a8007000c00d802104ca3d9c013806300820e344528a410a0e0bac00e803300490106001801b0042011402081ae804b0094761404180c600840ae81e30006006c1328f67004e00740df80411ec5018e03386a700ce008401483b500c5019e001801b0d3100967b1812f12521e747e4871d1fe1008600180248003000401040618002022a02dc0010119016600090c280af00040ca405180020562027c0010741012e00088b6808700042ce40358002096a019c0012171009e0018047004b3d7400dc0b100ae02c402880250162029403e88010036009c0088265046602bc07c80df0e5a3b440aa9149006600d47858e610bb63c3438b81bd0cfe070201ac0351bd60014731403582aa1f8c0e587eb01b63794771865507a605fc2f240339e123c5406d8ee0804f00cc058401b8162029403e803e802300040f64003803600042408071014a01f410b81f50006004401a806b06fe008406b81970dbd0046000848100e207b44008011027208cc10b804303c606fc20880250416009c3b68ed1018a3b740648ed8804f00042408071002204e40f68025037e10444008233042e010c0f18027041500462408071004a1f0c54d80110ed601b401a8ec7004f031476d4011890201c40a381b100962a6c052807d10021f0c2e3829f006a015c00880ab020e078c3eb81bf02ea052420882750326038456981e080230dfc00882210206151422480b6804b000475b401b80de00ec0138025003641140b1804e8037000445b8f67003608dc7b1821703c606fc020c41101923d82012c001042e07bc0fa8237037e010402c81c7023601dc06b8a3d04b6215c012811703a101660138f5680370004013801b1ead00ee00086a7095e1a62013c481007608dc02c8161121a289c013817c80b301647ac403b8076047c000819b00b200ec10b86a703c6016c257807f014600144cb8e2a80b7085c0f1904d132e413a02cc0010076031402c90b90492013a02cc33b0075013e11b8080807700a41258062806f023c0a5402f876602c2015c00115dd0096000826a803f0004257401780060006017801700b200dc00084d5003e049401780250d31007e012802f00ce01640308028800300bc0128059009e00bc012801f0002019c08f90570076069413a90db04a60bac116802b12ae05bc0ae402b803e00bc01280371ec6047c82b81a50fd605cc3ae815103c63a5482d89c100563d6a01bc02f004a00dc7b2404f80c6403201bc7bb002d00be04b80168057005c015848100b211b405f401f80561204017801f00e100be01280011ebd007e00b85d5009e06c409d80d70765005e04d801700023dea00bc017013600bc7c14017802e009404d802b090201c47ac4017813600dc02d801f1efa009404d8a9b002e3fba02dc09b005612048418205002e41dc2da8ff8806f026c7c080670396436c01d827504a60bac0ad829b0002460401b805b0e6a1bd40a1405b8cd600ac24087130d8215fc26c40378cd6098c34781f0805f00bc015848100e2020c04d8f80805f026c0128067006e06ac08f904f0396436c01d827504a6))) (q (ReplayFast.packedGroup 4 0xe00180050002002c014800f002200547b78007002637d200ac001001600a400380310022000c0028f291bde004e08a80648023003c0008f7300623cb2007c001001600a4006800f000e001479680c500263e02007c66f006a0bac4cf800d000a00040058029005a1da47d08f3b0a22072400387991e521c74007400d80060014000800b00523e4400685f10ed200047ca81cb21b63db40298f26801b000c7cb4009800600247cb801100020014004800b0052003454c80071ef629fc6fb40118002002c01480050012003428681c9100e100c1d480590021004e04e8f9e802318fc766400d800200b47d54009801a002454c80030002002c014800d000a3e442e580010306081c7658033083100360008003000a002c014800d1f223de400380eb1bf50036000800b005200240e48807000a1434201800d002229fc47140118002002c01480090396206453d85cb07be26ec00988b2801b0724403850d08063dec02c8ecc80130014000800b005200b47d0800901ee3e0a004c001001600a40168003034e3e62001c0090002002c014802d0006003400c80331186104400a8a6700210056000800b02f203e41c4804702f6148c45283848023072440380110bce076c7644011827a3e32006c00900720002004c001000a002c01480070012) (q (ReplayFast.packedGroup 1 0xc006800b005200140078f8d0002001c6fc807b1eee3dac0e590db03063e1c2e58f2500a60a8c2628f8b0da60eb2007c009000600147c387691f19) (ReplayFast.packedGroup 0 0x10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39262 : (runProg 6 (evenMask 217) (s39262,get4 s39262 0) p39262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h55 h57 h59 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39262 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3658,Z7490,(R u65 Z25 65)⟩,⟨Z1134,Z5147,Z1134,Z1134⟩,⟨(R (R Z1896 u5 5) u33 33),Z5829,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2678 u114 114),(R (R Z6761 u10 10) u74 74),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z343,Z3868,Z7781,Z343⟩,⟨Z1335,Z5308,Z1335,Z1335⟩,⟨Z2083,(R (R Z6035 u10 10) u74 74),Z2083,Z2083⟩,⟨Z2965,(R (R Z6930 u59 59) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z657,Z4927,Z657,Z657⟩,⟨Z1502,Z5519,Z1502,Z1502⟩,⟨(R u112 Z2286 112),(R Z6268 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3132,Z7122,Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5010,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z5692,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6576,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3399,(R (R (R Z7263 u10 10) u59 59) u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3710,Z7532,(R u2 Z156 2)⟩,⟨(R u85 Z1186 85),Z5194,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u98 Z1956 98),Z5859,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2758,(R Z6804 u59 59),Z2758,Z2758⟩⟩,⟨⟨Z377,Z4743,Z377,Z377⟩,⟨Z1368,Z5360,Z1368,Z1368⟩,⟨(R Z2131 u97 97),(R (R Z6104 u10 10) u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3028,Z7001,Z3028,Z3028⟩⟩,⟨⟨Z705,Z4943,Z705,Z705⟩,⟨(R u32 Z1523 32),Z5561,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2330,Z6324,Z2330,Z2330⟩,⟨Z3181,(R (R (R Z7177 u10 10) u74 74) u75 75),Z3181,Z3181⟩⟩,⟨⟨Z992,Z5033,Z992,Z992⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5727,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2467 48),Z6632,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3452,(R (R Z7282 u10 10) u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3771,Z7560,(R Z193 u66 66)⟩,⟨(R u96 Z1241 96),Z5236,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u55 Z1994 55),Z5943,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2796 55),Z6856,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z518,Z4822,Z518,Z518⟩,⟨(R Z1412 u75 75),Z5391,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2193,Z6168,Z2193,Z2193⟩,⟨Z3048,(R (R Z7039 u10 10) u74 74),Z3048,Z3048⟩⟩,⟨⟨Z748,Z4968,Z748,Z748⟩,⟨(R u96 Z1561 96),Z5583,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2347,Z6400,Z2347,Z2347⟩,⟨Z3260,(R (R Z7201 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨Z1027,Z5062,Z1027,Z1027⟩,⟨Z1810,Z5750,Z1810,Z1810⟩,⟨(R u112 Z2485 112),Z6708,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3512,(R Z7317 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3829,(R Z7703 u59 59),(R Z297 u69 69)⟩,⟨Z1290,Z5269,Z1290,Z1290⟩,⟨(R u48 Z2039 48),Z5994,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2892,Z6892,Z2892,Z2892⟩⟩,⟨⟨(R Z616 u75 75),Z4905,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1452 96),Z5414,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R (R Z6204 u10 10) u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,Z7076,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4988,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1604 96),Z5649,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z6498,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R (R Z7222 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5100,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1848 98),Z5785,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2648,Z6730,Z2648,Z2648⟩,⟨Z3613,Z7402,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3666,Z7496,(R u2 (R u1 Z41 1) 2)⟩,⟨Z1140,Z5167,Z1140,Z1140⟩,⟨(R (R Z1919 u69 69) u97 97),Z5833,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u49 Z2687 49),(R Z6773 u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z347 u69 69),Z3873,(R Z7796 u59 59),(R Z347 u69 69)⟩,⟨Z1342,Z5332,Z1342,Z1342⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6046,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2978,Z6951,Z2978,Z2978⟩⟩,⟨⟨(R Z666 u69 69),Z4931,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1506 85),Z5529,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2305,(R Z6276 u75 75),Z2305,Z2305⟩,⟨Z3150,Z7139,Z3150,Z3150⟩⟩,⟨⟨Z969,Z5015,Z969,Z969⟩,⟨(R u96 Z1649 96),Z5700,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z6584,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3430,(R (R Z7267 u10 10) u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z161,Z3739,Z7540,Z161⟩,⟨(R u32 Z1203 32),Z5198,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1960,Z5864,Z1960,Z1960⟩,⟨Z2775,Z6812,Z2775,Z2775⟩⟩,⟨⟨Z385,Z4763,Z385,Z385⟩,⟨Z1388,Z5369,Z1388,Z1388⟩,⟨Z2136,Z6128,Z2136,Z2136⟩,⟨Z3032,Z7013,Z3032,Z3032⟩⟩,⟨⟨Z721,Z4947,Z721,Z721⟩,⟨(R u32 Z1533 32),Z5565,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,Z6348,Z2335,Z2335⟩,⟨Z3190,(R (R (R Z7182 u10 10) u74 74) u75 75),Z3190,Z3190⟩⟩,⟨⟨Z1005,Z5042,Z1005,Z1005⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R Z6648 u59 59),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3460,(R (R Z7291 u10 10) u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3794,Z7582,(R u2 Z260 2)⟩,⟨(R u96 Z1247 96),Z5253,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,Z5956,Z2007,Z2007⟩,⟨(R u55 Z2807 55),Z6862,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4875,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5399,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,(R (R Z6175 u10 10) u74 74),Z2217,Z2217⟩,⟨Z3052,(R (R Z7045 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z770,Z4972,Z770,Z770⟩,⟨(R u32 Z1576 32),Z5589,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z6420,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7207 u10 10) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1031,Z5066,Z1031,Z1031⟩,⟨(R Z1815 u97 97),Z5763,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z6714 u10 10) u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3530,(R Z7327 u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z308,Z3842,(R Z7710 u59 59),Z308⟩,⟨Z1299,Z5286,Z1299,Z1299⟩,⟨(R u48 Z2048 48),Z6002,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2928 113),(R (R Z6903 u10 10) u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z622,Z4910,Z622,Z622⟩,⟨Z1463,Z5453,Z1463,Z1463⟩,⟨(R u48 Z2255 48),(R (R Z6214 u10 10) u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,Z7087,Z3108,Z3108⟩⟩,⟨⟨(R u2 Z895 2),Z4994,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u96 Z1608 96),Z5659,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),Z6508,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,(R (R Z7239 u10 10) u74 74),Z3335,Z3335⟩⟩,⟨⟨(R Z1119 u21 21),Z5122,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1854,Z5801,Z1854,Z1854⟩,⟨Z2660,Z6737,Z2660,Z2660⟩,⟨Z3617,Z7406,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3675,Z7513,(R u65 Z126 65)⟩,⟨(R u55 Z1155 55),Z5183,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨Z2734,Z6792,Z2734,Z2734⟩⟩,⟨⟨(R Z352 u69 69),Z3877,(R Z7806 u59 59),(R Z352 u69 69)⟩,⟨Z1355,Z5337,Z1355,Z1355⟩,⟨Z2113,Z6072,Z2113,Z2113⟩,⟨Z2988,Z6965,Z2988,Z2988⟩⟩,⟨⟨Z671,Z4935,Z671,Z671⟩,⟨(R u85 Z1510 85),Z5541,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2314,(R (R Z6288 u59 59) u75 75),Z2314,Z2314⟩,⟨(R Z3156 u117 117),(R Z7150 u59 59),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z980,Z5019,Z980,Z980⟩,⟨(R u96 Z1653 96),Z5706,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z6598,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,(R (R Z7272 u10 10) u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z177,Z3760,Z7546,Z177⟩,⟨(R u32 Z1218 32),Z5217,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 Z1968 98),Z5868,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6830,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z401,Z4774,Z401,Z401⟩,⟨Z1399,Z5374,Z1399,Z1399⟩,⟨(R u98 Z2164 98),Z6144,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3037,Z7017,Z3037,Z3037⟩⟩,⟨⟨Z737,Z4951,Z737,Z737⟩,⟨(R u96 Z1547 96),Z5573,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,Z6368,Z2339,Z2339⟩,⟨Z3208,(R (R Z7188 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨Z1017,Z5053,Z1017,Z1017⟩,⟨Z1796,Z5742,Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R Z6668 u59 59),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3498,(R Z7306 u75 75),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3816,Z7607,(R u2 Z265 2)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5260,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2018,(R (R Z5964 u10 10) u74 74),Z2018,Z2018⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6869,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R Z586 u10 10),Z4880,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1431 32),Z5406,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,(R (R Z6180 u10 10) u74 74),Z2227,Z2227⟩,⟨Z3078,(R (R Z7050 u10 10) u74 74),Z3078,Z3078⟩⟩,⟨⟨Z774,Z4976,Z774,Z774⟩,⟨(R u32 Z1580 32),Z5603,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z6430,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7212 u10 10) u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1039,Z5070,Z1039,Z1039⟩,⟨Z1826,Z5767,Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6720,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3555,(R Z7369 u75 75),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3859,Z7769,(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1305 u81 81),Z5290,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2064 112),Z6018,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),(R (R Z6909 u10 10) u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4916,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1485,Z5498,Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R (R Z6230 u10 10) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,Z7092,Z3115,Z3115⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4999,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1632 32),Z5671,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),Z6516,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3384,(R (R Z7243 u10 10) u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u85 Z1124 85),Z5138,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z1859 98),Z5815,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2664,(R (R Z6750 u10 10) u74 74),Z2664,Z2664⟩,⟨Z3642,Z7418,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3703,Z7517,Z141⟩,⟨(R u85 Z1175 85),Z5188,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1950 u34 34),Z5853,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2754,Z6798,Z2754,Z2754⟩⟩,⟨⟨Z360,Z3881,Z7826,Z360⟩,⟨(R Z1359 u74 74),Z5350,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2121,(R Z6096 u59 59),Z2121,Z2121⟩,⟨(R Z2996 u114 114),Z6984,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z693 u10 10),Z4939,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1519,Z5549,Z1519,Z1519⟩,⟨Z2326,Z6300,Z2326,Z2326⟩,⟨Z3175,(R Z7172 u59 59),Z3175,Z3175⟩⟩,⟨⟨(R Z985 u81 81),Z5029,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1657 96),Z5714,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z6612,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3445,(R (R Z7277 u10 10) u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3764,Z7552,(R Z188 u66 66)⟩,⟨(R u96 Z1232 96),Z5230,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u55 Z1983 55),Z5872,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u55 Z2789 55),Z6848,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R u65 Z449 65),Z4779,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,Z5379,Z1408,Z1408⟩,⟨(R u98 Z2176 98),Z6158,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3044,Z7030,Z3044,Z3044⟩⟩,⟨⟨Z741,Z4960,Z741,Z741⟩,⟨(R u96 Z1557 96),Z5578,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,Z6384,Z2343,Z2343⟩,⟨Z3249,(R (R Z7195 u10 10) u74 74),Z3249,Z3249⟩⟩,⟨⟨Z1022,Z5058,Z1022,Z1022⟩,⟨Z1800,Z5746,Z1800,Z1800⟩,⟨(R u112 Z2481 112),(R Z6684 u59 59),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3505,(R Z7312 u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z293,Z3824,Z7626,Z293⟩,⟨Z1283,Z5264,Z1283,Z1283⟩,⟨(R Z2026 u119 119),Z5978,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2887 u119 119),Z6877,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z611,Z4901,Z611,Z611⟩,⟨(R u96 Z1445 96),Z5410,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u75 75),(R (R Z6192 u10 10) u74 74),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3086,(R Z7063 u75 75),Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4981,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1600 96),Z5643,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),(R Z6442 u59 59),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R (R Z7218 u10 10) u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5078,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1844 u34 34),Z5777,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2628,Z6725,Z2628,Z2628⟩,⟨Z3564,(R (R Z7381 u59 59) u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z332,Z3863,Z7775,Z332⟩,⟨Z1316,Z5303,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z6026,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,(R (R Z6914 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z650,Z4923,Z650,Z650⟩,⟨(R u85 Z1497 85),Z5508,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2279 112),(R Z6252 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3125,(R Z7105 u59 59),Z3125,Z3125⟩⟩,⟨⟨Z936,Z5004,Z936,Z936⟩,⟨(R u32 Z1640 32),Z5683,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),Z6530,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3393,(R (R Z7258 u10 10) u74 74),Z3393,Z3393⟩⟩,⟨⟨(R u85 Z1128 85),Z5143,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1873,Z5825,Z1873,Z1873⟩,⟨Z2674,(R (R Z6756 u10 10) u74 74),Z2674,Z2674⟩,⟨Z3649,(R Z7459 u59 59),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3660,Z7492,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1137,Z5152,Z1137,Z1137⟩,⟨(R (R Z1897 u5 5) u33 33),Z5830,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2680 u114 114),(R (R (R Z6762 u10 10) u59 59) u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z344,Z3869,(R Z7789 u59 59),Z344⟩,⟨Z1337,Z5309,Z1337,Z1337⟩,⟨Z2084,(R (R Z6036 u10 10) u74 74),Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6931 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z660,Z4928,Z660,Z660⟩,⟨(R u85 Z1503 85),Z5522,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2287 112),(R Z6270 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3138,Z7123,Z3138,Z3138⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5011,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5694,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6578,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3424,(R (R Z7264 u10 10) u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3715,Z7533,(R u2 Z157 2)⟩,⟨(R u85 Z1188 85),Z5195,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u98 Z1957 98),Z5861,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2759 u50 50),Z6805,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z378,Z4745,Z378,Z378⟩,⟨Z1374,Z5362,Z1374,Z1374⟩,⟨(R Z2133 u97 97),(R Z6108 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3029,Z7002,Z3029,Z3029⟩⟩,⟨⟨Z706,Z4944,Z706,Z706⟩,⟨(R u32 Z1530 32),Z5562,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2332,Z6328,Z2332,Z2332⟩,⟨Z3182,(R (R (R Z7179 u10 10) u74 74) u75 75),Z3182,Z3182⟩⟩,⟨⟨Z993,Z5034,Z993,Z993⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5728,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2468 48),Z6634,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3454,(R (R Z7284 u10 10) u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z247,Z3773,(R Z7566 u59 59),Z247⟩,⟨(R u96 Z1242 96),Z5242,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u55 Z1996 55),Z5950,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2797 55),Z6857,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z519,Z4848,Z519,Z519⟩,⟨Z1413,Z5393,Z1413,Z1413⟩,⟨Z2202,(R (R (R Z6170 u10 10) u74 74) u75 75),Z2202,Z2202⟩,⟨Z3049,(R (R Z7040 u10 10) u74 74),Z3049,Z3049⟩⟩,⟨⟨Z749,Z4969,Z749,Z749⟩,⟨Z1572,Z5584,Z1572,Z1572⟩,⟨Z2348,Z6408,Z2348,Z2348⟩,⟨(R Z3261 u119 119),(R (R Z7202 u10 10) u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1028,Z5063,Z1028,Z1028⟩,⟨(R Z1812 u97 97),Z5751,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2487 112),(R Z6710 u59 59),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3514,(R (R Z7318 u59 59) u75 75),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3830,Z7704,(R (R Z298 u66 66) u69 69)⟩,⟨Z1292,Z5272,Z1292,Z1292⟩,⟨(R u48 Z2044 48),Z5996,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2921 113),Z6896,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z617 u74 74),Z4907,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1456 96),Z5415,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R (R Z6206 u10 10) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3104,Z7081,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4991,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1605 96),Z5651,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),Z6500,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,(R (R Z7224 u10 10) u74 74),Z3328,Z3328⟩⟩,⟨⟨Z1095,Z5104,Z1095,Z1095⟩,⟨Z1850,Z5787,Z1850,Z1850⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6731 u10 10) u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3614,Z7403,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3668,Z7498,(R u65 Z115 65)⟩,⟨Z1141,Z5173,Z1141,Z1141⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5834,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6779,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨(R Z348 u69 69),Z3874,(R Z7801 u59 59),(R Z348 u69 69)⟩,⟨Z1348,Z5334,Z1348,Z1348⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6048,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z6952,Z2982,Z2982⟩⟩,⟨⟨(R Z668 u69 69),Z4932,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1507 85),Z5530,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2311,(R Z6282 u75 75),Z2311,Z2311⟩,⟨(R Z3152 u117 117),Z7140,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z970,Z5016,Z970,Z970⟩,⟨(R u96 Z1650 96),Z5702,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z6592,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3432,(R (R Z7269 u10 10) u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z173,Z3756,Z7541,Z173⟩,⟨(R u32 Z1209 32),Z5202,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u98 Z1962 98),Z5865,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2776,Z6813,Z2776,Z2776⟩⟩,⟨⟨Z386,Z4768,Z386,Z386⟩,⟨Z1390,Z5370,Z1390,Z1390⟩,⟨(R (R Z2158 u10 10) u34 34),Z6134,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3033,(R Z7014 u59 59),Z3033,Z3033⟩⟩,⟨⟨(R Z723 u74 74),Z4948,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1534 32),Z5569,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2336,Z6352,Z2336,Z2336⟩,⟨Z3202,(R (R (R Z7183 u10 10) u74 74) u75 75),Z3202,Z3202⟩⟩,⟨⟨Z1014,Z5044,Z1014,Z1014⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5738,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6652,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3465,(R (R (R Z7292 u10 10) u59 59) u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3800,Z7583,Z261⟩,⟨Z1254,Z5257,Z1254,Z1254⟩,⟨Z2010,Z5958,Z2010,Z2010⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6864,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4877,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5403,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,(R (R Z6176 u10 10) u74 74),Z2218,Z2218⟩,⟨(R Z3074 u59 59),(R (R Z7046 u10 10) u74 74),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R Z771 u75 75),Z4973,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1577 32),Z5594,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z6424,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7208 u10 10) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1036,Z5067,Z1036,Z1036⟩,⟨(R Z1817 u97 97),Z5764,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2603 113),(R Z6715 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3531,(R Z7331 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z309,Z3847,Z7711,Z309⟩,⟨(R Z1301 u81 81),Z5287,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2050 48),Z6004,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),(R (R Z6904 u10 10) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z628,Z4911,Z628,Z628⟩,⟨Z1466,Z5459,Z1466,Z1466⟩,⟨(R u48 Z2259 48),(R (R Z6216 u10 10) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,Z7088,Z3109,Z3109⟩⟩,⟨⟨(R u2 Z897 2),Z4995,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1624,Z5661,Z1624,Z1624⟩,⟨(R u112 Z2390 112),Z6510,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,(R (R Z7240 u10 10) u74 74),Z3337,Z3337⟩⟩,⟨⟨(R Z1120 u21 21),Z5127,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u98 Z1856 98),Z5806,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2661,Z6743,Z2661,Z2661⟩,⟨Z3618,(R Z7409 u59 59),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3677,Z7514,(R u65 Z127 65)⟩,⟨(R u55 Z1166 55),Z5184,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z1934,Z5848,Z1934,Z1934⟩,⟨Z2748,Z6793,Z2748,Z2748⟩⟩,⟨⟨Z353,Z3878,(R Z7810 u59 59),Z353⟩,⟨(R Z1356 u74 74),Z5338,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2115,Z6080,Z2115,Z2115⟩,⟨Z2991,Z6966,Z2991,Z2991⟩⟩,⟨⟨Z679,Z4936,Z679,Z679⟩,⟨Z1511,Z5543,Z1511,Z1511⟩,⟨Z2315,(R Z6290 u75 75),Z2315,Z2315⟩,⟨(R Z3157 u117 117),Z7151,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z981,Z5020,Z981,Z981⟩,⟨(R u96 Z1654 96),Z5707,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),Z6600,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3437,(R (R Z7273 u10 10) u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3761,Z7547,Z185⟩,⟨(R u32 Z1219 32),Z5224,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 Z1969 98),Z5869,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6831,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z403,Z4775,Z403,Z403⟩,⟨Z1401,Z5375,Z1401,Z1401⟩,⟨Z2165,Z6148,Z2165,Z2165⟩,⟨Z3041,Z7019,Z3041,Z3041⟩⟩,⟨⟨Z738,Z4952,Z738,Z738⟩,⟨(R u96 Z1548 96),Z5574,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,Z6372,Z2340,Z2340⟩,⟨Z3210,(R (R Z7189 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1018,Z5055,Z1018,Z1018⟩,⟨Z1797,Z5743,Z1797,Z1797⟩,⟨(R u112 Z2478 112),Z6670,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3500,(R Z7307 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z287,Z3820,(R Z7610 u59 59),Z287⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5261,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2021,(R Z5966 u75 75),Z2021,Z2021⟩,⟨Z2840,Z6871,Z2840,Z2840⟩⟩,⟨⟨(R Z588 u10 10),Z4890,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1432 32),Z5407,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,(R (R Z6182 u10 10) u74 74),Z2229,Z2229⟩,⟨Z3080,(R (R (R Z7051 u10 10) u59 59) u74 74),Z3080,Z3080⟩⟩,⟨⟨(R Z775 u75 75),Z4977,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1581 32),Z5615,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z6432,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7213 u10 10) u59 59) u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1040,Z5071,Z1040,Z1040⟩,⟨Z1828,Z5774,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6722,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3559,(R Z7372 u75 75),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3860,Z7770,(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1306 u81 81),Z5291,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2065 112),Z6020,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2937 113),(R (R Z6910 u10 10) u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z645,Z4920,Z645,Z645⟩,⟨(R Z1487 u21 21),Z5505,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2273 112),(R (R Z6232 u10 10) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3119,(R Z7093 u59 59),Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5000,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1633 32),Z5679,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),Z6524,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3385,(R (R (R Z7246 u10 10) u59 59) u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u85 Z1125 85),Z5139,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z1860 98),Z5816,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2671,(R (R Z6751 u10 10) u74 74),Z2671,Z2671⟩,⟨Z3644,(R Z7421 u59 59),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3704,(R Z7520 u59 59),(R u2 Z152 2)⟩,⟨(R u85 Z1177 85),Z5189,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u98 Z1951 98),Z5855,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2755 u50 50),Z6799,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z366,Z3885,(R Z7832 u59 59),Z366⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨Z2122,Z6098,Z2122,Z2122⟩,⟨(R Z2997 u114 114),Z6985,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z694 u10 10),Z4940,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1520 32),Z5550,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,Z6308,Z2327,Z2327⟩,⟨Z3176,(R (R (R Z7173 u10 10) u74 74) u75 75),Z3176,Z3176⟩⟩,⟨⟨(R Z986 u81 81),Z5030,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u96 Z1658 96),Z5720,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z6620,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3446,(R (R Z7278 u10 10) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3765,Z7554,(R Z189 u66 66)⟩,⟨(R u96 Z1235 96),Z5231,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u55 Z1989 55),Z5879,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2790 55),Z6851,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R u65 Z450 65),Z4780,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1409 u75 75),Z5380,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u98 Z2179 98),Z6160,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3045,(R Z7036 u59 59),Z3045,Z3045⟩⟩,⟨⟨Z742,Z4965,Z742,Z742⟩,⟨(R u96 Z1558 96),Z5580,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,Z6392,Z2344,Z2344⟩,⟨Z3250,(R (R Z7196 u10 10) u74 74),Z3250,Z3250⟩⟩,⟨⟨Z1023,Z5059,Z1023,Z1023⟩,⟨Z1801,Z5747,Z1801,Z1801⟩,⟨(R u112 Z2482 112),Z6686,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3506,(R Z7313 u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3825,(R Z7632 u59 59),(R (R Z294 u66 66) u69 69)⟩,⟨Z1284,Z5265,Z1284,Z1284⟩,⟨(R Z2027 u119 119),Z5980,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2888 u119 119),(R Z6883 u59 59),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4902,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1446 96),Z5411,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),(R (R Z6198 u10 10) u74 74),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3087,(R (R Z7066 u59 59) u75 75),Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4983,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1601 96),Z5646,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),(R Z6444 u59 59),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R (R Z7219 u10 10) u74 74),Z3320,Z3320⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5083,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u98 Z1845 98),Z5778,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2645,Z6726,Z2645,Z2645⟩,⟨Z3566,(R Z7391 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z333,Z3864,Z7777,Z333⟩,⟨(R Z1328 u10 10),Z5304,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2073 112),Z6028,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,(R (R (R Z6915 u10 10) u59 59) u74 74),Z2958,Z2958⟩⟩,⟨⟨Z651,Z4924,Z651,Z651⟩,⟨Z1499,Z5513,Z1499,Z1499⟩,⟨(R u112 Z2280 112),(R Z6258 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3126 u57 57),Z7119,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z941,Z5006,Z941,Z941⟩,⟨(R u32 Z1642 32),Z5684,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z6532,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3394,(R (R Z7259 u10 10) u74 74),Z3394,Z3394⟩⟩,⟨⟨(R u85 Z1129 85),Z5144,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1885,Z5826,Z1885,Z1885⟩,⟨(R Z2675 u114 114),(R (R Z6757 u10 10) u74 74),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3651,Z7460,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3663,Z7493,(R u2 (R u1 Z36 1) 2)⟩,⟨Z1138,Z5160,Z1138,Z1138⟩,⟨Z1899,Z5831,Z1899,Z1899⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z6763 u10 10) u74 74),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z345,Z3870,Z7790,Z345⟩,⟨Z1338,Z5312,Z1338,Z1338⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6040 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2975,Z6939,Z2975,Z2975⟩⟩,⟨⟨Z663,Z4929,Z663,Z663⟩,⟨Z1504,Z5524,Z1504,Z1504⟩,⟨Z2292,(R Z6272 u75 75),Z2292,Z2292⟩,⟨Z3141,(R Z7126 u59 59),Z3141,Z3141⟩⟩,⟨⟨Z967,Z5013,Z967,Z967⟩,⟨(R u96 Z1647 96),Z5696,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6580,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3425,(R (R Z7265 u10 10) u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z158,Z3716,Z7538,Z158⟩,⟨Z1191,Z5196,Z1191,Z1191⟩,⟨Z1958,Z5862,Z1958,Z1958⟩,⟨(R Z2760 u50 50),Z6807,(R Z2760 u50 50),(R Z2760 u50 50)⟩⟩,⟨⟨Z379,Z4751,Z379,Z379⟩,⟨Z1377,Z5363,Z1377,Z1377⟩,⟨(R Z2134 u97 97),Z6112,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3030,Z7009,Z3030,Z3030⟩⟩,⟨⟨(R Z718 u74 74),Z4945,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1531 32),Z5563,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,Z6332,Z2333,Z2333⟩,⟨Z3184,(R (R (R Z7180 u10 10) u74 74) u75 75),Z3184,Z3184⟩⟩,⟨⟨Z996,Z5035,Z996,Z996⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5730,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2471 48),Z6636,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,(R (R (R Z7285 u10 10) u59 59) u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3774,Z7579,(R u2 Z258 2)⟩,⟨(R u96 Z1244 96),Z5247,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u55 Z1997 55),Z5951,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2801 55),Z6858,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨Z522,Z4854,Z522,Z522⟩,⟨(R u32 Z1414 32),Z5394,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,(R (R (R Z6172 u10 10) u74 74) u75 75),Z2204,Z2204⟩,⟨Z3050,(R (R Z7042 u10 10) u74 74),Z3050,Z3050⟩⟩,⟨⟨Z765,Z4970,Z765,Z765⟩,⟨(R u32 Z1573 32),Z5585,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z6414,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3262 u119 119),(R (R Z7204 u10 10) u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1029,Z5064,Z1029,Z1029⟩,⟨(R Z1813 u97 97),Z5752,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6712 u59 59),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3515,(R Z7319 u75 75),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3831,Z7705,(R Z299 u66 66)⟩,⟨Z1293,Z5280,Z1293,Z1293⟩,⟨(R u48 Z2045 48),Z5998,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2924 113),(R (R (R Z6901 u10 10) u74 74) u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z618,Z4908,Z618,Z618⟩,⟨(R u96 Z1457 96),Z5416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R (R Z6208 u10 10) u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,Z7084,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4992,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1606 96),Z5652,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z6504,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,(R (R (R Z7225 u10 10) u59 59) u74 74),Z3331,Z3331⟩⟩,⟨⟨Z1114,Z5110,Z1114,Z1114⟩,⟨Z1852,Z5788,Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),Z6733,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3615,Z7404,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3670,(R Z7499 u59 59),(R u65 Z117 65)⟩,⟨Z1147,Z5178,Z1147,Z1147⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5835,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6786,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨(R Z349 u69 69),Z3875,Z7802,(R Z349 u69 69)⟩,⟨Z1351,Z5335,Z1351,Z1351⟩,⟨Z2110,Z6060,Z2110,Z2110⟩,⟨Z2984,(R Z6957 u59 59),Z2984,Z2984⟩⟩,⟨⟨(R Z669 u69 69),Z4933,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1508,Z5537,Z1508,Z1508⟩,⟨Z2312,(R Z6284 u75 75),Z2312,Z2312⟩,⟨(R Z3153 u117 117),Z7144,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z972,Z5017,Z972,Z972⟩,⟨(R u96 Z1651 96),Z5703,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z6594 u59 59),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,(R (R (R Z7270 u10 10) u59 59) u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z174,Z3758,(R Z7544 u59 59),Z174⟩,⟨(R u32 Z1215 32),Z5203,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z1963 98),Z5866,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2780,Z6815,Z2780,Z2780⟩⟩,⟨⟨Z392,Z4772,Z392,Z392⟩,⟨Z1395,Z5371,Z1395,Z1395⟩,⟨(R Z2159 u10 10),Z6136,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3034,Z7015,Z3034,Z3034⟩⟩,⟨⟨Z735,Z4949,Z735,Z735⟩,⟨(R u32 Z1535 32),Z5570,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2337,Z6359,Z2337,Z2337⟩,⟨Z3206,(R (R (R (R Z7186 u10 10) u59 59) u74 74) u75 75),Z3206,Z3206⟩⟩,⟨⟨Z1015,Z5046,Z1015,Z1015⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5739,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6656,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3488,(R Z7293 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z262,Z3810,Z7599,Z262⟩,⟨Z1255,Z5258,Z1255,Z1255⟩,⟨Z2014,Z5960,Z2014,Z2014⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6866,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4878,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5404,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,(R (R Z6178 u10 10) u74 74),Z2223,Z2223⟩,⟨(R Z3075 u59 59),(R (R Z7047 u10 10) u74 74),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R Z772 u75 75),Z4974,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1578 32),Z5596,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z6426,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7209 u10 10) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1037,Z5068,Z1037,Z1037⟩,⟨Z1818,Z5765,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6716,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3533,(R (R Z7351 u59 59) u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z310,Z3854,(R Z7716 u59 59),Z310⟩,⟨(R Z1302 u81 81),Z5288,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2058 112),Z6008,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R (R Z6906 u10 10) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z634,Z4913,Z634,Z634⟩,⟨Z1472,Z5480,Z1472,Z1472⟩,⟨(R u48 Z2260 48),(R (R Z6224 u10 10) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3113,Z7089,Z3113,Z3113⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4996,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5668,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,⟨Z3339,(R (R Z7241 u10 10) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z1121,Z5133,Z1121,Z1121⟩,⟨(R u98 Z1857 98),Z5813,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2662,(R Z6746 u59 59),Z2662,Z2662⟩,⟨Z3619,Z7410,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3699,Z7515,(R u65 Z130 65)⟩,⟨(R u55 Z1167 55),Z5185,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z1946 u34 34),Z5849,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2749,Z6795,Z2749,Z2749⟩⟩,⟨⟨Z354,Z3879,Z7811,Z354⟩,⟨(R Z1357 u74 74),Z5339,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2116,Z6084,Z2116,Z2116⟩,⟨(R Z2993 u114 114),(R Z6969 u59 59),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z680,Z4937,Z680,Z680⟩,⟨(R u85 Z1512 85),Z5547,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2316,(R Z6292 u75 75),Z2316,Z2316⟩,⟨Z3158,Z7158,Z3158,Z3158⟩⟩,⟨⟨(R Z983 u81 81),Z5021,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1655 96),Z5712,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z6604,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,(R (R Z7275 u10 10) u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z186,Z3762,(R Z7550 u59 59),Z186⟩,⟨(R u32 Z1221 32),Z5225,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1974,Z5870,Z1974,Z1974⟩,⟨(R (R Z2785 u114 114) u117 117),Z6832,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z404,Z4776,Z404,Z404⟩,⟨Z1404,Z5376,Z1404,Z1404⟩,⟨(R u98 Z2167 98),Z6150,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3042,(R Z7020 u59 59),Z3042,Z3042⟩⟩,⟨⟨Z739,Z4956,Z739,Z739⟩,⟨(R u96 Z1549 96),Z5576,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,Z6376,Z2341,Z2341⟩,⟨Z3211,(R (R Z7193 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1019,Z5056,Z1019,Z1019⟩,⟨Z1798,Z5744,Z1798,Z1798⟩,⟨(R u112 Z2479 112),Z6672,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3501,(R Z7309 u75 75),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z288,Z3821,(R Z7616 u59 59),Z288⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5262,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2024 u119 119),(R Z5968 u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2841 55),Z6873,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z590,Z4899,Z590,Z590⟩,⟨(R u96 Z1440 96),Z5408,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R (R Z6184 u10 10) u74 74),Z2232,Z2232⟩,⟨Z3081,(R (R Z7052 u10 10) u74 74),Z3081,Z3081⟩⟩,⟨⟨Z777,Z4978,Z777,Z777⟩,⟨(R u32 Z1582 32),Z5624,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z6438,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7214 u10 10) u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1041,Z5072,Z1041,Z1041⟩,⟨Z1837,Z5775,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6723,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3560,(R (R Z7375 u59 59) u75 75),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3861,Z7771,(R (R Z326 u3 3) u5 5)⟩,⟨Z1307,Z5293,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R Z6022 u59 59),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2939 113),(R (R Z6911 u10 10) u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z647,Z4921,Z647,Z647⟩,⟨(R Z1488 u21 21),Z5506,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2274 112),(R Z6240 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3120,Z7094,Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5001,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5681,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R Z6526 u59 59),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3388,(R (R Z7247 u10 10) u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u85 Z1126 85),Z5141,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1869,Z5823,Z1869,Z1869⟩,⟨Z2672,(R (R Z6753 u10 10) u74 74),Z2672,Z2672⟩,⟨Z3645,Z7453,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3706,Z7521,(R u2 Z153 2)⟩,⟨Z1180,Z5192,Z1180,Z1180⟩,⟨Z1953,Z5856,Z1953,Z1953⟩,⟨(R Z2756 u50 50),Z6801,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z374,Z3886,(R Z7848 u59 59),Z374⟩,⟨Z1362,Z5355,Z1362,Z1362⟩,⟨Z2128,Z6100,Z2128,Z2128⟩,⟨(R Z2998 u114 114),(R Z6990 u59 59),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z695,Z4941,Z695,Z695⟩,⟨(R u32 Z1521 32),Z5558,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2328,Z6316,Z2328,Z2328⟩,⟨Z3179,(R (R (R Z7174 u10 10) u74 74) u75 75),Z3179,Z3179⟩⟩,⟨⟨(R Z988 u81 81),Z5031,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1749 98),Z5724,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2463 48),(R Z6624 u59 59),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3447,(R (R Z7280 u10 10) u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3767,(R Z7555 u59 59),(R Z190 u66 66)⟩,⟨(R u96 Z1236 96),Z5234,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1990,(R (R Z5887 u10 10) u74 74),Z1990,Z1990⟩,⟨(R u55 Z2791 55),(R Z6854 u59 59),(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R u65 Z452 65),Z4793,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1410 u75 75),Z5381,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R Z2185 u74 74),(R Z6164 u59 59),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3046,(R (R (R Z7037 u10 10) u74 74) u75 75),Z3046,Z3046⟩⟩,⟨⟨Z743,Z4966,Z743,Z743⟩,⟨(R u96 Z1559 96),Z5581,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,(R Z6396 u59 59),Z2345,Z2345⟩,⟨Z3256,(R (R Z7197 u10 10) u74 74),Z3256,Z3256⟩⟩,⟨⟨Z1024,Z5060,Z1024,Z1024⟩,⟨Z1808,Z5748,Z1808,Z1808⟩,⟨(R u112 Z2483 112),Z6688,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3509,(R Z7314 u75 75),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3827,Z7697,(R (R Z295 u66 66) u69 69)⟩,⟨Z1286,Z5266,Z1286,Z1286⟩,⟨(R Z2028 u119 119),Z5986,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2890 u119 119),(R (R Z6884 u10 10) u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4903,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1450 96),Z5412,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u75 75),(R (R Z6200 u10 10) u74 74),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3092,(R Z7067 u75 75),Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4985,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1602 96),Z5647,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z6446,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R (R Z7220 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5091,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1846 98),Z5779,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2646,Z6728,Z2646,Z2646⟩,⟨Z3572,Z7398,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z334,Z3866,Z7779,Z334⟩,⟨(R Z1330 u10 10),Z5305,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2074 112),(R (R Z6033 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R (R Z6916 u10 10) u74 74),Z2959,Z2959⟩⟩,⟨⟨Z654,Z4925,Z654,Z654⟩,⟨(R u85 Z1500 85),Z5514,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2281 112),(R Z6260 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3130 u57 57),Z7120,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5007,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1643 96),Z5685,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6570,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3395,(R (R Z7260 u10 10) u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u85 Z1130 85),Z5145,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1892 u33 33),Z5827,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2676 u114 114),(R (R Z6758 u10 10) u74 74),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3654,Z7482,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3665,Z7494,(R u2 (R u1 Z38 1) 2)⟩,⟨Z1139,Z5164,Z1139,Z1139⟩,⟨(R (R Z1918 u97 97) u117 117),Z5832,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2686 49),(R Z6770 u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z346,Z3871,(R Z7794 u59 59),Z346⟩,⟨Z1340,Z5330,Z1340,Z1340⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6044,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2976,Z6950,Z2976,Z2976⟩⟩,⟨⟨(R Z665 u69 69),Z4930,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1505,Z5528,Z1505,Z1505⟩,⟨Z2295,(R Z6274 u75 75),Z2295,Z2295⟩,⟨Z3147,Z7127,Z3147,Z3147⟩⟩,⟨⟨Z968,Z5014,Z968,Z968⟩,⟨(R u96 Z1648 96),Z5697,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z6582,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,(R (R Z7266 u10 10) u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z159,Z3733,Z7539,Z159⟩,⟨(R Z1199 u119 119),Z5197,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1959,Z5863,Z1959,Z1959⟩,⟨Z2774,Z6810,Z2774,Z2774⟩⟩,⟨⟨Z380,Z4757,Z380,Z380⟩,⟨(R Z1385 u59 59),Z5368,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R Z2135 u97 97),Z6120,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3031,Z7010,Z3031,Z3031⟩⟩,⟨⟨(R Z720 u74 74),Z4946,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1532 32),Z5564,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2334,(R Z6344 u59 59),Z2334,Z2334⟩,⟨Z3189,(R (R (R Z7181 u10 10) u74 74) u75 75),Z3189,Z3189⟩⟩,⟨⟨Z999,Z5036,Z999,Z999⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5731,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2472 112),Z6644,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3456,(R (R Z7286 u10 10) u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3793,Z7581,(R u2 Z259 2)⟩,⟨(R u96 Z1245 96),Z5250,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2004,Z5954,Z2004,Z2004⟩,⟨(R u55 Z2802 55),(R Z6861 u59 59),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z531,Z4860,Z531,Z531⟩,⟨(R u32 Z1419 32),Z5395,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2210 u59 59),(R (R Z6174 u10 10) u74 74),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3051,(R (R Z7044 u10 10) u74 74),Z3051,Z3051⟩⟩,⟨⟨Z766,Z4971,Z766,Z766⟩,⟨(R u32 Z1575 32),Z5586,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),Z6416,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R (R Z7206 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1030,Z5065,Z1030,Z1030⟩,⟨(R Z1814 u97 97),Z5760,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2512 113),Z6713,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R Z7326 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z300,Z3832,Z7707,Z300⟩,⟨Z1296,Z5284,Z1296,Z1296⟩,⟨(R u48 Z2047 48),Z6000,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2927 113),(R (R Z6902 u10 10) u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z621,Z4909,Z621,Z621⟩,⟨(R u96 Z1458 96),Z5417,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R (R Z6212 u10 10) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3107,Z7086,Z3107,Z3107⟩⟩,⟨⟨Z883,Z4993,Z883,Z883⟩,⟨(R u96 Z1607 96),Z5658,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),Z6506,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,(R (R Z7226 u10 10) u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z1116 u21 21),Z5116,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1853,Z5795,Z1853,Z1853⟩,⟨Z2659,Z6734,Z2659,Z2659⟩,⟨Z3616,Z7405,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3672,Z7500,(R u65 Z118 65)⟩,⟨Z1148,Z5182,Z1148,Z1148⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5836,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2698 49),Z6788,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z350 u69 69),Z3876,Z7803,(R Z350 u69 69)⟩,⟨(R Z1354 u74 74),Z5336,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2112,Z6068,Z2112,Z2112⟩,⟨Z2985,Z6963,Z2985,Z2985⟩⟩,⟨⟨(R Z670 u69 69),Z4934,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1509 85),Z5540,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2313,(R (R Z6286 u59 59) u75 75),Z2313,Z2313⟩,⟨(R Z3155 u117 117),Z7147,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z979,Z5018,Z979,Z979⟩,⟨(R u96 Z1652 96),Z5704,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R Z6596 u59 59),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,(R (R Z7271 u10 10) u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z175,Z3759,Z7545,Z175⟩,⟨(R u32 Z1216 32),Z5211,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 Z1967 98),Z5867,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6817,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z400,Z4773,Z400,Z400⟩,⟨Z1397,Z5372,Z1397,Z1397⟩,⟨(R (R Z2162 u10 10) u34 34),Z6140,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3035,Z7016,Z3035,Z3035⟩⟩,⟨⟨Z736,Z4950,Z736,Z736⟩,⟨(R u96 Z1546 96),Z5572,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,Z6360,Z2338,Z2338⟩,⟨Z3207,(R (R (R Z7187 u10 10) u74 74) u75 75),Z3207,Z3207⟩⟩,⟨⟨Z1016,Z5049,Z1016,Z1016⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5741,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6664,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3489,(R (R Z7305 u59 59) u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z263,Z3813,Z7600,Z263⟩,⟨(R (R Z1275 u9 9) u17 17),Z5259,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2016,(R (R Z5962 u10 10) u74 74),Z2016,Z2016⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6868,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z573,Z4879,Z573,Z573⟩,⟨(R u32 Z1430 32),Z5405,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,(R (R Z6179 u10 10) u74 74),Z2226,Z2226⟩,⟨(R Z3077 u59 59),(R (R Z7048 u10 10) u74 74),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z773 u75 75),Z4975,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1579 32),Z5597,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z6428,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7210 u10 10) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1038,Z5069,Z1038,Z1038⟩,⟨Z1824,Z5766,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z6718,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3553,(R Z7362 u75 75),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z320,Z3858,Z7717,Z320⟩,⟨(R Z1304 u81 81),Z5289,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2061 112),Z6012,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2934 113),(R (R Z6908 u10 10) u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4915,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1476,Z5482,Z1476,Z1476⟩,⟨(R u48 Z2261 48),(R (R (R Z6228 u10 10) u59 59) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3114,Z7090,Z3114,Z3114⟩⟩,⟨⟨Z920,Z4997,Z920,Z920⟩,⟨(R u32 Z1629 32),Z5669,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),Z6514,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,(R (R Z7242 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u85 Z1122 85),Z5137,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z1858 98),Z5814,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2663,(R (R (R Z6748 u10 10) u74 74) u75 75),Z2663,Z2663⟩,⟨Z3620,Z7414,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3701,Z7516,(R Z139 u75 75)⟩,⟨(R u55 Z1168 55),Z5186,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1948,Z5852,Z1948,Z1948⟩,⟨Z2750,Z6797,Z2750,Z2750⟩⟩,⟨⟨Z359,Z3880,(R Z7817 u59 59),Z359⟩,⟨(R Z1358 u74 74),Z5342,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2119,Z6092,Z2119,Z2119⟩,⟨(R Z2994 u114 114),Z6983,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z692 u10 10),Z4938,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1515,Z5548,Z1515,Z1515⟩,⟨Z2318,Z6296,Z2318,Z2318⟩,⟨Z3163,Z7166,Z3163,Z3163⟩⟩,⟨⟨(R Z984 u81 81),Z5028,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1656 96),Z5713,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2459 48),Z6608,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3443,(R (R (R Z7276 u10 10) u59 59) u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z187,Z3763,Z7551,Z187⟩,⟨(R u96 Z1229 96),Z5227,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨(R Z2786 u114 114),Z6838,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z405,Z4778,Z405,Z405⟩,⟨(R Z1407 u75 75),Z5378,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u98 Z2170 98),Z6152,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3043,Z7021,Z3043,Z3043⟩⟩,⟨⟨Z740,Z4958,Z740,Z740⟩,⟨(R u96 Z1556 96),Z5577,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,⟨(R Z3234 u59 59),(R (R Z7194 u10 10) u74 74),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z1021,Z5057,Z1021,Z1021⟩,⟨Z1799,Z5745,Z1799,Z1799⟩,⟨(R u112 Z2480 112),Z6680,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3503,(R Z7311 u75 75),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z289,Z3823,(R Z7625 u59 59),Z289⟩,⟨Z1281,Z5263,Z1281,Z1281⟩,⟨Z2025,Z5970,Z2025,Z2025⟩,⟨Z2866,(R Z6876 u59 59),Z2866,Z2866⟩⟩,⟨⟨(R Z591 u10 10),Z4900,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1444 96),Z5409,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R (R Z6190 u10 10) u74 74),Z2236,Z2236⟩,⟨Z3082,(R Z7054 u75 75),Z3082,Z3082⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4979,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1599 96),Z5630,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z6440,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7216 u10 10) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u85 Z1070 85),Z5077,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1843,Z5776,Z1843,Z1843⟩,⟨(R Z2626 u119 119),Z6724,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3561,(R Z7376 u75 75),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z331,Z3862,(R Z7774 u59 59),Z331⟩,⟨Z1312,Z5298,Z1312,Z1312⟩,⟨(R u112 Z2070 112),(R Z6024 u59 59),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2942,(R (R Z6912 u10 10) u74 74),Z2942,Z2942⟩⟩,⟨⟨Z648,Z4922,Z648,Z648⟩,⟨Z1489,Z5507,Z1489,Z1489⟩,⟨(R u112 Z2275 112),(R Z6244 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3121,Z7100,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5002,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1638 32),Z5682,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),(R Z6528 u59 59),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,(R (R Z7257 u10 10) u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u85 Z1127 85),Z5142,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨Z2673,(R (R Z6755 u10 10) u74 74),Z2673,Z2673⟩,⟨Z3647,Z7454,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z3708,Z7531,(R u2 Z154 2)⟩,⟨(R u85 Z1185 85),Z5193,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u98 Z1955 98),Z5857,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2757 u50 50),Z6803,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z375,Z4734,Z375,Z375⟩,⟨Z1363,Z5359,Z1363,Z1363⟩,⟨(R Z2130 u97 97),(R (R Z6102 u10 10) u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3026,Z6991,Z3026,Z3026⟩⟩,⟨⟨(R Z697 u10 10),Z4942,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1522 32),Z5560,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2329,Z6320,Z2329,Z2329⟩,⟨Z3180,(R (R (R Z7175 u10 10) u74 74) u75 75),Z3180,Z3180⟩⟩,⟨⟨Z989,Z5032,Z989,Z989⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5726,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2466 48),Z6628,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3451,(R (R (R Z7281 u10 10) u59 59) u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3769,Z7556,(R Z191 u66 66)⟩,⟨(R u96 Z1238 96),Z5235,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u55 Z1993 55),Z5934,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2795 55),Z6855,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4821,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R Z1411 u75 75),Z5389,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2189,Z6166,Z2189,Z2189⟩,⟨Z3047,(R (R Z7038 u10 10) u74 74),Z3047,Z3047⟩⟩,⟨⟨Z747,Z4967,Z747,Z747⟩,⟨(R u96 Z1560 96),Z5582,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2346,Z6398,Z2346,Z2346⟩,⟨(R Z3258 u119 119),(R (R (R Z7200 u10 10) u59 59) u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z1025,Z5061,Z1025,Z1025⟩,⟨Z1809,Z5749,Z1809,Z1809⟩,⟨(R u112 Z2484 112),(R Z6704 u59 59),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3510,(R Z7315 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3828,Z7702,(R (R Z296 u66 66) u69 69)⟩,⟨Z1287,Z5267,Z1287,Z1287⟩,⟨(R Z2029 u119 119),Z5988,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2891 u119 119),Z6887,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4904,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1451 96),Z5413,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,(R (R Z6202 u10 10) u74 74),Z2242,Z2242⟩,⟨Z3101,Z7068,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4986,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1603 96),Z5648,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z6448,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R (R Z7221 u10 10) u74 74),Z3324,Z3324⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5097,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1847 98),Z5784,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2647,(R Z6729 u59 59),Z2647,Z2647⟩,⟨Z3589,Z7400,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z336,Z3867,(R Z7780 u59 59),Z336⟩,⟨(R Z1333 u10 10),Z5306,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2076 112),(R (R Z6034 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R Z6924 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z656,Z4926,Z656,Z656⟩,⟨(R u85 Z1501 85),Z5518,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2285 112),(R Z6264 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3131 u57 57),Z7121,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5009,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1644 96),Z5686,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6572,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3397,(R (R Z7262 u10 10) u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u85 Z1131 85),Z5146,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5828,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2677 u114 114),(R (R Z6759 u10 10) u74 74),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3656,(R Z7486 u59 59),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39262 ok39262)
