import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s23670 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 6862873421732043227152) (lf 2113542) (lf 2113542)) (node (lf 11879653513) (lf 7453232278088559411208) (lf 11879653513) (lf 11879653513)) (node (lf 16174948559) (lf 8707755000186771390490) (lf 16174948559) (lf 16174948559)) (lf 3424537)) (node (node (lf 112709673787525) (lf 9150422815860589019164) (lf 112709673787525) (lf 112709673787525)) (node (lf 134152768102564) (lf 9529622542) (lf 134152768102564) (lf 134152768102564)) (node (lf 67626341195803) (lf 909818389697478694) (lf 67626341195803) (lf 67626341195803)) (lf 3342667)) (node (node (lf 47830836387863) (lf 9127075848) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 882795691481792532) (lf 4228341807) (lf 4228341807)) (node (lf 139104396091597) (lf 111058862358602) (lf 139104396091597) (lf 139104396091597)) (lf 734172510832263184)) (node (node (lf 103364831715482) (lf 107762944720964) (lf 103364831715482) (lf 103364831715482)) (node (lf 14027399305) (lf 747680009703178262) (lf 14027399305) (lf 14027399305)) (lf 2040053) (lf 837764099630121004))) (node (node (node (lf 13221798021) (lf 7896125277042280857616) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884109) (lf 1062924286098292744) (lf 130304812884109) (lf 130304812884109)) (node (lf 46734814781461) (lf 9002758795676143108132) (lf 46734814781461) (lf 46734814781461)) (lf 3178789)) (node (node (lf 43433863667727) (lf 8043564129339985739806) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 7231862345302922264590) (lf 3825655833) (lf 3825655833)) (node (lf 8389369933) (lf 134153572876356) (lf 8389369933) (lf 8389369933)) (lf 3473751)) (node (node (lf 118209782145171) (lf 891801246435426318) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515681) (lf 409620) (lf 1515681) (lf 1515681)) (lf 131957100495022) (lf 756694357796782104)) (node (node (lf 87971601760398) (lf 6051171642093026263048) (lf 87971601760398) (lf 87971601760398)) (node (lf 42336231399437) (lf 7453367393773962166294) (lf 42336231399437) (lf 42336231399437)) (lf 114852675792889672658288700) (lf 954862087988478004))) (node (node (node (lf 40134926016521) (lf 6198817663272125448220) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703017) (lf 76974001389580) (lf 3288703017) (lf 3288703017)) (node (lf 12617996333166656798742) (lf 882795692421578788) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3277107)) (node (node (lf 927837191354318991) (lf 8043699237328807100446) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 111060204470286) (lf 16711622809) (lf 16711622809)) (node (lf 1712289) (lf 16375562356) (lf 1712289) (lf 1712289)) (lf 3408241)) (node (node (lf 119309428007049) (lf 1062938032812687382) (lf 119309428007049) (lf 119309428007049)) (node (lf 954873085387358340) (lf 909834881834975252) (lf 954873085387358340) (lf 954873085387358340)) (lf 68727329169461) (lf 774708756574732316)) (node (node (lf 160532187643941) (lf 909801896485748744) (lf 160532187643941) (lf 160532187643941)) (node (lf 1062963875027697804) (lf 738675004639838234) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3318163) (lf 981891933633462330))) (node (node (node (lf 10403029131) (lf 6862963500321660567580) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 9395912716) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564384981) (lf 107763280150566) (lf 14564384981) (lf 14564384981)) (lf 3227973)) (node (node (lf 7674566190327676371080) (lf 8043618185729653817398) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094074909) (lf 82468875190292) (lf 4094074909) (lf 4094074909)) (node (lf 16107765928) (lf 1099008059235991602) (lf 16107765928) (lf 16107765928)) (lf 3506553)) (node (node (lf 120407194820755) (lf 91270270304294) (lf 120407194820755) (lf 120407194820755)) (node (lf 1646665) (lf 134148606820372) (lf 1646665) (lf 1646665)) (lf 1117027414004367540) (lf 927831144039825438)) (node (node (lf 100067236438178) (lf 693629112761401352) (lf 100067236438178) (lf 100067236438178)) (node (lf 113813078204559) (lf 10335436826) (lf 113813078204559) (lf 113813078204559)) (lf 3244303) (lf 981901277938794580)))) (node (node (node (node (lf 1597573) (lf 6862891436130552741904) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 9127215112) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 8707773014585280905242) (lf 14027432081) (lf 14027432081)) (lf 3195163)) (node (node (lf 112711552966797) (lf 8043708243428550230044) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 6124994650483552600078) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072629275) (lf 1062940779712708646) (lf 67626072629275) (lf 67626072629275)) (lf 3359055)) (node (node (lf 30238650327047) (lf 909815644542287880) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228243487) (lf 1062939679260966932) (lf 4228243487) (lf 4228243487)) (node (lf 1135039063399416012) (lf 134148606820434) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 783715955024183312)) (node (node (lf 17044242358287) (lf 1098987171535028294) (lf 17044242358287) (lf 17044242358287)) (node (lf 50033081294923) (lf 111060741341206) (lf 50033081294923) (lf 50033081294923)) (lf 16712114393) (lf 1080958479508570156))) (node (node (node (lf 4764803079) (lf 7526974227183351070744) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877965025420) (lf 7453376393276635529224) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 102762974726248130400518164) (lf 108862657576996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3326245)) (node (node (lf 81605370723245044590043142) (lf 8043600158137004769310) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3825541145) (lf 8707601871202370748430) (lf 3825541145) (lf 3825541145)) (node (lf 6376087631) (lf 129755660517446) (lf 6376087631) (lf 6376087631)) (lf 3318163)) (node (node (lf 963870386017198226) (lf 270356) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1630403) (lf 671764) (lf 1630403) (lf 1630403)) (lf 1657395039200477232) (lf 837759151089598488)) (node (node (lf 270361) (lf 7305550239107557474312) (lf 270361) (lf 270361)) (node (lf 100344827939107644646129676) (lf 7453376400973216923670) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16980541676) (lf 1080962877555081268))) (node (node (node (lf 9740205152083120300038) (lf 6862900449926877265948) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7583703057) (lf 90169349013516) (lf 7583703057) (lf 7583703057)) (node (lf 118761685827734) (lf 9002902910864219226148) (lf 118761685827734) (lf 118761685827734)) (lf 3522871)) (node (node (lf 44533509398537) (lf 8855419026968287068190) (lf 44533509398537) (lf 44533509398537)) (node (lf 67624193450035) (lf 9530458126) (lf 67624193450035) (lf 67624193450035)) (node (lf 1925283) (lf 1062957271447273522) (lf 1925283) (lf 1925283)) (lf 3506545)) (node (node (lf 972878685320454280) (lf 10805788698) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 5302198343) (lf 909835981346619412) (lf 5302198343) (lf 5302198343)) (lf 1675407238955171892) (lf 900809546141335580)) (node (node (lf 810740302977712260) (lf 5682272789415183171592) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535523106831) (lf 9002749782979330211866) (lf 44535523106831) (lf 44535523106831)) (lf 3482023) (lf 954873083104755784))) (node (node (node (lf 13624369291) (lf 6862972507520915324956) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 1062926485121548300) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 129753513033766) (lf 14564368585) (lf 14564368585)) (lf 3162439)) (node (node (lf 10403111059) (lf 8043735281518988918842) (lf 10403111059) (lf 10403111059)) (node (lf 8389107741) (lf 738675003700232212) (lf 8389107741) (lf 8389107741)) (node (lf 15906726091) (lf 909834882371895364) (lf 15906726091) (lf 15906726091)) (lf 3244411)) (node (node (lf 8043618172539944263818) (lf 13154394180) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12101460473106039078920) (lf 8707556839604143472662) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16712097975) (lf 1080953531370700830)) (node (node (lf 31338833158153) (lf 6125057697579801018376) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 882790193923768346) (lf 1712209) (lf 1712209)) (lf 3490065) (lf 1135023665269669972)))) (node (node (node (node (lf 1335443) (lf 6862900443329807499280) (lf 1335443) (lf 1335443)) (node (lf 11068532865974057410572) (lf 9127477256) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8855378520966094717072) (lf 1062934182642941978) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3326235)) (node (node (lf 7527046286980976582794) (lf 9150566931048665137180) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437260579666835849238) (lf 675618014934253582) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14698496154) (lf 671794) (lf 14698496154) (lf 14698496154)) (lf 3227987)) (node (node (lf 10256777044238889312262) (lf 9395511308) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 499761) (lf 91262820859924) (lf 499761) (lf 499761)) (lf 1974507) (lf 900809545336029200)) (node (node (lf 52228882915343) (lf 76974940848136) (lf 52228882915343) (lf 52228882915343)) (node (lf 181425459019851) (lf 10067329046) (lf 181425459019851) (lf 181425459019851)) (lf 1702428837122097210) (lf 927837191689322542))) (node (node (node (lf 2617434119) (lf 6862900447727854010392) (lf 2617434119) (lf 2617434119)) (node (lf 11142112670088899641358) (lf 8707773004689676255240) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16376307908) (lf 134151425392676) (lf 16376307908) (lf 16376307908)) (lf 3522857)) (node (node (lf 96217938927759) (lf 7822257243650597011486) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639145) (lf 7305658328797149446158) (lf 12416639145) (lf 12416639145)) (node (lf 6375989279) (lf 129755928952906) (lf 6375989279) (lf 6375989279)) (lf 3473761)) (node (node (lf 13745439023113) (lf 10805198868) (lf 13745439023113) (lf 13745439023113)) (node (lf 1459212463857270853) (lf 107756703334420) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1974449) (lf 927831143637172248)) (node (node (lf 1319065) (lf 675614712372822024) (lf 1319065) (lf 1319065)) (node (lf 130305886871749) (lf 8707773012386257649686) (lf 130305886871749) (lf 130305886871749)) (lf 1056893) (lf 963870386754863158))) (node (node (node (lf 110512261177481) (lf 7822131141761518780444) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686383) (lf 91268860657676) (lf 16174686383) (lf 16174686383)) (node (lf 8120901719) (lf 909817292870205476) (lf 8120901719) (lf 8120901719)) (lf 3408193)) (node (node (lf 82209907429036952849072136) (lf 8043618178033072422952) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1540283) (lf 882783597793673230) (lf 1540283) (lf 1540283)) (node (lf 133056612024482) (lf 108859839004722) (lf 133056612024482) (lf 133056612024482)) (lf 3309941)) (node (node (lf 50031738724379) (lf 11006148641) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834057990151) (lf 111056177938452) (lf 47834057990151) (lf 47834057990151)) (lf 139104664576213) (lf 963859940924637212)) (node (node (lf 3691323431) (lf 7305586267904576503816) (lf 3691323431) (lf 3691323431)) (node (lf 12322848423588720623630) (lf 747682206042079258) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 3211529) (lf 981896879892283468))) (node (node (node (lf 42334217707533) (lf 8043600157037493141532) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 8707754992490189996044) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564270233) (lf 91264968441894) (lf 14564270233) (lf 14564270233)) (lf 3457353)) (node (node (lf 46732801155093) (lf 9298140900131284402234) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091067) (lf 891797393312530452) (lf 16980091067) (lf 16980091067)) (node (lf 68727060930605) (lf 909835981883523142) (lf 68727060930605) (lf 68727060930605)) (lf 3391869)) (node (node (lf 15944730714125) (lf 13556596769) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399367) (lf 7453223278585886048278) (lf 14027399367) (lf 14027399367)) (lf 1990871) (lf 900812295390167080)) (node (node (lf 11342766245) (lf 7305649318299359805448) (lf 11342766245) (lf 11342766245)) (node (lf 5436465169) (lf 1062934181702942746) (lf 5436465169) (lf 5436465169)) (lf 3293461) (lf 1080983770423492698)))) (node (node (node (node (lf 11074084997) (lf 6641602564839673528336) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 882780298319118344) (lf 130304007577741) (lf 130304007577741)) (node (lf 185823505580115) (lf 7305658340891777351716) (lf 185823505580115) (lf 185823505580115)) (lf 3359007)) (node (node (lf 17043571204103) (lf 6862963501421172195358) (lf 17043571204103) (lf 17043571204103)) (node (lf 12282290327) (lf 693632413443768334) (lf 12282290327) (lf 12282290327)) (node (lf 6241869853) (lf 108864805060676) (lf 6241869853) (lf 6241869853)) (lf 3391829)) (node (node (lf 100615985504407) (lf 738678859104550926) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548473) (lf 91264968343572) (lf 1548473) (lf 1548473)) (lf 16174932143) (lf 981891930814890000)) (node (node (lf 87421577519247) (lf 630578722809937928) (lf 87421577519247) (lf 87421577519247)) (node (lf 8634058123378647646346) (lf 82468875419670) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727732084845) (lf 837768497676632116))) (node (node (node (lf 13745036271623) (lf 7822230218754297856024) (lf 13745036271623) (lf 13745036271623)) (node (lf 96768768655502) (lf 1098953084057321480) (lf 96768768655502) (lf 96768768655502)) (node (lf 48934106587159) (lf 90165456814116) (lf 48934106587159) (lf 48934106587159)) (lf 3457327)) (node (node (lf 113811198828687) (lf 9150422816960100646942) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 747675611656667150) (lf 12416622745) (lf 12416622745)) (node (lf 761937) (lf 16375513170) (lf 761937) (lf 761937)) (lf 3178861)) (node (node (lf 84628054252200188107210760) (lf 10066599958) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 178126521466949) (lf 129749620244500) (lf 178126521466949) (lf 178126521466949)) (lf 2007157) (lf 1116982327987077144)) (node (node (lf 1351717) (lf 9126969352) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 1098960780235784214) (lf 130306155323533) (lf 130306155323533)) (lf 3195139) (lf 927843788759089210))) (node (node (node (lf 900812294115631236) (lf 9150296715071022415900) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879653521) (lf 9395650572) (lf 11879653521) (lf 11879653521)) (node (lf 5973385241) (lf 9003074047650059616292) (lf 5973385241) (lf 5973385241)) (lf 3522881)) (node (node (lf 114910844559503) (lf 8043618184630142189620) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124085) (lf 747680004065902612) (lf 4094124085) (lf 4094124085)) (node (lf 16174882985) (lf 111058862293042) (lf 16174882985) (lf 16174882985)) (lf 3408249)) (node (node (lf 1270064576834289691) (lf 11140382753) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 963883583378350274) (lf 129749620506644) (lf 963883583378350274) (lf 963883583378350274)) (lf 136905641074869) (lf 783715955963707422)) (node (node (lf 100617059377319) (lf 9002686722688942260232) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 10335174682) (lf 114912858300559) (lf 114912858300559)) (lf 3244301) (lf 954876383787122766))) (node (node (node (lf 1207006484530069517) (lf 7822257242551085383708) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134702859460773) (lf 1062926486061547532) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133398278171) (lf 891803991187963942) (lf 51133398278171) (lf 51133398278171)) (lf 3195211)) (node (node (lf 1243039680132481045) (lf 134151224172660) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12684992669) (lf 1098962979258581012) (lf 12684992669) (lf 12684992669)) (node (lf 1639371844329504812) (lf 1062958371898753094) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3506557)) (node (node (lf 85837127663781805736280076) (lf 15839010924) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512009) (lf 738672810448420886) (lf 13490512009) (lf 13490512009)) (lf 2039929) (lf 981891932425502760)) (node (node (lf 11879653541) (lf 9002749773083725561864) (lf 11879653541) (lf 11879653541)) (node (lf 5436416017) (lf 882790194863439898) (lf 5436416017) (lf 5436416017)) (lf 3227927) (lf 1135043456478969976))))) (node (node (node (node (node (lf 1138821) (lf 7526956208386795044880) (lf 1138821) (lf 1138821)) (node (lf 12416524425) (lf 747672310437429256) (lf 12416524425) (lf 12416524425)) (node (lf 14027448465) (lf 9002902905366661087258) (lf 14027448465) (lf 14027448465)) (lf 3473689)) (node (node (lf 95118293082253) (lf 9297996768450533867548) (lf 95118293082253) (lf 95118293082253)) (node (lf 134153036538020) (lf 1098956382188765198) (lf 134153036538020) (lf 134153036538020)) (node (lf 67626072694859) (lf 9002920926362240368678) (lf 67626072694859) (lf 67626072694859)) (lf 3391821)) (node (node (lf 30238247673863) (lf 10805641224) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228341791) (lf 891802890870751252) (lf 4228341791) (lf 4228341791)) (node (lf 139104396091565) (lf 9003074068540780544074) (lf 139104396091565) (lf 139104396091565)) (lf 734173610343907344)) (node (node (lf 846764701413228684) (lf 107762945048644) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14564270217) (lf 10066739222) (lf 14564270217) (lf 14564270217)) (lf 16712114393) (lf 918828892922937388))) (node (node (node (lf 1006706695) (lf 5829873772398985314328) (lf 1006706695) (lf 1006706695)) (node (lf 846773498580074636) (lf 1098953083654127624) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 64327135158293) (lf 747687706284572708) (lf 64327135158293) (lf 64327135158293)) (lf 3227941)) (node (node (lf 9961448981879765196806) (lf 6862999530218191224862) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8120639543) (lf 7305649321597894688782) (lf 8120639543) (lf 8120639543)) (node (lf 6241755165) (lf 13154336836) (lf 6241755165) (lf 6241755165)) (lf 3490135)) (node (node (lf 118209782210711) (lf 88520216166414) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450145) (lf 13153894420) (lf 1450145) (lf 1450145)) (lf 1974385) (lf 774708756306296856)) (node (node (lf 1318945) (lf 6124958618387998687240) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 882787995840184342) (lf 59928551710733) (lf 59928551710733)) (lf 114852675792889672121417788) (lf 954870335466537012))) (node (node (node (lf 40134926082057) (lf 6346391615862070296604) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702993) (lf 675616913275142156) (lf 3288702993) (lf 3288702993)) (node (lf 14564384967) (lf 9002893903664964468772) (lf 14564384967) (lf 14564384967)) (lf 3309875)) (node (node (lf 927837191354310794) (lf 8043708244528061857822) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9150418326558640242840) (lf 9530130446) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14497218720) (lf 891820483057057842) (lf 14497218720) (lf 14497218720)) (lf 3441009)) (node (node (lf 828750302635278472) (lf 1098966829831716886) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 954875284410613892) (lf 107757643005972) (lf 954875284410613892) (lf 954875284410613892)) (lf 1675407239156768852) (lf 810737553593761820)) (node (node (lf 160532187676709) (lf 1062924286098046984) (lf 160532187676709) (lf 160532187676709)) (node (lf 1062963875027648652) (lf 7305649328194964455450) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3326211) (lf 1080966176089964602))) (node (node (node (lf 13624254603) (lf 8043555121041219354652) (lf 13624254603) (lf 13624254603)) (node (lf 168228903354419) (lf 129751768203276) (lf 168228903354419) (lf 168228903354419)) (node (lf 14564384969) (lf 108862791794726) (lf 14564384969) (lf 14564384969)) (lf 3260741)) (node (node (lf 7674638256168252850316) (lf 8043681238323460374586) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 1062931982679457812) (lf 8389107765) (lf 8389107765)) (node (lf 16644636840) (lf 129750560243762) (lf 16644636840) (lf 16644636840)) (lf 3539321)) (node (node (lf 6862900449933387776138) (lf 409633) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 44535120453701) (lf 6051225692985136201750) (lf 44535120453701) (lf 44535120453701)) (lf 1135041812513849524) (lf 963859941058854942)) (node (node (lf 1384489) (lf 693629114908885000) (lf 1384489) (lf 1384489)) (node (lf 13893197967) (lf 129752707727386) (lf 13893197967) (lf 13893197967)) (lf 3408145) (lf 981901280086278228)))) (node (node (node (node (lf 1204363) (lf 7895909104260166680592) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 107761266884616) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948553) (lf 1062934181703204890) (lf 16174948553) (lf 16174948553)) (lf 3244315)) (node (node (lf 6346382602072256233604) (lf 8043735265026314502172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307680295) (lf 82472901722126) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794250) (lf 13153894450) (lf 1794250) (lf 1794250)) (lf 3457359)) (node (node (lf 47830836371463) (lf 88519813513224) (lf 47830836371463) (lf 47830836371463)) (node (lf 516157) (lf 1098968476816801812) (lf 516157) (lf 516157)) (node (lf 1135039063399415980) (lf 1099008059638710380) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 810737552788455440)) (node (node (lf 34636696870935) (lf 108862456676422) (lf 34636696870935) (lf 34636696870935)) (node (lf 1486237360290627659) (lf 10067001366) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 68727731871803) (lf 1135001675037114412))) (node (node (node (lf 1543626759) (lf 7895909108658213191704) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 9002902895471056437256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704738771141) (lf 111061680865316) (lf 134704738771141) (lf 134704738771141)) (lf 3424553)) (node (node (lf 9961593105864873598982) (lf 7379535385880762466334) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8120639529) (lf 9002749776382260445198) (lf 8120639529) (lf 8120639529)) (node (lf 6376087583) (lf 134153707094086) (lf 6376087583) (lf 6376087583)) (lf 3375457)) (node (node (lf 963870386419859607) (lf 1318932) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1663171) (lf 15838576660) (lf 1663171) (lf 1663171)) (lf 13577380161132188794928) (lf 878304192119652376)) (node (node (lf 270353) (lf 7453124191697502322696) (lf 270353) (lf 270353)) (node (lf 100344827939109294114897932) (lf 891795195094941718) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16980541628) (lf 1116991674574110772))) (node (node (node (lf 9740205152083657170950) (lf 7379409283991684235292) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879702701) (lf 738667310205927436) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 891802894360690724) (lf 1777753) (lf 1777753)) (lf 3506491)) (node (node (lf 82208726765350394861289480) (lf 9150566932148176764958) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 67624193450011) (lf 909805195020877838) (lf 67624193450011) (lf 67624193450011)) (node (lf 1990851) (lf 107760327360562) (lf 1990851) (lf 1990851)) (lf 3539313)) (node (node (lf 1269787) (lf 88521021472794) (lf 1269787) (lf 1269787)) (node (lf 5839069255) (lf 108857154650132) (lf 5839069255) (lf 5839069255)) (lf 139104933028083) (lf 918823944650850332)) (node (node (lf 810742502000967812) (lf 6124994647185017716744) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 43435743043599) (lf 738675009471676442) (lf 43435743043599) (lf 43435743043599)) (lf 3514795) (lf 981894680869027912))) (node (node (node (lf 1155085) (lf 8043564128240474112028) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 1098955282677383180) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711885013) (lf 134151559610406) (lf 16711885013) (lf 16711885013)) (lf 3211591)) (node (node (lf 10335994003) (lf 8043744288718243676218) (lf 10335994003) (lf 10335994003)) (node (lf 12685107381) (lf 747682203089190932) (lf 12685107381) (lf 12685107381)) (node (lf 1925323) (lf 9002920942854914785348) (lf 1925323) (lf 1925323)) (lf 3277179)) (node (node (lf 8043618171440365453450) (lf 13288128545) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 119310502125765) (lf 9002704744784033169430) (lf 119310502125765) (lf 119310502125765)) (lf 2040023) (lf 774711505823563816)) (node (node (lf 10920724719606218145800) (lf 90169080578056) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436465229) (lf 891797393312727066) (lf 5436465229) (lf 5436465229)) (lf 3522833) (lf 981902377450422358)))) (node (node (node (node (lf 1597587) (lf 7526983229984559317008) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 129751499767816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033618231379) (lf 1098962979661971482) (lf 50033618231379) (lf 50033618231379)) (lf 3391773)) (node (node (lf 7527046286980775231620) (lf 9298140883638609985564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 6125012664882062114830) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 15838576690) (lf 6241869909) (lf 6241869909)) (lf 3277139)) (node (node (lf 10256777044239291965446) (lf 10805673996) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 466993) (lf 882796790993436692) (lf 466993) (lf 466993)) (lf 16175161519) (lf 918823943845543952)) (node (node (lf 52231030431771) (lf 7305541231908302716936) (lf 52231030431771) (lf 52231030431771)) (node (lf 120410416455883) (lf 882787994900512790) (lf 120410416455883) (lf 120410416455883)) (lf 1702428837122097210) (lf 954858789453594670))) (node (node (node (lf 4764917767) (lf 8043492068447412797464) (lf 4764917767) (lf 4764917767)) (node (lf 11879702695) (lf 9002920909869565952008) (lf 11879702695) (lf 11879702695)) (node (lf 134154915848388) (lf 11006853156) (lf 134154915848388) (lf 134154915848388)) (lf 3391789)) (node (node (lf 113810124972175) (lf 7896044219945569435678) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639129) (lf 7453232281387094294542) (lf 12416639129) (lf 12416639129)) (node (lf 12913148743045081579550) (lf 134153975529546) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490145)) (node (node (lf 48929945329673) (lf 134151224066068) (lf 48929945329673) (lf 48929945329673)) (node (lf 1459212463857270853) (lf 108856349179924) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16175177937) (lf 954852741401444376)) (node (node (lf 1319057) (lf 693629111150739464) (lf 1319057) (lf 1319057)) (node (lf 112713566560397) (lf 9002920917566147346454) (lf 112713566560397) (lf 112713566560397)) (lf 1056889) (lf 981884785264377910))) (node (node (node (lf 110512261243017) (lf 7895918118056491204636) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686313) (lf 7453232280287582666764) (lf 11879686313) (lf 11879686313)) (node (lf 5973401625) (lf 1062939679261343780) (lf 5973401625) (lf 5973401625)) (lf 3440961)) (node (node (lf 82209907429036952849055752) (lf 8043618180232095678508) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12617998490) (lf 909805195557945358) (lf 12617998490) (lf 12617998490)) (node (lf 581671) (lf 111056177938482) (lf 581671) (lf 581671)) (lf 3342709)) (node (node (lf 50031738740763) (lf 891802896977936420) (lf 50031738740763) (lf 50031738740763)) (node (lf 5839052807) (lf 1062960569982205972) (lf 5839052807) (lf 5839052807)) (lf 139104664576181) (lf 981874339434151964)) (node (node (lf 2751782919) (lf 7453160220494521352200) (lf 2751782919) (lf 2751782919)) (node (lf 12322848423588720590862) (lf 8707610884998695272474) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3260681) (lf 1080976071694614604))) (node (node (node (lf 42334217805837) (lf 7379535384781250838556) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661720085) (lf 891789700221157388) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711884953) (lf 7305793449980110340134) (lf 16711884953) (lf 16711884953)) (lf 3490121)) (node (node (lf 46732801187861) (lf 88519813898248) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 909811792090447892) (lf 12685058221) (lf 12685058221)) (node (lf 62129722466349) (lf 9002920943954426413126) (lf 62129722466349) (lf 62129722466349)) (lf 3416479)) (node (node (lf 51129237069845) (lf 13557309514) (lf 51129237069845) (lf 51129237069845)) (node (lf 114912455614601) (lf 738672807764066326) (lf 114912455614601) (lf 114912455614601)) (lf 1990839) (lf 918826693899681832)) (node (node (lf 11879653543) (lf 7453223270889304653832) (lf 11879653543) (lf 11879653543)) (node (lf 5436448841) (lf 1098962979258777626) (lf 5436448841) (lf 5436448841)) (lf 3326229) (lf 1135026963804553306)))) (node (node (node (node (lf 13221568645) (lf 7895981161854204739600) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 891787497708077064) (lf 103915460010125) (lf 103915460010125)) (node (lf 185823505596499) (lf 7453232293481722200100) (lf 185823505596499) (lf 185823505596499)) (lf 3440927)) (node (node (lf 25840603766799) (lf 7527046288075924013086) (lf 25840603766799) (lf 25840603766799)) (node (lf 101167352037526) (lf 9002704740385986658318) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241820749) (lf 111063828348996) (lf 6241820749) (lf 6241820749)) (lf 3539285)) (node (node (lf 118208171548823) (lf 747686058359308302) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548465) (lf 1062940778772611092) (lf 1548465) (lf 1548465)) (lf 1925327) (lf 1116982327450206224)) (node (node (lf 720663361889681550) (lf 639585915219591176) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8634058124478159274122) (lf 1098960780235522070) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727732084829) (lf 900818892459933748))) (node (node (node (lf 40133852209159) (lf 7896026202248525037592) (lf 40133852209159) (lf 40133852209159)) (node (lf 3288719401) (lf 78074720927756) (lf 3288719401) (lf 3288719401)) (node (lf 52232641470487) (lf 1062939679261081636) (lf 52232641470487) (lf 52232641470487)) (lf 3162419)) (node (node (lf 783713206245908618) (lf 9297996769550045495326) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622837) (lf 9529868302) (lf 16711622837) (lf 16711622837)) (node (lf 106390194915959185433296928) (lf 999506) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244397)) (node (node (lf 84628054252200188107194376) (lf 10805755926) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117111747322053) (lf 134148203626516) (lf 117111747322053) (lf 117111747322053)) (lf 68727597867093) (lf 1134996726496591896)) (node (node (lf 29140078370853) (lf 74770146295816) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886822541) (lf 1062931983619686422) (lf 130305886822541) (lf 130305886822541)) (lf 3227907) (lf 954865386523361338))) (node (node (node (lf 900812294652502148) (lf 9297870667660967264284) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686377) (lf 107761535320076) (lf 16174686377) (lf 16174686377)) (node (lf 8120901705) (lf 1062939680201080868) (lf 8120901705) (lf 8120901705)) (lf 3547567)) (node (node (lf 97316510998665) (lf 7822338320538517733428) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124077) (lf 10066509844) (lf 4094124077) (lf 4094124077)) (node (lf 16711753897) (lf 129749620506674) (lf 16711753897) (lf 16711753897)) (lf 3424633)) (node (node (lf 102815008792731) (lf 11141390374) (lf 102815008792731) (lf 102815008792731)) (node (lf 113263121064130) (lf 8187953172) (lf 113263121064130) (lf 113263121064130)) (lf 139104664330421) (lf 819744752982736926)) (node (node (lf 819750800968704162) (lf 675614719083724808) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14027448519) (lf 107762474844186) (lf 14027448519) (lf 14027448519)) (lf 3293453) (lf 981897979403911246))) (node (node (node (lf 1207006484530167821) (lf 7896044218846057807900) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 103366442524836) (lf 675618010907705358) (lf 103366442524836) (lf 103366442524836)) (node (lf 51133398212635) (lf 8707755006783841157158) (lf 51133398212635) (lf 51133398212635)) (lf 3244363)) (node (node (lf 1243039680132513813) (lf 10805583994) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091053) (lf 84670582833172) (lf 16980091053) (lf 16980091053)) (node (lf 139104127639757) (lf 1098987168917782598) (lf 139104127639757) (lf 139104127639757)) (lf 3539325)) (node (node (lf 85837127663781805736230924) (lf 999457) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027399365) (lf 91269531746326) (lf 14027399365) (lf 14027399365)) (lf 1693423836756607064) (lf 1080956280485314600)) (node (node (lf 101716168319113) (lf 738665113867026440) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965201) (lf 882790197547794458) (lf 7583965201) (lf 7583965201)) (lf 3277079) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 1204357) (lf 7895891089861657165840) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 8707610875103090622472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432137) (lf 891797396802551834) (lf 14027432137) (lf 14027432137)) (lf 3490073)) (node (node (lf 112710479126669) (lf 8043681221830785957916) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098981675520925860) (lf 78073513017358) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 50033349713947) (lf 909818392381833254) (lf 50033349713947) (lf 50033349713947)) (lf 3457357)) (node (node (lf 47830433718279) (lf 9127862280) (lf 47830433718279) (lf 47830433718279)) (node (lf 4228309039) (lf 909817289648668692) (lf 4228309039) (lf 4228309039)) (node (lf 132507057627309) (lf 1062960570922008650) (lf 132507057627309) (lf 132507057627309)) (lf 756694357259911184)) (node (node (lf 103364831715468) (lf 909835985037639750) (lf 103364831715468) (lf 103364831715468)) (node (lf 7969930299079227113608) (lf 107762206408726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2040025) (lf 954857689941966892))) (node (node (node (lf 1543577607) (lf 6346382606463792283672) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877965025444) (lf 7453367386077380771848) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 64327135043605) (lf 11006263332) (lf 64327135043605) (lf 64327135043605)) (lf 3260709)) (node (node (lf 9961593097067841052678) (lf 8043591150937750011934) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 3825639449) (lf 7453223274187839537166) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 111063962566726) (lf 8389369885) (lf 8389369885)) (lf 3539287)) (node (node (lf 819742003801809042) (lf 88520216494094) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 103366442483872) (lf 13288128532) (lf 103366442483872) (lf 103366442483872)) (lf 1657395039200706640) (lf 810737553325326360)) (node (node (lf 270367) (lf 78074452492296) (lf 270367) (lf 270367)) (node (lf 59928551661581) (lf 9002893895968383074326) (lf 59928551661581) (lf 59928551661581)) (lf 114852675792886373586534460) (lf 963869287243235380))) (node (node (node (lf 9740061028098951421958) (lf 6420178592157042720796) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288670225) (lf 7453160222693544607756) (lf 3288670225) (lf 3288670225)) (node (lf 14564384919) (lf 882795695105933348) (lf 14564384919) (lf 14564384919)) (lf 3326259)) (node (node (lf 1187857) (lf 8043735266125826129950) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 129751902421006) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 909834881834975282) (lf 1990891) (lf 1990891)) (lf 3457393)) (node (node (lf 972878685320454294) (lf 88520753365014) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1630279) (lf 1062957271447273492) (lf 1630279) (lf 1630279)) (lf 1675407239156768820) (lf 837759151358033948)) (node (node (lf 99517413531813) (lf 1098953083653881864) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 7453223280784909303834) (lf 1695823) (lf 1695823)) (lf 3350935) (lf 1116994973108994106))) (node (node (node (lf 10403045515) (lf 9297933718055750565916) (lf 10403045515) (lf 10403045515)) (node (lf 168229171789875) (lf 134149814779916) (lf 168229171789875) (lf 168229171789875)) (node (lf 16711885015) (lf 111061815083046) (lf 16711885015) (lf 16711885015)) (lf 3293509)) (node (node (lf 7674638256168252850312) (lf 8043699252721969889338) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 1098960780235292692) (lf 4094009373) (lf 4094009373)) (node (lf 136355549610152) (lf 891820483862380612) (lf 136355549610152) (lf 136355549610152)) (lf 3187075)) (node (node (lf 8043492070650799079562) (lf 13153894433) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 40136939708425) (lf 84672461881366) (lf 40136939708425) (lf 40136939708425)) (lf 2040051) (lf 981874339568369694)) (node (node (lf 22542605918217) (lf 9002704737087451774984) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165199) (lf 134150754304026) (lf 13893165199) (lf 13893165199)) (lf 3440913) (lf 1080980469741125716)))) (node (node (node (node (lf 1335435) (lf 8043483056850111528976) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 108860778528776) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027399313) (lf 1098962979259039770) (lf 14027399313) (lf 14027399313)) (lf 3277083)) (node (node (lf 7526974222789667537028) (lf 8043744272225569259548) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 7305586271203111387150) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794202) (lf 13288128562) (lf 1794202) (lf 1794202)) (lf 3162451)) (node (node (lf 47832447049751) (lf 1098966828892192776) (lf 47832447049751) (lf 47832447049751)) (node (lf 516153) (lf 90168141053972) (lf 516153) (lf 516153)) (lf 1080994218401956012) (lf 819744752043212816)) (node (node (lf 52228882915351) (lf 111061479604298) (lf 52228882915351) (lf 52228882915351)) (node (lf 181424653697099) (lf 129752439291926) (lf 181424653697099) (lf 181424653697099)) (lf 207816020156506) (lf 810743601377476654))) (node (node (node (lf 2617368583) (lf 8043483061248158040088) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 891787501197901832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14497259716) (lf 11006525476) (lf 14497259716) (lf 14497259716)) (lf 3457321)) (node (node (lf 96216999387275) (lf 7527109338470707314718) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639513) (lf 738668412401909774) (lf 8120639513) (lf 8120639513)) (node (lf 6376054863) (lf 13288554566) (lf 6376054863) (lf 6376054863)) (lf 3408225)) (node (node (lf 963870386419851410) (lf 108862456250388) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1613893) (lf 16375513108) (lf 1613893) (lf 1613893)) (lf 1974509) (lf 900809545872900120)) (node (node (lf 1319071) (lf 9002650693891923230728) (lf 1319071) (lf 1319071)) (node (lf 114912724082885) (lf 891795197779296278) (lf 114912724082885) (lf 114912724082885)) (lf 16980476092) (lf 1135006073083625524))) (node (node (node (lf 92918464454789) (lf 7526983236581629083676) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702697) (lf 8707601870102859120652) (lf 11879702697) (lf 11879702697)) (node (lf 5973401685) (lf 909817290185850916) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 82209907356971112272592904) (lf 9298140884738121613342) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67623924949019) (lf 78070828908558) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990819) (lf 108857154650162) (lf 1990819) (lf 1990819)) (lf 3178869)) (node (node (lf 32437673631771) (lf 88521021800474) (lf 32437673631771) (lf 32437673631771)) (node (lf 4899528711) (lf 1098987168514752532) (lf 4899528711) (lf 4899528711)) (lf 136905641320661) (lf 927831143905607708)) (node (node (lf 1368103) (lf 82472499068936) (lf 1368103) (lf 1368103)) (node (lf 52232104534031) (lf 91269800181786) (lf 52232104534031) (lf 52232104534031)) (lf 3547567) (lf 1080973872671359048))) (node (node (node (lf 24740957921293) (lf 6862999529118679597084) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140480991253) (lf 882782500966400012) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368537) (lf 11141070886) (lf 14564368537) (lf 14564368537)) (lf 3342663)) (node (node (lf 29139004497941) (lf 8855419042361449857082) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 10334978068) (lf 12685107373) (lf 12685107373)) (node (lf 1941613) (lf 909834885056249924) (lf 1941613) (lf 1941613)) (lf 3309947)) (node (node (lf 8043618172539877081226) (lf 13288874054) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13490512069) (lf 693636814174634006) (lf 13490512069) (lf 13490512069)) (lf 2039991) (lf 810740302842593320)) (node (node (lf 10920724719606218129416) (lf 738665109035188232) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436465225) (lf 909811792090644506) (lf 5436465225) (lf 5436465225)) (lf 3178773) (lf 1117010366271782998)))) (node (node (node (node (lf 873787397950750852) (lf 7895918111459421437968) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390243469) (lf 134149546344456) (lf 97318390243469) (lf 97318390243469)) (node (lf 1522266157846528083) (lf 91270471270436) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3473693)) (node (node (lf 7527046286980976582788) (lf 6862945487022662680606) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639143) (lf 84671925010446) (lf 12416639143) (lf 12416639143)) (node (lf 6241869901) (lf 16375513138) (lf 6241869901) (lf 6241869901)) (lf 3293523)) (node (node (lf 100615582834835) (lf 1098966829160628236) (lf 100615582834835) (lf 100615582834835)) (node (lf 1056817) (lf 891803990382395412) (lf 1056817) (lf 1056817)) (lf 1974479) (lf 927831143100301328)) (node (node (lf 86441664369572614550798350) (lf 7453115184498247565320) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 129207314784459) (lf 891795194289471510) (lf 129207314784459) (lf 129207314784459)) (lf 207815952777274) (lf 981880387217866798))) (node (node (node (lf 4765048839) (lf 7527046284777389129752) (lf 4765048839) (lf 4765048839)) (node (lf 11879702671) (lf 74774978641928) (lf 11879702671) (lf 11879702671)) (node (lf 1761367) (lf 891802890870865956) (lf 1761367) (lf 1761367)) (lf 3506477)) (node (node (lf 113811198713999) (lf 8043618172535514284062) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 747675608972312590) (lf 16711622839) (lf 16711622839)) (node (lf 778333) (lf 13556990026) (lf 778333) (lf 778333)) (lf 3514795)) (node (node (lf 84626873552489231146975240) (lf 10805526548) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 178125984563269) (lf 111055640870932) (lf 178125984563269) (lf 178125984563269)) (lf 16175177905) (lf 963859940656201752)) (node (node (lf 1351843) (lf 738665108095533064) (lf 1351843) (lf 1351843)) (node (lf 130305886871693) (lf 909809596288811030) (lf 130305886871693) (lf 130305886871693)) (lf 1056881) (lf 900822190994817082))) (node (node (node (lf 756688309946753156) (lf 8043492070646436053020) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879686289) (lf 747674509460684812) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 1098968476817178660) (lf 5973385289) (lf 5973385289)) (lf 3473729)) (node (node (lf 79724190736521) (lf 8043618181331607306286) (lf 79724190736521) (lf 79724190736521)) (node (lf 1532058) (lf 909805198242299918) (lf 1532058) (lf 1532058)) (node (lf 16712081609) (lf 1062960569982206002) (lf 16712081609) (lf 16712081609)) (lf 3252619)) (node (node (lf 1270064574955225115) (lf 90170758676516) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12027664488512367419398) (lf 1098989367538040852) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 139104933028053) (lf 981891931620196380)) (node (node (lf 3691372583) (lf 675614716399370248) (lf 3691372583) (lf 3691372583)) (node (lf 114912858300615) (lf 9002758790178584969242) (lf 114912858300615) (lf 114912858300615)) (lf 3326217) (lf 1117004868713644108))) (node (node (node (lf 1206988891270283277) (lf 7527109337371195686940) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 64324987297813) (lf 9002920912068589207564) (lf 64324987297813) (lf 64324987297813)) (node (lf 9150562459341049888920) (lf 882796791933206566) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3539273)) (node (node (lf 1243022086335823893) (lf 88520082333708) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685058205) (lf 84667898478612) (lf 12685058205) (lf 12685058205)) (node (lf 68726792233005) (lf 909835984567877702) (lf 68726792233005) (lf 68726792233005)) (lf 3441021)) (node (node (lf 33537051025421) (lf 671777) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564270279) (lf 8707601875600417259542) (lf 14564270279) (lf 14564270279)) (lf 1761463) (lf 927833893154439208)) (node (node (lf 12416524455) (lf 738665111182671880) (lf 12416524455) (lf 12416524455)) (node (lf 5436448785) (lf 84670583029786) (lf 5436448785) (lf 5436448785)) (lf 3162391) (lf 1117024659922944112)))) (node (node (node (node (lf 11074117765) (lf 8855247882485865283600) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 909801896485994504) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 747687703600218148) (lf 1744981) (lf 1744981)) (lf 3473695)) (node (node (lf 43432789811215) (lf 8043555122140730982430) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 6125057700878335901710) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 13154009156) (lf 8389369941) (lf 8389369941)) (lf 3359063)) (node (node (lf 118209782161559) (lf 9529729038) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548449) (lf 1098969576328445972) (lf 1548449) (lf 1548449)) (lf 1925295) (lf 734172511369134104)) (node (node (lf 87971601793174) (lf 5534662808028219293704) (lf 87971601793174) (lf 87971601793174)) (node (lf 1679437) (lf 82471559774230) (lf 1679437) (lf 1679437)) (lf 68727732019293) (lf 918833290969448500))) (node (node (node (lf 22541666230281) (lf 8043618169236979400728) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 9395404812) (lf 3288719377) (lf 3288719377)) (node (lf 47834326425623) (lf 7305793448880598712356) (lf 47834326425623) (lf 47834326425623)) (lf 3195187)) (node (node (lf 927828394321764490) (lf 8043681222930297585694) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416524441) (lf 107761669537806) (lf 12416524441) (lf 12416524441)) (node (lf 1777873) (lf 134156257230956) (lf 1777873) (lf 1777873)) (lf 3342701)) (node (node (lf 101715094462601) (lf 88520752775190) (lf 101715094462601) (lf 101715094462601)) (node (lf 954875284611965122) (lf 8187691028) (lf 954875284611965122) (lf 954875284611965122)) (lf 68727597867061) (lf 734173611149213724)) (node (node (lf 1315079681447624741) (lf 882780298318872584) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1062963875027697860) (lf 1098960780638715926) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3260675) (lf 963872585778118714))) (node (node (node (lf 900812294652559497) (lf 6862945485923151052828) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686353) (lf 108861046964236) (lf 16174686353) (lf 16174686353)) (node (lf 5973286937) (lf 1098968477220110372) (lf 5973286937) (lf 5973286937)) (lf 3178821)) (node (node (lf 114908697043081) (lf 8043735278220454035508) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124061) (lf 882787994900283412) (lf 4094124061) (lf 4094124061)) (node (lf 16644964552) (lf 134148203888690) (lf 16644964552) (lf 16644964552)) (lf 3449251)) (node (node (lf 120407194837147) (lf 11141128230) (lf 120407194837147) (lf 120407194837147)) (node (lf 117661167575234) (lf 1099008059235991572) (lf 117661167575234) (lf 117661167575234)) (lf 1135043461982863572) (lf 837759151492251678)) (node (node (lf 95668787273890) (lf 6125012661583527231496) (lf 95668787273890) (lf 95668787273890)) (node (lf 14027448463) (lf 108861986488346) (lf 14027448463) (lf 14027448463)) (lf 3326221) (lf 1080977171206242382))) (node (node (node (lf 95117487743115) (lf 8043618171436002656284) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098981675520925860) (lf 693632409685622798) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626206978075) (lf 9002902911963730853926) (lf 67626206978075) (lf 67626206978075)) (lf 3260747)) (node (node (lf 1237015) (lf 725156514947497992) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 747687700647411732) (lf 16980091037) (lf 16980091037)) (node (lf 139104127639725) (lf 1062960569982271562) (lf 139104127639725) (lf 139104127639725)) (lf 3383707)) (node (node (lf 103914386186381) (lf 108862456250418) (lf 103914386186381) (lf 103914386186381)) (node (lf 14564270277) (lf 747680007018823702) (lf 14564270277) (lf 14564270277)) (lf 13872528070710125068344) (lf 810742501865848876)) (node (node (lf 12416524453) (lf 91268592222216) (lf 12416524453) (lf 12416524453)) (node (lf 14027448525) (lf 7453376403172240179226) (lf 14027448525) (lf 14027448525)) (lf 3326231) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 1335429) (lf 5829873768000938803216) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 747672313121783816) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 909811792627712026) (lf 16174948557) (lf 16174948557)) (lf 3522841)) (node (node (lf 112711552868493) (lf 8043699236229295472668) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 5682272792713718054926) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 91267653058598) (lf 67626072694811) (lf 67626072694811)) (lf 3490125)) (node (node (lf 47832447000599) (lf 891801246032773128) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 90165456699412) (lf 4228309023) (lf 4228309023)) (node (lf 139104127393965) (lf 129750560243794) (lf 139104127393965) (lf 139104127393965)) (lf 774708755769425936)) (node (node (lf 1302559) (lf 108862456348742) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 108861718052886) (lf 1663051) (lf 1663051)) (lf 2039993) (lf 981891932693938220))) (node (node (node (lf 2617319431) (lf 6862891440528599253016) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280693858444) (lf 882780301943144456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762089264516544363790356) (lf 107763145932836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3309861)) (node (node (lf 9961593105863934074886) (lf 6863008537417445982238) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8120639541) (lf 738668409717555214) (lf 8120639541) (lf 8120639541)) (node (lf 6376087639) (lf 13288226886) (lf 6376087639) (lf 6376087639)) (lf 3211615)) (node (node (lf 963857191877664914) (lf 88520752545812) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1614019) (lf 13556596756) (lf 1614019) (lf 1614019)) (lf 13577380161132188794928) (lf 819744752580083736)) (node (node (lf 270365) (lf 7231763262812585050120) (lf 270365) (lf 270365)) (node (lf 100344827939109294114947084) (lf 882787998524538902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664527037) (lf 981891933230809140))) (node (node (node (lf 9740205143287027277830) (lf 6641539521041959993372) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7583703081) (lf 9002686724887965515788) (lf 7583703081) (lf 7583703081)) (node (lf 14430036119) (lf 891802891676336164) (lf 14430036119) (lf 14430036119)) (lf 3359031)) (node (node (lf 9346855575561) (lf 8043744273325080887326) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624059232283) (lf 134149948997646) (lf 67624059232283) (lf 67624059232283)) (node (lf 1925315) (lf 107757643006002) (lf 1925315) (lf 1925315)) (lf 3482023)) (node (node (lf 7969822190145161576584) (lf 10335035418) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 47834058006599) (lf 107760327360532) (lf 47834058006599) (lf 47834058006599)) (lf 1675405039931916340) (lf 878304192388087836)) (node (node (lf 774711505958748292) (lf 74774978134024) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535523139599) (lf 738675006787321882) (lf 44535523139599) (lf 44535523139599)) (lf 3449251) (lf 1135009371618508858))) (node (node (node (lf 13624270987) (lf 6715398554930970476572) (lf 13624270987) (lf 13624270987)) (node (lf 168229171806259) (lf 9396240396) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564384921) (lf 11140743206) (lf 14564384921) (lf 14564384921)) (lf 3342661)) (node (node (lf 7674638256168252833928) (lf 8043708259921224646714) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 82471559544852) (lf 8389107757) (lf 8389107757)) (node (lf 1941739) (lf 891820486546735172) (lf 1941739) (lf 1941739)) (lf 3219847)) (node (node (lf 8043618172539944263826) (lf 13154656324) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12101460473106039095304) (lf 693636811490279446) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16712098007) (lf 981891931754414110)) (node (node (lf 26940786647049) (lf 693629117593239560) (lf 26940786647049) (lf 26940786647049)) (node (lf 936862535504150670) (lf 10335764506) (lf 936862535504150670) (lf 936862535504150670)) (lf 3457297) (lf 1117009266760155220)))) (node (node (node (node (lf 1597579) (lf 6346391609265000529936) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 111059801817096) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948497) (lf 9003074042152501477402) (lf 16174948497) (lf 16174948497)) (lf 3293467)) (node (node (lf 7527046280383705464964) (lf 8855419025868775440412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437260579666835947542) (lf 7453160223793056235534) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14698496154) (lf 13556596786) (lf 14698496154) (lf 14698496154)) (lf 3195219)) (node (node (lf 10256777031044749778950) (lf 88519813840904) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 516145) (lf 11140382740) (lf 516145) (lf 516145)) (lf 1135037413930401964) (lf 837759150552727568)) (node (node (lf 34636696870927) (lf 630578715964833800) (lf 34636696870927) (lf 34636696870927)) (node (lf 181425459003467) (lf 134150485868566) (lf 181425459003467) (lf 181425459003467)) (lf 207816020156474) (lf 837765199141748782))) (node (node (node (lf 4764852231) (lf 6641539518842936737816) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 909801897023062024) (lf 1433647) (lf 1433647)) (node (lf 16376332501) (lf 129753378816036) (lf 16376332501) (lf 16376332501)) (lf 3506473)) (node (node (lf 113809185431691) (lf 7600896314765679738910) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639157) (lf 91268994875406) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 13556662346) (lf 6376054815) (lf 6376054815)) (lf 3440993)) (node (node (lf 1253401) (lf 111061479538708) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 999444) (lf 46734412161093) (lf 46734412161093)) (lf 1974481) (lf 918823944382414872)) (node (node (lf 1319069) (lf 639585922064695304) (lf 1319069) (lf 1319069)) (node (lf 130306155323595) (lf 909809593604456470) (lf 130306155323595) (lf 130306155323595)) (lf 139104597409980) (lf 837769597188259894))) (node (node (node (lf 92919001391241) (lf 7600770212876601507868) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702673) (lf 738667312890281996) (lf 11879702673) (lf 11879702673)) (node (lf 5973401673) (lf 9002920925262728740900) (lf 5973401673) (lf 5973401673)) (lf 3375425)) (node (node (lf 82209907429036952849072140) (lf 7822230227550390878248) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11585104751533025091610) (lf 1098956382189010958) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1597603) (lf 1098987168514752562) (lf 1597603) (lf 1597603)) (lf 3277173)) (node (node (lf 50029859676187) (lf 747687708901818404) (lf 50029859676187) (lf 50029859676187)) (node (lf 5839118407) (lf 108859839004692) (lf 5839118407) (lf 5839118407)) (lf 136905641320629) (lf 954852741669879836)) (node (node (lf 30239724216359) (lf 7231799291609604079624) (lf 30239724216359) (lf 30239724216359)) (node (lf 100948774286038799349235726) (lf 7453232287984164061210) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3178761) (lf 1117002669690388552))) (node (node (node (lf 42333143965709) (lf 6863008536317934354460) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 7453376395475658784780) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885001) (lf 909818389160411174) (lf 16711885001) (lf 16711885001)) (lf 3424585)) (node (node (lf 46731190542357) (lf 9150566947541339553850) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 84665750994964) (lf 12685107357) (lf 12685107357)) (node (lf 68727060930637) (lf 107760327475268) (lf 68727060930637) (lf 68727060930637)) (lf 3342715)) (node (node (lf 1286173) (lf 13288611910) (lf 1286173) (lf 1286173)) (node (lf 110514274869385) (lf 90170020102166) (lf 110514274869385) (lf 110514274869385)) (lf 16711868599) (lf 837761900606865448)) (node (node (lf 92919941079177) (lf 7231862342004387381256) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965263) (lf 84667898675226) (lf 7583965263) (lf 7583965263)) (lf 3277077) (lf 1080983768276009050)))) (node (node (node (node (lf 9463472261) (lf 8043492064049366286352) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 9127804936) (lf 130304007577765) (lf 130304007577765)) (node (lf 185823237144659) (lf 7231871364596804927524) (lf 185823237144659) (lf 185823237144659)) (lf 3490077)) (node (node (lf 1171471) (lf 8043537107742221467678) (lf 1171471) (lf 1171471)) (node (lf 12416639127) (lf 7453178238191565750286) (lf 12416639127) (lf 12416639127)) (node (lf 8389369947) (lf 999474) (lf 8389369947) (lf 8389369947)) (lf 3342675)) (node (node (lf 118207768879251) (lf 88520215658510) (lf 118207768879251) (lf 118207768879251)) (node (lf 96718788214909369626001440) (lf 909818389160312852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1974447) (lf 954852740864573456)) (node (node (lf 86441664369572614550765582) (lf 8707493781512778776584) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8634004080183119200394) (lf 909809593067388950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2072701) (lf 1080959579020197934))) (node (node (node (lf 1122313) (lf 6862999526919656341528) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 1062924287038291976) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 909817289648783396) (lf 48934106587207) (lf 48934106587207)) (lf 3522861)) (node (node (lf 113810124955787) (lf 8855274911780210950174) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622761) (lf 8707610878401625505806) (lf 12416622761) (lf 12416622761)) (node (lf 778321) (lf 15838576722) (lf 778321) (lf 778321)) (lf 3539297)) (node (node (lf 84628054252200188107210772) (lf 725164212468531222) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 178126521434181) (lf 5503336468) (lf 178126521434181) (lf 178126521434181)) (lf 2007283) (lf 1080953530968047640)) (node (node (lf 1368227) (lf 747672307484491784) (lf 1368227) (lf 1368227)) (node (lf 114912724033677) (lf 1062931982679949334) (lf 114912724033677) (lf 114912724033677)) (lf 3162371) (lf 918836589504331834))) (node (node (node (lf 900803498022609028) (lf 8855148809891132719132) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686381) (lf 8707610877302113878028) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 90168141430820) (lf 8120901717) (lf 8120901717)) (lf 3506497)) (node (node (lf 114908697059465) (lf 7896044232040197341236) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 738672804676943892) (lf 1548349) (lf 1548349)) (node (lf 16712081577) (lf 1098989367538040882) (lf 16712081577) (lf 16712081577)) (lf 3375481)) (node (node (lf 1270064576834273307) (lf 1098968479837356068) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 118211393167559) (lf 111058862293012) (lf 118211393167559) (lf 118211393167559)) (lf 139104933028021) (lf 1116982328255512604)) (node (node (lf 3691307015) (lf 8707538817509052563464) (lf 3691307015) (lf 3691307015)) (node (lf 14027448523) (lf 747682208726433818) (lf 14027448523) (lf 14027448523)) (lf 3178765) (lf 1135019267223158860))) (node (node (node (lf 1207006483456327693) (lf 7600896313666168111132) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 134702591025317) (lf 9003074034455920082956) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 9002893904764476096550) (lf 1794139) (lf 1794139)) (lf 3162443)) (node (node (lf 1243039678521868309) (lf 88520216551438) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091061) (lf 1062934181702746132) (lf 16980091061) (lf 16980091061)) (node (lf 1639378441600868428) (lf 108859839103046) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3473789)) (node (node (lf 85835946946058649289785356) (lf 1318994) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 119310502125705) (lf 9002749780780306956310) (lf 119310502125705) (lf 119310502125705)) (lf 136355683942582) (lf 963862690173468712)) (node (node (lf 11342766217) (lf 8707601867903835865096) (lf 11342766217) (lf 11342766217)) (node (lf 7583965257) (lf 7453367395972985421850) (lf 7583965257) (lf 7583965257)) (lf 3211543) (lf 1135039058432458864)))) (node (node (node (node (lf 13221601413) (lf 8043618164838932889616) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 74772294025224) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135158341) (lf 8707610890496253411364) (lf 64327135158341) (lf 64327135158341)) (lf 3490079)) (node (node (lf 43433863553039) (lf 6862972508620426952734) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655849) (lf 90169483231246) (lf 3825655849) (lf 3825655849)) (node (lf 6241820701) (lf 129755526299716) (lf 6241820701) (lf 6241820701)) (lf 3424599)) (node (node (lf 100615985488019) (lf 10805690382) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515697) (lf 91267652698132) (lf 1515697) (lf 1515697)) (lf 1695919) (lf 734173610880778264)) (node (node (lf 87971601793166) (lf 5682236760618164142088) (lf 87971601793166) (lf 87971601793166)) (node (lf 59928551710789) (lf 7305793441184017317910) (lf 59928551710789) (lf 59928551710789)) (lf 68727732019261) (lf 927840490224205876))) (node (node (node (lf 40133852274697) (lf 7896125281440327368728) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 1062926485121302540) (lf 7583703087) (lf 7583703087)) (node (lf 12617996333166656897046) (lf 7453367401470543560740) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3227955)) (node (node (lf 927837190414786698) (lf 7896125284738862252062) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622825) (lf 108861181181966) (lf 16711622825) (lf 16711622825)) (node (lf 1777825) (lf 15838691436) (lf 1777825) (lf 1777825)) (lf 3285391)) (node (node (lf 119307280507017) (lf 88520753037334) (lf 119307280507017) (lf 119307280507017)) (node (lf 918844288368394372) (lf 891820483057057812) (lf 918844288368394372) (lf 918844288368394372)) (lf 66528305913909) (lf 878288799225069596)) (node (node (lf 160531650773029) (lf 891787497707831304) (lf 160531650773029) (lf 160531650773029)) (node (lf 936861435992506508) (lf 90170288537626) (lf 936861435992506508) (lf 936861435992506508)) (lf 3293443) (lf 981886984287633466))) (node (node (node (lf 9597722763) (lf 8043537106642709839900) (lf 9597722763) (lf 9597722763)) (node (lf 8855234388183685070992) (lf 111060070252556) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120901657) (lf 11140481062) (lf 8120901657) (lf 8120901657)) (lf 3195205)) (node (node (lf 6493974569610265067656) (lf 9298122882434240004148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107771) (lf 909809593067159572) (lf 8389107771) (lf 8389107771)) (node (lf 16644964520) (lf 8187953202) (lf 16644964520) (lf 16644964520)) (lf 3473785)) (node (node (lf 120407060603027) (lf 891803996489564198) (lf 120407060603027) (lf 120407060603027)) (node (lf 117661570228418) (lf 129750560243732) (lf 117661570228418) (lf 117661570228418)) (lf 1135043461982863540) (lf 878304192522305566)) (node (node (lf 100066833784994) (lf 84671522357256) (lf 100066833784994) (lf 100066833784994)) (node (lf 13893198023) (lf 111061009776666) (lf 13893198023) (lf 13893198023)) (lf 3211535) (lf 1117005968225271886))) (node (node (node (lf 112709673787531) (lf 8855274910680699322396) (lf 112709673787531) (lf 112709673787531)) (node (lf 134153036562613) (lf 738668406630416398) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626341195859) (lf 891803993872318502) (lf 67626341195859) (lf 67626341195859)) (lf 3293515)) (node (node (lf 30238650343447) (lf 725157614459142152) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 11006148628) (lf 4228341815) (lf 4228341815)) (node (lf 130307900154029) (lf 1098989367538106442) (lf 130307900154029) (lf 130307900154029)) (lf 734170311808974864)) (node (node (lf 87971467575436) (lf 10805198898) (lf 87971467575436) (lf 87971467575436)) (node (lf 13490495625) (lf 8707610882799672016918) (lf 13490495625) (lf 13490495625)) (lf 1693423836756377656) (lf 819749701120606252)) (node (node (lf 11342749833) (lf 7305658325498614562824) (lf 11342749833) (lf 11342749833)) (node (lf 14027448521) (lf 891797394118197274) (lf 14027448521) (lf 14027448521)) (lf 3408153) (lf 6346364587667236257808))))))
set_option maxRecDepth 524288 in
private def p23670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116433a46b5835236fa1d5c49b07551aa62d88dc68d4716cc6be465b834e366231ec2b10c7915fe2d9857e8af716cc2bd4177834e05da0bdc1a702f5032e0d580ca819b06ac066457d8b6615f2069c1ab01a5033e0d580ce8a4b16d4292413b835204ea09bc1a9026d04d60d48134827306a409c45a18b6216822d2c5b10b49168e2d885a28a4f16d429346378cb618da339c6b50d45193635a86728c3f1ad430f45c38c9a170a322c64d0c89184632686108bfb19342fe45f38c9a17ca2eec64d0bb9175632685d48c1f1aa430745f18d5217c22edc6a90bb51a2e363868a8d0b1b1c34246398d8e18e234fc6dd0d3d19be36e866e8d071bcc34146b18d7e1b3a306c6bf0c1917be35f85ee8d5f1b5435d45d98daa1762259c6e70965174637385d08d5b1b9436644bb8d6e12ea355c6b109751a9e35784ba8caf1ab425d46558d5612ea259c6a709650c5e32b83168b6f195418b40018b6e00022e1c5c3000134a61938d28832b06940ca40d1835603420cbc1a5032d36e60d98dd09b63007c6d84db5836236d21a0c02106810b8e1718db89b5b06ac6d6452b8b6a14aa6b6c4691ad90efe20283be9aa70adc6a940e78366039a070c1b301c1037e0d980de81cb06cc072433f864e0cfa071c1b301c505fe0d7817e830706bc0c1439786560e5a0d0c1ad034106760d6819c86870c9c1a1433d864e0cf21aec32906b90d6e194835a87370cac1cd4149836205220a2c1b1028907760db81dc87330cac1cc41df836e077a0edc1b703b5071e0da81c6839706d40e5419f835a067a6c7c1b31b9d1b6e1938d8e8ca707ac18b86530c571b743154659862e12ec36d86588c9f193c18b4ddf862e196c32c4ddd833202f26edc3e51a79376602f80d5011d34760328d1c9baf0b342ca45bd8b7a00026eac0c7014d16e62dc80008d431a2c36386a08dd71afc3754dd389120e4268ec1990185178604e809f114102ae0c4802b0156000468e85e08ceb069c07782a90275181e09d83670cea181a2a8c55109a1374612a80e29b9f103c12e80e49b9b0bf42d64d6987fa35a26e5c405098514a62da8528830b06bc0c24dc984aa08a26e3c2e90b45363e00d8d8e9b8b118c6e1c3ff0985370626a84d700b10eae19783f3075536fe2298101026d36f60d5806f094605ea6ddc1a705ca01b40bd4db98b6212742a085a49b6f09bc13a8b328bcf0ab422f84bb0bce04da6dac467028936ce15581ec9b630ecc031808c8ceb196c33a4daf8d9217a635a85e89b5b09241fd80ce9b5712946cc85a50df2185e35a86169b5314dc2684da7865213426d2c33b0785368e1668d2c9b430dbc02b4d8380ca360a6b0c1a9094a03b46cc462d8d8e18b237ec0e91ad5180636e86008c93194c18b45cd835204ec06986010dba1792148c6e30522173432446478dfa191a0bccd6102f1367e37086058d6a18126cec0670029366e08e81469b330ba40bd4d7d8a7a35f26cbc4bb0bcf180436e86ae8b9317242f346198dfa18626cac4171a56098a6c9cd79066d07260da81c89b23362c19a4d8f86fe0cfa6c6c3391b1735e40e045eb8b9a17aa309c6130de617fa362c5c90d8901f603e80148ce31b7c36386709b0f361c1b44d8983720a126c3c32d086518c62e686309b0b07141424d8381d200526c0c063002935fe03480148a5709241fd852a9afb0b8c2d246f18de61bc26bdc3310cce17140e14d798c4e199635486649aef17343034d7588361a4e00086930d7e16f22e7c6e50b9d35ce13a81c290cb120c20c42e785ce0b7c16d886485cf218417388829ae30c5c2bf85c70ca535b62028d6c9adf01840474181835e0602359c4bb0d6610a20afc2f5035e057c0c04d0d863e34326b6c33b070935ae030801482d311a4217416782d2002c0b34d63864e0ffc6b184c3072611a41a143bf86760efa6b4c39307cd194632883169ac70ffc6b184c29acf0c9c1a04d65836a06dc1024d6386d60f9a36dc5cd0d6d18f60ec829a8bef18f42fb45c78b8e1b6a6b0c4bb0c261bcc35646338de618ca359c6ad0d331bcc34c45cb8b961acc25d4d5f85ce128427a8213075618d4343c6b50d0d357637385f69ab708140f0c1b703c1356662b848518a1355e20c81591aab1a44305c6d50c15354e0e282f304f9050e0d88142833706b40cd4d51883619ee33d85f6828f06c40a34679864e00522efc5df0dce19e26a7c4191a9b0e3c6a5c6290d21352636a85e09a8f0ca41ef839a86b30ca41ac4d458de6184a6a1c5b50a52350618b86c50d8e195269fc6910dd31b54374435f801e0d7a34ec6fd0d391a2637e86889a7b0ca41af46958832170634a85490b821b4235cc6e50d7117ee35f85fa9a53017c69445bf800217042df4d3b8dce177a68fcd1f072116ee2dd80008cf71b9c34746298daa19ea2e2c5c50c5134e6195801f07660d0a69bc65d0d19344e0008d13038517b637285ec9a6b05c40ab4d3384ca34ac20c4d318d521a52697c6bf0d2534b620d82671a571a5435486428c7b1b9c31e4d29803e0052693c17101f5349631d86218dca1882691c26f04c9175e37285d68c831afc3204d21871e347e000867b1a3b1b542dd4d1b9a320cd233fc6a90cfd346633b865d8dca197268bc05f01aa02fa68ac1c10002344e31086e50b6d34460b8807a9a1f017c00a466b8dce19aa686c1b70471) (q (ReplayFast.packedGroup 6 0xecc00f8e9f07323c6c6b1833e9d3b07dc0ef805b09c60acc7674c4386460c740d781b31d392c2e1ad8d3d06c210d478f4b0196022c2c2108c429c230e7c7088df49603107c2118b009edf0de46f54f6d8c1605527b5c1230339022604481849ed30954073442b8856130a7b3c3b107313d9614c8f049ec70d741ff8d3c9ec30bcc13d4f5f85f6092c11146698cd20d527aec39907fa0e6a7adc5bd0bde19047acc0fb02a209927abc68107213d5611387829ea70cdc7a8c6631a5e3d3e21084189e9b13ac1cd4341864e0d027a5c5ef0c493d2600b8d0e9e8f120c69fc4191a7e164a7a2c36d09c13d0e0d981af063a130419183bd012208940d981af003a02327a0c1ad0362111c0934415883e3c7420a4f3f8b321a5279ec1b3035a3cee1f080bc9e73166421282750a9119e633c82649e6f16042af4f358c520e2a799c6010c913cc617485a09e5f0c741684e8f8b02138a47ec1b30362078c01e805d11f919a674786688a23144426e4f2d888e0d72795c5d10b713ca615b82af03bd00ee2f886650b7e03e401d83369e4f007410f81ca9e4b121c20d454f86f20d6a115c4df0576153c13f4227844e0c6c1154e01805e0f2c7004f2380b60154231840d09853c8612483fb0a5108762438418843711a4230835c842f087410b8324842b085410d83249e3f105c78ecd37066d0dae1b5835c9e37019c1f083969e3315d469e4f1789d60f8c1cb4f15887a105a789c1ef003239540e48e951e23077c1578e729b8700841a18e8108d2370a787c35b1dee34f2786c3a106693c2e2cc85489e13120c7184f07803207bc7814f05846e078277ecefd00913c0e0e382f303913c0622381289dff0bd40494efd8baa199a77dc13100953bd62418ef49df307dc0ee4ef788c6372a77ac3911a96106a779c12303413bc612982ed06493bbe21283369ddb17cc34b4eeb836606c400c81ef00a93ba677283389dcf0e7419c4ee59a6e1062771c50b05ee16aa770c3fd1dbf11842614edd873e0e3276dc2f903013b6631982109daf030405f812300ca0672741c3b11d053b5617d85070b593b4e23982c102913b46231847102513b3e23981449d9b111c69e4ecb85ee16b2764c52d0a413b1e296850c850707d414a81de85030a0c18c82809d8b3ab44664ec3829e220a760c3391d7f19943684ebd9a621b4275dcde50831362e6c583369d730ecc36d489d910e23040a688e49133210c44e815111313ade06a80569d6b0ab422f857f1d6714a436286de9d6305bc2f680fa9d2f0e441e28e971a793abe14682629bbb01946ee4ead91e205344494dd9802e3762755c48508313aa62e386a69d4f107c19b4ea58c82098a6d1c4871b453a8e03380c29d4322cc453810710613a7e03183b3072d3a76112808a9d3706dc2684e9580323a5274cc18502c505e60d382e500e605e274bc43508353a560f781c69d2709d40e04e9189ce1342747c65d066d105620f84149d1b0e846df411f823e0672745c52b1b5e36b2744c483083535362418d4c9d0f07bc0ee4e8589d2018c1da83969d0713a41cb4e8180420cfa029c053057a052273fc24f01cd37ce1178df29cfb0d841ae45dd8bba1a0273dc28703bd39e60f881de9cef027c0684e758056373a739c2f304960c9271dc41f0a910cc619886610c520e341e28e3b1a7939c6000865d1c9d39be23681449cdb10041ad4e6b804e170a734c629071d399e21a8d3c9ccb148412e80be9cc7108458a4e0d9c1a37d2730c1fd04ee07226dcc4091b71397e1b08e3886630cc41b0835d1c7710d471d4e5d83fe0de42704e5b882e39661b08e57886a0d7272ac1f103b9394e1ce83429b8f0db46e34e1f86fe387a728c38f0cee197419c4e4f873e0ce2726c0251b9f16ec71c86291b9d392e13380958c8216f2048c09500060242724c4930671139628c84e49c8b39140464e4787b60dc41ad4e4585f20892721ce0d0671390601585c29c7f199433f83351b9f373c1c64e3d8cba0cd271dc4170d221a34314865d071a373c1984d4d9a9a106a71cce0d066938de01285ba852707d414981de9c6b00942de4e3386c20cf2718c3911a961062119c23303e60772717c423082d38b66a583909c57006c02c4e298d26105a713cd3d06ba0f141b08d1b07190dbe00d836f1acd389615686589c470db41ad4e2183ca06fa70fc01b1acd387630f83169c371a2c3554e1986da0d7270bc477083538561378b1c9c270e7c6fb8e119a320e32707c26f04c5383632e80009c17008c2e14e0982620094703c1110bf616f2702c0230b7d380e2df864304c538062e18681071937fe0cc80ba9bfb09c413146d98db21bc42d04dfb8d5a18ea6fcc64504c537de1cf833480f3031c03c4df5873e108419c4df3850e07826f8c6bf1bdf0e4421a8ded878a34f26f5c48506b60d741e284350722352c35f4de9878a18a41c84de7804a16fa6f2cd310c4d378e11b81dc9bc30f941ad4dd184da36626cac42304e236526e7c3611b8f0f141ad4dbf88421b926d5c023018e16ec2ec80789b33098c33ccd2503850186030801f0cf135f62cb852309ed1bce01083428d8f0ca40da86c68dcf00840e546e5882e1b7669b83388dab0ca437e46cf87460e32366c6450d011b1e00e86fc8d7f121420d46bb8a4e1b14355460788ba181a2f3c1a90bcd1ade0d38daa8ceb) (ReplayFast.packedGroup 6 0x13042918249051e14e42d78ec30d5213bc27888ad1132109c458822d11460a946b0887b00d63694455422d835a06cc4088321063a08b403580d3007a0a140e28894845b0c742608323045a0f0c0e2833b09c1109e0d681b3102206bc424831d064603bc2a0865b114601ac11681b9038a225401e82a903d90a3e0d681b3102206bc424831d1e6222ec2d785550aae22c445182a505c221ec44940c1836606bc0c6814f101203240d6828f10fe145c28a88690182026c492428f835e06340a78827019206b40d884271ef615b42b5828f10dd109e0d981af029e20241fd82490b6a12ac41381a308be109c0d7831d092e16b444144278b960cce3648528831b06b419988b5031a23b421385e78612147628b88d4884f06bc199887d035a22d40c688ed0b3e3ab417484a5036220f421388ef08be0ab423e851c8b3b239c28c88d48a3b06cc40f81ad116a068c28b851511aa239c11e84b107e219620c9c6d90af906360d88333107a109c477847d035e21f40d9881f035a22d40d1831d031616b4756418b8492117c15682e90316064c0c8818d062e17a4302859c83170ba425283fb0492117c15686590976063c0c585eb1b5a05c42f3442788fa0ccc0d8883d084e0a84316447d819223ea213c3330d36109c23e81b1107a06bc43e81b3103e06b445a80c903460c7419183170ca219242f486050b9a1bc431588e30c2e234401e867511d214742d78ead09aa129435481ed11da06e41fd84f101a6234c035822c8c2f0ccc34d842708fa185a34dc1ad116a0c1c316c56d11c1109e0d7833310fa06b445a831d05c20ba446c84271d59185e0d8883d035e21f40d9881f03460c5c2e684db11c5173630285e908ba21ea28ec5390aaa3ab425285a088fb06cc40f82450492234426b88ec866706b47bb847d029a0ccc229845f118e15ac465449f835a0bfc2b688a8866706b423e814d0366205c16e8f770642068c18e8333112e00f412282a9093e23242da83fb0a3a0bfc454856d1196185c2e680d301da179445285c70c5615f46d985391b11185e1548245007a06b40d7831d064601ac0368171113204ec1168603037218b46d9451d8552091401e83170d3e17a4352449f836606b440b81a30a2a145c46180c111420fc42f0830111ee3dca199c1ad08fa05347bb833305420ab4454856d1195109e2ab85ae866711f40a681ad06660c0417f88a1115214740d687650ece15cc268433388fa05340d981ad102e0ccc11e82491ef90cce23e814d084e06cc0d6881705ba3ddc0d18649062e18042f4887b117a0ccc26d88ca866711f40a681ad066622947bb81b3102e068c21382dd0c92180418b85e910f622f426c88c90c2e377c34d86fb063a22442d785390ab6231424f88928667068c23e814d084e0b7432486011eee03b4199813a912703bc09d8dbd085200e471c489188fa0b740a680c9035a06bc7bc88cd0d52168429e84f10a7222946a9889890f700fc1fc86e382761a960b880d2884f06b42da85b31192135c4654333835a11f40a6831d066616c42d688cc866711f40d6814d1eee06cc40b80390b86199c34b803f117a03b416e80c9034606bc6ef8649062e1a6c3008617026e36f444e8427118a0ccc19d8982884f36f40d981ad0982127c6dd817b00d636ac1e183c1122e0cb40338f3b084e24b421e841a8d3f00f41228f33027511f60d7847d1126167e18e85ac88fb06b40d7885506063ddc16f847d11220ab422f85b1035e06cc40681a30afe1b8c6ef823d049221ac28b888e88fb06b40d788551eee03240d8856d0ad621c4147c12b01fe2512064c1ad035e06c4147856d0ad604ac064847d059a3ddc2cf814d111a21c4086893c8b3f06b40d8812b1152231c083893c88fb06b40d8812b063a16b445a88f111d6238408689410b3216044a140c9863a16b40d681a3036211f424384810dbe209c76185b10192053c7ba8ea11166114c21fc6a70d3e10fa064c5b1035a06c409581b3034606bc424880910de21ec07f82a1060e114c21f89410d4a1a742cf8d770c9e195406481388dbf06b40d78f80851f0c742d681ad035e0a3c36f8f8182a605442c5885a8dbf06cc0d78f7b0dbe3dd40a7880907f60fc443f88778a2a21da36fc6df104d3dfe0d981ad1022092445b4f7b835a06bc45c814f11013b0e0d681af1d853dd60d981ad1022219e1fd83f1116e14544574827835a06bc0d88827029e20c236fc48108fa068c754459d9b5a05c409b42c78366068c0d781b110fa224c448880d105a223c16382cb0b620ab422f824907f6377c37186cb0afa1664293428f863a16b40d681af1eea0b3416382cb0b3a0a3c323c891029a232a147cf770366068c0d785b3055a117c2bf86d70dbe1b8c32386c51bbe3dec7548f7f029a12c4257818d101a2224446828f047a147c2ba88669eff06cc0d688171e4208f47bec8c90a2e22827bdc1b3035a3dec0a688171e420fc4464851511853dee0d981af101a3c841f8888f12f31454444459d863a16b40d681af1ef2224c2ce89789ef3053425288cc9eef06b40d781b1106605344164ea98b660ab422f8ea90afd3dd60d981ad034606bc0d888b5103e23c443e883d11de16c425282ad08be15fc36f86e10d8a3c84476851511ce12c41f885ca9ee703442e485b69c3b03fc1508e1d032d3b0e76188ba9ee3))) (q (ReplayFast.packedGroup 6 0x1364295869e89fb16bc0ba8f77029a062c109817b093e18bc22f81ad035e0c0445081b3102e0b7406084ed0346145c34f83fb09fa226428388c100de128c28e86c90bd21a1c2e580cf074e0f3428f88c28a3b06cc0d6852b102d13f61fd806d042218cc3608526842706cc0d685af02ea053440b80c1035e16d42d8869f119a140428188c1012201bc47a418b836606b42d78175029a205c11e82491142145c34f417b835a16bc0ba814d1eee05ec15082ad05ca22a20bdc17505ba068c2db86510d8a05ec0c585af02ea05340d681b3102e030427685270d3e145428b85e11185062e0d1817505ba19440bd85b70d8a17240d981ad0b5e053440b80c109da06bc067806d00de226444e85050a521a7a0bdc1b3035a16bc0ba814d102e0b7406084ed035e0fd41fd889d0d3e141444c806d1db105d606081750f7e1f0432d4175836220f42ce862f0b6606cc40f81ad116a16bc0d1831d02ea23b40c5821282eb06b445a85e70b3a18bc2d9855302f605d40d9881f018213b40d181af0a3a377c27e86fb11a601b448a80910a02192425285a48a3b06cc40f823d0a3916762a9817b02ea06cc40f81b1107a030427681a30d36167447c85a111da135c26a88d100ba00f4486459d8f7e1f0432d80c08aa706c441e82a1055a18b4172c56d0c5d05ee18e853902f6084e2d588f082f70b94317853b11d214f446c81b1107a0ab42a981b3103e05ec469806d048614e40ba85af018213b425f8321063a0a1421981b90676084c47185cd0c690b960d9881f02f6234c12182e511da16c40ba81b1107a16bc0d1869b09ae135446888e30552173418b45538366207c0bd88d304860b94476806d036220f40d788e50122154c31784d709aa23f446845538366207c1fa817b11a601b41218539097e0c8418e853d0a7623644748285086606e41968d5e82f714e40d9881f06420c740bd864909fa091412488d111da135c317853d1b0a236227ec17b0c9206cc40f81ad116a030417288ed0a0a23941fa806f09fa1724067809b013a167227ec1b3103e03040bd864905ca23b428288e500de06c441e8321063a18546b0827f11b10b962d881750366207c0d8883d035a22d42d780c109da068c0c5862f0d3614ac3658ddf038b0a842b6862c82f705d40d9881f036220f406085030a0e23b4472806f0946071430a817b05ca03b446c42e586420c7413f41c58366207c1fd8249018213b40dec6c50a4d05d62d781b3103e06c441e80c106220b940ba82e105d2234c46c88f10a0623b40e2803d037a234429c8d52838b06cc40f83fb018213b406985e90d92149a0dec8d3018213f446c81b3103e06c441e87bf0f8200f401c88d10b7e071431381bd09a2154c4ab4747835e06cc406887d0b5e0304121824910c6140c34f46bb835a16bc06086bb0dc6053c3a2c75f0eba196a371c6bb018206bc36cc7450e8e196a35dc0c10b5e06b40d7815102a61cf439f865a8d4b06bc06087550ea6196a34fc1ad035e223c0a688c88cb7139c6d4462f8b5e18bc47746498b5e06b40d78ec48c8f349c2f680008c5f06b40d786468c5b16bc0d681af11c2229c0a7886e8b8309bc2e084168c57018c1cc46178a5a13722d7c1ad035e059c4a445a184920fec6a085288b3f0f8c7a645298492149a23ec24907f61aea199c45f1c490b662748063076a0e62060c1ad035e059c0608948851f07fc0e341938b0213720c6c58109bd0326156845f1ae103060c981af031a03040a981b3035a054440380c910ae0fec2da81a3063a08b479086c90b96125c2d6885a845b06bc0d681b11046114c22f88530ad621620c9c1af031a03040a88153035a064c16f82d910b63b2c4234193818206340a98151035a06bc254884f0a3e211418081b11046129c429856b10b20ab40d988070192215c1fd82490346350a064c18d018205440a981ad035e0324254819281930634060815302a20a3c11681ad035e167c42d82df092e16c40d988070362208c06481a30b961a9c37c862f0cde1684199884b007e0da4196847d10b2135c02e890e88fb14e40d681af097e14ec2198850866714e40d681af0b3e216c0d988070362208c190831d09aa136442c88410a7a00f41228db31b12211a147c1ad036206bc411845d08be212c26a8858845b03040d6818d02a605440d781b3100e0fc40c9c515109d03060d981ad01822044433847d031a209c1478f7b08be06b40d780c1109212640d18333097635dc2f585cb0dc20ab40d98811045a22bc0c985170b3e227c2be8ec3047a027c29d887b019e22c42d788aa88b335dc2f586e2866703040d6818d095222bc116c515032703047bf81ad116e0634413828f1ef6117c15681af109212640d988110192167c7908ec30d921b0417485e90de2064c35485390a7614f427784f11162228c456822d11310a3e23e81ad018206342948333051e129c2b588b2866706b4060818d104e116422e88b1115616bc26a8f7f035a22dc29481b31022136c44a803d01a617a419945af835a06cc40881af10921304035806f1b4a22b2294c1ad03662044213c3fb07f222dc26a88aa851f06340d681af0182212424c81b31022209c0d185cb0cae12ec37c862f1a8a1a642f58d77051e22dc26b84d5112a22ac12282a910f50a3e0c681ad035e030442484990366204441380c9063a) (q (ReplayFast.packedGroup 6 0x125c24a885b109a0536280852710ad04ee37d84ed035a068c0d784bb0b4601ec42d40cb835e06cc0d688070346032c25d83f507f621342828856819706b40d7813a813301742d780ab007205440d681b1035e054c41182ad0366201c2d980c10346032c44c80990277125c24a885b0a0e213204cc5af035e06b4055803902a6068c02e85b302a206cc40381b110460ab4065889908be0304276809910b604d6281847d10ad032e16d82431bbd026602e85af015600e40a881ad036206bc0a98823055a117c0d988070b66030427681a305be168c6ef86f90492090c2e5885711320fd4282884c80f706bc0d981ad100e0fd41fd884d0a02215a01cc0ab0b5e01ec0a781ad01821d1401c407b835e030436c8039835e02ac2d7807b029e209c0658495092611e443c8039018216bc055807b029e06bc0d98809013221fc1fd824900ba209c156845f09da04d40c48139037a180a01cc1af10ea06cc404803f007221cc71c833b130104d60d981af10120fec12480d10bd21b2429540cb836606bc05585af00f6053c404809910fe12ac02e882708be16cc06084ed034611f204cc1b3035e02ac2d7807b029e2024255805d104e0ab422f85b30182068c065809910ba04d425d85cb0bd61be40a68861048604ec43a850105ce1964184851710d1053606581af09da0c8418e85031d861a8c6c2886c827706cc0d78809048601c4069803f09b221ca09ac0ab0b5e01ec0a781af036604d44044099818216bc055814f019606cc0d788090956017441382ad08be16cc0d18099026b0fc443b40cb835e125c24a8ec30a0221d204cc03d048a05d425d85eb01a101ee0d681b3102201ec7bf823d0a2e227a03dc0ab035a06bc42484990366204402e85af104e117c2d980c109da068c03d852d08fa22da03dc5af015603040d684b709da01ec293852d116d01ee0d68481035e212424c84ed063a1b0437886a90b563b0a02ec0ab0b5e030427681b3035a06c402e814f02a2204441888b900f6136c26b88ab116e3dfc29586c9038a173203dc0ab0b5e01740a781ad02a2225435d85af015601740a881b1035a053c41881b3102200f412288b90ebe1d7406084ed035e109c03d80d300da01bc44c88ad09fe05ea03dc1ad0366204425f8427036220c401e82450bca17a4300866f0d9219d429388b1116e1354455845d1b0d017605585af018213b40d981af029a1b8c04c807b104e2024065805d07f60fe443f84d510e501760d981af1012217401e824500ba0342065c1b3035e202442e803d048a0aa40d68849064213b40d1831d0312063c296887f0b6a14ac2d086c90d961814318813503da06e4139828510d901760d981af1012217401e8245035a212425584bf034606c42f285e90bd619bc364852710fe135402e887311e611741b484bb065a124c219887880f702ac2d780c1035a06bc0a98171108201ec296885680f706b40d881af0b5e02ac0a988230366201c01e82450552030427681a30b6a0fec29586c90d9617a431880d101a607b40f5802d0b7a16ec2f785d9045a181415485cb027612542498d27037601ea04cc5af0156053406084ed0196136c0c581b3035a068c0d788271012212443f8873095616d412483fb0a56117401f86c90bd219342e580d106d2125424980991c85062e05585af018213b40d981ad034606bc0d88153100e208c42b884b0b6a09241fd852b08ba00fc36486c50bd21934068836706d200bc2e1866702e21aac24a8e4882e302ac0d681af094e15ac429414d835a06bc7bd815310b1032e0d780cb09ae2202065c0ab0b5e06b40d7815309ae2162055c5af036606bc055887d101a0534122824910be1a7c06580ab029a16bc0d7887d03662034124869f02e2091442f823d10d60c4c0d68855036220b422f818b027203f407f863d10e1062e055814d0e8e19240d781b3101a090c43180c10b5e21f4124869f0a0a221c25083f506220c540d6885509da068c2ff86010de21a9c2d184b1031622220bac1890322365c09c4171835e06cc406824510be06c4416803f09b222120a6c14d01560c7435285aa829b06bc0d680ab10aa06cc40681751112053404d851f10d5053605581af02ea22243248171093a222c0d685af0942227425a887d05be16c40a68855060606c441681b3101a068c70e88710ada18bc15685b7062e172430f80d1032e00dc01f8101110a22341ab8d6c82eb06bc055864902e2127444581ad0b5e128444e84b510fa0b7c2d8814d10aa0c0c0d8882d036620340d1809d1c3a21c42b6862f055a16dc2e4868b01a2033c01b803f00d622141df8d6d070e0d141e74171835e02ac43e864905be16c40a681ad10aa0c0c0d8882d036620340d181750316222404e84b11c3a0ccc0b8418b835e16bc05587530eaa145428d82c702f715942684175835e02ac43e82df0b6206b442a8303036220b406084ed0346168c37d8ddf05420ab40b8c2e510e105360d780ab10fa06cc40685af07f60fc44bc869e8197135c31740ab8b5e030427681b3035a05d47bb814d102e062c109817b061a0b2c180849f0c5e117c27e86491ef21aa437a86f70df618042e4851d0276116409c817107e202ac065451d8b5e05d40a681ad0366205c7bb818b042605ec18680c109da0b2c27e8f790c921aa437c85cd117a1bdc362803d112e) (ReplayFast.packedGroup 6 0x376c1f282371e0a378c76b805106b522de0ac810d04cd22d630681588a0f141c6f5867706c238f22f0cdbf0672199c2f986450bc122ce0c48d568aa7154c4f8489f831e227a458c5c30c9b1a5c333864c915f108432841799ba226140bc48ad8016199469888ab867209cc20c48a9829603aa453c00b1bb608dc78283e51ed6030a260c2cd19590f0e002800b07be0b941cb84c118860f0a452c4351ae922861d288a091470dd4221835c9143083c6d5437788860dda44fcf1b07c23c3a44ec4230831226612e825b00b11a8e1cf86a2912f0f2c3a38f56912b2e5c0748bec91272e4c0748be890bf107c42f4891978e03a45b945ff897a17fa447cb7101d22f12446c0e91745222e2698b7a9113212456d485790ae2b62443cc0701d22eba442c1a7035203d2441cd9f027122062e3805c90ff34c427f487d88420a1243dcaf301d22b7a43cc41f1d5521de3338681073e0e341a4833490eb07dc6f1487381d22f42438cbb701d2302a437cae101d22bd2436c20f1a2521ae131828d18cd21a613a8ce090cf107c78a4863874a390a430c42110bf12dc42ec34d0b850d4e2f6863a869b0d4c1a68f1e8df3108437c485b8842107c5ae48599a4a099242bc0e915d521562118f1490a309bc27f484f84de09b4596484b98d2083c528484981d22bb2423c421096d211669d80a49083056441ec60f0c8520e6234846d037920de137802f106316fc27f482d84da0702413c2af04f5207e1368b2a902f09b427f4811805e16fa406c43d101300cc6ba475581aa01523a9c0d501151d1e01785c28e8b166471d473f83ee1bd239ecad701d22ba237dcae501d22be237cc41f1659126624c83548d3f2bdc0748ae28c3f04bc07c46078052181a024c00500160794710869f0091136e20f84da89f3187c27c46f7887a35d237ac29903bd1b8e35784f68d7709d421186ba8dbf09c407c439380160e4c0b080bc8db3191437746cb8b863d6c34b84188d83379474946bb81f23d2c74946b786ca3bba24fc033087a127a27dc365083e13ea355c365084213ee27d83368d4b035400286a48d53121411e46a786aa170c33646a5837a05d60ba80588287050c02a46a3884a390a34fc207018a023a34dc41f08422d3233ac4230509050e0a1814508e20162337c461085919666f48d3c86af153c0fb81dd03be15bc1ab46518cca34c4326ce5b066d192621a84588c6f0e7c6e74635891a0e6a319c00506f2016a318cebf1e7118be01985be8c5b12146a7462389063cfa30fc6af0c450f3e32283ce82bf057c049461589a62a8a04ac09504c9181e1b28e388c0b00cc1cf84268bff0ef404945eb83ee077a2f3c08d1db6023a1bbc37706b917967ae84c28bc3098c08380f88b9b199c19b45af91ae228c08088368b4b0434083882e89cb023417c808e81cb093c072447988f22a0c1368ace86af0d5c27245a386ea0d720edc28703b516860e0859d9d4a1892110cdf90ccd086611082190649159635885468aa7050c09888388aa3171432284fc89ab393c1cf866709aa3632294c26f09f9135632284d48a3b37ec2a44507890a0e3a27fc6270c8613f626a81c089f7198c6978f1489b709bc20b85c10d1a188432e81c309ea0ce226ac1e31cf6098a25dc2ff0ca512e60fb805a896f1a5c333841706960cda25ac365066d12862bc8546893f170c34b86be893b04bc0254499878a385c1cd44978cce0fe2240c6450b86075c131447d86c23cb223cc26f157511661bc835c88670e7c0188dce884f121469043f99cfa0cda1fac031012a0efa1e7c1d104c50efe1378eae86d31ac4312433389060c5e727839f1cd2198218ac0951a450c4e21e8da28623123401c430f84de0c3616684871a650c2e233835886070e5c1cd839d08ee3ba2174c3df0a9d0b9e2e18697043909ce23b827285cb0f7c16fcf0f072d0b2e20f8284858f0f7c5854285806610f47144273873a0e62122c39d1cbd08f63498418819306a40644179894605e2116c1a90c0d084e0d48ea88423018c7b841ed9b860e5a0f5c2e90d6d05361fe814c838b06d47aa41bd802e3ada02ec45f00b9068e2748f668323139c764408985f202220c7c0671e79062e7758f1282f70b04767405388e2014a0bac2bd028905c620180e282a70bec2d6415186523a6a0a7c52d09bd05361ff833e82770c7c14d413585320782065c45b0afd030612582388157007410f81c6813309340ec823880f70c7c18d827a80bb0ab42bf4039835a06bc06084ed0b5e02ac01c815102a6026402e84b5096e12a4427807b10b60b7c2d186f70d8a06bc0d981ad100e1454294885680f706b40d785af015600e40a9815101821cf439f831d00f502660d681af02a2054c39e873f063a1b7c03dc65b0b5501760d681af0b5e0174055803902a206c40a9882308be06cc40385b3018213b40d1809906160c0442280cb00f6216c2d186f90b960fec28b885680f7030402e85b30b5e02ac01c815102a606b40d881af1046117c04c830b019604ec31b830f0366201c27681a300f61aac362814d109a053c09a8898829f01c4108414d80f613b40d681af0299032e0d681af0e7a1cfc18e8497092a124c42d884d10a213ec2a885aa813306b40d785af00ba02ac01c81510362054c411845f0366201c2d980c109da026436580cb11320b6c121813b0972)))) (q (q (ReplayFast.packedGroup 6 0x238c5614673859e0f3c47c8acf078a19cc1f284210d4a39045654673879e10841bb826d14f617841ce83a5073e23e4325c26d000a002c2f985c50c8a03ec0e1826302de081c146809314a50b3e1678ad688a721cc5be42cf879e108416788bd11290b3e1bb83cf04da10841a288f90be6171432280f90386098c1328a97041a0bfc1cf8d27121e0b3c6df84a70c96114c339844094f70ddc46a83ce8217042c0ac43cf96420f3c594492594f603a453e48d781d22bea1e7c925079d16261ba858909b911f60dc847c892f00c414688d6879f004400984d10a6e0ddc24b8b2d083e09bc26d843506ba0d8419b8d8b079e199a69bc02d0489125e008801309a214dc1bb8d371a4e125c6a0841f04de166445686d11c753506008801309a214dc5964497962e2d5420f84969a6f2d8420f8497163d0f0e19684ed06ee06e41e14d278906243a68cc2690c6d125e1bb826f09b6154421a8496936709a42a848b58056062445a85bc924b24944a7c4eb164d24964878483165d243e1cf890f078a0e2c33b867d0cba34bc19a8e590835243e1ad8d3d06c210d448748bb929e0b9223ec32d09da0f0e27583c286ef11f41bb422b972607c418e822b03910dde68c8d2706ed221e4d880e91365141e5bd80e917990dde44383771a3234dc1cf88bb0a0e249442b4507910e0ddc68c85071a6f349c6324a97971203a45ef48bb89da0014005832d11762a5c4f8839f01fa261472689b6952f13b4002800b065a27c445d8b1683df3bac0f748bb952e22ea447c421111d22ee45d8d2789da3496002800b065a27c245dcacf07ca22ec5594d19910e34646928b050a0e1cf2692c887084222f46154d1995fe221c21088bd19c32b3c1f288bb1549302e5df80e916dd301e5bc80e917952fa66fa84831ea12b8e29b863686ef11f41bb4ad587be18d223ec013002211f2567c42116152a3e5ce80e917e911f61ef84eb1a7a15c4268445d87be13ac31a4377910e0ddc23e8a8f10f60e7c22e80e91d9a0f946708a7c88bb0ddc23e888708ba2a3c43d839f130a2edc4d84a8f951e2a5e1cf8924951f108447c8b0b151e03a41f288fb152d2a3e1f288fb151d11f6443850708fa2c9a31bc5810ac111f62108b0b062e052c47c80eb11f618dc10e868d0cba11f419b463787ca2b521bbc887006218dc1bb4a9984d203e21bbcb2706ee323c48cc28d114f23e43228dfc86ef10845858cb30026004429b851b09a10dce1bb837288bb2bfc453845c911f09c42f0445d88ba221c210891916160f14708888e9233221c0188e0d1855117622e88a780160b94122818f005a246222ec88708420c5c58583e508ba2a92443c887114e001454c8b1912622e4a54cc8a7160d26160ff894b86f22fa4319491589120e3a46bc2cd1c95229e0058915110e229c57188d707be0b940f88d3d127e048609081de914f245444384ed065a229c002800b112227c44a580e916f9229e0a580eb000a221c276800b065a229c4c2839f181627c464382cd09120e3c728867d0c1a19040ab80f304c9229e0a58887189a30744c18637114e048455381df004607dc4fa4887910e002c1ef82e5048a153c013890a910f24546038887073e338454c83e50a9e2edc5674ce1805a373a603cc07005a052c07589571d9a0f945694c0b92fe2e4c6384915922a310c60548d789d6235a621c00b05ca09140c7802b1245091600583df09d60d6c1228396981700146058985073e13b4002800b065a27c46e7802b004a2ad45d58a02981700c4603c637195d26362c081cb02a7054c2af494b92962e4c5e84985931a2e4c640491581fa2b8c626839f1b9e24544c2802500a227d2470c45906f223825f6c3791d392fa60bd84e283df3c1c74381ef1d2a07241258f2906492ede0138dce97570f942a74b939caa07c40e48f11038d2bd61388f0a82130564084826695e73ca473949f183e227c2571c00b12aa0b9256fc0251df52b5e5f080e917152b3e4f180e913a92a6654c80e915212a0e1f28f191e0927c60e481c71e060774794824b04523d0c10a48e191c206f24c2cb730062307248acb7300562a9a47ec8fd122a067a172c4eb05c9260e1cf8e2692af0e7c4ab4981859a30ca4bcc5970abd255e0a58e27088e03aa4a1cbab01d22ffa49ec27118910c5e2428316924b108419849159d9a23f405c81349163111c6ed445d805a22c21d3c1e316f618cc0f289cc82e7109413882650c8618ec2f8866500761ab469380f901f60cdc19c854702e611741f983a6858f108416343a7855a04e41d386850c0523f614c844711fa3cb2487c41b1a6e0cd246bc00b11ad23f60ef8053025523ee01685c291f3108432648f7851a380a338c28d1c950d9e2bf867106cd0ee61dc84c291df04c44778e348d4b3b7468c8e4e86e71a941b984c291eb1714322852891e7109459448f1826203e2477c5ef01f123b61ce833491d710d4473c3df1a79239623b8d4691c70cd41b08de091c3119c35248d9873e39d246bc96105c92106420826691ab22bc40b410384e2040a469ce2d10f1233624288cc91a312142e188cd8d2e1a046f848cb890a23267168f4e820703e40818262918f05bc07d48c5884222e2461c421116122ee21088ba91831a5c72182731e9d22f61cf83308a0f0e7c283435786ae116245dce410c9922e61f28b0a80a3) (q (ReplayFast.packedGroup 6 0xf0c556405180a205cc167873d0b9a153a0b9c051004a108416784530d3a32240f28c5a80a30b3c46a8c5b09060c440b9802b13ee014455441038092091442488710df6040c07e80130022196c4c28a01123228ca081c0130022196c07e8985020521ee77684168df7012437d824490e308ac424486f9caa07c4289818c8457004c0088e91000a14b4115485b921a2e4a081c42111f20f0c2f986450b86040c51c4849848a0124692884890af0d4c1314849859e2b3c2e6c8f90b860f942e6473d859e281451b8a310062114a37dc421000a04c434e8e3503c617bc54c81c88d3b009471a80011a5e173c20b8e5915bd19c61d08dce848b09145944659800a2e4a2e6c03100562ada1d3c0310ce10b7e1668cbe84e7009471b85bd1aea182c32088b6848b09cc02482df074e227c12243a78b9a004400984d10a6e03f4002865900620e9c1e1841f138a2fb458e43c387862c2a1eac5711bb50b7e45180490022004c13984d10a6e009434e800b0b86193420f893307aa0b7a34ec049004a09cc2e680110026134429b865988a6170c5aa841f0c99173645180110026134429b80fd126a2d8420f8b0b07aa2d5c32683310b860e84015802514822a1447089c6848b002c12243d587aa130a240c3a10661091612282e50056245a229c4830623170c18843a793820d5c58b43119aea1a046f7427389ce0b3c5954173804a35d471b84350cb1012618882731e5a3b3445e80e9009205cc0098011074e134429b845307be0cb4218887088bb109467f445386c2321c5ad8d0904da10946c581e506f228d21d3c31104e63b341e2804902e60b3c1d3885b059a2ca413682650c8619fc6e984e719f90e9e2738d06862309cc7968361117a03a40248173059e004c008886f08a609b42408da9181a10946c581e506f2278a139cb8b009305cc00980110622134429b83a700923b3479688bd04e60c3c34f8b2c84e70d8444a8273113e173447c88fb159109ce0dc8281065a10c40a58491109209b421088f911ba17cc3228f5880930e9c0a5801100260c44268853702e6002c1398b9108ba0c3c5d98deb06c20de44ec8027176e00041ce83a10b9e18840248a4684e70e9c00880130622134429b817304e60c3c5c744f98d3a1102187c41f061d09ce0058b81177a107c13785510d2e199c43c8419067209cc5da43a78022004c18884d10a6e05cc1d380e91e5a22f41b084f90df6222439e8be48df70d84609841f04de362c0f2837913cd13e65758bd50e7a2f5a1d3c4f9039a2224136842111f217cc2e280f9105a04bc1d344f990ae13e443d8ad90df6107c13788ad0aa2190c368869704ca38ec2c5841890af13e442b887b84da23e42a88b7a90af2b6443d86fb0906107c137887f083113e65c088d515cd0c460b984f91d9a13ac46983108d3f09b4210830c89f30b3c2738b8c8623139c167869f04da23e42e286450aa220b413181d116fe03a45e94173859e0cb4009801109f203a4188885709a214dc2188be119760b344388387165205cc65c487189220b3416a8b29195e32e4244842511d1216e2748cb690af0b3c18884e7196d12062738870862313e479683611d9a0f141888013002222a4268853707be12022e6cb61150a107c47d85cc8e7b108413888f9066e191433182651a5e1ac47a7858b1c751206196843101d20b3c248873d0902215c166848710b610847a7830d0d2209a4138860b0c5234d46e98a751e4e313a42dc487059a216c5aa841f05aa23a242dc8911659215e42488cb196921265ab889116c1120607484811092221c5ef448195f6304c138848111f11cf642d8857121e087418686910c521cf46e982711a05243e68288911a15215e6048c1110ae1a7a454c4eb09f23cb476680e91152234e27382cf078a2cac4658cb09153139c1b082cf18221a7c60488878842215e2418f528e7b2d7c6e98b5289f32e2c45483110026004442b84d10a6e13e4163889f1a6e249227cc8d309f223e45b789851cd6273227cc73d10f61bec4c28483083e13e444348d396f2261457389db1cd623e242bc311002600442628e91059e002c5ba8bbb12821a7c4c289d710ae0b945d848578842120c27cc4191cd61a5a188c31111a6215c6338ecd059e0f7c1e280130022243c268853709f1243e1e284c509f2243c21088cb190a0b34243830d0b0234fc1348978921f004c0088e911635215e4698ecd1e5a0f14074831108a6215c5eb837913ba23245e783e11526008c46148c989062322469c31116f5224620f8f1d10f10c4645e88a911210b4e18e82d3062122f607488fc9123001445e8891127e2e4a45ec8bd058e234a45ec8bd11c523664a288d891a7249c46948e3800a2e4c5b748d9800a2e4c5bc48d3800a2e4c39e48bd863a06bc0d6893705a2122c0b34895878a0f7c27c4873890a321227cc4f90842232c6428c830ce709c418644f9963e2c5c58e848711a50f0e24183c51c610dde0f289e6837f13e40df42cf87860b3c1bb8c8e859f255c167447d87ca23ec56540eb853203aa1e7c26504c60b345c8828d18d90dde1e18377059e0f3c0a580eb088e260c1368caf08420c3465a42cf86ee11f433982cf19211a9621686368b3b167441642cf8ce632bc33982cf11b20e7c1e7837710e61a94136864510d521ce1cf8377079e09b42a886a58cce) (ReplayFast.packedGroup 6 0x1a6c1ef874702a215c469e474787be153c0a584eb0e7a1d1c20f8817051a31aa40bc3df1cce368a3a3c2cd043a1bbc34b8d2f0c8a099c1468e3513451a6e34d82cd090e087434886970c16042632281090b851cf603383e10c691bbe166848711650f3e07e85bd0c820f3a36cc5370c6e22a4134859704ca1b642c946dd836e1a7e1958d9c8cb3160431b8577055e0a6a2fbcc4b031628b22f0c2cd0211154e29b8f368967218459a415f800a002c0af447f89a6317a21cc4d318290d3643f8f4e825704bc0954317838605e62cb817885871a5c333841f115505e6103850e822f080c1614105862e05e40828117069a11fc603800509a610e446c80e9129a2e4a23fc117062e05e4082834d0dba108454784d3096e014421ccb8101d22f5a1a6cc0501d22eb2082c10502f2045c668887d16790416082887d02f22cba082c11702f22d3c210801300220414625834d18fe00c421c84d11d2213ac67c8e7119e910e60bc8117169e0a3421d853719f5041608b8179169e1084136860518fe205c2f88d3101f2105c08285be82f305e421c85f7022e0c5c4308beb01d22e5207bc1a7035203da21cc43902f20c5c00284b3087205e42fb831708fe211a259cc0b096603a44a484d317262f32259c4d30207040c5bd447f89a60144283443982f20c5c08b821397ba03a45c341798bee1084142817883df11842bb417982f217dc210811703de0ccc45641ef89ce32a20bcc5f708420a140bc8117191905e62fb817908721084355843d1b7e3c5434685ed0c42197419b836108fe03f40098011000a084c2598da90aa607bc42d45539d3a27e2259c013002236a4635421388423c54346865d066e0d8c34b86450d5a17b4347843d04e210ec2a4854704ca03e42c5859b042603fc1a484b288ff0e74002800b04da20b40e180f901f6078c1038073025e05bc049805b132110e626981798bee0c5c32c81790cb2004c0088da90842045c002832d086210e4138843b050e318c0ef81f101fa0a0414181f70aa510e663e86ef189105e6210811704da178434f8551102e1a5c33387470be23d3c20b833701f603e4241847f08720fcc08381788d3f045c6314659851a045c00980110876128e6d48caa887710841388d95111e37f421d86430c7617c433286ad01f603e419b854709460fcc109460580620a3439e45f7862e222459088b7087a1814262800500160cb42698b0f09ce13ac5958b2713e2120c57f85f70836107437c8697136618da302c317111222dc5908659002600440028aff1b521814596869f161d196618b8889116e004c00884d10a6e1814587865916591a7e0f784fb12062e4a32cc86711ea1a5a302c4d3116d17de7728e4e869b262c32c4317869a131418b869f002600442fb8cb5090a134c44b8c6d15923a447b28cbf0c0a2e422fbc4eb069b0c5c34f8b2f084217dc1a68cb48bef0c5c59784210d3e002c2fb83e3159200bc438434d869a1aa23a3c6670d2e002c455469f862e045c65643178d3e0c5c44a8487101a2c845c18f4f0d2e1d1c7b28aba8d3f0c5c44a84871196134c5884317859a121c464869f062e2304009801115fe21bc6d4469f859a121c4648895165a107c42e821c862f2304187869f165a234c24382cd0d3e14dc00880131b520c5c4a748d38d3e0c3c59680130022196c59548cb88423d3c42ec85d0d2d230646082cd090e2c3c464cf4f0d22165637485949183134c44a48bd89d236a2406c4871019225644a88b7822e2c92456c4eb194922a629b85810ab91bbe4c48b92862f1bbc20e83168ddf160431b855d04d2165c2a886ef0b25225608b88a9112a108465283171951225621084871e9e1a3432e8339073a052c00584eb112922a62438f4f022e1a3432e8421067222a41ce84e70a5a32346528509059a165c7a348a98842121c7a7868d0cba0ce41ce814b001613a444ac48d073122462758da8815707fc0554887890a32d2438c747118121ae2438cf482bf0b641da821f02be3c9a23ec67b082d045e08b804916422b3c47c83e51c822aea08bc04910e22b3c47c83df07ca21ac23e8acb18de170c0118117143921ae56783c510d511f656788f907be11f2438c049164121ae46588c9151d212629684e08e7b09b47014117800a045c5f646fb9dce143a08bc1f7022e116236ec8d715cd1a9620f88f50c9918ce6aa8d348bef10841cb839b073a11dc36e8f4e86e700940988110858f261422c81ff022f045c3194245804e0c42081c93b11c501461368550809301240288c43048a0b1c028c04901fa0914028810306e6313413685f719020a34131863b0c4220b40f181e5129628ba1b9c10300a2012412285f7185a09b435280fd0b7e38fc6f3803100560e84501896114aa0dcc55a46a58c8621aa34ec5370d4917de02885f7020601241228c2d102e16fc015801300223a441ea8ac28c9700c447b45f7859e014465b410380a2040c1158c6700920a3412280fd0026004432d8cb91bfa26143218de7142108ae1678cb682e717dc131410384563492028c2450092040c028817319c2108413688f90bc217cc2e2839d01f6070c039864a8b9b09b4131864511f105ce0288103048a012446a8ce080a3040c122804900a205cc00980111d221084461803100560f541e18ab882e7004c0088e9111aa0f5421088c30056))) (q (ReplayFast.packedGroup 6 0x10042998c61072e31a4250c39f18c90dc61b481b718d606d460a8c5f04de0d84205837b09be31840f186371b150da618b839d036e06d460a8c6b18be09bc00684c90af20dc41ff840b06f60e5c6308c65073e31a42868509040e165c0e183690a890dc62c38317073a001c0db800d09920cfc6308371072e31941cf83a118d22944299850d09c2104412a80dd1ac90dc60db81b5182a001c18b839d067e31842bc8c6b18be09bc20084e103c6136c0e0879b0c4a0cbc2b24317836e31ac18b858709ee318c1b8835b07fa100425044f7836e31ac18b858718be06d460a826f0a5e128420283fd09b61e6c3cf83470ad61e92250c1b718be06d460a8c6b04de13243ce87d304fa0bcc17b850d0f061f5c2788c68862f06dc0da8c1518be09bc29784dd09be0d841bd81e31b223182110c3711cda1372106c317036e256c26481b50b02083420e8ae30442130c1ff840b0702137c29082b7049a0812110c1b7041a107457182690b020c5c1b08c5f099a0df42318c610aee0cd41438220841b0c5c106837b06fa0e160db895b098508361a581b70b020c5c1b0834512b2257462f81b5182a133463083391b1a35ec330866703c6090435785f30c8a137c0a785230a5e31a427b820d0b2e15742348385006e2c3c07c826504c60a8425d434b836e317c0da834918290c5e0db8c5f036a305418b834984da2c3a18bc1b70692160427181e3032614bc305831712b606d460a8d8d085631821a4c60b062e06dc4ad8c5f036a30540038c6b04de1284630833f09b61e6c1a4834b0f3e3b843d244db836a0a0218bc1b718be06d460a80071ace318418b86110c1631ac3e4826f06961e8426d84a18672363433181e30d62128427144db836e31ac0038d6718c2317c0da8c15073a162463484db18cd1626264852d09c2354c2864317836e001c6b38c6112b60034631835d06b610d4633831718d61b6417283db18ca0e7c634852d0b12130a36cc1b7000e359c6308c6706ba10d46df8b0e862f06dc62f81b5182a09bc264841f09b6193437285c118d217141ce83168cb331ac31bc41f18cd18460db895b1152064c571858105ee14c427182b70649182e0db8007083a359c6308c6709471084587449f87660cfa1fac1b700290d7e20f88f285d335246ea410b89a613ac08581b5051a0cac17484a308762c92174c03105d2107c349835e85d300c4084810b07be06d419584d107ea01a417443f58a6e2f92085c4d309d60fd40858031093e30a21fac4eb02160fd400380310656128c24fc003093d042e0e684d3021517de451873c877f06dc6d4422d911a2fe20f5c5b103d5044600d8da08217042c012822d022213ac1958109093e003403485c30c9a107c1df449f87be0ba61cd839708ee0e7417443bf9b522f22116c10b045a0442185c47106150ba66ba8e39086a0d841ac422d89d60a340f285a104de0cac084822d001a01a46d48be4845b0a340f285a104da24ac172411186560414084810b0222005426684eb004a379c2e18643077d04460348bdc8217042c034810917ba0ba44ef410b8216044445d8c188223042c1168c288217127c1958105002a0444475822d0656041400a84c9021600ac4728d74845b23ac11645e184d2192a116c031074e35d4162847700720b92088c4c902222ac401585c31cc61052088c4c900620fd408884350b86105420e842101fa08b45a64111851a00c40848105022210841468031074e16e46ba82c51aba11dc089818702da2bc22c8c26d164908b626686588223105478f86e50bfa19141f9811104c60a94136822c893f041419580150992227c24f85bf0c86170c264889f099a0efe6148c63077e10543258cab083a346224fc03118c50f3e2108af085970ca4687415186c223b2084c10902a209ce24f8033087a35d42438cb482a30cac0a881b702122244165880d1981054608481510a6e00cc142841d0c6e09a41e7415182121be4142410b92360b92084c151021604246f588cd06f2170c0128a168213121416688cd0c220422085c15104e61d1c24285e10216164420e84210db22d3a2c8c5910d5200942fb45e1890a107c43c86a90d221a5c012860b0c8a17842fb4747890a1d9c3a3841f10f21aa434886970062182c32285e118fd09ce0a88485102e09cc085885b083a1b64656485b8b2232b2139c30f1959042e67d82cd04e628ac0fb81df050e368c13386430c1e042c2df4817902e1d1c3b3c537090a1d9c20e863704d2192c63f86d9859a1b623b3c5910ecd205e20f830f0ecf1aa40188c7e8e8f33ec24b8c7c8e7b391c26146fb83fe00640e4400980122e4a377c2631b32190c10386650df5105634b8667115505460a88cb502960cac27584151b52003456a8cac882b32b420a841f198110560a584eb0e7a0d7c34b8e4115910d7e1ef8419082e11dc21a835f1e990546166848702a210543778591859a121c10e830d0d2209a437485530b2e1642377c41d0db115c60c48766882b15c420a86ef0842107c5aa46ef859a087437786970c8a099c1438f05158110561668415083e320c1468da304ce10d432184591bce28ca20ac2cd090e087437786970c8a099c1468c8315660f946ed835b086a0d8420a469b86c23c7a2b8ccf3083e0c341388b4882a30b34243814b02a20cac2758da905aa12343df415189d6) (q (ReplayFast.packedGroup 6 0x79468a480d85a603a40d681b1024a0a6440684d312b5203640680e905a520367a0896c8fe70b4c0d681af063a1e94168806902c51fae1b68f2c8fc32424098892e8faf0e246ba47c9829e08a23e3c4771ae91e9618e82d1091600e23b3c1b3035a0f9405e475f840a13823a3c1b30362015a39ecf2f00711cae08289768e5306cc0d6823701751bbe698867f1d2d0a46148857e8dd30af46da46e58742394236cc5ed11e11abe094819c8d5b0cfc216469b8d362ff44358cf08d3719cc67b848917fd19ce2428483180919be1958d7e87a70d1c1e94659836e0a6a31dc7290e56005231bc2530445060e3ae875f0029020e17c808303050976207825c8c4b0bd413d4611805a16fa305cf6d0d21179620e8d668b1f258c2f2858f125209b437d89508b1f0a1c2c789628bcb258c14382690b1f24a442b88848b170bd40c2455b86762542289c2b30a25156621186728a27119c6cd44bb86f613821b4c3690947128c242848719d9128e677848919d10da65fd8bf909062fda1a5c34b17962f1c2418bc486973564244848718990cee01081c8862f0c5c6438bd10912320218bc317090e120c5e7431790e62f5a0f5c0f303d5044e6a8811285bb196463a8c7708462c4a150c19d0175097612e80e28437144c72a420d8a1a142407dc2fb0b5503e626481b7062e0cec23b858b083a03e407d8c610542156c10683c507fa10042848c6907ae3194727839f1e6a1982106c3170b160a842ad8559036e06d460a80f9097a256c62f84cd043608342bb860b1b960a1c58784a31ba108360db82dd18c60c5c2c582a10ab615640da8c1501f6318420e834b18be1334264821b0aee0a1c3778c6906d20832150c1b701f6162c1a582a105ba318c25d866f09ed12ee0db82a105ba318c1a5879f01f6318407c84bd12b600342648dcb081610341cb879d0f521c2c632839f07420f2c74542dd836e03ec63080f90b1610747b1835b086a1a6c63342a181f20c5c1ff84010325086e07d866f0b1503ee18b80f9000e0dec19f8407032503e619d858b083a0d2c23b8317036e25644ae895b18be06d460a842b0986318410d8b0f18ce318c20c8d330d1a1a5c2f686210cba191407c80fb0386070419b826305420b7412083650975162e0db895b0b16130c19d84770b1e10d40db8c6708361a34310834b062e06d460a85e50382078c74745e5867611dc2c78435036e319c20d868d0cba18841a5895b036a305400684c906c23bdc1ff837b08160e5c63085e518ca37dc63445e58386070410381e30a1a3bdc270458f836e319c2c5833b08ee256c003858f0c22372c1a185e48c2306dc633833b08ee163c0038d670bcb31847a78b0e8b1f06dc266834b18be1a5c3228263050e0c5c2c085768b1b101c26e44f187fe100426e41c58fae071427887d28b170c5c26681b50b1615742b082f704f60abc2bb84cd062e162c2b081b50aba0bdc13d84630a89162e2c183168af30e841c7433b836e0cec63644a3836e06d460a8007001a132410380930a1e212a19dc1b7001a132419d839918ca128c2418c668947128c20e81b718be06d460a8b0f04da31b463384191a661a347588578894706dc00684c906760e646328007068631846338c6d0906128a2b2c4e30693137412d8d64867715940db834918ce0e744ad800d09920cec2f28c6518da0e1424186ed0fd619fc1c583c51a7a318c1a38dcb0f950e16241858c86770cec1a481b50696162c3d2838505ee09ea2c5c349099a0c5c2c18577036e317c19d82870696098c636858f0af237342b286430c7e1994374858d036e319c1ce800d0826120c19c858b18c9163e1a484cd062e160c2bb82870aca06dc62f82670c7e1ba42c78c6c8b17068c630433b8aca06dc2c5833b0f8d162e2b287f3036e13341a48c67062e256c00684c9036a31b42bc84830c1631942c185e48acb0d2418b81b712b613340da85970b1615943f58c6d0af2182c2c184c3080a0ff47b187cb0fb60d1c631460b8abe15dc17a88268b1706dc1a48c67062e256c00684c90b161ef43df841318da120c3dd8c651eba0e6c261851508d2064a2c5c597036e0cee19d8c6c8b130594177c2ef05a10cee0db84cd062e256c26482d105d60bb42b1855f08d60cec634850b080e130a19dc41d036e0d241ce83170b12318419d835d041a318a2c4c1b718ce256c00684c90666179463244a389461f822bcc1b718be004400682c5059a05ac5e64349836e317c0da8c15069206dc62f857918ce10d40088007001a16246308d67161e107420b868d0d2e17b432280fb04ca05bc162816b09422f322c4c1b7073a15e463384350c161b922bcc1b712b63bda2b2c1b70b1631b226dc41f1e3d0c5e0db8c5f036a3054635826f062e319c1408b0f08461e82250c2cd18d90e1626682af057615da18bc4a108d20c5c1c244a1836e0c5c4ad80070aca31841b88007036e15946308d67083a136c18b81b5182a31ac62f826f12b600441ae87a518c6319c21e8b7b09420a1c131863b0c421ab42a3857909c6078c4168b0e8acb06dc26d8c5f036a3054635826f0aca1e8419684308acb06dc32c4545856e14ce15d84e289ef1e6c3cf83470f491286094846d09850dc676f8d6686d3001c0db800d09920e7419f8c61072e128218bc007036e00342648317073a0da41b884dd067e) (ReplayFast.packedGroup 6 0x134c65441158766210a056c26306a623c203fc1dd064e0dfc00d8e1f0db6045402c840907ea02b403f88aa859f0c6c11c40e5859e0b2a05ac0b501c922de02d8e6f068122d62c382970aed22ce31381c0915b096c15882d287a70fb41e948ab849e038a44fc26d04e22f2244dc5091ebe1432446c2cd06291ace195848a81a33c846d780d088ab115419786b28f630df46b34777800a0cfa253c1930b51115e2c2831c854f115c153443f8826129c21f4775858211cc0a34771823206720d7c409035d0f4e25683d281a30fec0684763985232a41078a5c8eb7119c18e40398042077419d8039038d068e74181a30642216a0f6c4eb076607b23a8c46f00870ffc18e40418086010437f474f8a5e13823a6c4c90a5e14823a4c40109c115f601f87708083010439642e1859a285a0bbc7750ee20d1c3bb4043807a010c388410785c205da07fc1070f6203fc3b141078202041c3ad453f8e921d441a3874c81e303c4076874e854f14fc153857c910f06d413d4879802200342c482d490e70dd418e486b89a603e2434c24d047121766c981c281e703cc078871c90a7100c04647e98842003426483028f5b1fe43f4853f0f591636202858c907f11c415e8348906b094c6b2483385e20b42415cc3b18b209c458442ed9602310462a8425160d0956003800d036a089c1768254903f108c5904255811a09541124815903e324a409cc8b19460b345ed435f86be32742118b22901f1be4650480d95f209b45f9480b96aa09b466b450385f606d428182570449201e403826d10d1201e59c826f16b9201659e826f16c10fae1f5838907a1200e1bc8f2c90030bb40b5479584721e523ffc88719751f865ef848317c10bae17582d08f8f33241d08cd48f4b06d431246858d0a16da34dc4d30d3501be036806f0f051d9e01b81388aff32c41d08c9e80f706d403d42ab855615fa068c24901a11d1e18d831f04fd1cf60cc81268e570a642238d3d0a3e07820c0c2fd03011ca637b89ed13f209c44da46f78dee288c13a89ba8def09bc13689c48bef0dec19f45af867e0ff41b8407d8652005c0da828f03fe0b1c03e85a586f201622cfc3cb1de900e601c8af286e300e41b8450580723b7a261c0390bed002601c8008877300e41dc44bf80722e4a172c03905c9086601c8218885700e421542118072084210ac0390429085e01c8216897300e4791439580723bda1c9c0391de107b601c81ec864b00e46e5432380723712190c0391ac50c7601c84c285a700e419241b3883e353a08ac5eb097204541598e6e8363019c2cf41af810e3da20d6c021038e3a0428284e08223005c6b540398e5606bc0d980391b621e9201cc2d3007201a43d240398f4a21ac3b3803302220b1401c8477072a25da088c86b022206b44b083a712fd06b63b3886b006610f42d2418f864e0efa088c767063a3cbc169886b0ece00cc4898111036606b40d781b10072058c23b8393072a248c485818f018e200218ec80d068a12fc224886b00660c840d6831d03623bac13d873d05a211dc2d783950646217449845a58f8e1cf21cac6f710d50c8e435897f087a21ca088c395123e244c3ff83950e520b4c395880d097e06cc0d681af063a0c8c3d280690e7a112423b81110b4a08a41118e83078a1d1c40188bf10a601bc40a47478e563a041b081b303621d1c40187e11009200e435843d12ed1f860d781b1105601bc41f474790d6040435345a58e5621ac4038747018e169408086db0fc11d1e43588070e8e04040d981af10151ffe1a28767822211dc39e4747836606c440187ff101d1ca6395886b036606c401988348b4b200c0388878872b210c3d2418f90d624c4098890a822304440c787290b8625f434b87a5031e1ca44c38419083a063c088872910d6261c3a3872b064e0c840d6831d036224b421189890ece380c325810d0b4a257c419827b077e0e543794767831e1ca44c38423131214dc395841d04d209b42b189530dce3b543794747831e0444394886b020e25f44c385c31c061a5c20c80f112591ca639584351c310446169872b036606c43a381110ece204a0c7c18f0e8e063c6ba8986831f1ca439581b3031e06c408888131aea25da439cd7512fd20d60158813022224823f0cd7512151ca6394896d12e606c439581b30222204c2e1868107220f14711872a8e530b4c395886b036606b40d880650e5225b408887e1017a0f14446472985a6019443588350e5221cc4af8e07051a25f241ac2d30ecf01943b347478e561d1c41a489580361a7a447c3cb071922364358903004a347a43fc3b109d21422426c483071d20d64358033004a241a414c52d0a15209672b810e851f0064147481390fe21aa3ffc0730ffd203e0d981af0362200c41280710ff5201e403880e900706bc0d88829036606c441a806d1005201e0d981ad035e201c426806d1025201e0d981ad035e01cc038880691130e84721487f804a00ac47f487d891222d2421c0671e2d203e0d981ad035e226c421806f101d21e60d781b1104a01bc41a487390d600c4019895e90e3170c16147f3878a347a174c2e90b751cae3f9872b12cd21be20e8e3290d7203449d48678d2e00a42e1485d84da2552410cf2b00891d1e00d837f0e8d206e2de860d1a69202e405881b00e620822cec26d0b39216e1d8833e902f))))) (q (q (q (ReplayFast.packedGroup 6 0x83c562454186ca034229dc5410f5a14ec3d545b18b6216cc3fc4557836a178a2a0c5410f59125600380590aae035e06b84948e1b118c206831c8e1320d42c384dc87f30fe405e444388860c7204ec09d0ec21c5404d87908e071d74387809b0f1d1a0e0d38423084a331a127c1b7049d178e5268a6904de29da066c0cd1d16178c3e687e50fa61a0c1d547018e163a2c3d445658a8a1592379c25309c11b9e1fe8520895313340da855d0501117e18e846509c50fae22f84a907d503c611f82490e1103be07880ef0e8513e627c8ccf1b6e30d2362c1b505021cd439c87250e5a1cec398853d068e13e4667457b8af60ab444146af88e615b435741a9835606a22bec51509b906a60d486fe8927003426482351cc910fe249843e81df03c4077872489df0104382857d0e4103ce277877281e303cc07887328d7f11a4271469f899a15da037c2b1099a161c2bb406d80da01bc3c1466d84da13da02ec2ad00b913ce52b84d314e113be3bd84f30ed501be036806f0e8101b6336806d09dd19b638080710e95195638682610e1d13be037871288fb11f42774073836e06d452b8a4d03ca265a037c06f00e61c1a319c1b7036a096402782048c4b133445a460b80d63a2a304c07109e63a2a277c78909de1e2a2fdc2bd0a1d14ae207852a8bf31edc20287b48beb14bc26f84dd049a0ffc3a6452b8992100c24a80b10a4112560db84c90806093c29040cf8b921a2c36280cf07a20e8c29543eb87d6125470d45d9806e03422e9c3dd001a132405f840f0a4103661ee800d046a036405f409f8a5e06dc0da84df09ba0e04102409d813a1d6404f8702813b028404e87088ab7103c0038dc08aaf001c207840b00b1147626483fd08021422127c24f047104de09b80ff0e3d144e41f84e28a1f138c20584de89f313e4136826f169913e649e8b0289eb09b4594444f889e0d1c1f684f90ca911f627984f50fed11560da880710550fe61ee831c87c316d42d987f4826f061c21a80ff021a1c9a02ec05d08be367c09b4193915235f40c943d98a3a09921d6c5c30cda1a0445584b686df0ec442d846906850876243863304390dae75d8d7282bf018c00e81b502be00521afc39f03650d6635b8d791d250d0612b818c835b07fc1bf81ac867700a42df40a586da029203cc20f074601e213ec27d15ca2e942108bb884fb09f45708425174509f6211841f15b9060617b8180842314041de40ef81da03bc3d041ed847600f473b41df87e6126c22a41af86be203c65c41a7966e2cec20f8b3083030aec2ab827c82ff118c232861682ab12f4224412189a603e4268410f875a0c7207bc02d134903d64e6802b134902e6033842b07b23a0a05bc39f1a360e3a05ac3ff081a02f2052c35d0b5e0d6a001c975000625ac1fc8929035e2594052807512a102a6134833a814b02940ef81a9034e0a1c4b1826d10ae03d2052c1e30352000c4b581af12ca06ac03f8901005201142e985ef110a09b44b14075804212fa023c06303d9000e0d7896506da000c49c81a90356069403a8901004a011c1ae835b086a0f1408785f90bea35242e7804503c6077c0ee8513045e02d405487fd01722472023c959000624e403a8901004a06bc4b281a903560694023834112a2079402285d30bf62092023c0751202000c49c8e57083a00940d481a5008d01d60d7814d12c9011e23e810e800706bc4b2814d12c624a40d789650352069c0d589010006174c2f7888501ee09a4136841d12a20cec1a086f30dce014c04481808007000c49481af12ca06a40d5836d014a01140f18075008e17bc4ac888503ca09a42ad40a5800603a44a38023123a0d741ad843507c202944b840758006078c0238959004e16f2023c12106b9000e0d789651c3206bc4b2814d086a0dac0d7896502aa048c03a8947014a25c405b804700060b9205bc1a9034e132438e821102fd01d60aa8123125224040cc891d00ea0dbc4808023035206ac05b85b912221744363804503ca25420aac929086a0dac0d78965064e06a40d381a510461c7c092828702aa0d640308911016e24746c1802112a2258c1368625105d0d664a389631b4625ea0aac1a9034a0abc158882f12c60cec1368950808f24040d78965064e00540238435014a25c434f891d016e018c48840b7920206bc4b281a51b8e2112052c1a7034a121430586be808f06bc4b28327002a04b40528911008e247405b8d3c808f06a40d581a5004621142dc83c50ba20d641b08046814b069c0d581a500be018c48e8971004612140aa86091a7637b4052436f835e259419381a9035603e44ac8d8303be24740f1802310410dae0d7896506de111c096858f05660dac0a4436f835e0dbc4b24075835e259400d8021003e24044a88911004601d21b7c11b1c3101d60d789650352069c0d585b90b7600042e885d90bda01d444280f703761074022836f120102d620180b487f3134c4ac41af92520fe44b581af0be6211a1fcc50f125210840d785ef0cc60fe2287c4351252108443d81af884203da0c0c1af0ff50246048850f1ade0602466c32b1b01232e0fc81c6919307e416948c1890e122465748bf897a0f9a03fc1f700fd211601180c7108a16e245dc187086a04b2455c35508260e421fac3fd0639053600d84591c3e153c230814d063907be23581ee86a7) (q (ReplayFast.packedGroup 6 0x18642e583d1032a0e1c23d848f0f7d03fe16a851f007e0034264819d1162123431a84130f7d02ee16a856d0f8a15d405d82d501fe147c28a878f047e1f0a07fc0bb007e0b540db800d01fe067414d80c30562145c3b782470f8503fe16a87b90f7a114405d803f012e004400680fd01fe1ed4090810b024e02d4238831c824313243c78521047613643b7410b807e0b5428b80b10f86092438740bb85aa0044003800d0ada1f1405d87710c7604840ce803f05aa12343fe87e081ff12b41a383d30d42110205dc2d50ada1f142ba87bd08a200fc008800d01fe1964093810b018602ec28a863309bd042e01f82d5001a147c28b87b9017a1f0c31983ef0ede3acc15540ff8022003416a8007030615b43e285b30aea1ef401f8097104a0a7415982af0c7603fc3cc810b06121e3c090c51f0a2e1ee43e183ef1d69042e25781a5032e186c30c86010c9e09ac35a40a185aa1ebc3c78309007e025c4128011000e00340da81970c361874300863904620a240e7876f0c66356c3b3863a807f0b54090817101420c8c01f83d7063a119408587210f1d042e16a812102e2028401f83d7063a11941918007001a042c008863b0f6a1f1428a87c3047e0fda090c03f099e133400684c905ca04843a341718eca042c0cf82d502e20f6c07fc011000e003407f863a82e306dc33d80a1033e00fc3ed831d0f2a04ec41d84c9001a12341cc82d510fe1ecc1d981710e062a2a3d9c1b70f66145414d87cb8562137a1fbc3f71d691ece235858304fa1eea3cac4cd0b0a15da3b2c8e7007d19ee085888489e3111418e43638562138a080c80f063903fe3de8101030500fe0858885007e21fc3ff403f8142123c01f831d117e03e4412828d0cf615d43ca87b2807f0284085882508060ffc0cf888506c615b401f856b01fe03e201fc00700ae0b54008800d10fe273431d87b5007e1c3a1b1c4f10141042e08580a106c60f5c18e80f908ce11c41ae846d89a62f721b1c0a10ffe0d8c1edc86b0e8d0d8e1ed836288271a6c07c410b904a028416a80f90216123c3b287bf059a32d45648cbb005a0d8c16a87bf000e0ffc1fe87cb067e1f44409832f0d510d8e18e83e708ce11c41ae410b81f22094003800d09921f6c2468399073a0d8c1668cbb063a119c236847106ba359c3a388130216181c43f813f05c10d8e3ed848d05aa1efc18e800301f2209416a800708ce11b4238847306ba1ef43dd8d670f6a1f142098c9d0b66329c1b183a7087d1f6e00684c9091a3d72260c26d165d0c2e1368aec826f2a541e58bde814304dc44880a1104a1f6c45582cd196a2b241e584c10616208a455c7db026e224407c8be10f2a2a545ef802d07961d1c4528d3c8fb704dc24787950fb5224600684c90c6a1ffa050c0a1110b00440cf8127024b15d4092483b836e20ea43fc82516ca0b345c8483b827608e2050c137033e124416a80a10fc11ffe16a84910fc31efc3cac7650fc22f9a3b2c8c10ffd0286248882501420b3465a8cbb17222b2424281890ec9028607c8491104a06dc5f08be716ca2f7c54a8483051a1f6c3b287b3014204ec3ca4137801a132431a40ff81fe0a3409b883a904b1234412800d10d60b9464b82d517d61d1c66684870f7d2096412848f191e21ac64b82d510fe1efc3a383db192e323c43f848f110a21ac16a87bf08861d1a442c86b05aa123c3df867b0e8d20962488c8f01f2134c64b82d510fe1efc3a3835b104a34f2441c007072921fe241848917dd21ee269874685bf324c16f8be28457041411546a787961a9a439c39d083a0e3c6a5886490b738647118859886a0f1477a4857843e1ea241fc40b0639103e166826481f713a443f80fb0a19089620780be81cf089427282268103231c0b5404d84b21024040804d01cd20d65a78af1059a2cca3a3cc8d09822f72114c74705e608a2417c28d01590e561a183951acd05ce1b9826d02e50ebe1d7831c905b139c3d481910a5a085c44d482b884609c434a467b9ec621cc1ae441b883619ec1b943df87be239c1ad882588c6208e723831c9043232c16945e39476178c54f442f84f20b4a1b7c36d1bc102e61d8836f068602e4217480f88ca1372403c42f1acd1ff60d883e31a3a12323fdcc37178a31340848b7085ff151c148c2ff05460a42392c3ad065e12da262c0171199013e026804f0e4a0052043c0871b71076615881d881c3102407041f5898a0a4c0fa85870aee138c3fbc46308911ea62738ec68d97008c36547918f5200c43c847a98f522a24013899c8f5300b401587a8837b119c0de47cd8f9a337c2448cd28f9b12142438cd88f6f008c41847a98046272a3c8c02b004a268a3c5c74300b11e2621a8e2e8ec309b442c882c8d831b0444e474b8906347a316c42301590cd61ce862c83270e7c7278335083a0d840c945318a62137a0fec74b03fa2322341c4690639076612681d9040917d600d88b6887f113421f453b8a721a0a1f8c41d0a75027e2fa809e83db0fc40f6436b88460daa203c32b1121057e195815e8423101c108473d81d21cf224fc01f093d1d7617885ac864b11a419247598b0214dc2ae82f715c51d2e13c85a70aa5152e07481268a1313442a585088e87089c1298e448e8300140524739801608dc06147278746120c69047218a32137238fc4d319311c5620284e08bc7) (ReplayFast.packedGroup 6 0xfc008800d099216ac2d482fd05e205ac18e846f09160e5c28080c2809f0044027807b019a026c078831d08ca034a078c10d019a026c00380f100f606d408e81810b0e06dc264840107fa100c093850d00ae01b42d485ad0aaa0c6c077820509de263a086c0cd0136001c08e850305f616ac0a2831d0806015c08641458b0601ea08ec07b023a051428e8456828b01ec0da822708ae049e0788007001a0ff4429411d824e147408e412788ae01ea08ec0f1007e001c20083fd080635bc0a240f1823a033404d800701e201ec232831d0806015c2008587036e06d418d875e823b033404d800701e201ec232831d0806015c1fe8401001a0614047810d8e121382078c07b019a026c027801101a715b409440cd8ea201ea04dc07b08e6013c01f8011001a03c408d831d0136058c06688330a390336006804f01e2046c01f80110136058c03d8473063a0ff420182550eba01b4003800d063a0ff4201808d0802013c7968120813701ec239831d08060ff4200803f099a001c264809b02fa0be417e82f501761ab4286856314c61154038409b80f611cc18e840307fa161c003800d036a026c0c2808f0f16052204dc07b0b0e221c239831d07fa100426481b50a1a026c3798222813701ec23980f1063a10041fe810d09da013c08d82ef08060fa408e80070b5e161c0358149006e026c38887170e261c2c32a832f1915026e28f80cd01a61da404d879681e301ec239831d024e00fc003800d036a10041fe840300b2056c0788dcd0e8635bc2c580bb14c601c42a9845482e31dfc3c0878304c21f1a038c70b0efa01c43ce40f182b6001c1fe833f00f611cc0da851d05fa060434e85aa81a703c429386c90bd21a1c06987110e2e0eac389415b800e049c201805907fa100400684c9036a02340ad851d0a1a0bec31b415b800e00341fe8403011a10041ae81b5044e01b42538121836a089c0db8120828b01b405d8a62824f3b4c03d4121817613ca086c3fd080201ec264851d0aaa0832085c3f101621e82080c2b1069103ce06480b100dd03260d787a080f7145403d84dc811316240b6407b87fe0c74027801108d23b4407982b100f6042c3f3407b807e013c19184710e7a03cc2d188bf01fa152c0088ed10562145428f8089070611a42388d65020201ec39980ef00b902261f0846908e200fc00684c902b605741cc808902161f943dd87930e661e1411f830105b60322085c383020311a42668d6506fa01ec2b081ae8197032c13d40f38a2a137a058c3f10f5a14f43f3406f836a2cb464a826d1861013e037804f0ea2196428a87ca80df013c19184cd0ea215da027c04f00de02c426680f30aee0acc32c40f388e61dd424a831c816301bc058831d08e615f2058c06f057a12f40a2406f8162100c037804f099a06dc14d84570aed02c603780f3007e0044003800d00ae02c46b2834906360b4422b85d307ae068407fc48b02d901be079804f00dd03ce28a84e0809f013c22f8749009f1ba402740bb8992143423e81c4809f013c05d8007007e00440db800d036a03cc18e840107fa100c02b88690e12137404785871ab60c6c0d082d11d3103ce232857c818b134c27c404f8176001c01f84cf099a00440db800d036a3bcc09d856f01660ac40b68163040a00dc26e8401063a110c282844b08ce35a402b86171b9a15743d280f909a613e43cd804f0f561e741f982ad06cd02ee28a83dd020102ce0508658816306dc0da824d0e42161c10240a186320b4201fc0f9014200fc06280f9014202c418e8e4710f502c605880b30176028407c835b10f5030e2c284dc817713340da846f0706118c0ec85768163028405885870a1e138c18e837507b502c6059803f046a0284003800d099206d416980ff0162030c18e852f0e9e1014272889b044e0b7c05d80f281ff00fc00680bd019e030c18e40cf881a1d3a061c5850166145c26f40bb81f2028441280bb03ca137c270846f063a0e0417089de8167132405980c30a4102ee0508825036a26045df40b381f2028406180b31a7a21ea059c03f014202ec43f80b309e1032e17b84a881870284061803e818b0f9443d40bb807e028405d80c390d60f943a340bb81fa00fc006819d018502ce00684010449028601f82d5099a004400680bb0196174c18e80a10f861454061819d088a1abc2bb40a185aa133405d803f0196174c18e81ef0f76112c3d7878f060a025c4128011000e00342648523047e14841f1848f0f7e03e414681cf0ede031438780b304b2060c25581970142186c2c382b70b8e1f141538798818b0b5405d87af104a00fc06584c90a4614841f184cd0ba60c740f7848f01f20a343df85b50f76003406281ab07f60a8421f84450f79032e41282d501761ebc01f8235099a032c2bb858705a60b5c06785170f8616d407f810b01621c3c0d58097021a1dbc14f85b7051603e2086c5d91ac9033e16a803f01fe02c438784cd0176032c2bb80110d5e0c74085851f0f721ef425685170f860fbc04b868b019e0f4c2fc40ff85aa147c3dc80cb0f7a12b426680bb0aee1ebc01f80970022001c0068183060e04340cb861d0d160f4c3da846f016a0c72065c2d50a3e1ee428b87c307de16d405d87af007e025c0088007001a15ac3e282a301fe060c05e81a509620c1c38687b50196116c36b86e10d12))) (q (ReplayFast.packedGroup 6 0x6d4290803d10d218f4126806f012e359418c858701420adc2c684dd081a02d40d4806d00d635bc046874302ba13b403880730a4a3a2c36186ff11021c6a039c3e100820fa402787370fba1fd41f587ee80e31f4c745871280db010426e837b081a003402784c90b1a0e5c1f481b50446226c2d680bb0aa601b4038857f02e21cbc3e987130faa090c75a406d8aae1c0201ec041019e01bc01e806d002201040d084ef080a0212036c1b7009e1324290803d01820b3c020803f000e13842028d6f0a1a16b404d403d8082013c00684c9007a1c541cb403d807a013c006804101b2001c0da809d09de10140c684df0976161c16984e5105a089c2d480bb00e601b42bf82f508aa1e7204ec04109c2101402080d9009e001c00681b5031a137c2c382d309ca20b411385a9013702ec509403d8082036404b804f099214843bd870501a21c143bd8041099206d427784050ee6182401e809b09da182c44d409b800e00340da80e680df004402084bd028e1dd42fd4011808214bc0378041009e00fc00881b70992148404d81990472093404e81290ad6143a01ec7230e0e00f43b5409d808215b4287409b80de00fc00881250a950216027803f0022001c0db800d0992148416782d10182058c6b7818480df01bc03dc52f008101be042807b0082013c01f8011001a132404d8ddd08120e5c245806e8137013c2648521008215ac686809e810b004403d812d056601042b6809e80f7010425e807b010a0c7c0a44085809e00fc0cc8041036e08e43a6407b823600fc08c8199009e34f4020803f099a001c0db84c90aee156c2958521059e08e4060824d092a10146b7850d030a16b404e40418082021404c809b00f60104266817b0aed02760368120813701041598085036e0a6c04cc13f0639021618e804108e611c4289407b8eb60102037c87902d9010622b807b036e0214037828700820a6c18c82b1055e068418e80990d7e042a04cc4cd0abe2cb435f80ef030a027404d8098813b001c3aa40998132013c69e8b9b199e3374511843d02621cd204cc0b301f202c450a404180de0a1c042807b009e00fc266800d099206640918d3d052e01042ae80cb0216026459680ef02ba0e6c07c8b2d009e0274059826d01621e7c4d68a2b079628ca059c1b5186102c60f2859c813b134c6674099808201bc042831d02460e0c23a4041810a01bc0918297063a112c02780fd00f616c40da846900820a043d285390aca00dc2c7809d0af61cd4398872d0e76026438e409d8b62013c3ef87570fda1f3c3fc8099895a1294227404180de00fc042831d0896013c0918d3d033201ec2668007036a157c3628041049e026402b84ef0e5202c2020c04f00de02140918d3d00f613342af86c5007e0c74225819901fa001c26481b50a4202cc02d809d1b1e0aa402081390e52180c3cf878d0e1617240f640b3809e01bc04281231a7a01ec266855f0d8a00fc18e844b033203f40a58007036a0404456825b006e015c071806b02fa02c427c82a50a7e04e40768613020d02c602784f70f3e1eac3cd82ad07da0d9a037c08500f600fc266806f02ba0c74058855f03de042c0778b2c81630c7403d84cd03de12a2037c07b007e1334008800d036a01bc140855d063a11a405882eb02d502c62a287a480df01ec266855f063a15dc0f7810b110601ba042c03f00220034044807b099a001c0da80850a0a0e542ae828101e501be0da828100de0322042c03f0a96021434f803f002206dc00680c2810b01ec042803f0a9600440db800d0d3e02cc09d816302fa1a0c1b182d2813b06d4140804f1a7a1db40bb84f8810b00fc2a584cd019a15dc0da84cd0aba0a04008804f007e06dc00684c9016604ec0b1817d09160b4c1cb8d39010a02f4686809d019202c423c8aaa819b00fc2a58011036e003434f80c38166058c0c283190535026e23184e280f701ec18e84cd018607bc04d865906320ac40a785ac81370c74061846900f6026c30b85ac8137003402784c9002220cc01f80d302d601ec18e809b02c6030c2348199019a122c1cb839d083a165c0db81b5059e169c290852309c6078c0788aff0fd230b2078c3391b1a19843718814818701ec18e800d002220cc01f80d302c605ac02784cd036e132406184450c4a06642458397019615842d585a9059e140429040cb836a032a061c07b063a00340088833007e034c0b1804f099a068424980f10632030c2d6817f0aed03c626681b705a60a6c17b810d0aed034e03d831d1b9a034c03d831d05fa16ac6e684cd0ac205fc26681b5104e15da04dc83300f600fc008800d036a026c0b582fd1b9a03c413d82b7029d03c60088833007e003404d816b05fa16ac6e6807b063a13342b080d388d2185a04dc48b00f60c7404d803f099a06dc069831905ee03c40cc829b0aee07bc086c56102fe16a2078c0d305ee0c6c006804f09920e5c172807b063a026c26681b7036a068411c84450a4214042d485610d0610ac5918c99191619b461340d3801a013c264839700f606dc2d685010a42034c02785ad0b5601ec266849305a603c42b086830c2d03c615b84de813720cc027803f0022003404d816305fa37342458e850309034e11c824d0a61033630b85a88187133418c82af0ac216aa04dc03f002200340b2816d05fa0b4203dc581009e) (q (ReplayFast.packedGroup 6 0x11642a78435088e0f1477a8b470c0a2e9a14acc411686116413684470c962e8a077c0ef1889065614a804906ae0ca414d811118ce294458783a103290a6e03d801500f90a561ab8c6085270e8410e833108422c3210ec48307420a4c72c8d4c83db15443694157958600ac5c5407b829a055c03d8c8e83d71084166821c82af055c0f5801500f6052c40187fa83d7055c03d81ea82af01ec0ab81ed196a0c3c0848b8900e232ca0f6c07b193507ae00a8c3e82af01ec66983571902340424b8803175d01ee0a68bab002a01ec3e683571ede31c40f68acc80f70a6c1ab8f6f0296055c1a58c1d154e315c03d802d052a2dca0abccbb09120b341508ecd1e5a111c1e2836113060e4414986770cfa197430686410dd60cdc0ab840f1a4607ac2c942a1859a0a8455a83a715210a86244887d16fa07b601681ec8537128c1ab829a853b159c30b429b9ede33bc5688cc718ea00b403d8ba3052b1fcc766407b851a01ea01dc03b0c85093e5c08e09163d06260c4826d049d0a4e1d08d1b0af10a2e593827119650a261ef8c8e84d70f7c61542618b7e189c32184fd04da2c9a12ec26d081d096613682cd012909561368b16849f09c461041899c2a2bf203dc189059a12244204015858e0ca400c807b0029092629b898c834f0cb40d340bb820a02ea07dc3b101f507d614a81f4848f05246604243909e20c211fc26d100908ee20e861e814301940504231844a1d045a54225969601245a14223820a322a0d3c1a70a76108466e422183a606d2061c5c30cce344c0618d14841b009c01889d2840b08041a041f3804e23420ebcb230c0a2e120e9c1d703a616720f7c4d31919028619380a083db1fcc2a741b78db606dc70f41d9890a225a0e2c6a9083a0d0c1ce8426836f107419a41b584da038a0d5c37d093d06a62698c46834b134c653419f89a633320cbc01f0642127a0cac6491b7d06161ef8bdc83070f7c6144181805a26820bdc3df154505de20e8e1e82eb009c01689a681ef009c07b415d84de05120a3c01f07663a7c3158321067d04de1ef8ca681970d841c5839d0eed028600d80148137120c404407d97be2efc065809b00fa2d945f3813717ba2f645f0843d1d12167c34b8a950c8a3c1414380a0826f2f9c5f0848306de051c54a40cb80fa026c5ef8be117ce120c065813700fe277a09bc8fd17ba00a468f40cb91fa2f747b2813681430c2c131409b97b602845f0807d01363d9411b815d1df200cc065409b82ea026c0aec2830466057416941758dea04d4149824d03ee0b4c0ae8029005e267a0aec5c3096e107420f875917c90546017874a81432f845ef80a102a230040ae8c0482a32f7c050807d02ea2f82050c07d17c202845df414780560c42050c49117be028433982d517d61d1c3e081510236300a050c0a1028d05d63958b6515062a5401585c31b9e23e41cf8af682e30d44744416d805e0eb20b1c365075905761e7833282b7008c188414984de1eda0a3cbd90d4a2f92065c0291391026e019802f150d02161ce87a880fb2f3404d807d09a6032c0428bdc828b009c40b408597be1fac0a6810d010a051c241814d028a1bdc4f0864b1391051e0a68bf313ca2dac4068040828b009c0f288170d8209bc577408597ea2db44f380851825032e5e08bc30fd604345b18031051a032c57441279c3e21cc36d407d8136134c5e38bff0fd605341b68b6713c601f4606808517dd02361bf808c821b0db403e409b81362f6a077c54f10b2116204dcbe1177e2f7c0a2810d08da026c241814901de0d7c0a3410d821a049c24184d317d61d1c601815184de107c699410d8652026c2418149021a0f545f2841f1e1221941e286970a9e1e442e141499d9a3cb41e2836111620e4433b86810cba3a9c47d8a9a81372fd4609826f0c962db4223845906ee026a0a2c49117be05142368bdf17ce01c40a38333083a2b8c5ec85e116c9051e16f8bf1074e2da2038c53700e2146c76641458a6e0b540a284830142134c3a387c1021905162698c0502770ca408641398d262192096c26d04c5049e2698c04800f001c28440e5800e0392092c007080d044600381108247001c44a4121800e19ba08ec0070595046e003865a8233001c7a4410d800e3a42030c00700c1042e0038d82820f001c36a4101800e36a207cc0070df903ce0038d28802b001c00a40f1800e1342077cc0f08662daa076c0e301cf074c0eb85a081c734540e88e0281b3009c70640d7805e1a9a069c26d102d033e1ce86da819b001c1938e908197227c70140c98cca030e0f18207018321240a887a8817701245f740b58252078c24e40b38db21a32058c5810162088414181f305a610ac3ac40b19c46077428c8f44815f09a457140a1800e14dc1948e90813f14b40c6409d840e1ea204dc41f04de1944459408d8036016c09f8806810b09bc020407d800e0c9c2c085111b5101ee00c81ff0a9e01f472e85a5015e0972039c8a30d3901c60038da6807b160401e406f850e39e2036c75904f62b8a027c021014900fe138803e8083079414685a0807f1094056403d8aee398414d4011800e0cac45e400d898a001e0068041007a1014003840900ae004425e8174807b00f403d800d01ae010201ec04f00f60034020838108210036020852f002201041f4804f007e001c0db800d0992) (ReplayFast.packedGroup 6 0x5c4090816e82e332d412c8b2682df076465d40f1865613ac0784169883e12d20b3c007024a00bc1214159867621420a3c029133904861e58dd2814715cc0f04007800e30a408f800701460f7c13989eb153e056c61540a3800e30ca03bc477004600042eb85b91a76031c15580a30712061c03b816f02cd02c62758146800f02c464680b1000e2afa040c4490aed01e636785dd00f1001e0588ca7010202c40038b25194a01fc0b98c98810302c465380810162001c0b88ca5141a008c2e1869710ca120c340838f093635d42268d1f079a0f1c70286ed000625bc32b86f10d320e1424d8e050c86189c0a484fd03be10a405b82e2810302c40b88b4e80c709b40f681a280a30b1423b8080801733dc0828ce6800f001c058800b164a329c64c80510842018c275841480172c9400f83b3068632b4653841d04da0c345ee800b024103d61128105167d02fe00f81ab100e05a469c400b89d6002a003c0b114ba001c05880f5194e01fc64c84eb017e01a45ee81eb1649001e0588a5d0162283401180071932228465485910185001e1958149195613ac0ac83b10a5a226c00384dd03220df402141599c0a189c3b18591038503d60588cac817f2c941368421017d02c60588abb016203d41ef81111412323c0ad8c9081eb325c058c0b107be065c07a88d5150103d60cb8ac9157a216c56040b187be02c407a802302b203bc0a48e050b86189c321864d09fa10741348ae302b633020acc195055d055e16684871e4a056413340f582ae077450780ef09061cac07a831083bb055c14188d5138d02c61ef81570162044c5058ca302b6326a0acc2a302b101ce134807281630f7c0ab8e191c46029421a83c5003e0abc0ee8ef50162091c50b41dd941e2c9c52f802304da0a4c17441db83c6076a0cbc0ef15a505e61ce889a8017002c74f83b3032e0e620b9c5eb050e07dc13684210aa2366426a8667040e0304654417184da1edc506416188461b2a08fc3df022100ae01580251351013608f804c829733740d38b3704ea35cc0bc8548822733a40778cc681d7078c37a40bf8aa21052032c0651e0a378c14381e3022630b2032ca8302c2019408280bf03ba326403281051936322c65180eb102605c459140eb820a03a45918b85087a3a2434b8f050c8a0a1c09640bf83ba3c146f1828703c602fc646859d164902fe0ee8161017d032e01481c4817f019405f8f0500ca052c07540bf9bc6078c782828700fa02fc1638c96817f3c141438de303c605cc24182df087a00cc05f8e89030e1a3c34887390cd618a41e280cb06a90b7e0748de303c63c1414382de858f16745974295800a09946998643083a19fc14a42379a5604b20b8c48304da0994321867f1a6216fc0b8839083bb30a40ee816180ca047e11b8f0503620f8c7518161023d0abe64880ef195d0a0e68080ef19bd09ce1578c3881e7282464a84fb170502862418ca280cb2a0c0328ca700ca01346148cad164a3294646848304e632640798a5d014201f43a3825d107a34d2050c04d00ca32946148b25191a32b42418273193209b47b28b8701422834477841d08460a0c0368caa84e709b41a64065809a019403e8273185a2ca465d8c9104ba190c3178f65171509ce032804d00fa0b1c7828de31eca0a1c0f1827305bd0b1e6198c251e0a3d94143831316dd05ce593859d191d019643a82c7009a3c146f1828703c63d94032811396521674648406580ca0b7c21e817302262c845978483017e34b40c382c501fd044e21e82e109063a2408986971412191409642e18b3a325a0b9cb27141e05cc64742df9706167456d42d781aa005c0a142cf81aa005c02a42c7985a01340eecc331856120c57f8f05050e08dc77c89eb02263d945b74113887a106a026c04d0db9019e1368551108d013603383e3046e013442140bf806610f4089404d817e01340ee4181858e0602165c4230dbd0b1e011802715390abe0778c4c855b22a43ac85ac8557008c174429d853a3472154c3b70bed0a9e6288c5b0d9e293a14cc6b1034504fe09f84450e79076e11781da816b0a6405a86f4854b10241fa8ddc85470a1c45d42a1859a0a820d1c42315e902e6002800b0172068a150c48710350a7673f8ddc843b170c10e429b8906107414ace53071d0a4e6f98e02843b1a5c340836d1c32388c21a83c5082e0e3420e839d0679056e241815a81df30b410e8c67070e03bc50884f5028908760e683870439029e2ef80a6843b0444633821d185a284470286270c8613d427e421d95062b0a088c21d002a323a03dc02d0b7900560a680150526087403d8111052a041444980311996120c4528458852b08740888cc7045611641bc829d0275044610e807b00fa324408884590a9e10d41e282951d1a3bd459e42959dea332a088c32902222962149c21d06ae317a10ec01502af05340778c2b01de055c10e8293052a1164146844717110a562e68b26852703bc0ab821d168211641bc8435088e2e84146859d1b2a078c7478cea843b31345a88459088e18145d7415782ae03bc64d8c65185603bc0cac8d5164d055e0778357190103be0a6801502ae03bc14d819506520124088821d04420a4c524421d965e087451e415781de0ca4024829b022229841bc854f07420f141c6862917563cb40ab85ba81df00540ca829501de)))) (q (q (ReplayFast.packedGroup 6 0x13ac195802f00ba0404030806909d60cac080810516de0bb439f8415060627ac2ea83c506ca01b405a4061820a00bc2e188110b7a1a5c321860d10be2f245bb815718b90176275832b02020bb4142404b8006309c00fc07f003e000c616401f809602c400f8327000e000c02e80f900c230aa02ec01f005e30ac1e5874b16f210f406b828506c21792025c0030096018c4fa8a4b000e0f2c01780030b760aac314822f00ba314c05180cc80c7001c1e5802f0006018c3a58a4f13f60aac066822f0145018e2dd8629070e1d2c153406183b201f2025c0031856000c616800710221b4400184eb15fe30cc0c780fb1862068c617400d84e20582001c0031576003400180071586019c540400d8006012c55e4003800601840068007005e012c64585c30cce139c0fb85eb1df214b4424814f01820d8415a8e39043205e2030c063001a012c001800700c200bc40885c30c4e190c3338529017e027c0fb85eb1092053c06082b506c208647868a60813f027c67f40bf817e029e1e580a6817f204431386430a5213fc1368b55013f07dc04f40a7805e170c3928e0080c7000c00680f103ee17ac2b4814e80c32044313864309fa09b4591405d87961b3a006c05d0096000c0038c91001a322c01785c30d0201840318cd480c3170c43b8c8e801b32446458105001a324c0178a5910c61084590405d800e012c0b3805d195e00bc2e18681111e32741cf8cb680bb00bc40885c30d02017425b841d00c2018e1e58725111d0186313864309fa09a42948ae3196501760178c9b0796028468f404b80fe000a008c11b1965000e0018abb0006324400380030096004405383cb06ca05b2025c00700220f2c030802f0006331c3a58cca8023012c03080070006017403180110966334a008c0110095018e0088cc480bb001c001806100960174645806319a6335c27d8b970dea078c1ac8b3480c7001c001804b09ce018c16c83b508ee069c0b786670cc6171469786b10832052a031c0070006012c648836509ce00bc08280bf14d614b40b484fb0cbe290c2e88062817f00bc063836501e6325437a816903c63bf202eca19143a0cac08d8a1f10be288a025c061000e000c02583cb005e017405f8cc902c6336a05fc1711915017650c8a21143e0e7c44786770cba1ae47278193083e288a025c003191e049400381210006018405f804b19ae331466a8cd901862cd2025c4eb1916012c66e8cdb19be030c59b404b8096218459c404b86ca00bc64b80df01c2325420f8ea70186166432f86630ba21ac42a1805d01d6012a070c069005e21c45cd40df89f6325205fca19014f287c43089ba80db10d4334406180da0184193811a80f30f2c0a84061800e029c0018121141232441e5802f00c21d2c6714061817e0f2c017807901be03a40308a5881bf02745ce40a780da000c0928c8e80db000c648800700da0f2c01780030242282405f8b8301d204d4030822f192e296424180c7014e0e4205fc02f0b7a3804697839d029101b6001806d01f6323a036c003192601b40018c8f0006325407080bf018e083c113823305022c8406f82751031038605f8a5880db2824001c15901c2001c00189a5157a2b0c0148365075a181c1a787d68007048400180e102b22694561800700520c9c1a28ac9031e07d408d806d15022b1420e826d0e4e219451d868d003e17b407c88f1151505660708003024a2b020a4c43d1e2a21bc06b40e1800e00bc070814909ea20c20a4c02f0796347c24184c110610386003802f04c2049400140c38c621ada04ec5bd1a5e120c744834f1a3d000e0038003158e05644d24003800620dc0034003800e000c0178cb9196633041e5874a800705cc0038003039a2b0c4d28ac703222af2031c135016a226c0bf83ae800706540b9812100d2001c0618063039a000c508836504de038465b83b5035e027442e40e19976038433186b11e722ca2070ca110d6e2ca2001c41f0322000c50b8905096e09bc2e28645038607046918e0f04820b6c164829f0ca5018e0b98c9d000e04840348173032a030c505806b04de0e1c0018ca312d2018c64f83b505b211dc14081af08622c8c699869511b60dac36082db0592166c1d481e903ce1a12031c17300c62c8a061c0e1029207340c8826f005e298445080c3196d06461b2826f02d2107c27d84db0cce198c21b86450d62348c17f8e0e8293217c50840e1832e0384274814881c300bc505826f1946000c52d81910292031c68983c50792345418a82070412082c1cb81e9059214b40708d431dc620720cbc26f005e21b452d419599722854003812102e632840828365005e01a427581950df212d20cac65f0cc619ac2e88d2f093210d421e80b5171d0646017819114b505260a48a1282e7001c0b980fb032a2b1c1378029017e178c6894195800e05cc0a4800701f632f40b98195017e29920cac029041e213c68941918556380c0ed8d1482e7269401780010b7a18843208529142905c61e583651c2504860908bd902422aec0908171000e32440ec8c8e82e305c419584eb077d05c60908171192103ee29680fa82e3001c0178c95192e207c173416f834e12d2090c121152a0484003816f134a00a42de86eb15862b042428dd7159105be0928007024226945638029111a2b22090c00702ce01f401785c30d02) (q (ReplayFast.packedGroup 6 0x3182043c2b9057a072202fc0d500be06641fc4085808a3052039c07307be0444079407387be0444458814a80db378400340678e86023a01ac0ef190100c6003836f188100860258a1a802303443f840018002049401a8011164e0084043800080430044010811100ce00c451f8b4516b2270c1d08e6b0d0221345af40318042019c0888011147a01b40138031005a22c44d8406d8746373c0368b4280cf013c010c051002300040438021011a0ca400080670a720042033c09500420444046807f195e326c21080850042023404f8caf012a326c21083450002019c0388a4500e620ba04fc0210512023601083290002046c0008087011902560278020811b0084088804f011a0254505802714b6328c3938c9e812b108424083c301bd02360008c9d142239ac33386bd032632da010c4d300423292043c01d1cc2085406081cb03f210ba010c021003a00047308077004200740008e6109a6021c0468f2704f202c2046c08d19ce33e467b80a31c1902366548ca717d23262043c021000202d400e82a908560ab203bc215051d00862698ca5004200d6000852d03fa0632010c02109a600d4000812701b2108465340358e3e008601083270002134c08d8ca88043006426981a50042134c01a810a8043008404f406d8e4e2d1a034c1ff0df60dfc299806c80cf29bc0888994803f0dfc0ff828f0db6021c7154001803e0f7c000401f803e01462698b24803f00042698c8d195613ac1388cad026e1564211818500d2007c0af8047195232642cc810505860f6441585f300a1007e00084d3191a32ac09b84eb195a15640c280690256283400f8c991cd60b0a00fc4d3025628346468cab000204dc1958cad0ab2008407d80bf1952007c55f400d804e0252000c001011a019c6598b270142326c2128c8f0516000400e8cb109a632940888077195e283c5608cb5001a068c5ef86d1020e17c44788b8880cf0284000801d00ce2c8c5948b2f011a0382033c001011a0284000801d035e031c06b811d002a01dc07b8067197a383465c4067814206bc06380d7023a0054000801d00ee03dc09080671c1a32fa090c6a3196d04762698ca9194e0ccc65640d7992632441998c96818f327c6458ca1193a09c43118ca28143000400e84d30142029465240a189a6000400e80a1014a2c92050c001016a007426980a1014a134c6548cab194e09c42118623195902860528c8c80ef012408e405d80be1d4a000c07709a6035c095805d195e283c1458cb314be2c9c6528423004e191c09d83d51582192c0008e0280bb04ac269812100ba013c0d780c70902028409c405d94ce298451e8a6500ba2642090cb251956329c656805d1419035e646804f01ad01fe10688b100fd01de09a8077035e035c06c828b196a32cc6578a5f1962326c3a283a51d81036606381210272120c50b8b2f197e03646514139847a1b940138a0a8243299c531833314b5031e64e8a61018e284206bc0d71915037e520899914f20364536409f94e629bc09c899280ef006402784d300420c9c6568ca9006a28346558c8d194a297459283a304e2027c32585c3012a380c5ee81210d020b140ea8077071d00d601a80de81830074060414d82aa1fdc1b840df804e2832016c02d004e266a055c035004e26fa051c03501450196032848d036102164318cb080cf0f0c033833301560d4a033c8650d2e007408280df10ca1a3432e8333029a087c0338483010a06ca0a6ca13096a32a209cc0270271052e013803113b504e673581390d020a6a059c4230166215202ec48300b900660d6801903fe0a3c1bf8f031b9201620a4c105128504d6093812b803207fc14786fb1e0608a413f82bb029d049e00c81ff051e160478185310f9102fe13880bf194e0a34316406587c6210c032829c824302fc55f411584d20922085ccad194e1c9c65240f987be2c92079c02d004e26ba075c035004e28a2072c5ab0a15038624184d301c232f4655839f01ca044407b8d2081c3041420f835f083232a434b811101bf047407b85c2811b087c0468f2681af325c64781a71922296424186e4811b139c04640cd8b061582063c0271111030e1ef8ce8818308540e340bf97ba042c5c3406d80da01ea05ac3bb10ad02c610b88208147009c516409f922a1b34207408d8a5a3b8a03fc02d004e26aa03dc1ff06fe17d2036c1ff011900060168a0f17122f7c76684470d8e0f140008a5e80cf134c6554065897a0a92031c115016100ae019802a802b0e1c00a404580ca000a003c007154e000c0038a9d0c2a0d140038003153a2ab40228aa114fe05ec2108aa510ca1a5c7358111134101160038aad068a000c54e817b154a05340c08452800f001c0228c4707be09ca022c003008a001c60c83df1836308c2418afd00ce305c7a786970222018a033cc2307be306c0a6815b13d1018e70589e8808b001c614826b06520114016806308a600b408d8c4518b638345864063805a0872030c52f0781011600380451851017673586971139012e2418126808b0114016804b05da04e4619404b808a00b422985c31c32317458686970f11011600381831855007e14c807a80030a1c00085cf018e0aac42281cf030e04ac02240078872000e00380031849001e0018a9f0096000c003801f185a029c615401f800e000c025801f185a) (ReplayFast.packedGroup 6 0x9b45a8400d802600140528013020a000c00c8c8b0042000408880e9020a01f40068c3f03e627ba006c0e9020a000403e8369001900861ef8012801b0444082800d0dde0c443218027137a0974513400d96822894676826d059a003200cc02f0119004e00c80430042004c082802f18c2317c587826d008e319405c806314a2212c0e18d130c4e00a42ed89fd019e3442023c10518c200140234019808600840098105005e001400c8c6518c2011e0db80cb13f9006602c8043010a010c0108013005e2c3c00c89fd0052011c52882a118d9011e017804300422c3c0828c610172001469c8c6d0942107424385591a6604546354019820a318402381050032318202cc04300af00bc62f404389a6004a010c01309a600bc2834013842604140178013198603d4639800119ce30f424382cd04ba165431f4013805e004c6148c8d195a121c0108b25059a09b412e830d0c8610743078d391a6a2972010cca50086000c02a8c29000a071401380570042334202bc059000a071424280e900ae09b414a4059800a07145a7804b0155015e0e9883480ab00bc6314043805e004a001c0551706015c001805900862e840248ba88087016402b800300ba010c5cf81130222011424289cf048a2dea021c0590085017602c8b8300ba01240a4405d80ae01640018b9f045a044402289cf16f6009c2298ba680b301144454057800a015c26980a5170d015e0178b7a80ab001425f800116f5013603a8044805700ac026400380aa040c02a81b900062dea02ac4d307be2e1a021c105173201245c340318e8231d2017c005097e0112015c097005e00ac01189d0802f00c462340138002318a008c26504c6151c0998290801f046400b832b06520c9c058800f000200440fd8087059e2abc6338c6318ca029c630401180ee003e008809700be02c402a80db001e004c169804300aa003c06e80988087068406c80588027132c194813d0282161c1598080801f004404b805f0162004c007832b00860c641688057052e068407f80598656017403e40578086005c2c3806700b60154265870d0aed010e02a80db05a6005c033805b001e010c1408059064a1d62021c05501b60b4c00b806700b6131c02180570a42004404b800700be02c41938329001e0cac035808901260bec1c18553011e020a044c097000e0c9c265832906560844192856301070b743d187d909f20f2c050406b82fa020c05f406780aa036c06e84c70086015c290805f01620c9c007832b002e14b410184d705a6122c1de805900ce05f4041831701ae022a033c0130996003c195809302a6019a02ccf611dfd0156263804300ae148400b805900d6015202cc4c70086015c2908327001e0cac00b889900b20b4c272852f0a5a0ef2033c39300cd01ae263804300ae1484238883e80cf05ac06040578022025c04f40118086017c058832b006e2abc06a8d1700ae3774008848d062e1c62008c32b0a2e123418b801080af010c68b800f01aa02f405a80c70339015602b84d900a9010e021805f016201ac033809701aa0cac03e83270652145424882d5062e1f0438c87f1102612843a38e8b0a8202dc637406780860ca4007832b002e0f9c20183fd0bcd0176248832b0111010e194832b0086037406a83e68087147c00780431bfe02d402e404386520cac45f801700ce010c02cc059057a015a033c329065622fc263801700ce08641dc809080cf0ca419583e7001e005c1fe83ff00ce0162060c317011502fe1958491062e02fa044c3170111028612a8c6e81170c9c16e84310fc502265578b7b033615c202fc05f065207ba02fc08b01120ca4195848b00be01f416a80c50182028434d87c0818b0ca40d2405f827e017a047c3270859022e04484cb002e023c04580cd05a603142c0855301ae169c0a940c5864e0ca421881af018a1e8a045c08f064e003c263832b002e037c16982f305ea0bdc049808b01ba034206fc0890026005c14b813d056e12e409440cd852e04f406640d7864e003c19585530d3a169c17e85fe81a320a41de40cd8b0e045a047c08f040a036c04f80170402033402c408f81b60c6c04f8327001e131c195801701a2094c12d808f0b56142c37383bc81a3036c04f84c7002e0164066825701a20ffc29040d1802e036c044809900a90336193800f0656097c047840b0a6a0ef204fc327001e131c1958017013e0c6c06d824b049a094402c808f080a063407283bc813f02c411c4089813e0c6405a81a10d66004c007808905a2034205ac4cb0652033405a857708921fdc0de40cd857e0b04167405d8026003c00b805c813f035c04f8013001e005c06f8d1700bb1acc02e83dd0a2a0c9c26584c706560b4c16b827b04a60c746ec8839077a142c06685aa81bf035c009800f03421acc04440d98026003c195817d0916059206bc32b09220b54068c0d101ae1f02068c32910f5031e06380d081af0ca4195869a813f027c068c0b1002e08e406d824d0285027e04f80c78026003c1958017046a122c169805d82fa200402e409f865601f41938329013e0694060c2d506561244194848510f61f0205fc7a70ef206ec3c340b585660ac416740b183160112051c7910439007600e84be809b00ac0a38a8c8007013400140a1859a32d204fcb89191e326c0848cae812b108422e408d820a))) (q (ReplayFast.packedGroup 6 0x1413e8007170a229c5c7400793aa2e8c5dc8271007637f2002c001000a001c08f8b29164e26e40068b2315062a04011800f001500360278044801719c42298a40800f000c5924005800603e2000c003000a2c94000826d000203b400840018006001400880011851001600880010016003457f8001000e001446280ee801b004411080110016001400080ef002a004c006841d0df22b6c4dc80af0081004e008800b001a000400280ef002a22e43c880e30022002c0068005002a000407783290f220f0c721823f073e046c5af400d81da09bc00680051d9a0f1400a800101de22c401680710e962d82006c0051e5a0d8400080ef04da10844578d8b0c86004a002c00d07be044400281b5164d003600683df022200044f98007160a376c45888f9086a2dc42fe828d06e5004e0e8812c801b0f7c1968001189a04445a88013145e079402085a1175e0a1c0388f2d001a10c4140809500a6233a005c0110002000c00580ef002e030c1ef811100261fac5178041175d002e008800b00320f7c0008b410222289461f826d03ca01042d08ba1050e01c40068ceb025e1aea00cc01100020db403683df00220444507814502ba0434405400b802a002c0088019003600545138b4700e6034a00dc0150032120c0eb8ecd11620f140ba8d1e8033000400383e51c46309a008c01118c231b400c8b0f18ce108400d83c318c9006e1ef80198006318a008c00318c6013c1ef8c65022200d4005c36f0fd6028a001c4d30016000c632801918cd000e275832b0036002c001803709a604046358c67161e09c40598b7b00223184031806518da03ec5578c6910221b440d140118006006c13880b30846134c42386b70be6191433182cb0d62004200dc00b08fd0066636800300520272007c01d0089002e005804503e2000c37a8009164232445c18c950d5602cc0548c8a8017002c004c04503e20024080821b0319002e02280030052002c5948cb904e20062005c04500162cb442f80751645002e02281f110c201340d782850dea2e12001c4d30042319c58789fd0006218463086db06fe003c00f84e309ba0e7430b800718da078c2918c69009606fc6328eb91095000e2698c67161e2184630800b0db60dfc00780030c2e018426e400f8036387c1bf846b100e153463680f1001d0086022818b03e200844dc8de30dea269450b89cd00f2283c092867514290086022818b142100660378e02801f012c63240038006048a006c0031e01002e001800e800b01fc0754003800a00c4052800d005e0064019803d0006306403489fe800700bc006803318d6008400c8031004e002c0018005087a010c63280b9008e0dfc70f8069100e307c0c482810b5211842cc88de808f002c018800d005e010c63280b9007a00cc6358021004e000c4db8a0510aa3af40d14043804200c4005804b007a003401789fc807b0084021802f001a001401880a5162a00bc006803318d600840028031014a009c00580030262108c16585f10bda1b4434681a310ca31ec05c8c64806700cc023800301fa00c400280a5005e053401e4047804200640028031014a00340178c190087219c0244033804200640028031014a003401780030086306401986930091010e001800d005e001401880fd1cc201ec4fe4021803200c4006802f000603f46118021140e1bec03d827700d10086017800d0086000c00580050062029463f843d10ce38bc63580fd0042093a021c02f001a2c7a00cc00d005e31b4001800b008610f4018800d005e009c023801918d631a4024859910ce17040bb89fc8093000c005843d0062003401780051e2a3a2420e8c6506861ec408740198006002c021843d006200340178027024a00646328b0f050e08dc74440478006002c021843d001a00bc01880b901363192021c0050062029400680548063002c017808d001b0034018800b020a2c8a018c4d30002009c001828d001a00c4021800b025a190c0828c99001a0f7c698800b020a04445138a251d12184421a8ddb134d010e013826d0082000a018c00b020a000c0038c3d023e376c4f784351c1100360008005014a134c6148027000600c42698005014a0a34096826d0b3a190c02081e30be200345064031800a02940284027800a009c02b80a503dd009e111800a80430a1c00c400b805e002c0108c71000230e2010c02f0042009c005cc91004200c40058049194d00c60108230804f010c0138049188e000463c4027805e009c0188c78808700bc58c8001160d00862698020807b14dc00180fd000a00f2013c00b0002134c00b400b8016331c0dc804518e2001426980a51999002e00581b9008a319a00cc741000603f400285370b0205342bb400d800a0dfc70f823b00b5002e3028003801a010c01380010032009c021800d00062cdc26982248007009c000800d000630e402481a88007000c0068c90800709b402480030016003402c804719ed000e013800301d20172005c0270086003400180e900162fe402ec0bb09a60522005c0270002010c006800b0033016467283df0225002e013800d045600641158027001a067c11580270002010c0068059188e09b40738259001501662698026808f097416686430cf203243b04043805e003463384d30e8200346534027801a00860178c668033134c5a5401399a6) (q (ReplayFast.packedGroup 2 0x378c003818b0dea00ac0048005000616f42f78a0d194e2e1c65581310595001e00080451cf20a1c0f8803903160014004800700163274508803f1971002e00380010012011473c828703e200e40c58005035e002c50a8ca1004a230a005c271087602b450540078002002402281f100721cac73c82870316) (ReplayFast.packedGroup 0 0x4c300063234000804503e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23670 : (runProg 6 (evenMask 217) (s23670,get4 s23670 0) p23670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h85 h89 h105 h110 h114 h116 h119 h123 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u123 (R u119 Z3248 119) 123) 127)
  have u111 := (R u127 (R u123 (R u119 Z3254 119) 123) 127)
  have u95 := (R u127 (R u123 (R u119 Z3255 119) 123) 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s23670 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z4740,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1034 116),Z6810,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u112 Z2064 112),Z7456,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3434⟩,⟨⟨Z286,Z5145,Z286,Z286⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2311,(R Z7605 u105 105),Z2311,Z2311⟩,Z3670⟩,⟨⟨Z519,(R (R Z5981 u21 21) u85 85),Z519,Z519⟩,⟨(R u32 Z1574 32),(R Z7205 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2774,(R (R Z7802 u105 105) u125 125),Z2774,Z2774⟩,Z3978⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z6542 u105 105),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u116 Z1863 116),(R Z7331 u125 125),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u123 (R u116 Z3080 116) 123),Z4326⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4870,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1141,(R Z6834 u89 89),Z1141,Z1141⟩,⟨Z2145,Z7498,Z2145,Z2145⟩,Z3488⟩,⟨⟨Z320,Z5230,Z320,Z320⟩,⟨(R u32 Z1419 32),Z7085,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2362 48),(R (R Z7649 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3721⟩,⟨⟨Z554,Z6134,Z554,Z554⟩,⟨(R u96 Z1653 96),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 (R Z2836 u115 115) 119),Z4058⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z6734,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1931,Z7354,Z1931,Z1931⟩,Z3181,Z4442⟩⟩,⟨⟨⟨Z160,Z5057,Z160,Z160⟩,⟨(R u32 Z1212 32),(R (R Z6916 u74 74) u125 125),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2214 u59 59),(R Z7524 u105 105),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3559⟩,⟨⟨(R Z351 u67 67),Z5280,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7686 u21 21) u85 85) u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3827⟩,⟨⟨Z611,Z6274,Z611,Z611⟩,⟨(R Z1762 u114 114),(R Z7249 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2965,Z4130⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6756 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1974 u110 110),(R Z7400 u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3326,Z4536⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5091,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1255,(R (R (R Z6975 u21 21) u85 85) u105 105),Z1255,Z1255⟩,⟨(R u112 Z2269 112),(R (R Z7568 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3635⟩,⟨⟨Z401,Z5658,Z401,Z401⟩,⟨(R u32 Z1531 32),(R (R Z7181 u74 74) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7724 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3863⟩,⟨⟨Z657,(R Z6422 u105 105),Z657,Z657⟩,⟨Z1818,(R (R Z7291 u74 74) u125 125),Z1818,Z1818⟩,(R Z2996 u114 114),Z4222⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z6782 u89 89),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z2016,(R (R (R Z7427 u21 21) u85 85) u105 105),Z2016,Z2016⟩,Z3385,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1107,Z1107⟩,⟨(R u112 Z2071 112),Z7463,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3443⟩,⟨⟨Z293,Z5167,Z293,Z293⟩,⟨Z1362,Z7055,Z1362,Z1362⟩,⟨Z2315,(R Z7626 u125 125),Z2315,Z2315⟩,Z3680⟩,⟨⟨Z529,Z5998,Z529,Z529⟩,⟨(R u32 Z1580 32),(R Z7210 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2781 u114 114),(R (R Z7831 u105 105) u125 125),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3994⟩,⟨⟨Z735,Z6590,Z735,Z735⟩,⟨Z1873,(R (R Z7335 u21 21) u85 85),Z1873,Z1873⟩,(R u116 Z3092 116),Z4354⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4912,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u85 85),Z6848,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2162,(R (R Z7503 u21 21) u85 85),Z2162,Z2162⟩,Z3496⟩,⟨⟨Z325,Z5253,Z325,Z325⟩,⟨(R u32 Z1430 32),Z7090,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2403 48),(R (R Z7655 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3756⟩,⟨⟨(R Z562 u67 67),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2865 u52 52) u55 55),Z4078⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6739,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1949,Z7362,Z1949,Z1949⟩,(R (R (R Z3205 u110 110) u125 125) u128 128),Z4454⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5062,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u32 Z1221 32),(R (R Z6947 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2237 u105 105) u111 111),Z7536,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3579⟩,⟨⟨Z372,Z5303,Z372,Z372⟩,⟨Z1479,(R (R (R Z7117 u21 21) u85 85) u125 125),Z1479,Z1479⟩,⟨(R u113 Z2517 113),(R Z7692 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3831⟩,⟨⟨(R Z617 u74 74),(R (R Z6302 u21 21) u85 85),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u51 Z1771 51),(R Z7257 u74 74),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R (R Z2971 u50 50) u57 57),Z4150⟩,⟨⟨(R Z933 u114 114),Z6764,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1984,Z7408,Z1984,Z1984⟩,Z3335,Z4562⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5104,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1307,(R Z6987 u89 89),Z1307,Z1307⟩,⟨(R u112 Z2279 112),(R (R Z7573 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3642⟩,⟨⟨(R u65 Z443 65),Z5733,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1535 32),(R Z7188 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2713 113),(R Z7741 u105 105),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3869⟩,⟨⟨Z668,(R (R Z6455 u21 21) u85 85),Z668,Z668⟩,⟨(R Z1844 u52 52),Z7302,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u123 Z3029 123),Z4238⟩,⟨⟨Z1003,Z6793,Z1003,Z1003⟩,⟨Z2030,(R Z7434 u89 89),Z2030,Z2030⟩,Z3397,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1119 u21 21),(R (R (R Z6822 u21 21) u85 85) u105 105),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2079,(R Z7482 u125 125),Z2079,Z2079⟩,Z3449⟩,⟨⟨Z297,Z5184,Z297,Z297⟩,⟨(R Z1385 u59 59),(R Z7061 u105 105),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3701⟩,⟨⟨(R Z536 u9 9),(R (R Z6053 u21 21) u85 85),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1633 32),(R (R Z7216 u74 74) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u127 (R u119 Z2815 119) 127),Z4010⟩,⟨⟨Z739,(R (R Z6719 u21 21) u85 85),Z739,Z739⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7342 u21 21) u85 85) u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R (R Z3128 u57 57) u63 63),Z4390⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4926,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1173 u55 55),Z6858,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u110 110),(R (R Z7509 u21 21) u85 85),(R (R (R Z2187 u74 74) u105 105) u110 110),(R (R (R Z2187 u74 74) u105 105) u110 110)⟩,Z3515⟩,⟨⟨Z334,Z5261,Z334,Z334⟩,⟨(R u96 Z1444 96),Z7098,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2410 48),(R (R Z7662 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3761⟩,⟨⟨Z567,(R (R Z6206 u74 74) u105 105),Z567,Z567⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7238 u74 74) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u119 (R u116 Z2873 116) 119),Z4090⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6748 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1956,Z7372,Z1956,Z1956⟩,(R u48 (R u32 Z3280 32) 48),Z4490⟩⟩,⟨⟨⟨Z186,Z5066,Z186,Z186⟩,⟨(R u96 Z1236 96),(R (R Z6959 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2248 48),(R Z7545 u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3615⟩,⟨⟨Z378,Z5368,Z378,Z378⟩,⟨(R (R (R (R Z1514 u85 85) u89 89) u95 95) u125 125),(R Z7130 u105 105),(R (R (R (R Z1514 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1514 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z7704 u89 89) u125 125),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3848⟩,⟨⟨Z628,(R (R Z6353 u21 21) u85 85),Z628,Z628⟩,⟨Z1783,(R (R Z7265 u74 74) u105 105),Z1783,Z1783⟩,Z2978,Z4166⟩,⟨⟨(R u51 Z945 51),Z6770,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z2001 u55 55),(R Z7416 u105 105),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3352,Z4602⟩⟩,⟨⟨⟨Z263,Z5133,Z263,Z263⟩,⟨Z1317,Z7004,Z1317,Z1317⟩,⟨(R u112 Z2286 112),(R (R Z7581 u89 89) u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3656⟩,⟨⟨Z475,Z5745,Z475,Z475⟩,⟨(R u96 Z1549 96),(R Z7193 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2749,(R Z7769 u105 105),Z2749,Z2749⟩,Z3874⟩,⟨⟨Z676,(R (R Z6461 u21 21) u85 85),Z676,Z676⟩,⟨(R u116 Z1850 116),Z7312,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u127 (R u123 Z3037 123) 127),Z4274⟩,⟨⟨(R u116 Z1019 116),Z6797,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2039 48),(R Z7439 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3418,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z6829 u89 89),Z1137,Z1137⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7492,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3460⟩,⟨⟨Z305,Z5211,Z305,Z305⟩,⟨(R u123 Z1406 123),(R Z7075 u105 105),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2352 48),(R (R Z7643 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3708⟩,⟨⟨Z544,Z6114,Z544,Z544⟩,⟨(R u96 Z1648 96),(R (R Z7220 u74 74) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u119 Z2823 119),Z4032⟩,⟨⟨Z761,(R Z6730 u125 125),Z761,Z761⟩,⟨Z1922,(R (R Z7346 u89 89) u105 105),Z1922,Z1922⟩,Z3163,Z4426⟩⟩,⟨⟨⟨Z146,Z4984,Z146,Z146⟩,⟨(R (R Z1195 u85 85) u95 95),(R Z6882 u125 125),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨Z2193,(R (R Z7515 u89 89) u105 105),Z2193,Z2193⟩,Z3540⟩,⟨⟨Z346,Z5265,Z346,Z346⟩,⟨(R u96 Z1451 96),(R Z7106 u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z7670 u21 21) u85 85) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3810⟩,⟨⟨Z590,(R (R Z6245 u21 21) u85 85),Z590,Z590⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7243 u74 74) u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2946,Z4110⟩,⟨⟨Z883,(R (R (R Z6752 u21 21) u74 74) u85 85),Z883,Z883⟩,⟨Z1966,(R Z7380 u105 105),Z1966,Z1966⟩,Z3319,Z4522⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5070,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1244 96),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2255 48),Z7558,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3619⟩,⟨⟨Z389,Z5603,Z389,Z389⟩,⟨(R u32 Z1520 32),(R Z7175 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u116 Z2673 116),(R (R Z7711 u89 89) u125 125),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3859⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6401 u21 21) u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1812 u115 115),(R (R Z7273 u74 74) u105 105),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2988,Z4198⟩,⟨⟨Z967,Z6776,Z967,Z967⟩,⟨Z2007,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2007,Z2007⟩,Z3375,Z4624⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5141,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1351,(R Z7030 u125 125),Z1351,Z1351⟩,⟨Z2302,(R Z7598 u105 105),Z2302,Z2302⟩,Z3663⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5943,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),(R Z7199 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7790 u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3878⟩,⟨⟨Z695,(R (R Z6474 u21 21) u85 85),Z695,Z695⟩,⟨(R u116 Z1854 116),(R Z7319 u125 125),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3052,Z4296⟩,⟨⟨(R u116 Z1028 116),Z6803,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2048 48),(R Z7446 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3425,Z4722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4742,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1035 116),(R Z6811 u105 105),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u112 Z2065 112),Z7458,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3436⟩,⟨⟨Z287,Z5146,Z287,Z287⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z7050 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2312,Z7609,Z2312,Z2312⟩,Z3672⟩,⟨⟨Z520,(R (R Z5982 u21 21) u85 85),Z520,Z520⟩,⟨(R u32 Z1575 32),(R Z7206 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2775,Z7809,Z2775,Z2775⟩,Z3982⟩,⟨⟨(R Z721 u110 110),(R Z6566 u125 125),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u116 Z1864 116),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u123 Z3081 123),Z4334⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4904,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u85 85),(R Z6836 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2146,(R Z7500 u125 125),Z2146,Z2146⟩,Z3491⟩,⟨⟨(R Z321 u5 5),Z5236,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u32 Z1420 32),Z7086,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7651 u21 21) u85 85) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3722⟩,⟨⟨Z557,(R Z6142 u105 105),Z557,Z557⟩,⟨(R u96 Z1655 96),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2840,Z4062⟩,⟨⟨Z777,Z6735,Z777,Z777⟩,⟨Z1934,(R Z7355 u105 105),Z1934,Z1934⟩,Z3182,Z4444⟩⟩,⟨⟨⟨Z161,Z5058,Z161,Z161⟩,⟨(R u32 Z1215 32),(R Z6921 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u123 Z2223 123),Z7528,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3560⟩,⟨⟨(R Z352 u67 67),Z5287,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1463,(R (R (R Z7111 u21 21) u85 85) u105 105),Z1463,Z1463⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R Z7688 u89 89),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,Z3828⟩,⟨⟨(R Z612 u74 74),Z6282,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1763 u114 114),(R (R Z7250 u74 74) u105 105),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R Z2967 u50 50) u57 57),Z4138⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6759 u74 74),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1976 u110 110),Z7402,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3327,Z4538⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5097,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6977 u21 21) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2273 112),(R (R Z7569 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3637⟩,⟨⟨Z403,Z5712,Z403,Z403⟩,⟨(R u32 Z1532 32),(R Z7183 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7726 u89 89) u125 125),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3864⟩,⟨⟨Z665,(R (R (R Z6449 u21 21) u85 85) u89 89),Z665,Z665⟩,⟨Z1819,Z7293,Z1819,Z1819⟩,(R Z2997 u114 114),Z4230⟩,⟨⟨Z989,(R Z6786 u105 105),Z989,Z989⟩,⟨(R u119 Z2019 119),(R (R Z7429 u21 21) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3393,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R (R Z6819 u21 21) u85 85),Z1112,Z1112⟩,⟨(R u112 Z2073 112),(R Z7469 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3445⟩,⟨⟨Z294,Z5173,Z294,Z294⟩,⟨Z1371,(R (R Z7056 u21 21) u85 85),Z1371,Z1371⟩,⟨(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125),(R (R (R Z7633 u21 21) u85 85) u89 89),(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125),(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125)⟩,Z3684⟩,⟨⟨Z530,(R Z6002 u105 105),Z530,Z530⟩,⟨(R u32 Z1627 32),(R Z7212 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2782 u114 114),(R Z7847 u125 125),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3998⟩,⟨⟨Z736,(R Z6598 u125 125),Z736,Z736⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z7336 u21 21) u85 85) u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3115,Z4362⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4915,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1146 u85 85),Z6853,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2176,(R (R Z7504 u21 21) u85 85),Z2176,Z2176⟩,Z3510⟩,⟨⟨(R Z326 u5 5),Z5258,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1431 32),Z7092,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2405 48),(R (R Z7657 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3758⟩,⟨⟨(R Z563 u67 67),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2866 u52 52),Z4080⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6740,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1950,(R Z7363 u105 105),Z1950,Z1950⟩,(R (R (R Z3207 u110 110) u125 125) u128 128),Z4458⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5063,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u96 Z1229 96),(R Z6952 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2242,(R Z7538 u125 125),Z2242,Z2242⟩,Z3595⟩,⟨⟨Z374,Z5304,Z374,Z374⟩,⟨Z1482,(R Z7120 u89 89),Z1482,Z1482⟩,⟨(R u113 Z2518 113),(R (R Z7696 u89 89) u125 125),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3832⟩,⟨⟨Z618,(R Z6322 u105 105),Z618,Z618⟩,⟨(R u51 Z1773 51),(R (R Z7258 u74 74) u105 105),(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2973,Z4154⟩,⟨⟨(R Z934 u114 114),Z6766,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1990,(R Z7410 u125 125),Z1990,Z1990⟩,Z3337,Z4570⟩⟩,⟨⟨⟨Z247,Z5110,Z247,Z247⟩,⟨Z1313,(R Z6989 u89 89),Z1313,Z1313⟩,⟨(R u112 Z2280 112),(R (R Z7575 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3644⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z5738,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u96 Z1546 96),(R Z7189 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7745,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3870⟩,⟨⟨Z669,(R (R Z6457 u21 21) u85 85),Z669,Z669⟩,⟨Z1846,Z7304,Z1846,Z1846⟩,(R u127 (R u123 Z3031 123) 127),Z4254⟩,⟨⟨(R Z1014 u52 52),(R (R Z6794 u21 21) u85 85),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2032 48),(R Z7435 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3399,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R (R Z6824 u21 21) u85 85),Z1121,Z1121⟩,⟨Z2084,(R Z7487 u125 125),Z2084,Z2084⟩,Z3452⟩,⟨⟨Z298,Z5185,Z298,Z298⟩,⟨Z1394,Z7069,Z1394,Z1394⟩,⟨(R u48 Z2349 48),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3703⟩,⟨⟨(R Z538 u9 9),(R (R Z6054 u21 21) u85 85),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1636 32),(R Z7217 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u119 Z2817 119),Z4014⟩,⟨⟨Z740,Z6722,Z740,Z740⟩,⟨Z1899,(R Z7343 u89 89),Z1899,Z1899⟩,(R (R Z3130 u53 53) u57 57),Z4394⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4932,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u119 Z1181 119),Z6860,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R (R Z7511 u21 21) u85 85) u125 125),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3528⟩,⟨⟨Z335,Z5262,Z335,Z335⟩,⟨(R u96 Z1445 96),Z7099,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2427 u63 63),(R (R Z7664 u21 21) u85 85),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3762⟩,⟨⟨Z580,(R Z6222 u74 74),Z580,Z580⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7239 u74 74) u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u116 Z2878 116),Z4094⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6749 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1957,Z7374,Z1957,Z1957⟩,(R u48 (R u32 Z3283 32) 48),Z4494⟩⟩,⟨⟨⟨Z187,Z5067,Z187,Z187⟩,⟨(R u96 Z1238 96),Z6963,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2249 48),(R Z7547 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3616⟩,⟨⟨Z379,Z5459,Z379,Z379⟩,⟨(R (R (R Z1515 u89 89) u95 95) u125 125),(R Z7145 u105 105),(R (R (R Z1515 u89 89) u95 95) u125 125),(R (R (R Z1515 u89 89) u95 95) u125 125)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7705 u89 89) u105 105),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3849⟩,⟨⟨Z634,Z6366,Z634,Z634⟩,⟨(R u51 Z1785 51),(R Z7267 u74 74),(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z2979,Z4170⟩,⟨⟨(R u51 Z946 51),Z6771,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z2002 u55 55),Z7418,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3355,Z4606⟩⟩,⟨⟨⟨Z267,Z5138,Z267,Z267⟩,⟨Z1324,(R Z7008 u125 125),Z1324,Z1324⟩,⟨(R u112 Z2287 112),Z7588,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3658⟩,⟨⟨Z478,Z5875,Z478,Z478⟩,⟨(R u96 Z1556 96),(R Z7194 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2750,Z7773,Z2750,Z2750⟩,Z3875⟩,⟨⟨Z678,(R (R Z6462 u21 21) u85 85),Z678,Z678⟩,⟨Z1851,(R Z7313 u105 105),Z1851,Z1851⟩,(R u127 (R u123 Z3038 123) 127),Z4278⟩,⟨⟨(R u116 Z1022 116),Z6798,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2041 48),(R Z7441 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3420,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4807,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R Z6830 u89 89),Z1138,Z1138⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7493,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3463⟩,⟨⟨Z308,Z5213,Z308,Z308⟩,⟨(R (R Z1407 u89 89) u95 95),Z7079,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u48 Z2359 48),(R (R Z7644 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3715⟩,⟨⟨Z545,Z6118,Z545,Z545⟩,⟨(R u96 Z1649 96),(R Z7222 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u127 (R u119 Z2827 119) 127),Z4038⟩,⟨⟨(R Z771 u95 95),(R Z6731 u74 74),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1923,(R Z7350 u89 89),Z1923,Z1923⟩,Z3164,Z4430⟩⟩,⟨⟨⟨Z150,Z4996,Z150,Z150⟩,⟨(R u32 Z1206 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2202,(R Z7517 u89 89),Z2202,Z2202⟩,Z3553⟩,⟨⟨(R Z347 u67 67),Z5266,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1452 96),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2471 48),(R (R (R (R Z7672 u21 21) u85 85) u105 105) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3813⟩,⟨⟨Z591,(R (R Z6246 u21 21) u85 85),Z591,Z591⟩,⟨Z1749,(R (R Z7245 u74 74) u89 89),Z1749,Z1749⟩,Z2958,Z4114⟩,⟨⟨Z894,(R (R Z6753 u74 74) u89 89),Z894,Z894⟩,⟨Z1969,(R Z7391 u125 125),Z1969,Z1969⟩,Z3321,Z4526⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5071,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1245 96),(R (R Z6972 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2259 48),(R Z7560 u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3620⟩,⟨⟨Z391,Z5618,Z391,Z391⟩,⟨(R u32 Z1521 32),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u116 Z2674 116),(R (R Z7713 u89 89) u105 105),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3860⟩,⟨⟨Z647,(R (R Z6402 u21 21) u85 85),Z647,Z647⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z7277 u74 74) u105 105) u125 125),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2991,Z4206⟩,⟨⟨(R Z984 u115 115),(R Z6778 u125 125),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u119 Z2009 119),(R (R Z7424 u21 21) u85 85),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3378,Z4630⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5142,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7037 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2304,Z7600,Z2304,Z2304⟩,Z3665⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z5951 u125 125),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),(R (R Z7201 u74 74) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2768,(R Z7795 u125 125),Z2768,Z2768⟩,Z3879⟩,⟨⟨Z697,(R (R (R Z6489 u21 21) u85 85) u125 125),Z697,Z697⟩,⟨(R u116 Z1856 116),(R (R Z7320 u21 21) u85 85),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R Z3073 u52 52) u59 59),Z4298⟩,⟨⟨Z1029,(R Z6805 u125 125),Z1029,Z1029⟩,⟨(R u48 Z2050 48),(R Z7452 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3427,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4745,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z6813,Z1036,Z1036⟩,⟨(R u112 Z2067 112),(R Z7460 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3437⟩,⟨⟨Z288,Z5152,Z288,Z288⟩,⟨(R Z1359 u74 74),(R (R Z7052 u74 74) u125 125),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2313,(R Z7611 u125 125),Z2313,Z2313⟩,Z3675⟩,⟨⟨Z521,(R (R Z5983 u21 21) u85 85),Z521,Z521⟩,⟨(R u32 Z1577 32),(R Z7207 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2776,(R Z7811 u125 125),Z2776,Z2776⟩,Z3986⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z6571,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1866,(R (R Z7333 u21 21) u85 85),Z1866,Z1866⟩,(R u123 (R u116 Z3086 116) 123),Z4342⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4906,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u85 85),Z6840,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2156,(R (R (R Z7501 u21 21) u85 85) u89 89),Z2156,Z2156⟩,Z3493⟩,⟨⟨(R Z322 u5 5),Z5242,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1425 32),Z7087,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2364 48),(R (R Z7652 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3724⟩,⟨⟨(R Z559 u67 67),(R Z6166 u125 125),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R u96 (R Z1658 u95 95) 96) u128 128),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R u96 (R Z1658 u95 95) 96) u128 128),(R (R u96 (R Z1658 u95 95) 96) u128 128)⟩,(R (R Z2861 u52 52) u55 55),Z4070⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6736 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1943,Z7359,Z1943,Z1943⟩,Z3184,Z4446⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5059,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u32 Z1218 32),Z6924,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u123 Z2225 123),(R Z7530 u125 125),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3561⟩,⟨⟨Z353,Z5293,Z353,Z353⟩,⟨Z1466,(R (R Z7113 u21 21) u85 85),Z1466,Z1466⟩,⟨(R u113 Z2515 113),(R Z7689 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3829⟩,⟨⟨(R Z614 u74 74),(R Z6290 u125 125),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1765,(R Z7252 u74 74),Z1765,Z1765⟩,(R (R Z2968 u50 50) u57 57),Z4146⟩,⟨⟨Z920,(R Z6761 u74 74),Z920,Z920⟩,⟨Z1977,Z7403,Z1977,Z1977⟩,Z3328,Z4542⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5100,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6979 u21 21) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2274 112),(R (R Z7570 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3639⟩,⟨⟨Z404,Z5720,Z404,Z404⟩,⟨(R u32 Z1533 32),(R Z7185 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7734 u105 105),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3866⟩,⟨⟨Z666,(R (R Z6453 u21 21) u85 85),Z666,Z666⟩,⟨Z1822,(R (R Z7295 u21 21) u85 85),Z1822,Z1822⟩,(R u127 (R u123 Z3026 123) 127),Z4234⟩,⟨⟨Z992,Z6790,Z992,Z992⟩,⟨(R u119 Z2022 119),(R (R Z7431 u21 21) u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3394,Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R (R Z6820 u21 21) u85 85),Z1113,Z1113⟩,⟨(R u112 Z2074 112),(R Z7471 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3446⟩,⟨⟨Z295,Z5178,Z295,Z295⟩,⟨Z1374,Z7059,Z1374,Z1374⟩,⟨(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125),(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125)⟩,Z3697⟩,⟨⟨Z531,Z6018,Z531,Z531⟩,⟨(R u32 Z1628 32),(R (R Z7214 u74 74) u125 125),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2783 u114 114),Z4002⟩,⟨⟨Z737,(R Z6602 u105 105),Z737,Z737⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7338 u21 21) u85 85),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R (R Z3126 u53 53) u57 57) u63 63),Z4370⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4916,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1147,(R Z6855 u125 125),Z1147,Z1147⟩,⟨(R (R (R Z2184 u74 74) u105 105) u110 110),(R (R (R Z7505 u21 21) u85 85) u105 105),(R (R (R Z2184 u74 74) u105 105) u110 110),(R (R (R Z2184 u74 74) u105 105) u110 110)⟩,Z3512⟩,⟨⟨Z329,Z5259,Z329,Z329⟩,⟨(R u32 Z1432 32),(R Z7094 u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2406 48),(R (R (R Z7659 u21 21) u85 85) u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3759⟩,⟨⟨(R Z564 u67 67),(R Z6198 u74 74),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1712,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1712,Z1712⟩,(R u119 (R u116 Z2867 116) 119),Z4082⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6745,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1951,(R Z7369 u125 125),Z1951,Z1951⟩,(R (R (R Z3208 u110 110) u125 125) u128 128),Z4462⟩⟩,⟨⟨⟨Z179,Z5064,Z179,Z179⟩,⟨(R u96 Z1232 96),Z6954,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2243 48),(R Z7539 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3613⟩,⟨⟨Z375,Z5305,Z375,Z375⟩,⟨Z1485,(R (R Z7121 u89 89) u105 105),Z1485,Z1485⟩,⟨(R u113 Z2519 113),(R (R Z7698 u89 89) u105 105),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3842⟩,⟨⟨Z621,(R Z6346 u125 125),Z621,Z621⟩,⟨(R u51 Z1775 51),(R Z7262 u74 74),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z2975,Z4158⟩,⟨⟨Z936,(R (R Z6767 u21 21) u85 85),Z936,Z936⟩,⟨Z1992,(R (R Z7411 u21 21) u85 85),Z1992,Z1992⟩,Z3339,Z4574⟩⟩,⟨⟨⟨Z261,Z5116,Z261,Z261⟩,⟨Z1315,(R Z7000 u125 125),Z1315,Z1315⟩,⟨(R u112 Z2281 112),(R (R (R Z7577 u21 21) u85 85) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3651⟩,⟨⟨Z471,Z5743,Z471,Z471⟩,⟨(R u96 Z1547 96),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2734,(R Z7747 u125 125),Z2734,Z2734⟩,Z3871⟩,⟨⟨Z670,(R (R Z6458 u21 21) u85 85),Z670,Z670⟩,⟨(R u116 Z1847 116),(R Z7306 u125 125),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u127 (R u123 Z3032 123) 127),Z4262⟩,⟨⟨(R Z1015 u52 52),(R Z6795 u89 89),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u48 Z2035 48),(R Z7436 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3412,Z4682⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4778,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1133,(R (R Z6826 u21 21) u85 85),Z1133,Z1133⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7489 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3455⟩,⟨⟨Z299,Z5197,Z299,Z299⟩,⟨(R u123 Z1395 123),(R (R Z7070 u21 21) u85 85),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2350 48),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3704⟩,⟨⟨Z541,Z6090,Z541,Z541⟩,⟨(R u32 Z1640 32),(R Z7218 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u127 (R u119 Z2821 119) 127),Z4018⟩,⟨⟨Z748,Z6723,Z748,Z748⟩,⟨Z1905,(R Z7344 u89 89),Z1905,Z1905⟩,(R (R (R Z3131 u53 53) u57 57) u63 63),Z4402⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4957,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u119 Z1184 119),(R (R Z6868 u105 105) u125 125),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2189,(R Z7513 u89 89),Z2189,Z2189⟩,Z3533⟩,⟨⟨Z336,Z5263,Z336,Z336⟩,⟨(R u96 Z1446 96),(R Z7100 u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z7666 u21 21) u85 85) u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3763⟩,⟨⟨Z586,(R (R Z6230 u74 74) u125 125),Z586,Z586⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7240 u74 74) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u116 Z2879 116),Z4098⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6750 u74 74),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1960,(R Z7376 u125 125),Z1960,Z1960⟩,(R u48 (R u32 Z3284 32) 48),Z4514⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5068,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1241 96),(R Z6964 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2253 48),(R Z7549 u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3617⟩,⟨⟨Z380,Z5537,Z380,Z380⟩,⟨(R (R (R (R Z1518 u85 85) u89 89) u95 95) u125 125),(R Z7151 u125 125),(R (R (R (R Z1518 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1518 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u116 Z2671 116),(R Z7707 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3854⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6374 u105 105),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1787 u33 33),(R Z7269 u74 74),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2984,Z4172⟩,⟨⟨(R u51 Z954 51),(R Z6772 u105 105),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z2004,Z7420,Z2004,Z2004⟩,Z3359,Z4610⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5139,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1327,Z7013,Z1327,Z1327⟩,⟨Z2292,(R Z7590 u105 105),Z2292,Z2292⟩,Z3660⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5879,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z7195 u74 74) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2754,(R Z7775 u125 125),Z2754,Z2754⟩,Z3876⟩,⟨⟨Z679,(R (R (R Z6465 u21 21) u85 85) u105 105),Z679,Z679⟩,⟨(R u116 Z1852 116),Z7315,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u127 (R u123 Z3044 123) 127),Z4282⟩,⟨⟨(R u116 Z1024 116),(R Z6799 u105 105),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2045 48),(R (R Z7443 u89 89) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3422,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4834,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,(R Z6831 u89 89),Z1139,Z1139⟩,⟨Z2136,(R Z7494 u105 105),Z2136,Z2136⟩,Z3464⟩,⟨⟨Z309,Z5217,Z309,Z309⟩,⟨Z1413,Z7082,Z1413,Z1413⟩,⟨(R u48 Z2360 48),(R (R (R Z7645 u21 21) u85 85) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3716⟩,⟨⟨Z548,(R (R Z6121 u21 21) u85 85),Z548,Z548⟩,⟨(R u96 Z1650 96),(R Z7224 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u127 (R u119 Z2828 119) 127),Z4050⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z6732,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1924,(R (R Z7352 u89 89) u125 125),Z1924,Z1924⟩,Z3166,Z4434⟩⟩,⟨⟨⟨Z158,Z5007,Z158,Z158⟩,⟨(R u32 Z1209 32),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2204,Z7522,Z2204,Z2204⟩,Z3555⟩,⟨⟨(R Z348 u67 67),Z5272,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2481 112),(R (R Z7679 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3817⟩,⟨⟨Z599,(R Z6250 u89 89),Z599,Z599⟩,⟨(R Z1759 u114 114),(R (R (R Z7247 u74 74) u89 89) u125 125),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2959,Z4122⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6754 u74 74),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1971 u110 110),(R Z7396 u125 125),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3323,Z4530⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5077,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),(R (R Z6973 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2260 48),(R Z7565 u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3632⟩,⟨⟨Z392,Z5633,Z392,Z392⟩,⟨(R u32 Z1522 32),(R Z7178 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7715 u89 89) u105 105),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3861⟩,⟨⟨Z648,(R (R Z6403 u21 21) u85 85),Z648,Z648⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7284 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R Z2993 u114 114),Z4210⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6780,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u119 Z2013 119),(R (R Z7425 u21 21) u85 85),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3380,Z4634⟩⟩,⟨⟨⟨Z276,Z5143,Z276,Z276⟩,⟨(R Z1355 u89 89),(R Z7038 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2305,Z7602,Z2305,Z2305⟩,Z3666⟩,⟨⟨Z512,Z5954,Z512,Z512⟩,⟨(R u96 Z1561 96),(R Z7202 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2769,(R Z7798 u105 105),Z2769,Z2769⟩,Z3881⟩,⟨⟨Z705,(R Z6498 u89 89),Z705,Z705⟩,⟨(R u116 Z1858 116),(R Z7325 u105 105),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z3075 u59 59),Z4318⟩,⟨⟨(R u116 Z1030 116),(R (R Z6806 u21 21) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u112 Z2058 112),Z7453,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3430,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4751,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z6817 u125 125),Z1095,Z1095⟩,⟨(R u112 Z2070 112),(R Z7461 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3439⟩,⟨⟨Z289,Z5160,Z289,Z289⟩,⟨Z1360,Z7053,Z1360,Z1360⟩,⟨Z2314,(R (R Z7617 u105 105) u125 125),Z2314,Z2314⟩,Z3677⟩,⟨⟨Z522,Z5994,Z522,Z522⟩,⟨(R u32 Z1578 32),(R (R Z7208 u74 74) u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2780,(R (R Z7826 u105 105) u125 125),Z2780,Z2780⟩,Z3990⟩,⟨⟨Z724,(R Z6574 u105 105),Z724,Z724⟩,⟨Z1871,(R (R Z7334 u21 21) u85 85),Z1871,Z1871⟩,(R u123 (R u116 Z3087 116) 123),Z4352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4910,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u85 85),(R Z6847 u125 125),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2158,(R (R Z7502 u21 21) u85 85),Z2158,Z2158⟩,Z3495⟩,⟨⟨(R Z323 u5 5),Z5247,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1426 32),(R Z7088 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3752⟩,⟨⟨(R Z560 u67 67),(R Z6170 u74 74),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2864 u55 55),Z4074⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6738,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1948,(R Z7361 u125 125),Z1948,Z1948⟩,Z3202,Z4452⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5060,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u32 Z1219 32),Z6929,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u123 Z2235 123),(R Z7532 u105 105),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3572⟩,⟨⟨Z354,Z5298,Z354,Z354⟩,⟨Z1476,(R (R Z7115 u21 21) u85 85),Z1476,Z1476⟩,⟨(R u113 Z2516 113),(R (R Z7690 u89 89) u105 105),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3830⟩,⟨⟨Z616,(R (R Z6301 u21 21) u85 85),Z616,Z616⟩,⟨Z1770,(R (R Z7256 u74 74) u125 125),Z1770,Z1770⟩,(R (R Z2970 u50 50) u57 57),Z4148⟩,⟨⟨(R Z932 u114 114),(R (R Z6763 u74 74) u125 125),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1981,(R Z7404 u105 105),Z1981,Z1981⟩,Z3333,Z4546⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5103,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z6981 u21 21) u85 85) u125 125),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2275 112),(R (R (R Z7571 u21 21) u85 85) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3641⟩,⟨⟨Z405,Z5727,Z405,Z405⟩,⟨(R u32 Z1534 32),(R (R Z7187 u74 74) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7740 u125 125),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3868⟩,⟨⟨Z667,(R (R Z6454 u21 21) u85 85),Z667,Z667⟩,⟨(R Z1843 u52 52),(R Z7300 u105 105),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u123 Z3028 123),Z4236⟩,⟨⟨Z1001,(R Z6792 u125 125),Z1001,Z1001⟩,⟨(R Z2025 u111 111),(R (R (R Z7433 u21 21) u85 85) u125 125),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3395,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4769,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R Z6821 u21 21) u85 85),Z1114,Z1114⟩,⟨(R u112 Z2076 112),Z7480,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3447⟩,⟨⟨Z296,Z5183,Z296,Z296⟩,⟨(R Z1383 u59 59),Z7060,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z7635 u21 21) u85 85) u89 89),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3699⟩,⟨⟨(R Z534 u9 9),(R Z6026 u125 125),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1629 32),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2785 u114 114),Z4006⟩,⟨⟨Z738,(R Z6714 u74 74),Z738,Z738⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7340 u21 21) u85 85),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R (R Z3127 u53 53) u57 57) u63 63),Z4378⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4924,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z6856 u105 105),Z1148,Z1148⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R Z7507 u21 21) u85 85),(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,Z3514⟩,⟨⟨Z330,Z5260,Z330,Z330⟩,⟨(R u96 Z1440 96),(R (R Z7095 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7660 u21 21) u85 85) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3760⟩,⟨⟨Z565,(R Z6202 u74 74),Z565,Z565⟩,⟨Z1723,(R (R (R (R Z7237 u21 21) u74 74) u85 85) u125 125),Z1723,Z1723⟩,(R u119 (R u116 Z2872 116) 119),Z4086⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6747 u125 125),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1953,(R Z7370 u105 105),Z1953,Z1953⟩,(R (R Z3210 u110 110) u128 128),Z4470⟩⟩,⟨⟨⟨Z184,Z5065,Z184,Z184⟩,⟨(R u96 Z1235 96),(R Z6958 u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2247 48),Z7543,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3614⟩,⟨⟨Z377,Z5345,Z377,Z377⟩,⟨(R Z1490 u21 21),(R Z7125 u89 89),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u113 Z2520 113),(R Z7702 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3847⟩,⟨⟨Z622,Z6350,Z622,Z622⟩,⟨(R u51 Z1782 51),(R (R Z7264 u74 74) u125 125),(R u51 Z1782 51),(R u51 Z1782 51)⟩,Z2976,Z4162⟩,⟨⟨Z941,Z6769,Z941,Z941⟩,⟨Z1999,Z7415,Z1999,Z1999⟩,Z3351,Z4578⟩⟩,⟨⟨⟨Z262,Z5127,Z262,Z262⟩,⟨Z1316,Z7001,Z1316,Z1316⟩,⟨(R u112 Z2285 112),(R Z7580 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3654⟩,⟨⟨Z472,Z5744,Z472,Z472⟩,⟨(R u96 Z1548 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2748,(R (R Z7753 u105 105) u125 125),Z2748,Z2748⟩,Z3872⟩,⟨⟨Z671,(R (R Z6459 u21 21) u85 85),Z671,Z671⟩,⟨Z1848,(R (R Z7308 u21 21) u85 85),Z1848,Z1848⟩,(R u123 Z3035 123),Z4270⟩,⟨⟨Z1018,Z6796,Z1018,Z1018⟩,⟨(R u48 Z2038 48),(R (R Z7437 u89 89) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3417,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4779,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1134,(R (R (R Z6828 u21 21) u85 85) u125 125),Z1134,Z1134⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7491,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3456⟩,⟨⟨Z300,Z5203,Z300,Z300⟩,⟨(R u123 Z1396 123),Z7074,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u48 Z2351 48),(R (R (R (R Z7642 u21 21) u85 85) u89 89) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3706⟩,⟨⟨Z542,(R Z6102 u74 74),Z542,Z542⟩,⟨(R u32 Z1642 32),(R Z7219 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u127 (R u119 Z2822 119) 127),Z4022⟩,⟨⟨Z749,Z6726,Z749,Z749⟩,⟨Z1920,(R Z7345 u89 89),Z1920,Z1920⟩,Z3158,Z4406⟩⟩,⟨⟨⟨Z141,Z4980,Z141,Z141⟩,⟨(R u119 Z1193 119),(R Z6877 u125 125),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2191,(R Z7514 u89 89),Z2191,Z2191⟩,Z3534⟩,⟨⟨Z341,Z5264,Z341,Z341⟩,⟨(R u96 Z1450 96),Z7102,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7668 u21 21) u85 85) u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3764⟩,⟨⟨Z588,Z6234,Z588,Z588⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z7241 u74 74) u89 89) u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u123 (R u113 Z2921 113) 123),Z4106⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6751 u74 74),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1963,(R Z7378 u105 105),Z1963,Z1963⟩,Z3317,Z4518⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5069,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1242 96),Z6966,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2254 48),(R (R Z7551 u105 105) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3618⟩,⟨⟨Z386,Z5602,Z386,Z386⟩,⟨Z1519,(R Z7174 u74 74),Z1519,Z1519⟩,⟨(R u116 Z2672 116),(R Z7709 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3858⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6390,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1796,(R (R Z7271 u74 74) u125 125),Z1796,Z1796⟩,Z2985,Z4178⟩,⟨⟨(R u51 Z956 51),Z6774,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u119 Z2006 119),(R Z7422 u125 125),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3372,Z4614⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5140,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1348,Z7028,Z1348,Z1348⟩,⟨Z2295,Z7594,Z2295,Z2295⟩,Z3661⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5883,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),(R Z7197 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7781 u105 105) u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3877⟩,⟨⟨Z692,(R (R (R Z6466 u21 21) u85 85) u105 105),Z692,Z692⟩,⟨Z1853,Z7317,Z1853,Z1853⟩,(R u123 (R Z3049 u115 115) 123),Z4290⟩,⟨⟨(R u116 Z1025 116),Z6801,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2047 48),Z7445,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3424,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R (R Z6832 u89 89) u105 105),Z1140,Z1140⟩,⟨Z2144,Z7496,Z2144,Z2144⟩,Z3465⟩,⟨⟨Z310,Z5224,Z310,Z310⟩,⟨(R u32 Z1418 32),(R (R Z7083 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2361 48),(R (R Z7647 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3719⟩,⟨⟨Z550,(R (R Z6122 u21 21) u85 85),Z550,Z550⟩,⟨(R u96 Z1652 96),(R (R Z7226 u74 74) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u127 (R u119 Z2833 119) 127),Z4054⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z6733,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1930,Z7353,Z1930,Z1930⟩,Z3167,Z4438⟩⟩,⟨⟨⟨Z159,Z5023,Z159,Z159⟩,⟨(R u32 Z1210 32),(R Z6912 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2212 u59 59),Z7523,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3557⟩,⟨⟨(R Z349 u67 67),Z5279,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7681 u21 21) u85 85) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3823⟩,⟨⟨Z600,(R Z6266 u105 105),Z600,Z600⟩,⟨(R Z1761 u114 114),(R Z7248 u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2962,Z4124⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6755 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1972 u110 110),(R (R Z7399 u21 21) u85 85),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3325,Z4534⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5083,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1250,(R (R Z6974 u21 21) u85 85),Z1250,Z1250⟩,⟨(R u48 Z2261 48),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3633⟩,⟨⟨Z400,Z5641,Z400,Z400⟩,⟨(R u32 Z1523 32),(R Z7180 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R (R Z7717 u89 89) u105 105) u125 125),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3862⟩,⟨⟨Z651,Z6414,Z651,Z651⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7286 u74 74) u125 125),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R Z2994 u114 114),Z4212⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R Z6781 u21 21) u85 85),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u119 Z2015 119),(R (R Z7426 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3384,Z4638⟩⟩,⟨⟨⟨Z277,Z5144,Z277,Z277⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7039 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2307,(R Z7604 u125 125),Z2307,Z2307⟩,Z3668⟩,⟨⟨Z518,Z5958,Z518,Z518⟩,⟨(R u32 Z1573 32),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2770,(R Z7800 u105 105),Z2770,Z2770⟩,Z3974⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z6506 u89 89) u105 105),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u116 Z1860 116),Z7327,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z3077 u52 52) u59 59),Z4322⟩,⟨⟨(R u116 Z1031 116),Z6809,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2061 112),(R Z7454 u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3433,Z4736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23670 ok23670)
