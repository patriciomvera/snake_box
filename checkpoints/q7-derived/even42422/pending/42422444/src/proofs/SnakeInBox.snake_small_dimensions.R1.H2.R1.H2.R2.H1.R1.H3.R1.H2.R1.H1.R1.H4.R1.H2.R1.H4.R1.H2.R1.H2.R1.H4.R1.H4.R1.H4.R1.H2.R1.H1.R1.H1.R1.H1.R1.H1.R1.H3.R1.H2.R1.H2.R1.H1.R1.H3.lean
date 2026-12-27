import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35874 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3539291) (lf 1098993771087822918) (lf 548875)) (node (lf 16174686383) (lf 7527046284777389129752) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 725162012774154252) (lf 16174948559) (lf 16174948559)) (node (lf 140753663492272) (lf 801717706734059532) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 43433863553039) (lf 3383707) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524441) (lf 9372026940224896368670) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 882794047717539862) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456473) (lf 9076680867865308987406) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963870386017198226) (lf 900814488306475052) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564833) (lf 9372062976718496792620) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 141302815146088) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 115458787541014) (lf 2105599) (lf 2105599))) (node (node (lf 29140078370853) (lf 1135043453861691459) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 9371909869724328706120) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908967) (lf 801715507710803976) (lf 1908967) (lf 1908967)) (node (lf 3178789) (lf 135247849947172) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432581) (lf 3211625) (lf 127557442584680) (lf 84122371432581)) (node (lf 837769598330101906) (lf 9371873814539030609944) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1089988771796639890) (lf 1098966829160628236) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727597867061) (lf 1044950571666964492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175854093) (lf 954842291477438480) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124061) (lf 9372026945722454507560) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 17248698404) (lf 5973385241) (lf 5973385241)) (node (lf 13946306040904549089338) (lf 1098956382189486094) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 972878685320454280) (lf 963865983540813870) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 46734412161093) (lf 9371909855430677545006) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 1157562558757945448) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 9076680872263355498518) (lf 3416479) (lf 3416479))) (node (node (lf 57727112224777) (lf 9371648630159615164432) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772377293) (lf 9298239990318203011150) (lf 15772377293) (lf 15772377293)) (node (lf 136904835899593) (lf 115457848623112) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195187) (lf 8560181060790966075442) (lf 3195187) (lf 3195187)))) (node (node (node (lf 106507) (lf 3482023) (lf 1108019656671527020) (lf 106507)) (node (lf 134153036538034) (lf 7379481341585722294300) (lf 134153036538034) (lf 134153036538034)) (node (lf 134704470319301) (lf 88520216379406) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 891790796242714638) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7674638256168252833928) (lf 1080947480969371672) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091037) (lf 8855247897879028072492) (lf 16980091037) (lf 16980091037)) (node (lf 1558312547588472923) (lf 141299190448178) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 68727732084845) (lf 891810587452260372) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 1144014369366499382) (lf 1286173) (lf 1286173)) (node (lf 1026937276696404100) (lf 9298239976024551850036) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 729169) (lf 639585916293333000) (lf 729169) (lf 729169)) (node (lf 3293455) (lf 891810587452260388) (lf 3293455) (lf 3293455))) (node (node (lf 1342130966160048138) (lf 9150359758868735950864) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14832738445) (lf 9372081028500401651824) (lf 14832738445) (lf 14832738445)) (node (lf 893035) (lf 9224011624975863758860) (lf 893035) (lf 893035)) (node (lf 3195205) (lf 1125997771565662258) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925142) (lf 6862963501421172195358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996333166656798742) (lf 108862456250388) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 140204310323415) (lf 1098956382188896270) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47832447000599) (lf 1080950779504255006) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 8043699245025388494892) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1126007669787672644) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 127557442535444) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613844549646) (lf 1144026463994478659) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1646665) (lf 9372062982216054931510) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 945838394246873096) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424537) (lf 115462009045028) (lf 3424537) (lf 3424537))) (node (node (lf 7449468943) (lf 9371864802941729341456) (lf 7449468943) (lf 7449468943)) (node (lf 14966972559) (lf 882794046778015752) (lf 14966972559) (lf 14966972559)) (node (lf 13429788191944845393964) (lf 675616917167456268) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3539273) (lf 1108000970208362564) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 9463472261) (lf 3440993) (lf 1044943972583931974) (lf 9463472261)) (node (lf 11879653521) (lf 7379481339386699038744) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 801729253753634828) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 945863683283124236) (lf 16846332147) (lf 16846332147))) (node (node (lf 9961593105863934074890) (lf 3506559) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8254890043) (lf 7379481348182792060968) (lf 8254890043) (lf 8254890043)) (node (lf 8191327264458147414166) (lf 141301338259478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 891790798927478798) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31337759301653) (lf 963864884029186092) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548449) (lf 7896026214343152943150) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 134154512769140) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 1125982378402283542) (lf 3162371) (lf 3162371))) (node (node (lf 160532187676709) (lf 6346364587667236257808) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455598217) (lf 8855419052257054507084) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 137447141654564) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187370117) (lf 3260781) (lf 14093762668) (lf 110511187370117)) (node (lf 1089973376620322962) (lf 9372062965723380514840) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48933972254741) (lf 88520215658510) (lf 48933972254741) (lf 48933972254741)) (node (lf 1675407238955171892) (lf 1108000966450266124) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 44531361882121) (lf 1116971880478695440) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094009373) (lf 7527055302971760164908) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 17247879204) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229403) (lf 82465788182548) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 12550643859) (lf 1135002771931029550) (lf 12550643859) (lf 12550643859)) (node (lf 1459212463588810818) (lf 9372062977818008420398) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967038159) (lf 141304022384748) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 891795196973989910) (lf 3547567) (lf 3547567))) (node (node (lf 15637815465) (lf 7895918111459421437968) (lf 15637815465) (lf 15637815465)) (node (lf 15705161932) (lf 9372026969911710318676) (lf 15705161932) (lf 15705161932)) (node (lf 136905372803241) (lf 74774173548552) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 9224263847445717893170) (lf 3359031) (lf 3359031)))) (node (node (node (lf 24740957888523) (lf 3277173) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424633258007) (lf 7822230220953321111580) (lf 65424633258007) (lf 65424633258007)) (node (lf 990910679573217476) (lf 1098966829294845966) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827109511223) (lf 1098956382188765198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1466515) (lf 774704902311346204) (lf 1466515) (lf 1466515)) (node (lf 4228341791) (lf 9371765739143089799212) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 891820489163980868) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 1125997771565187092) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478164998020239958036) (lf 1080966172667043898) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12027664488512367419458) (lf 7896044233139708969014) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1827025) (lf 8559928836122088685576) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 97863917256740) (lf 3457297) (lf 3457297))) (node (node (lf 3020201997) (lf 7527055287578597376016) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 141302814277665) (lf 1695823) (lf 1695823)) (node (lf 2056427) (lf 882782497342128140) (lf 2056427) (lf 2056427)) (node (lf 3342661) (lf 9224471013028577312818) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552835717) (lf 3162491) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825639449) (lf 9371720695450234617886) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 17248698388) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372063017957968232630) (lf 7305712371992677990414) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1252047979033116695) (lf 783718698635870248) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325151) (lf 8855364991469339918380) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 115462009528390) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186097745982) (lf 135254024044564) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14966579343) (lf 1144027563506122819) (lf 14966579343) (lf 14966579343)) (node (lf 57729259986953) (lf 7896134307331279798330) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 882780298319003656) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 1098987168514752548) (lf 3375389) (lf 3375389))) (node (node (lf 3288719405) (lf 6346382606463792283672) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 115459526557704) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 891789696731217932) (lf 62129856700463) (lf 62129856700463)) (node (lf 3440975) (lf 9224416979728653418564) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1122313) (lf 3539297) (lf 108859034009670) (lf 1122313)) (node (lf 32439284441139) (lf 7379517368183718068248) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 115459526590476) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 9002893890470824935436) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198713999) (lf 756683906732064784) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107379) (lf 7379508369780556333096) (lf 12685107379) (lf 12685107379)) (node (lf 9076798001593970114710) (lf 141297311399958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979483) (lf 115458251259918) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210772) (lf 1135001672419401772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105529) (lf 9371783754641110941742) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 135254024134774) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 801723204292198422) (lf 3227907) (lf 3227907))) (node (node (lf 15503646895) (lf 7526956208386795044880) (lf 15503646895) (lf 15503646895)) (node (lf 128107132035209) (lf 9372062994310682837068) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 945864782526332936) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162411) (lf 7305793456577180106802) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 134154512400494) (lf 110512261177481)) (node (lf 64324987412501) (lf 7526983236581629083676) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 141296773922830) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 9003056020057410568204) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 79724190736521) (lf 711652308504789016) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 6715425585324827770924) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 141304022384676) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 108856349065236) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14698143891) (lf 927840484519862324) (lf 14698143891) (lf 14698143891)) (node (lf 117111478853765) (lf 7822257255745224917044) (lf 117111478853765) (lf 117111478853765)) (node (lf 14966972575) (lf 141304022384750) (lf 14966972575) (lf 14966972575)) (node (lf 3293449) (lf 115458788147222) (lf 3293449) (lf 3293449))) (node (node (lf 1044936280432255112) (lf 6420241635954756255760) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 59928551661581) (lf 9298239994716249522262) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 639588114242846732) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375425) (lf 1098993769745645618) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217805837) (lf 3211639) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639127) (lf 7822320292945868685340) (lf 12416639127) (lf 12416639127)) (node (lf 1761367) (lf 1125988427059118094) (lf 1761367) (lf 1761367)) (node (lf 1684412239320891446) (lf 945838394649526286) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46731190542357) (lf 954848888547205148) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 9297996777246626889772) (lf 8523341879) (lf 8523341879)) (node (lf 14967070931) (lf 1044942876494856260) (lf 14967070931) (lf 14967070931)) (node (lf 139105067245789) (lf 107759522054164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832345229) (lf 1117002666804314179) (lf 14832345229) (lf 14832345229)) (node (lf 118211393167559) (lf 9371864823832450269238) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 74769206771720) (lf 1810641) (lf 1810641)) (node (lf 3277077) (lf 891820483057057828) (lf 3277077) (lf 3277077))) (node (node (lf 90673421238059478307602444) (lf 7379517363785671557136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920488879407095878) (lf 1157502079175065608) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 59930564993069) (lf 76973061865484) (lf 59930564993069) (lf 59930564993069)) (node (lf 3260743) (lf 891820485741428804) (lf 3260743) (lf 3260743)))) (node (node (node (lf 918828891648401540) (lf 3277179) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639513) (lf 7379517371482252951582) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 17247879188) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 9002812826777043746830) (lf 2039929) (lf 2039929))) (node (node (lf 100615985504407) (lf 918826688061136936) (lf 100615985504407) (lf 100615985504407)) (node (lf 499769) (lf 9298113870836938735660) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 141300532609094) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099733975230) (lf 7382859796) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270367) (lf 1135024762163740739) (lf 270367) (lf 270367)) (node (lf 99135754491495030974873608) (lf 9371873833230728282170) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990891) (lf 74774172958728) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 14093746212) (lf 3490077) (lf 3490077))) (node (node (lf 3288702993) (lf 6641539518842936737816) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 88519813726216) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666798638) (lf 76973196214284) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3424597) (lf 1126007667170312260) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 40134926082057) (lf 3260771) (lf 1098987168515080262) (lf 40134926082057)) (node (lf 168229171806259) (lf 7527172385566955733016) (lf 168229171806259) (lf 168229171806259)) (node (lf 133604958691475) (lf 88520082161676) (lf 133604958691475) (lf 133604958691475)) (node (lf 16309182643) (lf 8560181039900245147660) (lf 16309182643) (lf 16309182643))) (node (node (lf 113261375783055) (lf 837748700024881168) (lf 113261375783055) (lf 113261375783055)) (node (lf 16845856947) (lf 9371864816135868874792) (lf 16845856947) (lf 16845856947)) (node (lf 8120901719) (lf 1157562553255018518) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 1126015365093998606) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 828750302635278472) (lf 900815587818102830) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9445588753034933305504) (lf 8855364992568851546158) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 141302814310504) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 945863683954212886) (lf 3293443) (lf 3293443))) (node (node (lf 15436529832) (lf 6420169578360718196752) (lf 15436529832) (lf 15436529832)) (node (lf 8560262142083443769480) (lf 9298122896727891165262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803303) (lf 9002902895471056437256) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 882803390882021426) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900812294115631236) (lf 3342703) (lf 1126034061355073652) (lf 900812294115631236)) (node (lf 103366442524850) (lf 6641602571436743295004) (lf 103366442524850) (lf 103366442524850)) (node (lf 119311307530437) (lf 1157532865903755278) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040563618513108) (lf 9076897039547911536652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6493974569610265067656) (lf 927825091357073432) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685058205) (lf 7600869300864496861228) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 115460667613234) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034554964132026) (lf 7382269972) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 119857371906194) (lf 1135006070465912884) (lf 119857371906194) (lf 119857371906194)) (node (lf 125907840311429) (lf 7822338320538517733428) (lf 125907840311429) (lf 125907840311429)) (node (lf 778321) (lf 5239505895649074839560) (lf 778321) (lf 778321)) (node (lf 3293453) (lf 1098960780235997206) (lf 3293453) (lf 3293453))) (node (node (lf 7181017099) (lf 7600833256674315042832) (lf 7181017099) (lf 7181017099)) (node (lf 14027432133) (lf 9298239996915272777818) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052578913616040) (lf 945833996468731916) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506497) (lf 9003056040948131495986) (lf 3506497) (lf 3506497)))) (node (node (node (lf 86321394720901) (lf 3309943) (lf 86321394720901) (lf 86321394720901)) (node (lf 16577388723) (lf 9372026939125384740892) (lf 16577388723) (lf 16577388723)) (node (lf 52232641372183) (lf 10804822036) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204444672215) (lf 115458250670094) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039680132513813) (lf 774706001822973982) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325103) (lf 8855337969871575646252) (lf 12819325103) (lf 12819325103)) (node (lf 16846119123) (lf 141300398407748) (lf 16846119123) (lf 16846119123)) (node (lf 1153060609606975708) (lf 108858899480596) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52228882882575) (lf 981896874993221699) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661570236615) (lf 9371900852629469298742) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105561) (lf 74774172827656) (lf 2105561) (lf 2105561)) (node (lf 3277079) (lf 107759522054180) (lf 3277079) (lf 3277079))) (node (node (lf 103365905588364) (lf 7896107262643771342864) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448463) (lf 141296371138568) (lf 14027448463) (lf 14027448463)) (node (lf 68726792233005) (lf 7231799293808627335180) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408201) (lf 1044950575425060932) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 7600977379558972555294) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 141304022384660) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 8560172033800502018062) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118208171532435) (lf 1144006672785104936) (lf 118208171532435) (lf 118208171532435)) (node (lf 96718788214909369626001440) (lf 9371927868729675431980) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 1157560357452955718) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 1126034055449444372) (lf 1056895) (lf 1056895))) (node (node (lf 1319071) (lf 1144034160575987779) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 9372062984415078187066) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 7231925392399170682888) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 137453047332900) (lf 3440927) (lf 3440927))) (node (node (lf 7583703057) (lf 7379454317788934766616) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1125988426656464904) (lf 5436416017) (lf 5436416017)) (node (lf 62129856913489) (lf 7231925394598193938444) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359067) (lf 9224480030123436720196) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 17314627594) (lf 3318163) (lf 1108000970342580294) (lf 17314627594)) (node (lf 11879686313) (lf 7822194189957278826520) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 1157507577001721868) (lf 14027448465) (lf 14027448465)) (node (lf 140753663295664) (lf 9002812825677532119052) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 25840603750411) (lf 3408255) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622825) (lf 9372062969021915398174) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068439) (lf 115458787516438) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775456441) (lf 9224254820455253835790) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870386419851410) (lf 918828887084392492) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2105535) (lf 9372080991117006307372) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 14094180460) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 82470754353174) (lf 2105597) (lf 2105597))) (node (node (lf 1315079681447624741) (lf 1144050653250650179) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128107668906183) (lf 9372026963314640552008) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 801715507845021704) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 137447141638180) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92918464454789) (lf 3309929) (lf 1099005866521034856) (lf 92918464454789)) (node (lf 1089973376620331187) (lf 8855401009271242670104) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1089990970819895442) (lf 1157559254048997388) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 66528305913909) (lf 115458117042188) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361898509) (lf 963849490866397200) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107771) (lf 9372062974519473537064) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 141302814277668) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140467) (lf 1125977980356362254) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10671595667) (lf 981880382318731310) (lf 10671595667) (lf 10671595667)) (node (lf 11953868503918762827842) (lf 9371927869829187059758) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967070927) (lf 17247879276) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 9224254824853300346902) (lf 3449251) (lf 3449251))) (node (node (lf 10920940896786848227336) (lf 6346391609265000529936) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 15772377295) (lf 9372026966613175435342) (lf 15772377295) (lf 15772377295)) (node (lf 136904835899561) (lf 1098993766927073288) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277107) (lf 891810590002561074) (lf 3277107) (lf 3277107)))) (node (node (node (lf 122891) (lf 3506545) (lf 1126034055449444460) (lf 122891)) (node (lf 134153036562613) (lf 7527055294175667142684) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704738771141) (lf 141296774512654) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040562678857908) (lf 115458250539022) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237139) (lf 1116976278525206552) (lf 1237139) (lf 1237139)) (node (lf 9298010295745849426076) (lf 9150395803058917769260) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1558312547588472923) (lf 1157559256599134258) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 68727732084797) (lf 115460666703892) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237020685) (lf 918836583665786938) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276964839556) (lf 9372026952319524274228) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 106390194915959185433296928) (lf 6567680476157833232392) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375377) (lf 115460666703908) (lf 3375377) (lf 3375377))) (node (node (lf 1342130966965354506) (lf 9297933711458680799248) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 114912724033677) (lf 9372081032898448162936) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255299691) (lf 675616911396077580) (lf 8255299691) (lf 8255299691)) (node (lf 3227973) (lf 1098976173398802482) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655861) (lf 7527046288075924013086) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856315822102) (lf 141300532297748) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 140204310192311) (lf 1107963581577854990) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447049751) (lf 1134993975838007326) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 9298077842039919706156) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 1157562556342026308) (lf 6241869909) (lf 6241869909)) (node (lf 69827243729007) (lf 14093746196) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86441664369572614550765582) (lf 981897974504865859) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535120453701) (lf 9372080996614564446262) (lf 44535120453701) (lf 44535120453701)) (node (lf 876611) (lf 675614718144200712) (lf 876611) (lf 876611)) (node (lf 3473689) (lf 1044943972181000228) (lf 3473689) (lf 3473689))) (node (node (lf 11879702671) (lf 9372026932528314974224) (lf 11879702671) (lf 11879702671)) (node (lf 122609439662223) (lf 1157532865501102088) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574827) (lf 9224047653772882788364) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391821) (lf 1126015368717877316) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 13221568645) (lf 3473761) (lf 9003056051943247773766) (lf 13221568645)) (node (lf 16174686377) (lf 6715425574329711493144) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 882794047046451212) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 8560172032700990390284) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593105864873598986) (lf 3539327) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8254906427) (lf 7895990182247599030312) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002144061571222) (lf 1044923634303172630) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302006923448) (lf 9002902898769591320590) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 48929945346069) (lf 981879282807103532) (lf 48929945346069) (lf 48929945346069)) (node (lf 2105533) (lf 9150404811357684154414) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 141303620452468) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7231925400095752077334) (lf 3187075) (lf 3187075))) (node (node (lf 12282355881) (lf 6420151563962208682000) (lf 12282355881) (lf 12282355881)) (node (lf 128107668906181) (lf 9298140910026889052236) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 945863683014688776) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 1108019656671526948) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261111941) (lf 3309933) (lf 134154512400492) (lf 110512261111941)) (node (lf 1482805) (lf 9372080980121890029592) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 141296773791758) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576213) (lf 1126015364959780876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072140) (lf 1134986279256612880) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 7600842279266732589100) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 141303619682340) (lf 14564384969) (lf 14564384969)) (node (lf 139105067163867) (lf 891795194289242132) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 14698127507) (lf 1144009971319988270) (lf 14698127507) (lf 14698127507)) (node (lf 1459212463857246274) (lf 9372080992216517935150) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 17114587351) (lf 141303619682414) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 9224263832052555104278) (lf 3383707) (lf 3383707))) (node (node (lf 12416524425) (lf 9371657637358869921808) (lf 12416524425) (lf 12416524425)) (node (lf 15705260236) (lf 9372062998708729348180) (lf 15705260236) (lf 15705260236)) (node (lf 132506789159081) (lf 1098953083654602760) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506487) (lf 1044950574217101362) (lf 3506487) (lf 3506487)))) (node (node (node (lf 24740957921293) (lf 3309941) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437260579666835947542) (lf 7379517370382741323804) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1098999269854716114) (lf 1157559254183215118) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440148023) (lf 1125977980355641358) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1728659) (lf 810733699330375708) (lf 1728659) (lf 1728659)) (node (lf 8523341883) (lf 7379535393577343860780) (lf 8523341883) (lf 8523341883)) (node (lf 14832853203) (lf 1157533969039278148) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419772) (lf 891820483057057812) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478164998020239958028) (lf 1135009369000796218) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1468216364308684866) (lf 9371783759039157452854) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105567) (lf 639585921125171208) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 1098976173398310948) (lf 3490065) (lf 3490065))) (node (node (lf 7315234853) (lf 7379508356586416799760) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806791) (lf 17247862817) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722712109) (lf 891789696731086860) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162439) (lf 945864786552864836) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639541) (lf 6715425577628246376478) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 127554154201108) (lf 119311441748119) (lf 119311441748119)) (node (lf 9150697582724241866934) (lf 945853787812544526) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87421443301523) (lf 810740296400142376) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 9298086849239174463532) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 141301338652742) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711701987074490430) (lf 137453047332884) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014031999119) (lf 1080980466318344259) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 8043708259921224646714) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 891787497707962376) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 1107994367903711268) (lf 3391773) (lf 3391773))) (node (node (lf 3288719401) (lf 7379400274593406222360) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 141301338144776) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 115458116452364) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457359) (lf 107759522381892) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 22541666230281) (lf 3162467) (lf 1098987168515063878) (lf 22541666230281)) (node (lf 1378133375436881971) (lf 7896026202248525037592) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133605092925651) (lf 141301338177548) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 9076680866765797359628) (lf 16577880243) (lf 16577880243))) (node (node (lf 113811198828687) (lf 774698305241579536) (lf 113811198828687) (lf 113811198828687)) (node (lf 16845873339) (lf 9371765736944066543656) (lf 16845873339) (lf 16845873339)) (node (lf 1777753) (lf 1098966829831716886) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 115458251276302) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107210760) (lf 1144008871808360492) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450145) (lf 8855337970971087274030) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 141303754670198) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 9002812831175090257942) (lf 3252619) (lf 3252619))) (node (node (lf 12215238824) (lf 7895891089861657165840) (lf 12215238824) (lf 12215238824)) (node (lf 128107668906121) (lf 9372081008709192351820) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621361844068098120) (lf 8560181037701221892104) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195179) (lf 945863685833261106) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110512261243017) (lf 3244399) (lf 135254024044654) (lf 110512261243017)) (node (lf 64324987297813) (lf 7600770212876601507868) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262711230532) (lf 801729253887852558) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664461525) (lf 9076842996352382992396) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 97316511015053) (lf 774702703288090648) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107357) (lf 6862999537914772619308) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 882803394304573490) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501134042) (lf 14093156372) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14698373279) (lf 954862082686738484) (lf 14698373279) (lf 14698373279)) (node (lf 125907571875973) (lf 9150422829054728552500) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587295) (lf 1157560360539963508) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 1108000967121354774) (lf 3326217) (lf 3326217))) (node (node (lf 3959808045) (lf 6641602564839673528336) (lf 3959808045) (lf 3959808045)) (node (lf 12249052440094493409292) (lf 9372026971011221946454) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8855486620552901755048) (lf 639588115316588556) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 1108000969000402994) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887652997286160605194) (lf 3228023) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16577405111) (lf 7896107269240841109532) (lf 16577405111) (lf 16577405111)) (node (lf 65426915254343) (lf 1157562552718147598) (lf 65426915254343) (lf 65426915254343)) (node (lf 1684415537855774774) (lf 801718802353258510) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801155093) (lf 1080949679992627228) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341871) (lf 9371783753541599313964) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 1157552660737228868) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067245757) (lf 1126007667169984532) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14832607389) (lf 1135017065582231619) (lf 14832607389) (lf 14832607389)) (node (lf 127007486189767) (lf 7896134305132256542774) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105565) (lf 801715503818244104) (lf 2105565) (lf 2105565)) (node (lf 3293461) (lf 115461874810916) (lf 3293461) (lf 3293461))) (node (node (lf 103365905588364) (lf 9371765723749927010320) (lf 103365905588364) (lf 103365905588364)) (node (lf 12322848423588720590862) (lf 725157614459142152) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930637) (lf 1098955282677137420) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 9002902928456405270596) (lf 3293511) (lf 3293511)))) (node (node (node (lf 918828892453732493) (lf 3342715) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 8855256897381701435422) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 134151224066068) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393833) (lf 9224173755661961019406) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118208171548823) (lf 1080956277062393896) (lf 118208171548823) (lf 118208171548823)) (node (lf 499761) (lf 9371909854331165917228) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 141300532625478) (lf 6241755165) (lf 6241755165)) (node (lf 1153061709118423230) (lf 134148204101652) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 270365) (lf 1144031961552699459) (lf 270365) (lf 270365)) (node (lf 99135754527527676485877768) (lf 8855419042361449857082) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 133056612319460) (lf 1098953083654012936) (lf 133056612319460) (lf 133056612319460)) (node (lf 3522845) (lf 14093762596) (lf 3522845) (lf 3522845))) (node (node (lf 7583703085) (lf 7379409281792660979736) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 141296371859464) (lf 7583965261) (lf 7583965261)) (node (lf 13503584176538449985582) (lf 1098955282677268492) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3473749) (lf 1107993268392411204) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1188989885655154697) (lf 3309923) (lf 1126008766681956422) (lf 1188989885655154697)) (node (lf 102816619602099) (lf 7822320290746845429784) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605092909203) (lf 141296640294924) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 891789699281633292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113261375897743) (lf 900799095143686160) (lf 113261375897743) (lf 113261375897743)) (node (lf 1126004373065261234) (lf 7896134297435675148328) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401625) (lf 107762944606244) (lf 5973401625) (lf 5973401625)) (node (lf 13946306041455445885018) (lf 1044913186124136462) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 972865490711134344) (lf 918829986596020270) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 565315) (lf 9298086850338686091310) (lf 565315) (lf 565315)) (node (lf 8523604047) (lf 141302814326888) (lf 8523604047) (lf 8523604047)) (node (lf 3318163) (lf 8560172038198548529174) (lf 3318163) (lf 3318163))) (node (node (lf 15436529838) (lf 7379400270195359711248) (lf 15436529838) (lf 15436529838)) (node (lf 8560262142083443753096) (lf 9371909873022863589454) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 9224263824355973709832) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326251) (lf 9076680887656518287410) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900812294652502148) (lf 3408241) (lf 127550731681896) (lf 900812294652502148)) (node (lf 1098981675520925874) (lf 7822194192156302082076) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134704738771155) (lf 115459526606862) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513076) (lf 78067741655054) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7674566190327676371080) (lf 954846689523949592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091061) (lf 7822230229749414133804) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 141301338488882) (lf 16711884953) (lf 16711884953)) (node (lf 9298289549712696230074) (lf 134148203511828) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119859250970780) (lf 927841584031490102) (lf 119859250970780) (lf 119859250970780)) (node (lf 1026937276964864197) (lf 9371864822732938641460) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1056863) (lf 945832896688652296) (lf 1056863) (lf 1056863)) (node (lf 3162383) (lf 1125982378402873366) (lf 3162383) (lf 3162383))) (node (node (lf 7181131787) (lf 7895981161854204739600) (lf 7181131787) (lf 7181131787)) (node (lf 14027432077) (lf 9372026973210245202010) (lf 14027432077) (lf 14027432077)) (node (lf 1925227) (lf 8559928838321111941132) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 97863917731890) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95117487743109) (lf 3375481) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819292311) (lf 9372062967922403770396) (lf 12819292311) (lf 12819292311)) (node (lf 65427317907479) (lf 17247272980) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775308983) (lf 1044913185855143950) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1237015) (lf 783713201077731358) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 9150485875051465343020) (lf 12819325087) (lf 12819325087)) (node (lf 1794259) (lf 1157559257807093828) (lf 1794259) (lf 1794259)) (node (lf 1153060609606975676) (lf 108859033698324) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10551816850933027094542) (lf 1080976068271767619) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 126457663258823) (lf 8855401025763917086774) (lf 126457663258823) (lf 126457663258823)) (node (lf 1777825) (lf 1098953083653881864) (lf 1777825) (lf 1777825)) (node (lf 3293463) (lf 1098986069003108388) (lf 3293463) (lf 3293463))) (node (node (lf 12617883788) (lf 9371846788543219826704) (lf 12617883788) (lf 12617883788)) (node (lf 114912858267791) (lf 725162012505718792) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314408012) (lf 7305586270103599759372) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424585) (lf 115461875138628) (lf 3424585) (lf 3424585)))) (node (node (node (lf 17043571204107) (lf 3473789) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416622761) (lf 9371900839435329765406) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 88520752660502) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 882783599538503694) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118209782210711) (lf 783720897659125804) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 9298239971626505338924) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 1126008769299300422) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 801723200399769622) (lf 1056893) (lf 1056893))) (node (node (lf 1319069) (lf 1117024657037197379) (lf 1319069) (lf 1319069)) (node (lf 128106595147973) (lf 9372080998813587701818) (lf 128106595147973) (lf 128106595147973)) (node (lf 134155989721284) (lf 7305712368694143107080) (lf 134155989721284) (lf 134155989721284)) (node (lf 3473695) (lf 1126027458379579428) (lf 3473695) (lf 3473695))) (node (node (lf 11879702701) (lf 6641602569237720039448) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 725157614727577612) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 7305712370893166362636) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3391835) (lf 1044950575559278662) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 1126015368852095046) (lf 1204357)) (node (lf 11879686289) (lf 9297933715856727310360) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 88520081571852) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 9224173754562449391628) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 43433863667727) (lf 3441023) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622809) (lf 9372080983420424912926) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 115459526672406) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 945864782928986126) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1253401) (lf 927836086473351212) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 7379508373079091216430) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 17248698476) (lf 16980353229) (lf 16980353229)) (node (lf 2105593) (lf 1098960780235407382) (lf 2105593) (lf 2105593))) (node (node (lf 160531650773029) (lf 1144052852273938499) (lf 160531650773029) (lf 160531650773029)) (node (lf 128106595147913) (lf 9372062992111659581512) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023655) (lf 9002812823478508863496) (lf 2023655) (lf 2023655)) (node (lf 3227941) (lf 134148204118052) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110510650499205) (lf 3178861) (lf 1108013065775792232) (lf 110510650499205)) (node (lf 1089971177462849682) (lf 9371909843336049639448) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1089990970954113170) (lf 1107974028415385612) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727329169461) (lf 115458117058572) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854089) (lf 981863889644314640) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094074909) (lf 9372080988917983051816) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 17247862820) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140459) (lf 1098956382189502478) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 12550660253) (lf 1080959575597277230) (lf 12550660253) (lf 12550660253)) (node (lf 11953868503918762827842) (lf 9150666020136072118318) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 17114587355) (lf 141303619682412) (lf 17114587355) (lf 17114587355)) (node (lf 3482023) (lf 945864783465857046) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678565896) (lf 7379409277394614468624) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128657491869900) (lf 9372081009808703979598) (lf 128657491869900) (lf 128657491869900)) (node (lf 128108474212521) (lf 1108000966181830664) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309875) (lf 891810590136778802) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 7600842270470639566876) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 88520216395790) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 78072573493262) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1143997876692082712) (lf 12013723795) (lf 12013723795)) (node (lf 4228341815) (lf 9297969755648862617644) (lf 4228341815) (lf 4228341815)) (node (lf 190223699640411) (lf 1157560356110778418) (lf 190223699640411) (lf 190223699640411)) (node (lf 68727732019293) (lf 1044932977064558612) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478020867438799912972) (lf 927843783054745658) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630279) (lf 9372062981116543303732) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 7231763262812585050120) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 1044932977064558628) (lf 3408145) (lf 3408145))) (node (node (lf 1342130966965370890) (lf 9371720687753653223440) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 121509793800333) (lf 141296371245064) (lf 121509793800333) (lf 121509793800333)) (node (lf 909419) (lf 76968230027276) (lf 909419) (lf 909419)) (node (lf 3260741) (lf 1125997771565678642) (lf 3260741) (lf 3260741)))) (node (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825655833) (lf 8043555122140730982430) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 14094180372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372063017957968363734) (lf 1125977980355772430) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1252047977422454807) (lf 1144001175226966046) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819226783) (lf 9371864818334892130348) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 115462009045025) (lf 6241869901) (lf 6241869901)) (node (lf 69827243728991) (lf 14093762580) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10671546511) (lf 1080977167783411779) (lf 10671546511) (lf 10671546511)) (node (lf 57729259987013) (lf 8043699252721969889338) (lf 57729259987013) (lf 57729259987013)) (node (lf 23757406274) (lf 9224047651573859532808) (lf 23757406274) (lf 23757406274)) (node (lf 3490073) (lf 108858899480612) (lf 3490073) (lf 3490073))) (node (node (lf 12819226767) (lf 9372062961325334003728) (lf 12819226767) (lf 12819226767)) (node (lf 999913480378695822) (lf 891801246032773128) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69826572574799) (lf 801717702841630732) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457357) (lf 1044942872938086468) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13221601413) (lf 3490145) (lf 9076843028238220197958) (lf 13221601413)) (node (lf 16174686353) (lf 7379508360984463310872) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 882782501436162060) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 882782500026875916) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938927759) (lf 684626312694005776) (lf 96217938927759) (lf 96217938927759)) (node (lf 8254873651) (lf 8855220874082240544808) (lf 8254873651) (lf 8254873651)) (node (lf 9076770979996205891734) (lf 1157552657650221078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854496202495295672) (lf 9224263827654508593166) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 31337759301641) (lf 1080958476085649452) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515697) (lf 8043618181331607306286) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 135254024044577) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 7305712376390724501526) (lf 3195139) (lf 3195139))) (node (node (lf 15503581353) (lf 6862873421732043227152) (lf 15503581353) (lf 15503581353)) (node (lf 119310502109321) (lf 9371927886321861476428) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 882780301003620360) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506473) (lf 1126034055449444388) (lf 3506473) (lf 3506473)))) (node (node (node (lf 92919001391241) (lf 3342701) (lf 135254024044652) (lf 92919001391241)) (node (lf 29140480991253) (lf 6346391615862070296604) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 725162012908371982) (lf 51132995510293) (lf 51132995510293)) (node (lf 134706483601589) (lf 1044912086612508684) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 82209907429036952849072136) (lf 1143993478645571600) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 8855220876281263800364) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 141303753916452) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 115458787426324) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14698373277) (lf 900818886352986164) (lf 14698373277) (lf 14698373277)) (node (lf 117111747322053) (lf 7896026217641687826484) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 141303753916526) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 1044950572338053142) (lf 3178761) (lf 3178761))) (node (node (lf 15637881001) (lf 6420223621556246741008) (lf 15637881001) (lf 15637881001)) (node (lf 15705260238) (lf 9372081013107238862932) (lf 15705260238) (lf 15705260238)) (node (lf 136904835670185) (lf 1125974681821478920) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522875) (lf 115460667179058) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42333143965709) (lf 3342709) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639155) (lf 7896026204447548293148) (lf 12416639155) (lf 12416639155)) (node (lf 1098997070630109380) (lf 1107974028549603342) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826975031351) (lf 675618011847245838) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161436819) (lf 837755297094647836) (lf 14161436819) (lf 14161436819)) (node (lf 4228309039) (lf 7527109346167288709164) (lf 4228309039) (lf 4228309039)) (node (lf 16846135515) (lf 115461875572804) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 115461874810900) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 1144016568389754938) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762355195970) (lf 7896107283534492270646) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1826977) (lf 9002650693891923230728) (lf 1826977) (lf 1826977)) (node (lf 3522833) (lf 1107983372787269668) (lf 3522833) (lf 3522833))) (node (node (lf 7315234829) (lf 7822230214356251344912) (lf 7315234829) (lf 7315234829)) (node (lf 61029271330887) (lf 17247879201) (lf 61029271330887) (lf 61029271330887)) (node (lf 68726792478797) (lf 115458116321292) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211591) (lf 8560181070686570725444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 774704907479523460) (lf 3219847) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825541145) (lf 7379508364282998194206) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 141302814277652) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372063017957162926262) (lf 8560090969007209201678) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100615582834835) (lf 837761894164414504) (lf 100615582834835) (lf 100615582834835)) (node (lf 516153) (lf 9371873825534146887724) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 1044943976006484038) (lf 8389369941) (lf 8389369941)) (node (lf 1153061709118619870) (lf 127550597431316) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 8191210140627843072142) (lf 1144030862041055299) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 8855364999165921312826) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 115457848016904) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 1126008766681628708) (lf 3440925) (lf 3440925))) (node (node (lf 3288719377) (lf 7526974227183351070744) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 1044923633363648520) (lf 7583965263) (lf 7583965263)) (node (lf 13503584177088541573198) (lf 1044912086343516172) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3539279) (lf 1098986069003436100) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 40133852274697) (lf 3195235) (lf 1107994367904022598) (lf 40133852274697)) (node (lf 168228903354419) (lf 8855256894083166552088) (lf 168228903354419) (lf 168228903354419)) (node (lf 118211795902611) (lf 1044923633632083980) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 9224254819355742208012) (lf 16846315731) (lf 16846315731))) (node (node (lf 95668115996815) (lf 783705504496336912) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819325107) (lf 9371783751342576058408) (lf 12819325107) (lf 12819325107)) (node (lf 5973401685) (lf 1157559254720086038) (lf 5973401685) (lf 5973401685)) (node (lf 68727732002875) (lf 1098993767329726478) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 84628054252200188107194376) (lf 810743594935025710) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105521) (lf 9150485876150976970798) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 137453047652474) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 9224173760060007530518) (lf 3260675) (lf 3260675))) (node (node (lf 126456052433064) (lf 8043465042451602014224) (lf 126456052433064) (lf 126456052433064)) (node (lf 8560262142083443769540) (lf 8855401038958056620110) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361844068098088) (lf 891787500258377736) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3244331) (lf 8560172053591711318066) (lf 3244331) (lf 3244331)))) (node (node (node (lf 756688309946753156) (lf 3285391) (lf 137453047332974) (lf 756688309946753156)) (node (lf 134702591025331) (lf 9371657643955939688476) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544200349672429617172) (lf 1157522970298957838) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139104664461493) (lf 9224416948942327840780) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114908697059469) (lf 783709902542848024) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091067) (lf 7379508371979579588652) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1157532868319674418) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501134010) (lf 127550328438804) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14698373267) (lf 1080962874132160564) (lf 14698373267) (lf 14698373267)) (node (lf 125908377247941) (lf 9297996781644673400884) (lf 125908377247941) (lf 125908377247941)) (node (lf 778333) (lf 1157562559563251828) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 1126015365630869526) (lf 3178765) (lf 3178765))) (node (node (lf 3959791627) (lf 6862963493724590800912) (lf 3959791627) (lf 3959791627)) (node (lf 12249124504285802504204) (lf 9372062999808240975958) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9150634525732254580904) (lf 6567680478356856487948) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 1126015367509917746) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887797121270329483274) (lf 3252619) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819292339) (lf 9371864809538799108124) (lf 12819292339) (lf 12819292339)) (node (lf 65426915254295) (lf 88520752545812) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672243) (lf 882783596853886990) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 46732801187861) (lf 1134992876326379548) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 7896107278036934131756) (lf 8523341855) (lf 8523341855)) (node (lf 16846151899) (lf 107762944933956) (lf 16846151899) (lf 16846151899)) (node (lf 139105067049149) (lf 115462009045012) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990895282853224588) (lf 1144024264971190339) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127008023060679) (lf 9371873831031705026614) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810593) (lf 115457847885832) (lf 1810593) (lf 1810593)) (node (lf 3326229) (lf 1044942872669356068) (lf 3326229) (lf 3326229))) (node (node (lf 12617908397) (lf 7379535378184181071888) (lf 12617908397) (lf 12617908397)) (node (lf 12322920488879407095822) (lf 88519813005320) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 68727060930605) (lf 1125976880844013580) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 9076689904751377694788) (lf 3342663) (lf 3342663)))) (node (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639145) (lf 9371765731446508404766) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 141303619682324) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950943320) (lf 7305793436785970806798) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 118209782161559) (lf 1116985074618228776) (lf 118209782161559) (lf 118209782161559)) (node (lf 1056825) (lf 8855419034664868462636) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 1098987171535028294) (lf 8389369885) (lf 8389369885)) (node (lf 1153061708849987774) (lf 137447141638164) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 270361) (lf 1080983764853276739) (lf 270361) (lf 270361)) (node (lf 99135754527527676485861384) (lf 9298239979323086733370) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 1107960283042971656) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 134154512400420) (lf 3359007) (lf 3359007))) (node (node (lf 3288670225) (lf 8855148807692109463576) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 141296371875848) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 1107962482066227212) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 1126007667170328644) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1188989886728896521) (lf 3342691) (lf 9224471024023693590598) (lf 1188989886728896521)) (node (lf 100617462112403) (lf 7896107267041817853976) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970954121427) (lf 88520082178060) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2007157) (lf 891789699415851020) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 918813493921603600) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 8855401018067335692328) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 108862456250404) (lf 5973385289) (lf 5973385289)) (node (lf 13946306041455445884986) (lf 9224416950041839468558) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 972878685320454294) (lf 927837185984978990) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 1157559260223012968) (lf 6375989279) (lf 6375989279)) (node (lf 3326211) (lf 882787997585014806) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 7600761199080276983824) (lf 1384489) (lf 1384489)) (node (lf 14698537165) (lf 9298140911126400680014) (lf 14698537165) (lf 14698537165)) (node (lf 136905372803301) (lf 1044950571398529032) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391789) (lf 9224254840246463135794) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294652559497) (lf 3441009) (lf 134148204118124) (lf 900812294652559497)) (node (lf 1098981675520925874) (lf 9297933718055750565916) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 121510330785989) (lf 141301338193934) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618382004) (lf 801718802353127438) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7674638256168252850316) (lf 963853888912908312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12684992669) (lf 7896017206044386557996) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1157552659529269298) (lf 1794139) (lf 1794139)) (node (lf 9372076526007534436538) (lf 135247849357332) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 119859250954386) (lf 1080963973643788342) (lf 119859250954386) (lf 119859250954386)) (node (lf 954875284611965060) (lf 8855392017465150701620) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 761937) (lf 9224002615577585745928) (lf 761937) (lf 761937)) (node (lf 3211535) (lf 1125982378402889750) (lf 3211535) (lf 3211535))) (node (node (lf 1342104577880981514) (lf 8043555114444149587984) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14832738501) (lf 9372081016405773746266) (lf 14832738501) (lf 14832738501)) (node (lf 7449976939) (lf 639588120148426764) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 1098976173398786098) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112709673787525) (lf 3408249) (lf 112709673787525) (lf 112709673787525)) (node (lf 16577454263) (lf 9372080982320913285148) (lf 16577454263) (lf 16577454263)) (node (lf 65426780905495) (lf 141299189956628) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 78072573624334) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30238650343447) (lf 918821190502998046) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 9371846803936382615596) (lf 17114325179) (lf 17114325179)) (node (lf 16846119123) (lf 1107993271278157892) (lf 16846119123) (lf 16846119123)) (node (lf 1153060609606779068) (lf 1098987168514752532) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10551960966121102950414) (lf 1117004865827602499) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 126458200129735) (lf 9371927874227233570870) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105553) (lf 1125974681820758024) (lf 2105553) (lf 2105553)) (node (lf 3326231) (lf 1107993268392067108) (lf 3326231) (lf 3326231))) (node (node (lf 103365905588364) (lf 7600977371862391160848) (lf 103365905588364) (lf 103365905588364)) (node (lf 14966972615) (lf 88519813136392) (lf 14966972615) (lf 14966972615)) (node (lf 13429788193594314407980) (lf 945838394515308556) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3457353) (lf 115461875155012) (lf 3457353) (lf 3457353)))) (node (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 8855401012569777553438) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 141297310793750) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 882783599672721422) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 819742003801809042) (lf 810742495423397932) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564857) (lf 9372026947921477763116) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1157562556476244038) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 882787994900398102) (lf 1056889) (lf 1056889))) (node (node (lf 1319065) (lf 1135039055815114819) (lf 1319065) (lf 1319065)) (node (lf 110514274869385) (lf 9371864833728054919240) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 945853787409891336) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 7382859812) (lf 3490079) (lf 3490079))) (node (node (lf 11879702697) (lf 6862963498122637312024) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 88520081440780) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 945853787678326796) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3440987) (lf 115462009356358) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 1196164) (lf 3408225) (lf 1044943972449714246) (lf 1196164)) (node (lf 16174686381) (lf 9371720692151699734552) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 141296639705100) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 7305793435686459179020) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593097067841052682) (lf 3473791) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1531963) (lf 6641602578033813061672) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 115458788302870) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 891790798793261070) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 13745439023113) (lf 954857684640227372) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548465) (lf 9371756733043346669614) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 17248698478) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 1107967979624366102) (lf 2105585) (lf 2105585))) (node (node (lf 160532187643941) (lf 5756068777307456864272) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107132035269) (lf 9372081006510169096264) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892551) (lf 9224173752363426136072) (lf 1892551) (lf 1892551)) (node (lf 3260709) (lf 135247849963556) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001325701) (lf 3244397) (lf 1126027464285306984) (lf 92919001325701)) (node (lf 1089973376486105234) (lf 9372026936926361485336) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1744981) (lf 1125988426924900364) (lf 1744981) (lf 1744981)) (node (lf 1675405039931916340) (lf 1098993767195508748) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 26939175837705) (lf 1080943082922860560) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107765) (lf 6641611587432091074604) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 10805428260) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140443) (lf 9224470993237368012814) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14698143901) (lf 1116988373153112110) (lf 14698143901) (lf 14698143901)) (node (lf 1459208065542299714) (lf 9372026949020989390894) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14967070879) (lf 141303753916524) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 891795196839772182) (lf 3514795) (lf 3514795))) (node (node (lf 11879653513) (lf 7526983229984559317008) (lf 11879653513) (lf 11879653513)) (node (lf 14631420108) (lf 9371909876321398472788) (lf 14631420108) (lf 14631420108)) (node (lf 136905372803273) (lf 1126015364691345416) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326259) (lf 9002902918560800620594) (lf 3326259) (lf 3326259)))) (node (node (node (lf 15944059559947) (lf 3178869) (lf 15944059559947) (lf 15944059559947)) (node (lf 65425170161715) (lf 7379508363183486566428) (lf 65425170161715) (lf 65425170161715)) (node (lf 9003002018649834406084) (lf 141296774529038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511255) (lf 78072707710990) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14161207443) (lf 711654507528044572) (lf 14161207443) (lf 14161207443)) (node (lf 4228341807) (lf 9371756731943835041836) (lf 4228341807) (lf 4228341807)) (node (lf 14832853203) (lf 1157562555134066738) (lf 14832853203) (lf 14832853203)) (node (lf 68727732019261) (lf 97863783038996) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10478164982626875768844) (lf 981886979388497978) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 47834058006599) (lf 9372080995515052818484) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827033) (lf 945833996200296456) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 97863783039012) (lf 3440913) (lf 3440913))) (node (node (lf 1417261) (lf 7379481334988652527632) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 10805583892) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1007723) (lf 801717702841499660) (lf 1007723) (lf 1007723)) (node (lf 3293509) (lf 9076897060438632464434) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639543) (lf 9297933719155262193694) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 14093918228) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968363702) (lf 7231925395697705566222) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1252047979033067543) (lf 774711499381112872) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325167) (lf 8043708252224643252268) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 115462009790534) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634616894) (lf 134154512400404) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12819095695) (lf 1135020364117164099) (lf 12819095695) (lf 12819095695)) (node (lf 40136939708425) (lf 9371864826031473524794) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 801715503818375176) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 108859033698340) (lf 3522841) (lf 3522841))) (node (node (lf 104465417232526) (lf 9372080975723843518480) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 1157533965012746248) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 882782497342259212) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539277) (lf 9003056050843736145988) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 107761535877253) (lf 3514795) (lf 9224416980828165046342) (lf 107761535877253)) (node (lf 1466419) (lf 7896017195049270280216) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 891801246301208588) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 882782500161093644) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124972175) (lf 702640711203520528) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104751533025091634) (lf 9150368779262130241576) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798002144061472918) (lf 141297311383574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 1044950571801182222) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 1116987273641484332) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515681) (lf 9297996778346138517550) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 135254024396918) (lf 6376087631) (lf 6376087631)) (node (lf 3219847) (lf 945853788349415446) (lf 3219847) (lf 3219847))) (node (node (lf 15503646889) (lf 7379382255796850196496) (lf 15503646889) (lf 15503646889)) (node (lf 128106595131529) (lf 9372026965513663807564) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 9224254817156718952456) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 1126035154961088548) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110511187435657) (lf 3162479) (lf 137453047332972) (lf 110511187435657)) (node (lf 64324987412517) (lf 7379409283991684235292) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 88520215789582) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028053) (lf 1044912086746726412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849055752) (lf 702645109250031640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 9371729710346070769708) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 137449758998564) (lf 14564384921) (lf 14564384921)) (node (lf 140204578857147) (lf 107756703219732) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 12550660243) (lf 918833285130903604) (lf 12550660243) (lf 12550660243)) (node (lf 112713432342661) (lf 9371765743541136310324) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587343) (lf 137449758998638) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 115458788130838) (lf 3211529) (lf 3211529))) (node (node (lf 15637749897) (lf 7379454313390888255504) (lf 15637749897) (lf 15637749897)) (node (lf 1679437) (lf 9150666042126304673878) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 9224470989938833129480) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 115460667195442) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217707533) (lf 3162487) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 9371765730346996776988) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269854716100) (lf 1157560353694859278) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1684415537923154006) (lf 7231799294908138962958) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 29139004497941) (lf 918820090991370268) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 8043618180232095678508) (lf 4228309023) (lf 4228309023)) (node (lf 1810651) (lf 141301338636356) (lf 1810651) (lf 1810651)) (node (lf 114852675792886373586534460) (lf 107759387836436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684861581) (lf 1080973869248479299) (lf 12684861581) (lf 12684861581)) (node (lf 1468220762757849154) (lf 9371846809433940754486) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1810649) (lf 9224011622776840503304) (lf 1810649) (lf 1810649)) (node (lf 3178773) (lf 1125997771565187108) (lf 3178773) (lf 3178773))) (node (node (lf 59926403915789) (lf 9371756716550672252944) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 725156514947497992) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478765) (lf 1044912086343385100) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227975) (lf 891820485607211076) (lf 3227975) (lf 3227975)))) (node (node (node (lf 918820095555379332) (lf 3244411) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639529) (lf 7896017198347805163550) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 17247862804) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372058511608756486326) (lf 801718806379905038) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118207768879251) (lf 900812289283219496) (lf 118207768879251) (lf 118207768879251)) (node (lf 516145) (lf 9150539918246993887276) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1157552660871446598) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118619838) (lf 1099005860212703252) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1318945) (lf 1080981565829988419) (lf 1318945) (lf 1318945)) (node (lf 99135164195684672269221896) (lf 9298086856935755857978) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 1044909887320260616) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 127557442535460) (lf 3473693) (lf 3473693))) (node (node (lf 7583703087) (lf 9371648634557661675544) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 1157552656710696968) (lf 5436465169) (lf 5436465169)) (node (lf 13503584177088541573166) (lf 76973061996556) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3391829) (lf 1107993268392394820) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 40134926016521) (lf 3228003) (lf 1126008766681940038) (lf 40134926016521)) (node (lf 168229171789875) (lf 9371765728147973521432) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410819158163) (lf 1157552656979132428) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 945864782794768396) (lf 16846315699) (lf 16846315699))) (node (node (lf 113260302041231) (lf 810727102260609040) (lf 113260302041231) (lf 113260302041231)) (node (lf 16845889723) (lf 9371846801737359360040) (lf 16845889723) (lf 16845889723)) (node (lf 5973401673) (lf 1157560354231730198) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 1108000966584483854) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119307280507017) (lf 837765192699297838) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105505) (lf 7896134300734210031662) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 141304023105658) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 7305793441184017317910) (lf 3285391) (lf 3285391))) (node (node (lf 15436464296) (lf 5829873768000938803216) (lf 15436464296) (lf 15436464296)) (node (lf 7969930299079227113608) (lf 9150548944137946316878) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551554600) (lf 891787500392595464) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260715) (lf 882803390747803698) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900803498022609028) (lf 3309935) (lf 1108019662845558900) (lf 900803498022609028)) (node (lf 134702859460787) (lf 7379454319987958022172) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400518164) (lf 882794047180668942) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134705544077493) (lf 1125976880844734476) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114908697059465) (lf 900803493190197272) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1157533967831318578) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034555501002938) (lf 7248052244) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 102265185861778) (lf 1116991671687995444) (lf 102265185861778) (lf 102265185861778)) (node (lf 117111747289221) (lf 9371783757939645825076) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 1157562559697469558) (lf 778329) (lf 778329)) (node (lf 3244301) (lf 82470754942998) (lf 3244301) (lf 3244301))) (node (node (lf 7181131821) (lf 7379472327789397770256) (lf 7181131821) (lf 7181131821)) (node (lf 100344827939109294114897932) (lf 9372081014206750490710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579047833768) (lf 7231763265011608305676) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473729) (lf 1044932977333436466) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9887797121271134789642) (lf 3277175) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12282388631) (lf 9371909845535072895004) (lf 12282388631) (lf 12282388631)) (node (lf 65427317907527) (lf 141297310679060) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775538391) (lf 891790796242845710) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1243039680132481045) (lf 1144000075715338268) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325111) (lf 8043681230626878980140) (lf 12819325111) (lf 12819325111)) (node (lf 1827035) (lf 141300398391364) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 1044943972181000212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1302559) (lf 927853678659469379) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 7896161326730020814902) (lf 127008023109831) (lf 127008023109831)) (node (lf 1777873) (lf 74774038609928) (lf 1777873) (lf 1777873)) (node (lf 3211543) (lf 107759387836452) (lf 3211543) (lf 3211543))) (node (node (lf 11812577420) (lf 7822320286348798918672) (lf 11812577420) (lf 11812577420)) (node (lf 14027448519) (lf 74775447896072) (lf 14027448519) (lf 14027448519)) (node (lf 62129722466349) (lf 6567716507153875517452) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375433) (lf 9224263857341322543172) (lf 3375433) (lf 3375433)))) (node (node (node (lf 7527046286980976582788) (lf 3391869) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639129) (lf 7896107270340352737310) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 141303753916436) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950812216) (lf 945863683417341966) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100615985488019) (lf 1134999473396146216) (lf 100615985488019) (lf 100615985488019)) (node (lf 1056817) (lf 9298140892434703007788) (lf 1056817) (lf 1056817)) (node (lf 14832853205) (lf 1157559257941311558) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 134148204118036) (lf 2105473) (lf 2105473))) (node (node (lf 270353) (lf 1135026961187029059) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 9372026955618059157562) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 1125974681820889096) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 135254024044580) (lf 3408159) (lf 3408159))) (node (node (lf 7583703081) (lf 6420223625954293252120) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 1157559253780561928) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 1125976880844144652) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 9224471022924181962820) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1188989886728962057) (lf 3178857) (lf 127557442568296) (lf 1188989886728962057)) (node (lf 133603213615283) (lf 9371864807339775852568) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380739747986) (lf 141296640311308) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727597867093) (lf 9224263826554996965388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 927820693310562320) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 9371909852132142661672) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 14094180388) (lf 8120901717) (lf 8120901717)) (node (lf 13946297033705294348346) (lf 78072708431886) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 7969822190145161576584) (lf 954858784151855150) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 9150548926545760272430) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 1157560359734657128) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 882787997719232534) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 7895909104260166680592) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278989) (lf 9371927887421373104206) (lf 15772278989) (lf 15772278989)) (node (lf 132506789388489) (lf 115457848606728) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162419) (lf 945864785344905266) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 137447141654636) (lf 1006739467)) (node (lf 134152768102578) (lf 9371720694350722990108) (lf 134152768102578) (lf 134152768102578)) (node (lf 134705007206611) (lf 1157552657113350158) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150688575524852891828) (lf 882783596853755918) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7674638256168252850312) (lf 981868287690825752) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091053) (lf 8043591158634331406380) (lf 16980091053) (lf 16980091053)) (node (lf 190221820592219) (lf 141299190431794) (lf 190221820592219) (lf 190221820592219)) (node (lf 2072701) (lf 137447141048340) (lf 2072701) (lf 2072701))) (node (node (lf 119859250970770) (lf 1135007169977540662) (lf 119859250970770) (lf 119859250970770)) (node (lf 1026932878649892996) (lf 9298113875234985246772) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1056861) (lf 639585915219591176) (lf 1056861) (lf 1056861)) (node (lf 3244303) (lf 882803388063301668) (lf 3244303) (lf 3244303))) (node (node (lf 1342130966965370924) (lf 8855211853688846254096) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13758931085) (lf 9372063014101892137072) (lf 13758931085) (lf 13758931085)) (node (lf 8255283307) (lf 9002650696090946486284) (lf 8255283307) (lf 8255283307)) (node (lf 3178821) (lf 1107983372787744818) (lf 3178821) (lf 3178821)))) (node (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577388695) (lf 6641602572536254922782) (lf 16577388695) (lf 16577388695)) (node (lf 12618104422856315822150) (lf 107762944606228) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 135805995245751) (lf 78072707842062) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836387863) (lf 927828389891956766) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 7600977387255553949740) (lf 12819292335) (lf 12819292335)) (node (lf 2056411) (lf 1157560357318737988) (lf 2056411) (lf 2056411)) (node (lf 1153060609204125884) (lf 1126008766681628692) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10551960982613844549654) (lf 1135019264605519939) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 126458200178887) (lf 9372026953419035902006) (lf 126458200178887) (lf 126458200178887)) (node (lf 1712289) (lf 6567716504954852261896) (lf 1712289) (lf 1712289)) (node (lf 3408153) (lf 1126007667169984548) (lf 3408153) (lf 3408153))) (node (node (lf 1433647) (lf 7896125277042280857616) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 801729253485199368) (lf 13893165199) (lf 13893165199)) (node (lf 13429734148749316948012) (lf 8559964867118130970636) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3490121) (lf 1098993770953605188) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 9371909846634584522782) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 801729254424723478) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554777) (lf 9002893891570336563214) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963857191877664914) (lf 837764093187670060) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564849) (lf 9298276000423524368428) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 127557443002472) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 891795194289356822) (lf 1056881) (lf 1056881))) (node (node (lf 1319057) (lf 1144046255204073539) (lf 1319057) (lf 1319057)) (node (lf 128107132035271) (lf 8855401035659521736776) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 8560090965708674318344) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 134148204101668) (lf 3522847) (lf 3522847))) (node (node (lf 11879702673) (lf 7379472332187444281368) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 141296639574028) (lf 14027448521) (lf 14027448521)) (node (lf 140753663492304) (lf 8560090967907697573900) (lf 140753663492304) (lf 140753663492304)) (node (lf 3490139) (lf 115462009372742) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p35874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2172276c7010e0e2d7c3818b630baa2b248a8812900221c145b086f70ab2154c18b831106160c7c1968b590c3e127c2768b4b0b1219ec42e87210fde10dc0908a1701a244fa5a5c12900220ed618a8311036104a6380870516c21c1c5af831506222d542c4858d152606c4380870716be1c145b08b550b1a2a4c3818b63229600cc0188a1713a605d41fd812916a213c42e986cb008a02bc3a287210fc60ed2365c7010e0e2d7c3818b630ba6306c0268b4a82531c043838b5f0e0a2d845aa858d152600c44e98033142e00ac8a581290d961e54564804b169744645274795862a0c2c0ee46cb8e061c045b1870716be0c541858c1b0baa074c56441298e021c1c5af83fb02ea1c0c5b186f7008a02bc3a287210ed621dc8a38a4f00d62b2400380cb019204a42ea82ab0f2a32fc5a5828d0d95451e3818701224e2d8a5aac7010e0e2d7c3818b630aba154c5aa85d50ba62b245a89151229e45241e3804500c601ac4e98a4f02ee07e427a82ad228e1d148aac7210ed6052a8a8c7010e0a2d842ac8317062209c48a89136a29f1c043828b6116b2127c3818b630c3e1c1c5af8b550ba62d442ea8ac90dee0c54185867b10be1c8c3a39155226a274c0fc914ea2ab1c043828b6116b2127c3818b630c3e1bdc33d885f0e461d1c3838b5f16aa174c5a885d515920c54185914b229f07748a3c04500c6274c0bb914696ab1c043828b610e0e2d7c3818b630dee2fcc68c8385071e452c5aa883d0e46217c8a8914f16b2187c24f867aa29f1c043828b6117e6454468c8385071e335c67883611282109c8a78499069a0ca48a9d0710f9545461378271152600cc50b514f97e634641c2838f0e021c1c5af914b16aa20f4391885f0e0a2d8437b85590aa619ec8a6c61d089d2d56380870716be1bdc2ae85530a9617f41f983ed07f62d445aa89d3078e02c41f2514b83ee07e4549803113a54526380870716be1c0c5b1832d16a2174c5f9838f1a31451e1fd80aea28b0cb4224514383f20fec2fe5141854e1b3a89fca4f00d605523cac7010e0a2d843818b630ab2154c30e861f0f2944f615684f50cf61b3c89dc85d10f221da89cd13513a6004c89bc121142d44d62ae8317062a018c0604323864644ce3e4878b031144c63c4912f90061f1a896c243165d445e6619117195544ae03c81e6a2531ca43b3512789ea0ab40a5512598ee19cc6364a7596aa147453a51239a6a0a346615121a182217288fc3270f7f15943df911d90d6204a88dcc1b0392329288cc553062e0c2c0aa4c2398461c0418a830b1956074c0e48ac8a22f08b463a510f8c2a443a88ac299026d444e0b28138a22315742ac800d00120e6a396c86b0e59443e381870109ba1aca886c47b06bd442e0658006a21308cc0c451078e0214bc2b0510589d2143487f51038dfa12642868542a2030be433c90df0f6943d620290f4a1ff43340a650fd8252001a87dc5e521f3150c861887f100943ce0bd84fd21e543de0fd81d8a1eb0cb41cb50f38a461582878c4b1089543be1ff852321d615841ce84b106851816383840b0c0943b63838604a1d713dc27c834298b3316c62c8318a09b159482681c0a1d317dc2f850e7836219b62c0819a8cd319a42b7866ca1cb183c33250e389324332870c7291021437e391885ea19b150c3b58879100d05168668144a1bb21e43f7480d8e4e20342a150db85f2430c3d8887f910221fa3abc86d0ead436625b868aa1af15dc1a050d58b5a1a32602cc07180a0c62869c203056e074a657ccaf19620c62868c17d218a156418c50cf8c1e15ca08cc17d023143363b882f90e4e1ee2865c5050dbd432641a8796a18f185c2b9411f82fa12e408f50c582fa047a39fc8550e7d1bae37c851b0dd5430e37c86eaa18321e43b550bf8dfe17ec3dbc2f9107e21043db50bd90f220ea85dc85510dd42e62a187f91102201271cc60d0c2638e285bc6130ae51fd644087f4a16b1e44412c86b104942ce40a85648eb320d43ac4ba18e0e1c0c3808ba50bce2e82858c55d0aa6001c0058009078d42be18a830b215b00340ee47d390061f4a853c7070e0a429a38fc71f0f3542ae38c87988e7b21b439e47178f461c5c38ac715000542a60058006a14f163c2c88baea14b0cac385c7bf0e161c263848002a14716f42b2479588962d62389c795030a1c4c3c2478b8e3e1e2a850c5c520b9427e82781bea13b00341df8342a1370c54185800d077e075403a50998312425e8448790a0cf000c83381888e9f21ac3a750958e0e1c143818701177e18845e0509386f616ba83dc56520f60862848c00d000d423e0698c74a11b159c38387050aba15642bf83970b71206640c8564a1171e7c844c86b0f01421e840907b0ac9421638290838e060c4418582390c75420611782168e6b21ac39a507f846241f62b2821720f7206483cc8350f4541de0e39075a09e070a839c64d16511c463888002a0e321ac3df506f8e0a1c0423c8664a0db159440d87198e361c64001506b818a001a834c00320cf1e044358708a0cb00240035063839632a23e6c34f0e1f1f34387870d8e1a000a830c81520bf21b43e6505d8aca41340e2505b90aa1e5282cc71320af205c2b250558ae2414e23d8424a0a3175c2ec8bb8a09f1594826c7952097215440b504984b2411e2c28666a08b0fdc0fb858f0bf5) (ReplayFast.packedGroup 6 0x218c364c8410fb9190e1b080db02521c1c38287030e0215642a586430c7615bc303860b0c1a16bc2458bb3176a162c65e82491a3d190e38287010ab2154c2b3856b0af2199c2248d27019609241128cbe89db187409482650e0a1c0c36484ed0c7b190c2b5863c8d931c1c38287030e021bdc0688ba9175a2eac2c5913c89db0d8427687070e0a1c04188830b047218340648229024a346452c858b14b50b3606d812901ba13c4070854b062e0c0c16687d70d9205b23ebc7050e061c045428a8314f6187c69246c986220c2c121812901b6037407084f1059a1f5c13287050e021b245d580d316891b2606d87010dee15642a5858b1a4a1b242fe883d0e461f6c42f837506e619e421883450c8a123c5d347d78e0e1c04188830b1752034c3eb44f18e0e1c042a5831706060fdc1fc83eb1502278c5d1808f02d90b362ac8553089e112c13287070e0215742a58317062a0c0c16684f102da29fc540841503f226ac05f9065017913c62ac8553089e112c38387010aba0c5c18a84f114fe2a0420a81f91356001c848800b018113c62ac8553089e0c7c22587070e0a1c0406584f106ea1f74392886310762efc0f781f9165202344f2483b8e0e1c0437b8311061619ec36490950faf090c5a146c98e061c040f781f90d9218844f3808d16551b26380831106161b240468243139d1b2638083110616090c58342cd863e152c18b83030d920b340b646c98e0e1c1438086f715022a0c2c583750bfa1b0e3ed886110790b3603c831f04ca05d438387050e061c0437b80cb09e20dd43eb87db0fba1cac39187250ff21d1c41e8863015a17f44f18bc1177e2ecc166808f0cf6104436186c917462eec28784c089e31c1c38083150622162441d858b0b2213c4550483b8b121c1c3828701062a0c445df858f154613c6003800b03610b3603c826502ea1c1c38086f70e8e1ed405682f913c60b340468b2682531c043838b5f0e0a2d843818b6302522b242ea84f11a4a188459783b786220c2c12141298e0213c43828b610e062d8c188830b221a1c043828b61076e285c13884f10e0e2d7c0948b4f0b16128c1fb870316c61bdc2ae85531a4a19ec2e9886316a21c943ee883b06ea29d418f83c690771c041db8a1702522d3c0088015226a274a1dbc4f110760edc2ac8553062e0c44227844b023a42bc527c0c7000d20ee27887010e0e2d7c3828b610e062d8c188830b159217548868d2489e31c043838b5f0e0a2d840948b4f0b16128c1fb870316c61bdc2ac8317062218745498ac903e6175415585fd107620f4390872310ee217c367867b09ea139c2788271149e2d745a88a17025642c40904a93862a0c2c0ea4a75808a1c043838b5f0e0a2d840948b4f0b16128c1fb86f704e219ec42f872314ea05d43a38a4f00be274c0fc80ae94eb0114380870716be1c145b08129169e162c251870316c61bdc89e8b4b0ba6274c0318b5090f7156418b831120d604721dbc7010e0e2d7c3828b6102522d3c2c5870316c62d6430f83b710f600348578c23159213b42ea8d1890f70d0486b85791a390ede381870116c61c145b08b590c3e1c1c5af8129169e162c2ae855306220c2c1db8b51078e011443d84ed1a4a1754564806300d6274c5278b5504d644b243dc5530aba1c043818b630e0e2d7c0948b4f076e2d441e380450e0a2d842c58559062e0c441858d190baa2b24031806900d6274c5278b5504e209ac50b8b2f000e0474062823889db1c1c38287030aea18e42b785ae876f174c1908cd682531c043828b610e0e2d7c3818b630aba1564094801109da2d442e983b716b2187c69286cb073615d48a346cb8e0a1c0c188830b0af2190c31c860d04710ede2ae81290022156453a83990b122a4c18f87010e0e2d7c2768b5107e61c0c5b185d309e21c145b086f706220c2c3658045076e1f8c3f287210e4a20ec43d85fd05e61b3c30e910d8c4244b253aca93063e1c043838b5f0e062d8c2768b510ba62f2c1f984f10252004437b83150606161c0cd86cb008a0edc89b87e30e421d14403854314ea274c0fc912b015529d6380855d062e0c5405f8091011a29d2365c70109da2d4409480110aba0c5c18a80c10d96274a549c129002215642ae83970e021c1c5af870316c613b45a885d30aa60c5c1888c6f0242112450b8107191e031c23d810089db04a400887070e0a15742ac855309da2a4c196839b211a16c42ba844e95271c043838b5f09da2a4c09480110e062d8c2ac8317062244342ea913915914436381870116c61c145b08b590c3e1c1c5af84ed1526163468c8d250aea4522276c12900221c042ae8559062e0c44276910d0b120e6c1978c6f0242285c0838c8f227f030c003510d89da44fc6928d190b4a44348a4c7050e06451e31c860b1a0944362768d190b4a166c89f8d250252004438085590aa60c5c188832d21ea31bc0908449142e182c0838573191e0e7c886513f8e021c145b0870316c615642a9861d0c3e2d64196844e89db04a400887010e0e2d7c3818b630aba15642a985d522a22b2489a89d309da0f1c1cd804500d616245278b5516b244dc8a68b4aa26f04a400887010e0a2d842ac83170622129c89b4b4b8e061c045b182ad09ea05dc3828b610dee2d2a5aac7030e022d8c15684f502ee1c145b086f70c3e127c5a5c67b22aa)) (q (ReplayFast.packedGroup 6 0x16c2108c0f70c1a423c38287030ab2154c18a83110c7a18ec2ba8579089203340038009184503de84787070e021c0c5e08705177e0c54188830b060608444f2826101ee001c004800d04722d0c310911703e615d4611d11103622cea4f2c7010e0e423c513870317821c145df855d0ab20c44185858518ee001c848800904722d0c31091210c2241bc1cb8b8313ca219c2ba8c2319ed448638287030ab2154c27884490c7931de38087070c8a1c145df908f144e09c42538175008a1c0c5e086f70246032c52c84f109ea0ab430e814b224219da108c7010e0e423c51387050422161433386070c2213c638187010e0e2f043828bbf0ab2154c188830b047a112c278421182521c043828707177e423c513870317820c44185912d000e00240068c770472192c5a18bb30c42084489a424794b213d40678be3142e0442108c0db0e061c043838bc1061644b4003831104722d0c1538c7700121c145df908f144e09c425381750dee157418b831502ca02fc4f18211022231746158bd90ec2091c052872308271ed417c42118e0e1c043828bbf225a001c63b864b17660c2c1888239168600348478a270e062f042ac8553019e034c52c8ba900ca019c09281270892104c0e88b7717761adc52a869704223f0289ac5590a960c5c18a8311060605b424785870332066c0d8809306b616940f98c9517ee041c63a512d8e021c143838bbf0ab2152c896864b176603e4065848aa25b1c04383908f144e15642a580c30196325c245912c98ef3314383870106220c2c11c8cad18ee08b45a15131819208f2896c0e1176544ae188830b019208e2886c44f048613c65d484f1168543362bb85aea17b033411e509582ea0454057876110c21d1a847d06b0186001c846c559062e0c440048120a0d70c5c188855902393466866814a999707bc2fe4c2397ee0d9c66d4be781ea43125f1c2ad02992d663109140968b09ac33d49e5968a2794665836919a52a5e3838701152e162c5ac4a978e0e1c0454b8b82978b150c055872510152eae5c888048e4b1c943a44b9191021dd25c7c115142e05325c6c6530f422146436885096fb323c65f8311060609846938b67849204a25b0c7050e02160c3334b4f952629525a2c9e506d62d1252ac7070e061c0452a8b4f17812d7e2b8863896bb03044f14b598b222a82534caa50b1629a254bc58d152d2d56514864b14492d4638287030e022f0c3258bb6969f175c5814a558e0e1c0452a4b4586ce33ba59dc7070e0a13b43808bbf144e2a845c1859114d300645f74a558ba6176457e48678e0e1c142ae8559072e1c6e2c085ae89e3188484741d18e021c1c5c78703172607442ea871a83a3074465f8ca50e02274c59d822d18dd074665281d109e21c044b087050e06219c5348d250aea183431d86390456109c52a819d168a335c5a5c38f067d2d161958b2fa262061a52ac4f110ce29a469285750e0a1834381863903a21c1c2ac855309da0e3c51acb070891287e38387050b0206bc2d8486783a241ac5f98701062a0c441858303191e434450f883b820e31ba0e8c4f10e021c0c5c98707171e1c142a98317062a0c2c0e8883b03ba2b942ea8c1b17e6055452a804b13c2008c01284ec9077074427885890e0a1c045c8870317261c1c5c786f70ab20c5c1888045001229a45f98bc50242175450f8ae5094e09c402d867b13c2219c0fc83fb015e1f1e394874c83a313c42c487050e022e443818b930e0e2e3c37b8559062e0c4418580111532048450f84a704e207444f0805b00b22b9452a85d518de44f4067861d14690746382870117220c5c18880110ab22a640908a1f04e2129c006804509e220ec2c489610e062e4c3838b8f03f20fec00a81d10e372a4c57241d18dee17540e885fd19ae20f419387230f8e217c38d867b0f1218840c34a99862a1c043818b930e0e2e3c18581dd15ca175488d483b80221c042ae8559062e0c541888a99018220ea54cc7050e022e44137819d002213c42c4870317261c1c5c786f70ab20c5c188830b001a04848468a1f0b62129c009857513c2090c02d805916762b9452a86210baa44f2278ca930e021c145c8870317261c1c5c7831506222b942ea8d190b1616345be8a99036200c401589e109e229540389118965341842b2479d89be1aca0f9c7050e0615642a9863b0c7a182c22441d183e6175415581d10bfa42f43ce4b07819a001a564c55d062e0c5401880c095071efc1954a7f9026159253ac4990cf520ee4f08013107529a6382870117221c0c5c98311061618743108a3584862cea50bc76b10f21d7a4d5c725107d20ee0908a1e8c870c44185861d048518b65b38697171916e6253913c8b6f0c54185800700120772278c141038e17540258077183513b62dc85670b6d0b3606d812901ba13c413287070e0a1c0c38086f70aa60c5c18582cd0c3a13b45428a811506162c89e867b146a217c0aa8723107a17f40f981f914d2017c4d544ed859a187406d812901ba13c41b080e104ca15642a584ed0c8618b44e980c9045204cc50b883b084a29d42474a7b8362066253ac54b01b60c0c18b816d0b0e0d6c049819a942f1c14380904693cb2f9c5f1836517dd274e188830b0471273e885848890771c1c38287010dee15642a9854b0892122c18f8bb3176a162c3ebc67b06ea) (ReplayFast.packedGroup 6 0xc54181830b0622029406d90d1144e157418b805b0182278c07b8bbb09b607b45c184c5802a2faa10fc5590a96122c244858306b507b62ac85530662112207bc0a501b61c0438385590a960c5c18180f70a1e144c2868ba315022ecc0b683df091e0a8c383870101ee14345d980a501b615642a5850f17460c0c18b8513150205b41ef84890e062f0427a853900f2023c4f18093164e07b410f872b0ff2131434784bd0196050409e830b0535087e05280db0e061c043838bc1055a13d40b9831506220c2c18187430ed202b40a48011020e434451340f7897a050438187010e0e2f0407b8b77027a1a5c06486cc81ef12f405280db0282016c38387010ab2152c18b831106061dac3d980c9027205b408e8643144e033c0688b431752086c10f812901c22ecc07b87050e0215742ac85530a9615b4333848f07be0e9c1ad800706620f1a07bc05b0aba154c1d583c701ee001a3d9c30b06060a6a321c0a501b6016c38387010ab20c5c188811d17fe190c51347a986220c0c2c282608d9b1c0c380870717820ab427a8705177e1bdc188830b09861fe439588750d9a1874310823d16851dae25e80a501b61c0c38087070ab2152c18b831106060a642e486b30c1e1854130848b02522ecc07082ee8c871c043828707177e09c4253870317820ab427a817300b61bdc2ae8317062a05243b587210ebe201c08a8543002202a45ae42ef823a289a153d13b0ced0576208844881ef1c1c380800b065e0cdc5c18ba901ee0572123c30b062a074c0e88a552235029602d87070e020c54188830b0606077457e80a5048e072c6024247814a1c04383805b06160c540ee8246814b1c0438380a50e4221dc3818bc1055a13d43828bbf0dee2d6436786431685091e0e68afc82bb1c04383855d062a0c5c02d80c113c61564188812117b2005451340ef8e021c1c2ae8315062e016c06089e30fde1dac3818bc109ea05cc3828bbf0aa6187c24f80f717c610dc026831f01dd03de38387010ab20c5c18880d10242289a077c3c715310296380870702e6016c3828bbf0aba0c5c18a875f10ba02945a180ef144e129c1388113002203044f1801315421bdc18a83110616090c0d8861d0b1219ea077c559062e0c4408e885d00b61c043828707177e1bdc2ae8317062a03dc5d9849901de278c06082a7005a00bc55084ed04de305c0ae867881df1c043828707177e03dc5d980ef04de0bbc55040ef8e021c1c0528b4301ee2ecc38087070dee21743828bbf0932156418b83110616048407782470486187433d40ef86221c043828707177e126437b830b000e21ec077823d0c3a19da177c3170622156409087010e0a1c1c5df8499100e1c0c5e084f502e61bdc019802717060fe42a18519150203ac00340f78e021c1c3d9870317820ab40b98705177e1bdc07980f5150204a413382cf05f21c0438380a516861ddc0b9805b0aba0c5c18a80f713c602f403c815a81ef016c383870103ea07c455090d315f902963d987770ebe1c0c380870717820ab40b9805b0e0a2efc37b855d062e0c5413580f7144e1ea429b849909462ecc5c1906b01e603d45408129059e0be40b18079017a278c05287070e02156418882ef03ea0284550816300662a0407990c4814b1c043838705177e1ea42518b8309322ecc29b875f01ee289c13587b30eee1c0c5e082ad02e6016c37b8c0301e603d45408129059e0be40b181f5014a2a840198bd08f531c043838705177e1d7c07b8a2704d61c0c5e0862110ba1bdc2ac8317062219dc33d8121023a091c0778006854f00b40178a9682bb201c3bb87030e021c1c5e084f502e6016c3828bbf0dee157418b83150c9604a40788a810a32150c0ae8079014602f44f140ef8e021c143838bbf01de03b45d9864b0251091e0148027152d03de1358173094e033c088405b8e061c043838bc10e0a2efc022908f144e05d425382710f522d0c4f2824713ca016c380870701ee2a048478a2702ea43f4153800716ee21d409582c90e562eec3ba851302bd0a9e38187010e0e2f043828bbf0f522d0c31082a700b61bdc87e800716ee04ac5dd84e70d2e1b324f2c7030e021c1c38287a900b603dc540908f144e0c4418180db01be03745d9812913ca098432f8007019613c489085790c7527963838701211e289c07b8a8101be2ecc06d805b0ab2152c1518b0709151ea602d912b000d1d868928c7485471c14380858504b2184c333421182ea2e3a0f4c7050e0611043058638824b21843b0405b8e021c1c8478a27062a0c441858009001a04944f281b10aea07cc11c87010e0a1c1c5df908f144e0034092861d04e2129c37b831500120c444f281b10b1219ec42f87230f6a216c39587a90aea07cc07b8a81041e016c09480dd059e092a092c7030e021c1c5e08705177e15642a983110616443207bc7010e0e03dc0648007001a423c513870317821c145df85590aa60c44185910d042203dc306861d0e021c143838bbf211e289c13884a70dee0c541888005001227940d885890cf6217442f87210e461dac3da805b04521c04383908f144e05d40228703178204948938a5880b71c043828707177e423c513827102ea1c0c5e086f70436062c5bb8b2705460b1c17c81ed03d2278c02d8afc93cb0034004908f0e0e1c142ae8559167644441cb857f0aea))) (q (q (ReplayFast.packedGroup 6 0xc2c066823886c734041b184598012442a1b1c7030e021c145e183b5094e09c40088a5d02e6187437b867b10ca203c3b2811301b6217c430880904d634043058cd318da01dc5a3855d0ab2152c188830b014a305c1ca8cef02862e1c1b1854308b22edc247904904710ed6008826b0e061c0452e81730c3a1c145e1805b0dee0c5c2ae8559062228ac08e83b5072a00bc01980a513ce2a9402281f907f6163413780af1a021d2c23d880f176e219453a43b5862e0c442ac87010e0628ac08e861d0e0a2f0c02d86f7170e0fdc2c584a31a02031c1da8aa503ee09bc33d885f10c220f42fe85b714aa42c45c943b58e021c0c5158027000d09ae38087030e0a2f0c02d81e904d62e1c2c58d0084d70c7c380870314ba18743828bc300b61bdc18b855d0ab20c441358121073228ac0528271094e01141df8b9307e613cc1da8aa50b1a19ec42e88790fc60eca135c7030e021c145e1826b04de09c45528033145509ae1be801103d2187438187010e0a2f0c02d86f70ab2152c1358a2b094e1c9c2c68aa50062279c0fc83fb0e8e19dc3228487176e116c5c9832d175a0344634445b82e613cc02680af0e9a1d243de884110221d8c2a1845b02251d1e02d83fb03f21c0c38087051786129c0b9885f10ca218440787470eca02bc08a804d01a22e4c1968bac8e4f07a468044f189122eda135c1e90e061c043828bc300b600cc552858d1a0101de381870114ba1b3c30e87051786016c37b83170ab20c44115826b03e60c7c2788a2b0242004407b8077170d03de1fb858b09461f5a03bc6cf03e60c5c18885590242002c38187050c7a1c0452e832d005e2e4c4f3804d152601dc07b44f18d9e1c14381822b0c76181c30681f303d218f41528701178609ac0b9805b094e033c636858b170e0cb45c984f31342036c2788110859b098416646cf8aea1dc4393910b0d9d1dc62bc82ab8e061c0418b855306161e54155815516062e4c07b805114b91c9e38187010e0a2f0c02d83150622444484680090e432e1c51581b114d11b3e2ba85790e061c043828bc300b615742ac855306220c2c224863d047234042c5858d170e2a941cd802b0d9b032400345b98c1642122cdc7050e061c042ac854b09121ea45b1866909e90b3627a8b62848f181c2ba857d0ae5087e2cd857282171c0c3808705178615642a583110606122c1308bb70252192c0718c96814b1e54380855d0aa60c5c18a830b02aa0294061810b03a203dc32180bd0182059400387010c860084123847b01fd042e08582aa81ef03dc0e8410b8e0a1c0c188830b0b72001c19b82390c7902962a9879506160c5c0aa810b059a0294094831106060aac2dc82610c0e1ea43db87050e0219942bc87030c720cb41cf821e8b7315e438287030c1a032431c8337000d0b3612381d0854f002c1be833e848f2954682410b8a960c5c18180cb09b604e43bf816c814b0c5c1888559023a1e543808245054e032c0f482ab03a229541238a07055607441858553062e0554380824718de323c60d810702160294003800f059a27140128adc855715742a983c683d315e40f442a7848a1b3418b83110ab20474185855302aa1e5430e805b0e0a1c042a5848b054e13d436785d50556296c2dc8a568d9f1c143808b0115e616e632588748557091436685590a96122c30e87950616154c18b81550622047415384f50e0a1c041558bb501c2323a27ac7030e022d4443a8bb68557129c132817500b61c0437b85590aa62a0427a82ad0b720344367858d0b1621dc43e87210e4e21743b886770296192c5798ba7153e2e04025805108922b2419689e0854f016c38287030e021bdc50389ef145228ac51289e3055613d413385d509320a9c3674a8189ea0ab4367814910fa296640787708b7309c42dc4a3f86be0d642bf839a944f1c1c382857f0b6127961be803a93c71c143808b549343016c38187010ab2152c18b83110606122c5be811d04c2174c0948b51176e28ac43ac0e1192d1fbe19b83c68f6f15742a985730af20f1a3d9c5790ae50c8e18d83228eff1c14381855d0aa60f7c1d383ad0ad215b42b8835b0c721dae19683c68e531ca43bf475f8b1a09bc3db85fc8e570df401c472380b61c143808b790b1a2a52366c60716c1190e05289a100a22712052c04d009e28fa02dc7070e02154c18b830b00b602940aa8a5885df0df401b40f794aa306a077c1730c85029605280db0e061c043838bc1055a13d43828bbf0ab20c5c18880ef002203dc5d482ef0cbf127c0b9827101a2190e08a84f1942e052207bc0ef0e0e1c0407b8bbb09b602942ac855309e242a422444f189b6036c38387010ab2154c2a5831706220c0c00280c902620474224844b1502289c2bc80dd01be04a45d982610f52122432f857306fa0e8419f40ef8e0e1c0407b8bbb09b6029406d805b0aba15642a98317062a0c441858303018243444f18a2701de2ea432180c9026213c42248a810af2037406f8129176609843d4865f0ae60e8c1d081d91746025c0e88a5500fe310a321c7070e0203bc3218ba881df1c043828707177e0c54181830b0622029406d90d1144e09c4253855d062e016c06089e30e062f0415684f502e61bdc2ac861f01a203bc0a487210eda1d7c42e8723022a19ec3f880150b1210dc5c1831f0735190e00387010e0e) (ReplayFast.packedGroup 6 0x30aa0d1c3bf00dd0196381870100ca29742ae8315062e017c05f89e72136068a0eec4a707f607e40bb858b002a02bc1ba874d0f7a1f820d1c7010e060c5c1888559024228ac03b855d0aa60e5c2278b87175a00540688bd880cb1c0c38081a3000e003403380650b362c0a0d1c7030e02068c5c3855d062a0c5c02f80bf13ce1c0c38083170ab20c440908a2b019613120d1c05f0ab215741cb800d021630ac631829f18e1042e03b87030e020c5c2ac855306220c2c0908a2b000e032c06490f1047a2eb40698b4680bf1c0c38087051786016c18b85590a960c0c008805f0b1616345c38aa506c600cc018802b1456279c0ba8271094e0fec08580af0e9221043b1811301b605b454280df139e2eda085c04500b61c0438187051786017c2c58b870b1a2a940198a2b0b12018407bc0770e061c043828bc306220c2c3b08c750486316c1518b47045e3172030c0770e061c0418b855306220c2c0aa824314ba033c5a3405f81ee0d8c085838f09ea1c04381805f13ce05dc0088061101e1d2c05780450e061c042ae8553062a0c2c1e381dd1726013c58140618e021c0c07b810b06c600443828bc30f1a06bc552826f0345017e07b810b071e004403b87030e021c145e183170aba0c5405e8031005e01145528a2b04de129c03081f3175a166c581805f14ba150415283b7168d166e3808703172601dc02d85d71a4a335c2178c6e83e701dc2ac8553089d018638187010e0a2f0c253804500ee15642a9806300c22c0c52e82a903e6150606884ef042113d600880770e061c043828bc300b60c5c2ae85590aa60c542a0853d07f60fcc4f38b93017a00c4017806300c201145528a2b1606297413782a9042203440f9410b81ee0d8c02d87030e021bdc18b855d0ab20c5461f839519de0a7c08585fb07f60fcc4f38b93034b0efc05e410b81ee01dc68e836300221c0c380870517860c44185883f108a21043de878f021628ac0198aa504de0694278cc6d048608cc5a3410b8ec6218c5e48cef0e061c043828bc30dee15642a58271094e19e4089864508ba036c085436380b61c0c38081f703f22a9401889e681ef004403b87030e021c145e1805b0dee2e1c1fb84a301ee28ac1b18d1d187e33bc636842f06ea1f7c4078843053e17ec82281f9154a00b44f3429f8e061c042ae854b079e0a7a217c0770e061c042ac8553063e10c40f943638e0a1c1c0d784ec81ef03dc06d87030e021c145e18b870946016c1fb80110dee05d413881130eca1d9c40787bd10ca1f8433d8375063e0b3603b87030e021c145e185590aa60c441858243089e2d1c3118bac853f0f945d2415989b6121a07bc7010e0641ac5158b870022056438187010e0a2f0c138807700b61bdc2ac855306220c2c1218b47053e03dc63a831f01a607ca0acc7010e0641ac515854b06060c5c0b68a85170e004403b8cab18fa0564618429f8e061c042a58303062e05b4542823318ae30ac0acc15902e21c0c38087051786128c02d858b07ee01dc37b85590aa6152c13880df176e123c322867910be218c43288611082203c40487dd0eca150c1ba8115085e0c7c0f9c44f175907b6421880f0e9502960fc83fb015501de03b86cf143e0292085c48f176d029636787030e0a0c5c2ae85590aa60c441858121021602940f681f3072e44fc00282390c1a095c31c810108f611220f6c0a5021607b489f40a5821615742ac82cd014a0e5c0f6c3310d950296166810b0e061c043828bc30c3a0c5c1888559024228ac13880770b121bdc253867b10be21843da880902ea1b3c02d830b014a0dec51381f304721834151863903da0d8c27a8b630436062c5bd8b2b03de0b1c17c82a1053e29740328b0286c7016c38187010dee0d442088ba5177a0fb4287854309d2139452e806717250b3608587030e0a156403b86cf0aa60d8c1bd82cd09e2183431c8449082a001a278c6cf08b7274c0f942cd80ee0d8c2bf810b06f61c043818317062215640908a2b0d9e1c142a982cd0c1a28d431c436382161c0c38087051786187418b83110ab20484515827100ee162437b84a70cf6217c430883d0d9e016c383855d0a960e5c0f4848906c6183431c832d17260fcc1da84f516c616042d8818b16562d3c66543b58e0a1c042be866486c715642a584890e0a1c042cd82cd84d6181c332426b8e061c0418883030599042e38280770d9e1c1c38d40778e061c043828bc300b60c5c2ac855306220c2c03b815504d60484515810b170e162c6368bef002a041c4f38c8d00b244fa085c7030e021c145e183170622156413581211456129c138830b0aa601dc0aa80450d9e187402d86f70aba0e6c888831f03d2001c091812b018603245428bbd0216191430386770c722174196887917261f8c1f984e5076509ae1858553062e01dc0aa86cf0c3a1c0c38087051786016c37b85590a960c440088009000e43f406581230256030c0648b7b150a2ef408e810b059205c42898a2b0c8a181c13884a70cee18e442d844911020c7c3ba80f702be2e1c06f837d09e101de38087030e0a2f0c02d83170aba156418a831104d601dc090839b0e4101de13587010e0601dc5a38a5d0e0a2f0c02d855d0ab2154c00883b504e2129c1b1858b0b1a2e1c5528395005600c405289e7008a07e41fd909501a22eb422480070622)) (q (ReplayFast.packedGroup 6 0x16040ac80c90f6a1d9c0038723031a05543d48d171a0e34043eec8630e0a1c0402d8a970fba163c5c24155862e15642a9854b0616121c24784db02ca03f409c908d02a91c8e06480070ade08942c285870ace1c1438185590aa6152c18a831106161c8c0c9848f0f52439c00584490c72090a3dac5870f6920f6383870510791f862c6858f16291ede5928a8d0b222c4a3dac56d0aba152c1f283ad09b630f23d4c56f0eff136c212474b89b6341a391c0c902ca1f8404a41598b0e0c2c181829b0e020c442c2874b02b2064413087b7188e313c61a885b0dc60a34588415986160c0c14d874b0b0a16042ac854b0f6a217c0ac877f090e21143d48875031a344c3718723051a32ea43ac5590a96121c0948d1282b30c5418181e702b2313a42fc30b06060a6c3a587b50b0a16042ac854b10b61dfc24388450f52217c431c6e31a25217e2c2805b0bee2df23d4c7a91a3d216e2ae854b07ca30d4146881c8f6b16142ac854b188e1ed43bf848710891d2e2c283110606314c6988cc70e9606443db82608e9716143bf85590a96121c2c08d21108a1e343a5484581860594081474b9a6e33f438385590a96123c64c845d04922d6a0acc5590a961b8c09481590e9520fe0618165027d1dfe26d877e8f6b34b42ac854b091e1ed241ecb1f1516163458e483188ba1f3240ec7270e0e1c045b685e716e11e6e3cd86a10f5e21ca3e6c31d0f991f8e01080c08fc3001c18b8559062203f401081208f6f05943db80948fbb1c143808a9715451f5e37185f28f6f030c2a9830b000e04dc02c836282531c1438081288f6b33cc6488cc108ba0a341248b488f53346c6468cbd0dc62d9a2cdcb9b0bce2e52094c59b025219243238b0882531c04382859b0252192c590479582ca026a3c7c86d10611e362fb8d288eff15bc2ac854b0196109409f8165091d1dd66998d1303d2337a3b8c81d0ac91d9e2ae8559072a42a41cc47658d321a5c02f47618e9a2e7c3498b9c8e9b1c0c3808b6b16e21a445b7474b8e02017c591869716211d2655685e515551d1e18d904e836706cc3498b1a8e872b3c3498af68e4f17ac2f4805a8e4327244ee8085134d1c6e5c58b890baa2b82367c56520c20d2a365c17301a209b408a462b8c5618cc2b945fd8dfe07dc2c785fc8cef156c2a782b902a917ee10280bc8b6f149437a459b961641cc58f44f5827e1094296816c89e30b0436e42f382c21dd444087430ed202ac179814a898b101427c8560885f1bfc2fd441982fa03cc0b643b5881a02f21b1c17b02a90cc606684248557002c2bb8b4a81eb03d413b8060854312ac29483ff0ac109ae2a18bab02c507ce0b982a10291077624d80df0221042e0bb804d09e6053207bc06b057a43da03bc22f04663b02030c4af0239017e08581dd00be01e4381870100b6018400880b1000e279c07b817703f20fec0568a5d0e8643f4091812b11022dec5428bbd0eea0b24289816080c301dc188830b0e021c0c2ac80610aa6113c5d68705178607cc3118b47047a077436641f38e021c0c18b83110ab20484515807703ba2fdc63a8107227e32520eec06100120772085c061055503de03080770e061c042ac855306220c2c2278bad01ee03540688b47145621ec11e40f78e061c0403b855900c2154c2278bad0e0a2f0c188830b18ea188c5a390bd18d1018603080770e061c043828bc3062e15742ac8553062a0c44185800b001a05540608243024229744f38b471456033c63a8bd90c4600545d68331170d0186003810b00c201dc38187010e0a2f0c18b855906220c2c07b8c75071e048451581f3175a188c217410b80c203dc1c7810a83e701dc2ac8553089610640668415018e0ed413540f780c215dc03b87030e021c1c38283170ab2154c18883410b5e112c2be80cd082a031c135811d1455018602f807900ee1c0c38087051786016c2ae855906220c2c03080f7175a127c0f9858b0b1a2e1c5528399006200ac019801106c6001c4f38a2b02ee0fec05682710e9221043b1811501a610be8988b4681ef07cc030805f00f201dc38187010e0a2f0c02d855d0ab2154c2c5858d170e2a941cc832d066200c400883631726001c4f383f302ee02b43a687bd1022112c20a8417176e2ef4272910280c3016c38187010e0a2f0c0308b870b1607ca030c37d0e061c043828bc300b60c5418881b1154a16340f9405f8e061c043828bc300b60c54188805f00c203dc1668c3f0b1616345c38aa506fa06c2166c7070e0a15fc14fc37b219901962c1806481ef01dc03082cd1895018602f806101ee0e141bd81dd80ee1c0c38083170ab2154c188830b04860484166844f168e28ac0ee8c7481ef018402f80770e061c043828bc300b615642a9831506220c2c12181f3168e163455281b106fa00cc07b844f145607760698bac80c31c0c38087051786016c5c3858b00c207740f9c0771a3a328c381870106220c2c27841dd80b61c0c3808b8707ee1c145e184a300be0d142c583730fbe203c43280770e0e1bdc188830b0afe16bc2bb8243059a2d145a340618e061c045c383170aba0c5400880bf13ce027c03040658c2241ba030c7010e060c5c1888559024228ac03b87051786016c00a81dd17ee10bc5ec405f8e061c0418b855d0ab20c54188805f017e279c0328121145601845ff8bd9013e) (q (ReplayFast.packedGroup 6 0x2d762fb859696b306a40cb4b55827205ec0a8856096a707ec0ea4b518c122d2e2ba857296931d043cc4b47801600e25a2c249160d0c961b083249687002c1be8340967709c43dd4b2b86ee0d6a35cc57f06f60d6a35bc6b90ae21ada594c1e103812c9e0f0904c964b002c86b4b1b8afe2c6a591c3af0bbd2c7e3ab80e8963b1fac4034b1b86f60d7258ccb2906992c5e2bb800d21ae0cfc25484ff0ac12c561418b13895a1a22585d09703812c262bb8572960f08bc10a4b0383960622580c36506992bf6058803895e70aec4ee4add86d20d32564c24904292ab61228aab833a0662552c6730c4d2a8e08380e70eb21c52550c7190f4a085254ec19b032e059c54dc27504c10a5e1498296953308c410a4297852e0c6254bc50905820d8a54ac28703852a3e405879e951b0f141a14a8b813e0152542c1cb14e92a061b3834c94eb06840c24a69848a066a410c7110e12416c84481c303120a1c4104a5d833a065a52dc7390f31295e11689e49457066c0cc81df033a28aa52ac361146b0f241ad4a2b8e260702368c6090da21aea514c09f0e221cdc02a4a278e3228963c4879910d9287e11789e5842a2206845818890f31f0c40d85e090db06140e0886b833a21860ef81968f6718243d94855a16621264288650908f0ac40ec4841901a222241ac6170532032411348278e1a417c1a648218456089a179c17305e513d606584f48ebf07dc3af480f82e643fa0a2c1730289200e0b991048a8312842a0465f89de197a365c4a10d951ffe00589e48e57002c39541dd82ea07723dec70521a90cae18d832a8cf71bf433d46798dfa19e233ac6fd0ce9052e0b9814a829305cc0a4414782e6051a0a6c17302991b9e37c86e68dd31be4374432586360c92194c31b06510c9e18d832686930c741a4434d863a0d32057c177015d02ae0bb80aa822b05d408a411182ea0442089c17502251eb63de87ac8ee71ef43b947df901e1ffa3d7c80f0fbd1df6407877c80071ebc00147a78f5e1e9a3aec7af0eb91d563d787548e671ebc399475b90061d6a3a9c8030ea51ce640187388e63200c39847eb90821faa3f2c8410fc91fde43087f68fe321843f847db90c21f6a3fdc8790ff51fe644087f8903f20d44244751906a1d4240dc855104d1cde42a8736902321b4410472f90da1cba405c86b108d2026435881e8acb206c2b245439022150a403c80b0a85201640485428f73201c2a1471d900a150a17cc7b905f1000e38e800282bf05c40af416182e205820adc17102b502b60bb80ac869f0c741a7416382e2058a387c5c90e1d17f61fb85fc883314b420c45b78e0216da4f7c70521b113c638184f08bf705fc2fd43b582fe0ed20d1c00d034501860be806093cf0ac487b40a582ee02920f9c4e903e5278e37f914293c312c487a49dd8e06432a4e9c727174103060bf80c0817705fc05d40b982fe02e205fc17f017d02f60bf80bc82db05e40b646038e0e180a300c7070c0117fe38385fe824305f4090411b82fa046a08ec17d02391b7e38186de8d1b1c1434646f58e021bd2345c7050d151a2638286888d0f1c14343485f818e4152379c7010de51bc638086f08ddf1c0437746ed8e021bb236ec7030db91b6e38186da8db31c0c36c40f582fa03d23d1c2190f46070a3ddc2f90a8643843dd48138aca217c40947b18f620be24e7c219038a1e8e86487a29393059404b49c5816201c2419c565209620ca433ca1f10cd1f5e2e187d690e3417c3c14857875a04cc04d483d8e061c045cc8b690d262e6a3f1c31d16511d862e186e30fc51d363a687650e061c043b0476782ca001c3b381388fc31b8c02d470f8e061c0426f860f0d650d2e387834a8f6f08bc0c1474190061d023d4c45d069d1e3618e8cea8ecf1edc07e415581961ea2094c1290b0e055403c856d0aba152c1f2872389b60eb22cdc83510ad069641a88708253161c0aa80790ada0c5c2ae85590a960c5418185810b0a0f9424381e70b3634043918d0703c21f841e783a919f204a40c7878d072a06943b347e182aa341c0f085811a020c54181807903ce152c2ae83e50e0e2c642fb8d048b370c54181815500f2079c2ac854b0b0a121c2ae83e50b361f840c78d070e4e0f3c0948cf88fc3152c2ae815500f20f942ac8585090e0c5418181e70b3616044e2883d0e4e341a2cdc5850b021c1c3828701172a2e6c5cb859b1a5a346c324858d16a6063c54d47678aba15641cc87670fc203b401a49c599de0f3c68d47e18aba156419783948f1b1c143c687e1151e162c54449a1863a0d3c82f879290fb0c741a547818312159488e878090f71c1c381805b17721a4c5b948778b7a206243ac6c10bee25f2437c8630f9d205e2e186c121461a7c85d881690c72154419485f90d61e040c247ef8aba154c3f74815902a428a42dc361033a13b23f1c6a120b221ba3eed08d062e157418a87e28f6f423488c47b58b7a1dc23c6c7070e0a1eda391cceb031b0634689459b8e0e1c042cd8b16831b1174644415984ae040a0aac7010ade15b4381879d0ab2152c0ac80c90b02161c2c28155048a064412b818f091e1ea43b3818d1a0e1f742a58559091e1c046778d1f191a0c74371845d00b62c8432985e910b21f4c1a7418d8a96156424787071a6233f46908d37193211743c68a9d214e2dfa0aac5850b0e) (ReplayFast.packedGroup 6 0x17043b8878b1962426c0c245b99a52170418b81290e0e1c14381831506220c2c18185b91a4216c42d782cd033a0d84671831b0ee215943c5912f0652109c63c8d350c7a08ac0c38cae98f30b34671843118f116e669485b90ae234c42fb9127225a34d4339912b1a6d44b669485c1062e1c1c3828703062a0c2c31d8cb121360754115890d0f01449e6948d310bee1704383870512f6449a2dcc5b92257019468b4c5387be0eb22dcd12b18a6345c18b85b898a734dc8958d291a6217dc2e0831702521c1c3828d350ce625ec82b857310c6186c39183c918a544ae18b81290ae6186468b5127a0ae42cc43188110b260d848398a3518a70f7c87481e118a5449618d906c8247048c04b5121846234b288fd0b310222d7288ec0cb09ba04e288dc553061600341b15119829641460528af78e4a1dba570c5f71a0d07465a781d08e371c1c381871b15c22bdc2e98af48e37071c383870320a21c6a3f0c5f70fc1219e18b88672122301a888c3170e0e04a43829110a22f072c0c251118b5e0d8443e510d8e3e070a882c1cb1455440e33985f712f543fe18d8770a1eb0a344e750e18086417286cc73d011143568848c788e371c1c381871aa1a7095c07e49c580122712868d089030d433686f8804a1971c1c381805f0bca2bea419c8330fad42c6094886094e729cc8424d2d9032336e83c8214992b44bc1944c698b1e0612435c0430111216e4358d26862f0c5c683831710b642c40e58ca090d7072c656485b992a0c5c858885b00b617dc02f86c11a0215d4685485b862e42c464a885b19b616f42b4812918d234042fb85df0bba0ebc3608d0b0af2333c65083a906360f2482b8a7f10c642242f8886b030931a618b90b10b7a15dc2ba8ccf1a16328418d8a7f211244246344cdb862e20b43d3881b0e0a04a4380856b0cce091464a90b11a5a16f4383870320ae0c6c10c8ccf0d2615dc865897c9957206c2ef485b992a42c418b868f10b633cc5a7485b8b7a1c1c3828d130dc6017c36090cd0aee15d466d8cab063629fc8449071030a216c19350cd80b6432e2fb8d00a19317dc4864c95862e325468b4159818a0562858c3171a0932562b585690f3b1c0c380879c8fdf0c7483643b7a112062218bc7ef21620edc2b4910f0ad615642a5830b0606136c065813f062e109414d83df0546123a3f7d0b1076e15ac2b485590aa6152c18a8311060605b404984db019613d4885842306721fbc004844f0aea06c464a50bd8e82022a18bc569062e13d626d83aa862f15742a9856b21620e740658423066a0f1c1db83170a960c0c0b684f50272019c87e4b499692022a858c5690e45412e1df83a8876f031c003904b06160c0c2b4910f076e0a6c06390b108220eac3f78067027942c62b590b0a17333c466b836717e5412e063856b0efd0ede82580c70ad60edc31b90b189b6108a825c0c70ad215ac11280fb09b6412c09c800700ce0eaa855c0350b4a00da853c4270651428e146907a90ab092442a509b862a0c4418583031a52072c6574c07a236072c0e68c06a12f1b8c695509582e60aa40288d18a11f057c3948542a1170cfc006911aa10b1b8c327507382520d6a51ac12914692e065c085e0a0df202c53f506ba156334a830c233030d2bb6185830315d941668388328a0ab0d94367504d8ce6193a825c5530616136c06583630271412689983268f371e6c0e2504584c20662696c2a31975347e2e1906c9a3b1efc19447138e26070a4f1c025018107b64f181ed0149346e09b8059012929ce2cd8818942b285406f8a72951700fc5454a29807e28a2679cd130dc6345a2f1c5e30ac933be14680410f451d2638387010e91337e4d5888695db032414d4aaf99fa338c1b28d208e932ba43a48aae95d31c9c383870115d2179c5764cd380820702665c1c91025331e1b28b6e99471c7c0e24b6f90fa2dbc3e54c998b8a325e1b2911e992b04a40cb4c8d84f21a2a645c5690ada0e0c1ae84ad0b5d3226100860298fb079c0fe8198806700cc140812098ef15e42218379001a0d0261cc5f71702177a61bcc371872158263ac61509ba31b6065842298c7026c62ec09718b707fc0604c5783be29a2625cc8d19160c6261fc16703ca026a61ac0fd095e04822f6c5f70b26191c2f64c31848a0662615c245139d308e22884270841305e26e80cb16e5304e1e4834e9807092410c4bff856e07ec18c4bf79826304418c4bef880e43b25f5c4b502392f8e20382070c052f6607e84af090d2f4673383671a852f2685c84c0978710041ad40f98a5a03e42454bc1881217ea564c23115912efe0e68054977b09244e74bbb819a08a25dcc56706b52ede38f8838976715fc1ad4b25871e2c925d6d12f06551ad635d86b505c616da5d5c6bd0d660ad436f4ba9835e002401d4ba78492295a5d2c2bb0dbd2e8e13c8688974303341134b9f848a287a5cec78520b6070a5cbcb9703852e6e1b28326857b01bc0fd82bd03a92e66124907a972f0a1c35e4b9588a20d325c7c57908820d0a5c4c6c9100d2e1e5bb8422970b1324269856097071aec36f82fb0de92e064128a7e96ff15e419f4b7d88822dee2108b77800a0d0a5b9c61508492dc6143813a96df41c41934b698b022da25b6c70b064d2dae3e9834e96d306b4128819896cf101c3014b638802180a5b0c7d30699))))) (q (q (q (ReplayFast.packedGroup 6 0x183414d8cbb051a075456941b380be01942dc87050e020c4418583030c16186414d81b3197e34941468b790476188459b41b386160c0c03286190536182c02f805b0b721c040e885d50d82448c56980cb0366001a169cae11a090a8e3718cc483d333cc68341b3a15e15742a98069078d019603281b3019634120d9c0651a4616e40948701036607a416981df03c21c9c85882a31886349c371819b000e026412b87dd0046323c510883b17e50b4e0f481b300ca16e416982870eca0a2c1448229048a348c2dc85c702521c042ac854b0546095c69386e3076e0d7c228848b0ca6136c2cd897910310ede02d8c8f1a4e2f2c38287010dee15642a58cf1091e117441e8bb516420fb40c5875f153d0b4e0f481b300ca348c2dc85c705a607143c9879110a242241518d270dc61e6c25e83b7191e16e403282a31a4e1b8c09483d5048a194c228845d06be33c21eac12900ca08940cc822b033a061c65243b782520c54181825703361d9c0f342d39a4616e42e380010082306c83285b902520a8c693909119ae1d842b284bd225e0e9c1d7832706c20d6c85c41e98366019469185b9062e1c1438185590aa60c441858303197e0a6c146881d03d2010460d909118de08e4652845b045a34942278b351666187c59841e980ca16e465f828d06160c0c14d85c702521c1438081c520b607a43338d270dc6253482b41e98b720a342e38c2a8367019469185b90b8e04a41858303036632fc14d828d03d2077c0f08c4307be33c40cd8245196107a618b81290ae60e8c03285b9051a0f243818701027e0b4c0218c43012607a458742d380ca16e414685c702521c1438081c5139e1e4c122878f0cce1f5c69341e996221a4458641b380ca348c2dc81b300be1b8c1518d268367019418b81290ae63294185831503aa0e8c2dc81b303d20e8c1cf8317063a0c6c6788d0519ae10941a8908a83d3301c1e48d230b8e0c5418882a31a4e20cc0f090b118860f7c8328867036106ce2dc85c70e0207a4169904f03650b4e38087650d262be20f4c9130d22242a0d9c1bf038642c4000819d102501962dc831702521c1438185bf00ca07a42b981b305a61b0469586390c76109c1159063195231c40c487890f0a1d4c82d81bf0386077c021804101b2035c6238c1f028203248328bf5020e32443ca8165074604e2169c1b300ca0c5c09485730b7216fc3818315061607548318ad115da0b4c1d783b685a71c0c56885b90b7e0f541d384bd02661a7c4348873104a1c7c16943d58e061c1c57d8ae307e61c1457f805f179a1bdc38d851109ca001c1ea908d140a129c38e87f9097d0f56381855d062a307c1d88cd92236002c51e80c1009a270a1dbc70312222e02169c05f0e0e1c0c57d85e1037e070c5758a6707e60b4c021851b07aa058439487ec8367019418b81290ae616e418a830b0366075414385b90eca418c02f85b90e061d2c3a141b38eca1c0418a830b0d2606cc02d41e9862e04a42b985b900ca0c2c181829b0b7e0c5c38387050e06330414681e90d8234ac31d822b076e252483e43b780ca16e40f48cc1051a0c2c181829b20c61c042e98a9315a62b3434883a1159d07a603285b919820a3418583030536418c381831503aa2b420c6c3af1701019618b81290ae616e40328765031a1a4402d85d503a20e7c2dc85bf0e020c5418581d512262ba484f418d831a16e4032876503d216e403287650b7e0c5c09487070e0a1c0c380830b0606199c151824505362c3c5ba894b031617dc2d8907b197907a62dc805f0dc616fc38183150616075442d81bf1222413a0c6c5b900be1b8c0328765097a04a438387030ab2152c185830303be179c0f089d316ea0a6c57682a3189e0f7c67c819b04ae123c5d884250319019603282a30b720c5c094857303d21b8c2df87050e060c541858cad03aa216c38d8ae90e921b043498d33037e18ec3c8822b076d1d2638190cb15d507a638083150616016c02f81b383a207542ea81e880cb16e403286c100be1b8c1858303053616fc09487050e061c04192828d198a199433387e10bee179465e81b30eea25da0d9c3170e0e04a438285af06c216c42dc830b051a114438183150aca1f4c1a48cb703160d440ea81b30e911f862dc887b0eeb136c65d43258d821c0c4a5881680cb0c2c181829b0b7216fc18b81290e0a1c0c38080650cca32bc31d822b064a3314146877520f90c96371805b00be07442ea831702521c0418a830b0ae60e840ea8af883d30e8457c406586160c0c14d83170e0a1c0c0328caf0c7218ec213822b0b7216fc19281e9051a1dd466141e98ab2152c6628cb50fc207a46718cbc864b16e42df831702521c1c382831b19861594146912f198a1f843718cbd169e0c942d74ce3859a121a3bac701063625343718774998716e43b08771198a1e9c10b4caf86160c0c14d85b90e0234cc89186e3129a1d82032c5b90b7e04a438287010cce091465791231986342c0328cf719630c7483d4caf8e0a0c5c841471b873e0e8c38d4c79965e0ca22dcc31506220c2c18185b9195d2abe1e4887c8b7316e467e831d1a5217045578d350ee21e2c0e590d4955f34a42e085b919fa0c7463c8565225e2abc0f48d16955f2abc6718d17062e1c14381860b214e18e263cc7050e0e04a418b85b1033a16e467e831d1a52) (ReplayFast.packedGroup 6 0x86c6048c07192a1e923a6cbb117fe2ff45b78c0b061e05fc1848313060205f43a68bcf007a30145f98b748e9b2ff45e58bb116de302c18d800502f205f45c2810703b630043a680ff0f4a11445e64bcb976205fc0bd817d0fa241e460f819d17fe00f44cd8bcf03b62f2c5fe874d800a041c603874d1811307e3e58bb116de302c187830906260c045fe8c05183741c4844832901a6061a603c0cf04252ffe0bf817d033a004c01e8bce97eb41643e54bb182fa05ec5d889ea979700140bc817b17870a1c09b4bb182fe05f40ed8a11131e05e44f98bb11412062c5e541db800a156c2a6817f02f205f412280fd18022f0c0ce803d03322f3c2c28587184a123c607845d03b6004c50e4bc3800a05f40bc824501fa30045b78c0b06360c3c0bf830906260c046028bfd17e6263c4f98bc301c628740ae8a1b01aa061c3c1878920be2f3638c807b179a2fea5f9c0d1019e31e25e6c17f02f2025c1e4834907be303a5d8c17f02f22ec25e5c03d16de003a0aec55b0aaa05725e1c179000a2ed60bd81389763077c03e809517f52ebe06880cf18f230125c2c17f02f605f44cd89eb002628dc5bacb75031605f40bd89eb02f228bc00280fd149603746004b7582f605e4517817f16ea266a5b7c00502fe05e40bd817d001600345fe8bcf16de266c51789eb020e004c6008a3701fa062c5bac095175e29025b7c00b001a2f3c5ba819d16dd2dd6005800d179e2ff4002830f02fe05e4184817d16ea041c0678c0101fa2e1411c89cb14da2a440c58095160a2ebe03e8bfa970b0014006874c96eb002c0068bcf000a156c2a6817f02f205ec0be88b7131e27e44f98b750e96300400f872f0e1a01ec5fd8097012a04e40c58a1101c628745c0c3a309b60e74576848896df00341808313061e0c2460280050abe2dbc0d08c150b0215dc5bcc6030b652dd65fe830106260c3c1848c0502fa08e4604822d14192dbe5fe830f061205f44fc8107019e1d3411c8a9096ab086c11c4b4f86d60d945f24b37835600f459ac2770331285e2018a169667362c6ce83651b2109ee13d827303312cc60d9829104c12c8609b89a989fa0d8a4c9c38506b5076e4d480dd1325075e0eb830703b52c5e1e7836510f912460fc83fb085d1236248854709192c46255848689d70fd42758804961f14cc0b64b0d8ae215b40cd8199044a08a416c81fd04f608dc0d94afb896212a41ae4af985c614ac33186f495db0f7c1d44aeb8c0a2f0c8764ae98b0e1c2c1af84ab07352b8e825856d03312b862c085b295a716148674ad1895a1a1a567c25b03352a7e3aa87c8952710042ff4a67a17a20da52dc39b06b928f627d86dc946b0d9c5b74a218dba190250bc1ff012202f2358c5250d621bc2409c2e710251af635b86bd0c121b7a502c52f13a70b8c37849cf86b60d7c3c6c5210f19270e2fb85de90f7141c1b148738a060d8a434c4a9091d219e3e5880916b9216e27f81e8907b16040cc483b8cce19bc256868c903b14bc379481786ce0c9a409c52f0de91f8614080fc8fbb161c0cd47bd820e007a019c4b900651ede291852908491e7626c8b728f3706bc0cb45b78cc616da3c6c4ab05411dd61de837903d103ee17080fb0ecf14b40b6476588620ca23afc5810b691d36600874b82f205f4869445b8b06116a3a4c04300051d0e14d81368e4f1864210471b88020804876470f86ca165c43e87d310451c2e2c3835a8e0f102c2ff470589521c0e29481e88e03171c85146f78b920eaa2f1c65b174516e6256868a8b2b12a4208848a8b270a0c3de40f181e204722b0c52b05c6198c378455d8b82334a2acc2bf0db9154e25d82850241083610680c08a9712ec08e421f8b4a087a262c00906c5113608e81210556113422780c708fa184427b842488b712141af43d5942e04421dbc1cd177e296c669432589761a3218cc38b0b690c5e26c83aa862b13e427f8422862301d40378205017d0c2e0d682530331016e02d8bfe8607016c58b42d380b62d52166c05b17090a5e02d82968543016c262424180b60a8211fc05b21dd08ee02d90f283d3016c2b041b380b60c62094c241060a08fa032c4df0759016e02d85c9221e08ec675854b0ab21c3c24381b30c12342c68285c103d242cc3c788111a260194680867302521c1c3828d0705a616542c98baf033a0d1c151c86121d108ee02d85c9221e06cc3048d0b1a0a170438781e921661e3c4088d1300ca34043398d0705a6164c1b09073146a0f7c87481e1187907a602d85c9221e1c3c68981b30c12342c0328d010ce61c1c38282d312f5019602d85c9221e019418d878d059a333a032c7050e0e04a418b85b1033a016c2e4910f1a0a17040d986091a16019465d87710f1632840e587b683a31c2c19441b380b617243ce406580b6172418b8129218d017e1d783c90751016e03285b900b6017c305861103a206cc69186e31a4d074684b8d328367016c032805f0c2216e430c81d1051a1b040d941d1854633020d9c30b0606019402f86190536016c30885b90e060c540ea8ad10396216c3718ca880bf016c2dc80650e0e1c0c18a830b0606341468381e90c0e184c685829b19761b04146894b064a2dd42f184bd0bce179416987d30e9a2c3c68081e707be4444675405b80be016c2dc80650e020c541858303036634142ea86c11a16)) (q (ReplayFast.packedGroup 6 0x7a2536c0d506551b4627c86d094b70324148822694a70c6c6c54a5183920612525c31b1fb1291e5068a5a948314842444a3f863a0d9458c4a3783c217142f84a2f892e14542a14a23840a030250dc443088a07a250cc1cb02b528361ae83ff06bd27fe84c81c28b9f173c314411b823612bc25a841c93f32fd41a449eb969207124edc3ab07fa0eb24ecc00b0679275e20c84af01e60bf408e49d586d6068453a859713a320443c149cb86fa0d724d7c005222526962e285649337032c39184db131f15c421248b7801a2a3244dc0c9044e09cc114483d877e0e9a3d5c5470a9228fa3afc5c917551c161fe8615062a18545b9870508451b3e2de8a7e8d630c6c5414637857e140428290ad068516de2be8b088a73415c43190e887ab15fc1bd85770b650bce064911485e3001403742ed839e0612175c17b02fa27ec0688a3885ab010460742a980823082152c5bd1871092e0bc817d16b629f406e8a22842716fc2b241f18082010c5fd41db86ce1b3a0e8c44b067506f60bf8179012d06060bf817902df0f7c04b415d80860574020816f061e0c24189830109b62fda0b7c309062607540bf817902f601cc1ce809682bb136c61d415b9102085a0a3c36700f504361168216810719f431d407b8ab605fc0bc817b0aaa05f40028b6f03b6002403d899b131e020c06880cf13ae272c22786310c6e04340ae8138821b05fc0bc89a502fa263c0bd899b061e0c24189830101fe276406f8c7b17b632045f9819d03421d7c625408382fe05e403d89a502fa263c0bd899b16de0014180815b0496057404189d718aa13bc25080fd021a05bc0af851f026e051c4ed416f8eee1de48608125029a0bc408841478cc61ac2086c2eb05da0f540a64083861e076c1848301062631640048bd500f62dbc62f8083033a06846358581032e077c0cf817f02f226940be898f021a00140ad8bc7113605ec4cd816f02ba275c27781470e2228dc82d82a50302053452c82f9059206f20a3c17b02fe01ec4cd8b6f000a056c0ae89d709de0c040bc89a502fa263c06e89d1028e1da45c880430b6e276c055c51f05aa0582041c17f02f226940be898f01ba2744184830f06260c0462c89af0156062c04a89c7010630a20adc17f02f226940be898f01fe276406f8c5481570c6c0bf817b0e122db484483af145e061203dc17b000a05e409c84db18ca2dbc002807b0496136c666407b82f205ec002807b0272136c64f407b82f205ec0ed8009000a01ec09c84db17d101ee0be817902b627cc0bd89eb16de076c0e8807b000a0c3c1848139026e084c27780d5141a08e410d8a11059e0bcc15481f102961da43b78b910e4a058429c80aa85e705f40bc815b13e628340ed830f061208e410d8a11059e00145b787ab02f627ac0e8807b13fe0624034878314321cbc1fa801f05e6067428c89d51439084e19487c10f921cbc3aa801f01ae07d4152818113fe01a450c84f307ea052c57b80aa83a305e40bd8005026e0014004817902f604e4109817d02f627ac45b87ab107a03540e8483d850e0c3c184831302fa283412182390c1a086c50d8c7b17b620f40ce81b121ce061c2c0857503be1e142b9905b0b76071241ec30f06120c4c180817d13f2068441e8c4a943705f4508817913e622dc0718a1d0e121cb48448a1b033a27564ea8198946f1c24844817f02f62db40c483af145f071c0394a1b803e061c5ee49d58ab615342c28587091d084e0be88b717c2326c1258a2f050e1eac64087190f4a1c24396801f033a0684668858103320914551845106ba332422e8cdd04b232cc11682128f5705f40bd89eb061e05e418480ff01fa057450d80d516aa2832125c1791769056e0ed800916de00144ea815b17c2041c640824b0e961eac1168cb28f5705f40bc80fd048a0c3c184874b196608e44968aa0849700140be817902b62dbc0ed800917c2041c64080fd002627542ad854d061e05fc184855f0aaa1d2c6598239045a29b4548807b0316025461b415b83b605fc0bd80050012275412580cf01a20ca43e4878b0312071c039815b00260c6c0bf817902f61d245e98097073a04e2132c5750cfa16d2125c00503b600240ad801313aa2dbc3d582650496156c0bc817b0aaa05f407f8451145e086c52380d314a20ca422487c108f6417c1a68be4945f05e40bd81368f570c3c0bd8309160a2f7a132c17b02f228bc2ad854d02fe2f6c06f8a5304ca01ec5e98097170204e2132c31b02fe05ec001870916da1f2484483af065201cc06981c70311092e0bd8179145e05f407e8a4b01ba2f6a0adc31b13aa0c3c0bc817b061205f45f98c1b145e28dc520818b01fa292c06e8265059e2e1411c820f04961c243d5877d00f6056a5c2c17b148e08cc1168c9318fe2dd63068224948305ec0bc8a2f13aa0c3c0bf8309012a290403e8bd3020e30b43a58c33160b08e41168a4693ab05fc0bc817b02fa2f74083801318f603f44ea8a2f146e062c04a8b75148127560be817917ba041c63d80fd002605fc06789d5152229b40c58095160a2dd603e8c2e93ab05f40bc80fd061e05ec1848239043604da0edcb6f061e05fc0bc817b06120c4c1808c0b1762076c4d28a2f17fe2ebc5fe474d858e0be20edc00502f205ec5e18bfd17622dbc605817f02f61d344cd89d503b6034406789d11396) (q (ReplayFast.packedGroup 6 0x337454d8ba907560ea426383d703d12ea61dd8c9095370f7423987aa8a13324c63c8427063615ac284880b192a2a6c210842308a213646528c6f0aca1f4c540906516792a6e0658c788d63066c54d81968a1331e418f857b084e0c6c2b58c7b044a1c9c21180f51962142426c86b1095631bc1d78565225e0c9c1b38ba9167b34fc2188d4c94f70bec183830504c229ea541c56b0ace2a0a596c78b03be29740c34a8388ce2bec21046b18ad213d20f6cb2d19760c7c18d856b0ad215ec6898c290d622cf45e981ed18de1a3c26c8c71062e2a0c1d689db078216f4622910697a7398471d8e531c9a32dc7318b45846209246964b3d8ad60c7c3588569019a08946198007048a002426d8bd3084632d438146b1818e11ec60f41ed90160c7c18d88190ee21ac483c878b075e30040c4819d03d91c0e1d689db0e052cb659e8cba8fc309443f0819894df0b640cd4a6b8a8a151c2274a0f8aa2155c2274a0b965a29ac06f8a0a93e327c453780dd141d2cf66038b4510162cf42b48cc5198616f42e18ea2985b09dc08e49f181c603844f84c1f884230b42124c07863e15ac2b38c0719c6136c6804b45863e15ec18d85671cc2395c71d8e5d1ca608c45a28245033206bc6a083670b8234725a2c31b0ad2085469687a50b7e44bc73284d9183d2cf674f8ea5197a32b259cce5f225e27362de85648a1315ac2b38c0719c632bc68041ed838e202c2b381971852344c2b581ed18861744506850900e6167e0ff80be8a1308ec20e8503089d07b60e38c290ace06645d1819705be162423d8261061a348438589930b3e0dfc5a280bf00e6140c2848b3f16722cf44e685d903d9202e4058e49045a39c2690c35116c613b2600c1871802202c7384c338e4e0cc4616c4f7089d2f4e2aa855f17a52d1623d847303d231346248c2d168a30ca614c467070630f25e9c31f063611442398467089e07a42118c2d17a630a40ae8aa29a2f0ac40394d138ad6159c23c8c3d188616841c1866b0cca097440e831707821364227841c8647072c1914d0b830e336e66d87869a0f0b9c3794d0589f61b62680c0cd0662108c254844f0a8a123a67ec40307c9338e0668ce299f31e2c3d38cf0901708bc1198e3c8c4f32242764329a11241c44058187065216443134a8f951e18a267bd071187133ce3c487a519e330c40c34ceb8f162c0a618c19d18620852671c259044933762e88385132606bc1eb8197033232242f184ec99b306bc01d4cd785061a32668c25717e5333e12c80c90449324e6498e60999303341124a838ad615a42b38c411d4631c426c8317075a276c1e083dd220e119c5414cc58ad615a463884d9075a276c29783e499871ac41d784f499830d9c1944cbf870611bc1ae4cbb9cb23a4c74a85c5197632b47484cbd8b823a7a65dc2331c8532de2e28e5e996b13dc27f83aa996731242188c2899633a2c2188e40995f1484247470589b20c5c38283ac8ba30e141ae45cf890a0d722e6ccad0b9a0cac3e487c50f16207c2e781888b9b17442e68189195332a43144cad863620643b886b1103e1e2c31485d9031132a640f8786994b3a347438a19851a286238bc7172101328674c85bf1d21326e34084ec992b39c42188e3c992710c471d4c91878207a2647c1cb1d2132063c683ac98ff0ebc63786b098f7033463cce4308623a525e7c56907522f3c0394c7189b20c5c1e0875e98df171c2e08ea298d716242bd4c5f886208cc18d88190ee21ac43a8878b075e316606c91090282071c03a4c558b8228aa59dc175167514e62de853894e7170c5394b6d86362db25b7c17516dd2cc616b8b3093d7010c4f543b780820eda226c4b50899313e2de911e989713cc84a4c2189fe3082316c2870c592c660ba8b18945f0fac51744eb82ee13aa3bac3770ee92efe0208bbe97ff0ff45ff46378af218da18cc57706312df62bc8b7c8f530c743d44bc7894e2f1a5c0c57d17012dce2be8b72866318641984c47818e414a078c27701e116562908594861715f4185474b818a1d2a2aec1cd0ab90c5e2e483169887161c1af49938afe264a587c2e9161d30f62c3835c864b0a1419245e3895a178a106c40f04191c9e06687268a970a142a545598a0a15625ddc61917752e8630c8ba089e314242784c3986d60ca261bc007006e030c615c2810239309620180bc984311242ab83c6983f0cac1d783aa98370afc607c5010db9302e2c38572980f095c603827b17e5301e12b80c517e6301611482af048530060c3822f045a39225ffc5510aae0ffc19f833d17eb15e42254bf3818a08925f0c45d06992f7e2c2825f03352f6e306863e97ab128c2c58678979f100c05f906501792f362b6856707720cfc1ff83a8979714943794bc784e219e25e1c69905961b9a5daca7f101618a25d8c5850ae52cee2538b3a975f1b8c3294b9382f205ec09d4b8b8ff21da2565c015159501ee1cb807a970b05fc0bc8b5a96cb139c34b84c28c5b18b45c58699172518b631686910d262d925c0c5750cfa16ba5b9c5750cfa16c25b7c271094e44025adc1df01292d56432867a9693196437a4463900a1fdc2314b198dfa09c425390cd0cf12c162d490ec95ef0c2418981d495230efc006904b075608fc19f4a8d818e00140d78581033200ec2da82770a952a0e2e484d9062e107427f8a7d95f6) (ReplayFast.packedGroup 6 0x1efa6c1c36516d936060ce809d007128960e58a249aff1e640e14d6f8086072c8334d49863a15a43a48d249a63010c8364d2586ca1f543e48cfd90fa017c5cd4cb789b20ebc7454cb3863a0f3c3a48839146d13f600283c1075613f403a4ca18b8230ca5e7c5c10b8a3faa5a0c0431a452cfe1168a18963f08b4581c56719e529d61168b0290e313541f24867833609d40cb4815963e1e823e5c0b100691cb62e285c7207d0a8e2e085c51f7502ce5e7856907520f2405985750af2076c5348d310196362c7ec8fdd19fa3f6a0edc5790aea076c69880cb05451c3e0cb819b04ea06c2151c56907520f2400282a306ce21f43e5905f0e5a422438781a114e91c3e18e9021102a407a151c56907520f246cf8da1166636742de856710fa0a8c65941db8aea15a41d483c9063a159c692870f062e317c0ed831d20aa35ba387cf731ada3dbc7b883670b7a17dc43e870f05471f3c0ce8863054502ce5e7856907520f241d5831d019200143b28b3f01662d0465b887110ce105c650809d012235241b08369067a3f9a433d023206206841b4887d10ce40aa438c56907520f2406588709a93159c43e87cb0e5a3912438c31d1a9208bc43890211852407a6a4cfaf1f5a33f47d54cb78aee32dc0658fde996f032c2bb8f931fba3f6c1178c298b7a30ca5a0cb3f0ad20eac1d48b4107920014650808f18520c5c20b831d0af60cf41b0887d20be42cc62fcc5f0b7a170c7c14c5f9efa16fc7c44c299ee63dbc65b8f70968315dc534c0cb1ea502ce2b483a918be0f646508091016643b473c81290ad20eac6148d4918be2d04117831d0ace39b45344b419afa360c6bf8d53062e08cc6828d871b021b042fb8b4098bf15dc0658d8a967f15a41d483c9063a2cfc62f836710fa1f2c39685690752159c650809d0122391652e801c98bf352462f8e6d0ad20ea465080911c8a39e60658da29cdb16f42e18d9f062e36b2722c22f0ace29a65348d2c98bf36146c085bd18be354a6a4c0cb1b412cfe2b483ab167e30a41b3856907520f2443e87cb20e21cb482f831d1942027400d8d49020e172c7ba80c71e09352640a8eb69853032c6b64b3f9ee63e147a48f7d062e105c6148eb91f1234141188431167d34c62b48d258162328267ec3690342219c43e4cc3a0be324e2e090b2979f165c0658e849673159482b8a7f225e206c8448c69064d29d600e8cc314e92abe64985de8b2f2f3c2bc8575019215a467e904f075e2ce42cb8e671cf238fc6a28e77045a068406381871c9e34943c1459781922f3c2b48cfd209e0ebc59c85751a6239b4557831d06ca2e6c3e087c9225e20443c587a70aca41141168e451a7e06842cb4aaf9d1e352426c8367155e205a736cea51cd92ce62bc8b391ca921c60d0836910e12e361248b8ca09f00141d583a91942100c09583109d3f097c0cc4aaf8f820eb482f8aae99fb1d942bc8cfd1a6f032c73b4cfd8eca33f41d780c90ad22ce46988d3717361f243c587a71d4a41141168e9f1c8541162b38cf09d4b39ac74fc4d91d170eb41e48cc69a630ebc18e8d371a622e6a69bc575000a442c7474b39863a15d472e8e5b06ca2ce41934d358b8208b46194d31a25e31bc2b24cfd8ad20ea41d5852319fa32823b2c0050ad22f3c0588ca1197a1d940be8d31075a0f845d48393035e00e2699c23101ad34c61ce8131012d328600283ab025601ba5e7c0c9019639644058bcf000a15a40f683bf0756137c0958075038e32843c041ed808a07b473b4b3f8d822cfa695c38d13b11d9600290aa8b970d9c3b2459794ea172c2cb4d2986ce21f2615cc2b00710af60588005057a271254fc2330862035c54f832a9a4f142401a4d258e5e33aa691c5c520d932ae65587c29a430d9c6ce4c5f800a317a63dc431046631ea68ec7a91d5927764ee86ba9a2717048364cbb8b8232ea4eac5f703962752634cc690bbd34062fb81cb0bbd33ae1b48cc583421ef2661c1c7013a01c265ec3bf0af53166002823318b132ee2e29010975b0ebc5d64cb78b7a0c74859853920be077c43e809506d202c46b64cb38bee0d942b48b5d0e1e208c1e4912f07520ebc5cd4caf83fa079a5e7c31d1d09142608c811d097200e210ec4a9089107b60f68509043a0c7c65782b705720c241838c29150615ac60f847317522f3a657c567196531e62288c42843b396418f857b0ace09ec10e8c79195e090a10ec567043932c65d481e907ae0ea2657c22b060e0ae415b8bcf075e0cac3e4878b191e06225dac3dd17512cf615b81d48a1307b42848bb5196230a42b584270842108c228831b09b232bc63780090aca2cf43e98a80996709ec1214c7f82f605fc0364c49855e2eea5dacbb50a1230a42b48c7f18923a843828ea70b7e330a63fc22b0ad21734620870518fe13d2657cc29000d32b6254844e976b1424614822b063615a47308c2f1cba1c1473286c10b7e2ed2284cc790a123a5210ec27b000a04a4121821d060e0ae415b819900ea01b40d783bb017d3296360869e992b06242f08c9390361e12648c5c714fd31ee360862919d62132638c31b1a3930ce53f9089160530a6066812890e3061c438887c8a1339641158508980f44cc19545098b9a3a420f6c50903d930062e2877097a70d9c5b64a9b85fe0c340d490448a1331e418f857b196615a42b385091852)))) (q (q (ReplayFast.packedGroup 6 0x29545ae40d981922c0c40b80cb215a036405981ed186d0366218823306361c643849067214a1e243a783af01b23164028907c986f032c7cf4b038196205c61b8cc5160607b6021861d063e07b2581c817045e0c6c38c8b02998b032c0598ffc986f032c61b4c8f886235ba61bc817186e331418f861d191e07b6724804103d9323e40b8c37198a08bc18d8e49191e419a6b7c10701ad07b60f68db89a27072c50f4cc5845e02cc2b480cb1daa2c0c2188a19225e444c1954c37845e0c6c6b749d193a22d72614c36b1989289e2e08a26963f1c6458f4b3988fe0f8c1af48179672162440b8589212a15d418d80cb211a08b46899030967330a418d8569019630dc02190b1019602cc2b48ed51f3e08b47fe8a191672444e80283af222142c68899115197242c473551158ad22c741168e911d26344e2de8d12a227032c7248e429943091452b4c3786361c640658c37194227347d74c3786361c640658b1f20e62c8c7724c29a15e427c84a822d0636032c6149020807330dc01c511189be0eaa419c5c3106542e60e5886c9c9315a42b389ce98e715a42b38c7321723922533c5bd14cd443e058806ea203439c26a84cd1961299e53390e8a1e72c3c09d50ef8636429210cc28d0431439e1d68bb50755273e57683df0302273a58ec18121610f4658e83d0944f072c18d8043144d42f62b4856721794356171881c96730c6c2e081cb1671434e1ce870b0f1a310a866c249175d432e1c190c788da0d72514c1cf145142f665a8a7ca1732bb41ef89cf939e0eb2858caed07be1c2c6408c42840f081c30050af81963eaa84bc0cb212d42b606585cc902f032c40b50ab8196030c78050a781963dba851c0cb01863c62689c5670ee234b43c58d129ddb3b3c2bb8eec8fe71b243f9509f81963b8284ac0cb1b0141d618e9074a107032c759507381963b8a388c0cb0e21418e0658f709c63032c7184d81a12a407a64bc31d192d349613b81189a272ab473641b5839a070a059c0cb036a02cc68980411bd5344e0da831d1a263dc2659c1cd1a0132860648fac94db10c485248619eea15e47a9432988620ca240bcfb10aea3eaa388c0c31e5d06d6059831d0ace06d4388907d0082426c38c82330f121e64528819d102e03340cb90631d8d205e0208cb28e23032c18e81b50e2202cc40b80410e321e24528819d0f32159c67e88610ab9205e83980cd1b011c460da831d0ad2205c0668ca10082072484d80030e2234947db85751f791c4618e87110e6e1c643c480030f92420c1d88a6c902f0c742b48ca10082072484d80030e321e2440b831d0e221cdc00187c90aea40ac1d88ee714db29b402b4ca1836a02cc83e41b5863a06d4117909b019608bc059831d1942388a84dc0410392419a0dac0cb0369422e2e085c51de106d6059831d036a360402087190aca170467ecfdb0af240aa0dac31d0ad233f4020871900061e240da88179a4a205a0dac575036933f6059908b19fa1e247118a751b99425e06180c91e1d38c60618eac9c23384470585791c6138462ba85771c21360671385791c112cce5998fdf0aee408a599c5750af23f6240bc31d0e1241c43888737063e0d14002901f0762073c5b6881700aa06141b08d81166542562ba902aa11b3b9c2ba8ee0a117389c2ba8e20a1070c7438490710e221cdc00283b1039e2db440b8055030a0d846c08d52a0fb032c0648dfca0e737e42bc8e0298d3073c634506383be157282cc2331f79414e0e49108a09f07241d88b389d4b073c8844e458e9e1e7a612c2091849374e10390ec997b07240ad41db845a374a0c6c3b1173502ce065818d0af215dc059831d03b6010c38c87890ecb413c752432381923d0a0edc569031a0efc1d585790aee02cc021831d0e321e943c48005036a137c0958cb300ea08c40e3821720ce0a347bc41b59eea3914815418d8196063419180c91f250636065832303b63f7c7ed831d0b8215942b585691d9a41fc38c8287051a06d47f184df0d760eac35f818c81670d1465e80b28647032c19145cd81923b0a191d0530b9a076c1a28765019202cc7d88f431d8635f41d7823308620d9c1918faca0a7076c2e68ea5063a010c38c8789209f03247a190459d86442481fc1cb1f593a960648fb09cf317048144cfd86ca15a43e9912f19f932ce18e8d131dc5326602185c10fdd173606581db068a32cc05983af0eca0c7473c85cd1ee217043df8c988b9b08bc18e85cd0f921e2c3d3818921023a2e0da80029cf33dd46d1902b102e1f243c58e4594ea3b9a0dbc31d045e010c38c90670f4a42040db85649967032c6594d018b82070a659c1db063a32cc6808231086215ac2b48d490f4a212c58f82170c520a1c14686bf1ef2137c35d4d49863a010c38c4d019d6608bc021906703963b8a659c31d1eea3b9c116804320ce072c8154c99868a02cc3b283af102e35b2591c5bd20d917361958817086235522cbc431046617320edc0c9019615d40ed8f531ede3dc47b985f7068a0c7465980b3075e32620edc0cb1c8a076c7c98fdb179e3f742fb8ecd03960d1453a8cb30f0a02cc40d8b2283b70d142cb81db075e2e6c3e1881b1a021f243c5912f063a26948148a751dc934067d78fad0b8a34022cbc3451a92165a736c22d030d39162ba831d019640847708fab203e08b46144d87863a) (ReplayFast.packedGroup 6 0x5fc0bd82f0969f097c243406980d2001a536c31b14d9207e1d78b6c85a72e4c2ad854d02f20c242af830105a51f165a78bed06ce33b2169c29b01920b4a34ac7c90f8a44bc3d3881f0aca085c34a8628a3af0a0403051d589fe112a8e9c529091547460fe819b05ca06ca8e7d1bd0239312612c8c4919c547362928330a3970cc48d184a90a52123a8e4c58504b207f28e3c6db0dbe132428091a2a38b123c60f41fd833207f40cd51c3834e078c0cb51c18db628f484a86dca37f09f466451bd895e12d421051bb896a30b28dcc005033215bc11251b7841203028dac4a90a0207a286dc51b0df207e42f290da96ff11245bf844a89cb13945e447fb8ff6130a66fc5e5085e337c37451b3861a074a8d8c409078d46be0ff81e6a35b15441b151ab84c216140cb51a98a06112a8d3c2b906c521ce15c8872a12b10fc8c9475184ee1d4240bc81703812f9e306822695470ec484a4a0b99a2095c2b781988ea312bc5f340d7819a18645518715048a1d4406b822493e327c450551a58aee0e1c2d94a7d94fa0f928d1c619019a108a8c5ccb523152fce2008c88849f093406287e1049e2fca8d0c61304b21614337519f8f1e1f5a127c24f233b09f407e519b891a122c255835aa333032409b82e10451332630c8cc897e715bc5f95197819204f28cac2570325464e3058422a3230b7c10081b2a31f182c2208420a31b15bc2b683ab0846109427f918b89521c0a8c4c4f7095214840f4518793b6441c1d651858f1a0ef412083ac90b70d0419f84a910b52cbe5978326a3070efc19f4d23863601046914c398aea30e28c0c157011545fe1ef8064a2fb019c43d514b8afa452a8bdc31d0e312a6e2c08a9a86970c741a543b78b820eda68dc0051a3533be2e38ceea29f15fc8a747058b921c12041c575010545a62c291688e5b170439650cb8afe432a671c61119c50bbe00582ee96fb182c5be4cbf8afe32fa2e8c57f0ba1173e2c185ce95fb002457e4cb19962135c873517982ae04fa593c5c5164d32c687384cf19612bae1058aeaa2ef080c15f81d8a2eb0f1c1d34cdd8b0233728b9c58122e317245a8516f8b0206bc0cc40838c0e020a874d0e910de21f23c0c5c503921e0288ad089048a44540c2516d8d5e15ca888c5c9222101962e48064a19f15f486746518ca245ae1b086710b6945a612e81e50335142628487caa2cf101c8b051658a56341a8b1c5b522c3082c3014ca58b7e329234fd079034a1a7c10b5115833a064a34fd1150d3d2ec63038bb0a2bf171c2e2901aa2bb082405f515b8a561bb279ec5c50b8e3cf261cc60d0ae530c68ad8c39045a161c67c8c3106361dc42dd85c5163a1c640218e9285d70bac55d515b82563dc28a3c2e90de943562e19146a12b01048524e8b8ee6052a073c10701cd30c611687890f4a30c47364d358b8e171481a4c39825641ca5d3c1e103892e6626783aa968b160c86a4aaf8f161e9c0c48e8b042d289e8978c388f6b2abc0c2476584f216e215ec52b0de504ae06585871a6a04ac84b80db168a036418f85c10396289c62c8b1d07be15c43858c4306c212ac24585450a4211241d383af064e1f0c3e4881b0f1617840c491150ec904ae3da831b0b821dc45a28a2718b20f7c621846d167206040e5831f01b21e2c38f87650e9e0614020819d20fa065c5d481e3057a2e640954aad802634ea3dacb45155a08b418d8cf922b642543da903303962e9a84ac7b52129456e5a28aad045a33e406c831b227a1ed450c90348f9700143e54cdb99b639b28acccf90ee134d65568b45063634d288fc78b14e92ab606585cd0b0e032c5568b45144e2c747214aad9c622ab418d85c9223e455e0658eeaa2ab032c7724aad8ae22d1406c831b144e1724556915181963ba2556c0cb155944de1ef835e955b3bac7218ee514322ce40c083df045608bc1ad835f06c244dc556909ea26f12ac1bf81e91dce133c89b84ff074d453e1c186850b5d45361178a18a29719f45c085b504162d8a8a4cc890b61177641285dc81d31d6407451479032166c5d743118a060c428a1c5c9075927ae0f089ea99ef0c6c67b86cea283181c89b513d8b92433a89bc67d0c7d32060c083df19022bb289ac1510621035e083822b01ad44b633e8664968b44b40658b450afe3dba5a2d083168a42aa095c35b226a04aa5ccc67d0b6a2dcc1bf8602968b032c7b980cb193e44b47b780d9063616f40648f43226e2d147bc828d0086010472c8deb07be0d6c1af837f095644ec23f8b991eed44ee5d481e92273133c1d34b458b9215cc5a8860f1eea2d147bb51378b7a449220dc41b0ae544d62028ae8a1ab19ac33290d506bd44ce35d86b322630b7437a512d8b820c6c3b880cb0b0e3dcc0648f430e9239641ef8b1d06b617241b08f79155b313c5568700a25703247d751278c8218e413f85b8a203172488051238b7218fa88ac6bf2229447e1248700a237172430a8572a22b08ac320412b800a0e9c1ad8ae90256103403751138186032c79250b984623da2858c2e7103942b618d89a4a12b030c0658f30a09f0c6c827508d81963d8262cc0cb019239aa581c56719ba15ea06cc0cb01b1205e85a85de81b3205c06c8b030086392472c4b0386362c0c6919028960717048924a558b7a43a240bc0b301b23d823a7c5c121711c260e581c083db)) (q (ReplayFast.packedGroup 6 0x156c0bc817b0aaa290c88881bd0792038425e83a3026a0c740ae8137000a02cc0018343067e1f542258361176247641a4415da222038425e83010a9a1bcc184829b148a04d40de83c90e961534521855b02fe05e40b7848900da46844fe40e182f205ec1848301151204ea036c17902f60c24180815d027604e4064806d0dee0a6a036c03500da0efc0ae81f102f205ec09c817f012a025c38d839f0e961534065855b048e1224064813b061e0c2418082d5053602cc569826101c2010460a8c190bee30720f8c17b006a05fc0d181f1006a15dc3a5854d02f205ec0ae81390196156c1238489019204ec522830f02fe0c24180817d012e0efc1cf829b219e45cc13082a9047a27c40208bfd04623022123c17902fe05bc0bc817b02ba04e403682f103e101b6036803506120c4c1df81d880db05740bc817b027200140bf806d03e1074e0658a4503a631920c0c56706a60cfa09ac5bf148600d40bf8a4502fa0bbc0c08be9026a041c6324181948600d40bd817f03460c3c184831306022fda09aca43030230ec04f813502fe05f4521899509be32e45218a61050e05ec0be817f111a00d40d1818103e234542e39077131207346814135806a05ec0bf81a3030205f41778a43148a083c51d8be918763044632809f020e265426f81351a2a0a344c641d3820e2fa20a3c61508390386522817902fa038450a824a81c329140bc817d0496038c07089f480f700144dc4049800a105c1a140358092161c01a817902f601ec064813902ba0baa03dc581009100d6024856f048e290c4cf8a450e96156c2a6830f0abe0c0451d800513da16fc24482d30afa00d4130839717d20d9c4f9404983a6267c57b83af02f205ec02482f30192298409c828702ba0e743a1804514ee31fc1cd8b6d06c20d6c0a3836700f62fc40e58bdc8e87074c2af8555078d0bae521899f03a60ebc175439b83a6267c1d7855b0abe29dc1cd8b6d06b61f12024c247009228ec169c2d302ba290c4cf81d3075e27b4175c5bf1b0633fa169c2471486267c0e983af02f205ec09c83ad13da0f242df8cc719fd091e0e9855f0aaa17241d082d3078d012651d874b0a9a290c2ad881f09122914187817b0aaa0c040be8cb90b7e3194224804904c247646878249149a284c0688b568093267c5218005146630442aa855b0892319465c81d315ee0ebc187817b0612091c3a1823d1a120bac53684310092292240fc1d302f205ec4f68139073a0d6c1b081d302f205ec09c815d103d27b6521899f186232e240fc81f133d051e002899f0636074c1d7874b0ab615346308be5193a051c852842719ce182c8c984210742091c2474147933e074c1d78a45020e051c54f8cf493d30c6c1d790a4934f01444c4498782fe05ec0be899113d2013c4c349a38392334a0e9d11103a5265e4cb89a2932305ec0be89ed02fe05f4500804b1321265e0bf817902f6265c518804b134d265e0bf817902f601440278996934705fc0bc817b14c628b402689a283a7074c4cfca4319991c860e48b9d14a1190e0bd817d13d2013450041d3959a267c0e9804106362d3482e41d3969a077c53c899f008a0c6c566854d06120c4c18081d30c861bcc62281d9188207341d88adf0bd62b92321c04120ee1c822dfca4319cd074e0ef8a79133e16fc2a6855f06021bcc1f28b5b03c231443ee8259189a1b8c022817f02f60c2418981d3185e190c0e48ae496b7077c18d8587032e06746658ca694f3267c566817f02f22d345ad8a78969b17142e38d2e94f3010418d905c933f0c6c56685bf02f205ec4cf8b4d184e2fec2e38b8520ba057453c4b4d82fe05ec1848313169901ee1698a771466057418d807b190a0d9c38c8bed17f1321667d871917db171c6bf499f959a05fc0bd83090626267c5a6c1d500e5267e021831b184e171c38c8799133e0712566c5bf050e29860bc817b019204da3a1c22d193d16fe184830105360c3c1898bed0e860bc465c85bf17ed27f68ec87cc8b7f2e4c0ae85bf038e33346188d1519ce0a342e390748b7f27f4670828d0b7d27f668a828d1a060ec40e68acc8b7f29145c9815d02f205f466a8ce10b7e07343d18a6101ba27f2554c3af22212a2614d8a79819204e253bc009146528ee0bc817b147604e2538d05303922e72522c74b190a290e0bc817b0196136c09c49f780161b324efc60f0cd5087e2de90e8806b05fc0be8037043e00d203dc0450ab6157c006807a935b2a244d6801513ed1d2e3a5817902f629123a5c74b14e1267e0f08c1c9333267c4dd805113bd1c860bf817902f626643908a771552012c5214a7780fa020453c4a71818628ee26f8742828f156c2af8345028d28ce57b8c7e943b28e44f480d31475051e1cb8146942308b466d4827863a209a4dcc337084526c62c08b08933b18242e48c0a8e8705e40bd830906021d0a3d9c5c90f6526660bf8179133a26e44cc8051134602144d8499982fe05e40bd8999010a265a4dcc17902f6013c03f804d145926764ce804d146526760bf817b137201444ce49f382f205f45388a1113e6038c50e4a7194ee2d3406f8a7094ef038406e8a76a3b7078441951d988ba343a88ec0df0f99291606181389317006400b898a946705e40bd8a4500fa28ca676c24919dd2fb60bc817b06120c04065911d0e852ca62e28b2885e3) (q (ReplayFast.packedGroup 6 0x2acc16482c114721bf4182829d0a020d64254855f157e14ac5638679094e27ec03080db08ee1ec233cc2bf056a0aec559869905920b0451c829d060e280c51186e888cb0afc15a82bb15660b241608a390dfa05cc182829d060e1264514877717221ca48608465029628bc38e8045156a0fbc1f683e913662b0455b80c10cf214143b54465860e0c1415d82bf058228e415a8ab3059228a43bc87f709320bec27784e915762afc3758547096a12c44fd8ab501be0d1c23286450c8e2b1c35386f08dd70afc15d82c1147213a455f84e10dd606ca514c4990dfa05cc0b0815f00f201fc06d80df136627ec05f802d002200bc5438ab50b220fac1a383730d92201c2778beb1575280e0b98883111243043be880d029605841f7804500f2280a375c2bf056a0aec55982c90a42149455e8ac70c8e28a437588890efa057c06d80e301be2ac461689fa94530afc15d8307144514be285852f0a4614a45638abf157a1a6432386e694471794409c60315811ec60af877721822e4437e8173029611243d8871d0946129c55a89fb065a048455b802f009a26ca3d8c3eb07d22ad41968ab6850b18bc344417181b60afc15a82bb15660b240af877721821ca45c8855707ce15441608a3902e60a74279814b009a26cc207840d08062b0455a8ab90dfe28bc38e8abd0946129456189fb0c5e0a1423e844a81ab0a743bb90c1029601143948b91057e0aec06a842701a20c141838171023a0484010913e8cf314145f78b25078d05c62ab84bb097212bc0608ac3156a2af401686fd150e28bc1378ab90f62285c0f58aa680fb2acc1648171060a0a74183815f02c2036c03c811d0232152c0308557092612e45618abd156a1bf40718ab100fa26cc01680bd150e0114137859102961db452c877321be0be4517867903d62ae43228647154e204c563407d8dfa2acc1648171053a01f41fc8aa70f7243040a580a10f7609bc0c58a8694370fc43dc90c1029601140268a03817a26ca068ca0313f6034455d4a0381aa033c501426b82e20fbc03f851d04d528562b48b5e9427146462542db85b605b2014c029023d03ae0758bea940326bc89f49fd89fe10140d9421d89fe27841968405036611cc10e4179881205e24fac2b31a2d0a1625d82850d11193632686e693e705d4253880c8cb3196429586f493130fec4c449f193e23d940e68de893e3072c0e48e1a93db184423a842493bf0abc16c817e93a342741ac883c938306844e88a84937f100c8db49bd8736276c23d83df07ba107c65a831293772e3460149b9896e0ffc0d949b788fe0d7a4dac1c920d5269e20284070b5d267e1188eb693333adc0e68dc4932f3d4c7ba84311d6526561198dc6932313341d548478406211a4c6c98d045a08cc7dc498d9dde08bc7624987930e08b482c49879d8e08bc77948039d9208bc77c474d8a1e0fa4272426983de1d32089c4930aae05d42288269019e034455f8abb156a2b0428684b30dfe150c4028ac30ee644a486f87db04e2162c0a58bd5008a261c089845d06e509a6249855704d200444018af5131a1bfc05f80c1008a203c28c851514ca023c57348038022124c2ab81750a1a26444018543008a1dcc06081f3159626d24c8cc6705eb032c09e4269892605d44c8850d04d2150c17a80ee84d31dcc89481f3022a09a4559499189262afc13480ee931307e4056498782ea0044060898713122634274850d13221bf43dc90c10292033c55a80151365264656d80151381263656b8015137926264c48ad907f626da4c4c01507ee26fa4c3cad5002a26ea07fc16501fd216e0e48188903f02cc2b947c582720acc14d478d8a4e14b4198477584be12142c18c43187a066c0cc800700561dd452385ad13be42c433447758a8e12dc4ef8d070cd106ae0d381ab02fd1d2e3a18d671ae608c46a847438e8636141198d528e8708bc1168d5a8e0b1844066870384b208a2321c3fd070e0cfa1e1c529067e0ff401a42418aee0cfc1e182408b7f12a42434035806a216a2afc0352369156e01a91908aab00d48c5454d806a461a20bc0350e050e6e01a918c86b300d48c44353806a4612189c03514f90c3e01a91d0861300d46584303806a44ea180c03521a50bc601a90bc85df00d488042eb806a439a16ac0350e090b4e01a8ba8859b00d45da42a9806a286a150c03515210a5e01a8b3084ef00d43c6424b806a2c32123c0350ee9016e01a805a848300d4181423f806a0b3211ec035052d07c601a82a083d300d412041d9806a08fa0e9c035220d06ce01a81e882ff00d40d9417d87720ea20bdc03506b246241d640eda2de336407691ba82f3018c511415d82d2318a070c165108a01b607f8277024100d601a817b02fe068c0bc817b148601b41438b93026e137c0648cb9051a3452036ca4301c201b418e87190f3205f40ae41bd8af22ec20bec06d1966340a09ac585216d03860bc817b026a12f409c80cb02ba03841d7803502fe05f42df8d0305de05bc5f481d31876027c4468a29193d05765218c1081c305740708a43187503865218c11047a1d2c2ad854d06120c4c52180e1091212f40ec813500da29144cb81f100fe44740de41f1948a265c0f880df02fe05ec4cc423d868a04d425e80e083e305fc0be8991134e261a070d11101c106f64c8804f0c8505760368035148a) (ReplayFast.packedGroup 6 0x151416480a700fe2ae40e98529158e2af437c80df211d029e0b0877b17221c9438e82f70159029616082bf057628e415a8ab3005e2ad418280a307f2142c0b98307014e297c03e80a50ef603543928ac3131202b456081f5160a2a1a053c5470a16149c299852d01e22afc5638abd15621a6437c82cb092e210432640a587f2151c285854502e601fc03e8ab91722074c2948ac7157a1be424b871c8147151c023c011002a04844fd402f85820afc15d8a39056a0c1414e802f017e26cc05280a70292052c022804d156e011c00881210ed60342023c29d05760afc15a8ab3058228e40b9802f017e26cc05281b3014e052c02380a30a160c1c0558ac70a66297c16481610ef61c9405440ab853a0aec15f82b515660b0451c8173005e02fc4d980a50366029c0a58047009a2adc051850b0df20444293852304ee297c55c8abd015609ac1f7877b17222b0c38e8725092a126c4c48abb13f62b0431785a70649044614e82bb057e0ad455982c1147205cc01780bf136602940d980a70296011c051850b157e1a6426182bf05760c1c40087c70153262440940a38366142c47e80a30152297c29385330a5a2afc5638abd05961a6426188010fbe1eb4444828f0c9a2a82054c1b30a160b2403f8ab903d2074c2918abd158e2afc37c8699098620043fc87df0e521c74444815f08aa1b9a053cab30366142c3b487f9022202a452f807f1572074c29180a68153142c05441118ed21fe45c88ab30a161eac52f80a98a4e14cc053c6eb157d029615d82bf017e26cc01782c114720a7418382fb0a8e124c25b84ab09721de45618abd13f609c40538079014a084408a8045009a1d8c55b872513122b04876838b078d029e0a4876d024a04440ee80db02da297a052c2bb057e12e44fd84b7158609c437e84ab157a0b0451c8779092605cc15a8ab3053a0c1c03c80a5014e02a40a4876d14b2430409282f90f720774163851514be2a9c0498ab8814b12e44fd8013150e1de40a6876f0e4a029456080ef8b56181205fc2c1057e0aec51c8173056a2acc14e83070a5e27ec10e8493096e12ac3bc8ac3157a1bf413880ef0022030405f8045029a1db452c8773024a077452f808d011e2a9c55c82c704d2145417c8ac10a8607ac1f48a87156e16ac5f740ef84e203ba10ec2bb057e14bc4fd802f058228e415a829d060e06cc10e83b5018201e40088031150e09b41f1839501a10f8e51c80ef0292126c3b48abd17221ec21cac2bf05760c1c10e80c100622a1c1da802f036614bc4fd8305086a0e54227832d05562adc3468ac30dfa129c28582c1057e0aec51c8173060e1b64876868f09a62b0455f83f317910e5615d826d005e06cc28582c1057e28e40b983070c3a18bc2208ac3078e1bf42538ab7072a162433d8865101a0fcc4094395872a0f8c2398c42886b09b401781b30a160afc15d8307089243c419682ab0c3a18bc55b90ed15862b0437e858d094e0fcc4f98b54843b00bc15d82bf0a5e27ec1608a39053a011410e8011004a00c4543826d0a822aec83280cb228a01d210ec02f05760afc29782c1056a0c1414e8307017e087403c81b31472001c848805d072e1b2c55b84730f6211243bb90c10cf1087601781b300f2011415d82bf13f60b0451c82b5053a001403a821d15760344250814d0ed21db45c887f10f621b2c18f84348d971b2c1cb47b18a162acc2968a5f0f570b240b0421d843a278419686cb87c61eaa297c305097214ba017c2c1057e0aec51c82b5060a0a7418382fb0a8a153c28286d50a0213ec55b86790eda1dbc0928725005e14bc51c8abb13f61b2c06080bf00ea00341cb83df074d1b2e00880310d962a1a017ca39156e00bc5598abf00e626cc0268dd50d321df63798ac6805f03440908033002200bc54389b3009a0fd40fa80ae8cf3052c0a4804d01a226cc297c02f024103560f882bf057602841358ab9056a2acc16482c1147205cc14e87770efa4304444814b029214bc33c8ab50ef206cc2828501156e2aec02680d513651de625884b901a119e60f882bf05760b0451c872901421bf40b98307094611962a183f7102507c615f82bb014209ac55c82c1147213cc2748ab7073a2afa050c2bf056a0aec55982c9058228e417d85490aae028427984e9156e2afc0f88409080e0ff455a89b315822ae42c5807f02c21dec4d584910bca2b1c0b8c6a70de502861f382bf056a0aec1608a390dfa05cc18286bf08ca02845c8871d094612642538ab5157a27ec202806102e22ada050c3e70aa22acc16486fd02e6058405090c10f72128c24c8ab5157a07a42068ab900fe26ca050cab3059205840af83e708ca109c37e88fd053a052c0a4803f00fa1c644fd884b1676129c08489f3014221944d9840f081a2b0455a858b0c5219ea232c6fd02e60a7455d849f0f72150c8608729029201f4068426b857e0ad415d8ab305920b0451c86fd02e60a741838465157a19e4135876921822e443fc816100f201fc4d980bf00221de455d849f0cbe1ee44fd83eb005e2ad23bcc2bf056a0aec55983590abe2afc29586eb958e1a64261467985760afc2328abd058228e427786eb09522aea135c2bb057e119455e82b515660b241608a390dfa05cc182829d029219e455d80d1093e018403e80db01aa09ac4d9467985760afc2328abd056a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c2128577070e001419f40a3857e0ad415d8ab3058228e40148abf09d200bc2ab830505961a6428880a315860a1432286e70ff6220a051c511057e0ad415d8ab30d320b2c1608a3909d21bfc01783e702e60c140508a5f0146222440689f3093227ec0788abc81471b9c37486470c9217942f38abd15622ae4553809301f500a601785570aa20b0415f82bb14720ad455980a3158600a434786d30d4e2b1c16580a5156e13cc0538abd0822112a052c3e7081210141fe89b3156a2ae40fc858b0a36337a014c02f0aa21b6415f82bb01462b0c0178029080a2ad42c58409136607e41fe8ab90a920f9c1608a3902e60ad4559829d05f60e84379862b158e0b2c2f290bf04ce09bc558818f150d00a615f82bb01462b0c0178549058228e418282fb156e13cc05280ab0de62b1c05685370946129c0508ab513f6297c07580f30052001a056c41105820afc15d8a39156e13cc37f802f0aae15241f38173015a121c1a283d71572146c2f283d0815b0afc15a82bb15660b2c1608a39156e13cc37f802f07ce05cc32280ad07462ae428d90fa815b18cc5d840ab857e0aec561802f0a920bec55e877d014f126437f802f07ce154416082bf057628e40b982b515660b2c323851702c243e42c585e5156a0ffc55c40a5805e154436c40a38dfe00bc2a8862f0db20c140178557050a1914317868d07ce154416082bf057628e40b982b515661a3c35386ab0d52433c56385b70b420b2c2238ab508222af424b85170dce221444487f7101a117c2798347156e0ff455c402f85760afc1608a39056a2acc1828307005e138429a853d09de13a455d8abf01462b1c16580a5158612cc31781b3050a1a3429186450b122ae43018ac10bca430c44389ab085e07dc6828a870d56168c86740a5857e0ad415d80a3158e0b0451c802f09d22afc2778abb06b214fc29a84e1053a0c1c17d81f114be149c0d984b1096a27ec4098ab5157a191c55982cb0b162dbc0fc81ef13662a9c04681e681470afc15d82c1147200bc2748abf05f614940b8402f857e0aec17d80a3015a2b1c05282bf057602b4563802f156a02ac56083f701460b0451c82b5053a0c1c17d854f014e12b425d8abd13f6044c35386f10cfe1b62053c2bf0576124c0568ac7005e2ad40558ac107ee028c05382c1147205cc17d80bf0e3a1fe437982bf05761a3c35384c1157d02fe15f82bb005e2ad40558ac11586162c05f80ad158e044405182c114720ad417d86f30dea1a8c35386a5157e143455e84af0cc211b406885731dae02cc09e411582e22afa05fc2bf057602b456380a305f605c40a640ad857e0aec0558ac1014600bc55a80ad036602fc2598ac30b16057a05fc0a3015a06cc15f82bb005e2ad40558ac107ee029c1608a39053a0454561858b017d04562498173095a12ec0e94111857e0aec0178ab501562b041fb80a3014e0b0451c8173053a04445618115158e02b40d98493095a12ec25981d3957a034428b81258a861dcc0a440ad8146029c15f82bb005e2ad41608a39056a2acc14e83070a0a140427d8ab715762afc24e80ac822b0bec37986f50daa1a040d941118b120afc15d802f156a02ac56083f70146029c1608a3902e60a7417d84a3017e2b1c08886f30dea2afc36a86a30d4a19142be81b3161204541e3804502961db486090df0f722f1c28689fb095e2af208ac2fb0dee1bca05fc2bf057600bc55a84a30146029c1608a39056a2acc14e8307017e06cc28284fb156e02b455f40bf857e0aec0af8abb056a2acc165802f156a128c0558ac107ee028c05382c1147205cc14e83070a9e058455e84af13f6034408a851b0a3e2ae452f80bf156219245e3885d2182052208ac27102e6201459d880f024a07e402281151366004406041618a2e191c406888910ca1b9c33a868f0c3a1b620afc2bf057600bc55a80ab15820fdc05185010abe06cc55e84b50a2e191c58c89fa829b0afc15d802f156a02ac56083f701460b0451c82b5053a0c1c2af8abd096a044c4fd411189f61a9c3788b810db103c6079806081ab0a347eb40bf81f6023c4d980150cbd02b61f881730d321d342888a1b1572150c03c87730e521eac0a58a5f009a023c4d940ab860e180a054c6850365029e15d82bf060e0bec37f86f90dfa2b045638ac3014e02a405585990d021bc435186a50ae502ae18390ec8153167487640a785f602960d986d50de5028e15f82bb005e2ad41608a39056a2acc14e830701462adc05380a50dfe204a053c5470a8a0afc15d8305093a128c24b84a515762b0c55e89fb0c5e0a14346848308ea43141558446814b0fc428581731436150c03c87290f56297c2938533157e2b1c34c84e481470aec15f82b515660b0451c850b005e2ad40b9829d060e0ebc05189b3014a297c16480a7111602a423282bb057e0ad416086f9158e149409d40a98a8e142c15f82b505762acc182849d0946125c55d8ac3157a0a14290852b0c8a2afc56386990dcd029e14e83070ee61ca40a587ab008a01e405e40a58a1605cc29385330a6214b455f8ac715722af434c86f905960fac5178497101a1eb43b98889051e052c3268041042a015439a879e81470aec15f82b515660b0451c850b005e2ad40b9830507f2028c05289fb094a029c52f85270a662afc56386990df22f22053c5470a16) (ReplayFast.packedGroup 6 0xdae2b3856f0c7d0d1e2c189b6864b0ffc206809686430f641d442f98aee0d741ad86430aee09a217bc35d23a60d6a16dc5790882182c19d807b06810b3e84e83bf0ad20ea2165ca01107e0acc1b142c98166001a163c1010aa619aa162c4ff0365077620181dc81cb1c343ab80e4843f0d941e7821e853b03f42388120851f21bc1a7428586be2cac4e84283884a09c6210826f86be283429184f715f606ca136c5c30ac909ae25b868884d314a401a42678afa44b210ec22d19e108562e482a9065a13541d54211842a39146b740ed871e002c59280ed000d07de0f1819283eb473c25a8c2d237d07ce0218ba683e3136c1df83b9077a10e40d981eb03df14b4298899a83d704fc09c82b310f50776048859e83a708bc0e489e4831f161c0cc4173841202e20b8cacf04b60b9407e4163839e32520b0c13905b604f20afc36b03422cba02fc7d3225e21f402f8326829b3d84117900082930f2403241458ad6136c212856b0ad2136c2aa8422824b2fd422441158842131c0f44113866215548d141118f5211743e8859b2199016e06482271136016a087c5c91321042e167851d02c503ce2ab84ad187a0f92078c2fb060e079a077d0f703f60bec0f340eb854e0df45dc40bf83fe02f2057c37b0d722c6c65f852907ae02b615481b3077a0cea055c5790c162e1a053c43d014e2e1c2b883aa814f15a41d540a5867a0cec00280a38ad6108a050c41d083e15ac5bb407d8aee424c1ea828316262c6a023c4ab036500be10580ee805b0e2c86b4029857e0aec15a82c1060a0a7417d8ab3147205cc01783e70aae00a455d84ef008e01f44d9840f081a100c2048ac1156a2ae455b86ff06420284068811d0242028c008802d100e2a1c364858f06e9028615f82bb005e01f44d980291576103c56086ff05f60a7418282b515660b0451c804709de0f9c0b98125057e0aec017807d1366100c55c854905f6029a03ec029005e0aec15f82c114720ad45598305053a0bec03e80a10a76029455a840507fe102c55b8ab91582013428d85150a1e07e45638abd157e1a9c32c856115862ac413382c50289029617d829d060a0b0415d82bf056a2acc017802900fa028451c8abb09de0f9c05281490eda1dbc86f87e501562b040568ab907fa2adc0268321076502b6017854905760afc17d851b0a2a143c28e8ac7157a2afc52f86a70cb203ec3788ac3156219141338bd481570a7416082bf057628e40148abb09de0ad4017807d05f62acc0a4876d0fe20c1405080470802101c55c8ab70a36143c1908ac7157e10dc353861d1a09029617d829d060a0b0415d82bf056a2acc017802900fa02842a48a3900f2029455c80a78a36143c08a8ac6814b0ff42008ab715820134828810a814328e40238abb09de155c050812113f6029437f8bd7158200542058ab4814b0f9c0b98124814328e455d84ef07ce05cc0508ac10dfe0492050c09d157628e42058407156a276455b8073064201346e4407d813a0bec14e8305156628e40238abb09de155c1f3817301a20474090807d1582102c2008407156a276455c8ab700e60c84051804d181a346203ec0d1060a155c0908011023a036c17d829d1566011c55d84ef07ce05cc37f80a1009a2adc20283fd156a2ae4051871d17221fd403e8a5f01e62af41a384608147145428e8abd01e6297a050c1f9157613bc1f380af0e8a43040a54047957613bc2ab8537093a127c24a8ab515862af420283ff081a102c32c8ab7157226cc5608ac70596179433c87690ede21fc4d590c3092219142c4868a805300bc2ab82bf05760c140148ac10816101c55a80470946129456189fb0c5e0a142268324808f0b0415f82bb147200bc0148ac1080e2adc279840f136601341f3829d1d161f9c023831f0765011e14e82bb057e0b0451c802f07ce00a4560840f1366101c55b804d09e6155c2058ab51d16100455c855102e6283c224862f15861bf42a18a2f0a1e2af42088abe805300bc2ab83e705820afc15d8a3902e60c1437f8029157e13a40508409080a0ff44d98ab51572143c0518abd092e0d1c40287db008e0dbc1b9831f0b16283c3178ac281470afc15d8029157e00bc05083fd1572143c2028ab5081226cc1608a3909d21bfc2a483e702e60bec0518ac30946162c406871d10861fe424885e5158e1bcc34784c081470afc15a82bb15660b0451c8029157e028c0f9802f01420ff455c850f081226cc27486ff0aae0f9c2a88173060a0a7417d862f050a196422586450cae2b1c20a847d059617948e790db21f2043c4fd40a3857e0aec0148abf005e02841fe8ab90a1e101455a82c1147213a437f855707ce05cc15a8ab3060a0bec3b490c110fe1ee42518ac3050a19643228bc3158d028615f82bb058228e40148abf09d200bc1f3829d05f62adc050850d0a1e144c55e8ab914be100c1ff89b3156a01340fc814b22321dbc03c8725083202bc00a89fa81430afc15d8ab7058228e40148abf09d21bfc01783e702e60a740528ac30142297c05189b3009a029c0a590e31579028e17d82bb057e0b0451c802f0a921bfc0148abf01462b1c0b9840d08062ad455c84a30e9a1a3c37940a78dfe05cc026814b2232430403c87b913ae129c4fd40a5857e0aec0518ac7005200bc2ab830505f618bc14286590d1a19542ab85510896)) (q (ReplayFast.packedGroup 6 0x6ca387c0d901963dca312d06301b3032431280b301b230da312c0c901b218940658fac8e0f0efc19e462581b209ec2bb8625215d1a9e3c487531add18960e580d91c9220341e48c5909e61a9a310c7070c422bbc3128afe8c43188c3108af08e0f2b14561861f15751b3e1bc90c685030a0459a46a7819644aa2d2c19b10ce1c3c17f82608a7303c438741ed8ace16f43678d2d101209140cd819903be06740f6853889fb0f1419e442b81963b9a184c70715260d6a178c93503a717dc7fd40d9861203642e0881701b209ec2bc81d30b4a3bda0e9c0d90396169413d857901663b74639827b0af215dc0598eef1dba21fc27940d9a0e6204c442827b0aee074c06c80cb203d074e065902881b3159c13d8579041e261c67c8839198a04a46008711019609ec2b4817d101a0f741788933085615dc2ff8935079239242bc856b0ace3a440f089150be61b8406c8245049231f481682fd1075036606c80b30ad2295c0e98d0b038e388c353858d09fa24b44dc8936902f072c40b430984f615e4059800100860104420885d0b8a0c2432a8c331db10c2613d8569000a39240be880d07ba0bc46d883bf06120de419e485d81663b6c7248e469083159c1168cf9037700043b881b9837606e40ad4817994221922d2c1cb0b821692409c563163d16965cf88648b470ac409d427b819609ec06c8fdc84f7205c43c885d00861694420820f10de21e42b38813045a220467c88390b4609ec0ef819710f6066a2d1c5a3110b03640658cfc84f716242b385f714aa0f241ad8707126a249413d80f10471220e06c80cb10c122062d180d920ce032c0e58cfc9027036453445a38c3a036406490a3102631ac2d1487f8792203243dc245033a284243cce4910df036405980cb1f9521962b3910490bb036469b484b839613ca420c0d92146168c40bc0c9102703640658f928c4f062c31345a581b2032c76645a38196205c1248245102615d406c80b30ad6159c7e58fdb1fbe3d4c7f0822f031e19b42d185a503be199c3858cf90dc20f2441c8fdd0b7a17ca40bc8130aea036440b8fdb1a263f7a40bc0d91ea5204e06c80cb1fb120362b3880d06b5203e02190a0901b15a42b3835f075a09dc1d445af8b6a459c2d74805a2c616ba400c9ad1316271c0098a088ff7131c0d947f98ce213b23fac67d04ce19ac1718bca8fcf08bc3d547e58c7619042598c8c8fc7105411447df8de6183c37a47c7818643ca3dcc25f0205169e14686c10b4d1ec62c3800b13960df43d6826906b51eb65ff8b2a8f5706840c3479f808226d23cdc0c713791df62e088168ef7010c593451181961442279c04309e503ce25b80f283eb18640fa40d181a22872070c0c301c105ee1ef817a82bb15240ae4779808229c23bbc575229514062e08500815f15dc05741f1819607c23bac0c30ee91dce18e89cc8edf0a548cc42678c0e099a055c441015507ce2e281f28edb010c59440ff818603fa321c5770c851da600691828ecf15d48a747638aea45023a6c613199d125e15a8496828b032c0a24745896227f2392c5810f351c7629991468e13160c59c46f18b822892375c1cb18a91ba633e86070aea18e415d91408dcf19ac29586668dab1034018915c810b241446c807f010a224c05f88fa8da7031412b81008d970c6c55142f9800a15fc17c4657800a026c04b86ab0cae316a361c48306b104c6098883c8d5b103405d46ab864a318a354c40918b509d60d882750fb91a9e1fb858f0bfa1b0c1b6455f8abe07240e58dbc8d4b148420b46a3895610340d9467f8a520ea233dc46d036519e676184311f2501de32a8fa700ee3d022a9c3c72221076e2a981db132a379233acd971c3a027c744465f839637aa32cc9990392072c6e8465788120cfa230c7f708c113a6274874a8cab1954116822f1db9195685c8eb08c9b0d7c1ee81b28c672d8c1d4462f8a5644c2315ceb31dc206846aa40a9815243b2302c4f90a4206ca2f6c1cd151516de18e83cf23b5169e54782168b4308bc0e788812101167e5b0842e8b3b16f44e1444999c609642c28448846b08d411b817e8b33248c4528409017d157e6d981cd1cb9154e10781db046208bc6e24543800a09a41ae4541800a0eac2b483428a7f170c0f981e1233e1e4a29ec5f706c21c1c4798c4e8a77184421245378e6a2efa29acc31000d14be14081188a3b161c0cb451b89ae20f2288c4db09ea0e9c2b883dd07ae108c21281610952140c0d9428f851e1f5a280c0430e110be61bd82f889ef0c5c2e48cb689e707845948bb714a913be172876689d306844c644e59e0a3bec1188ea885af0b5c53744d3863a0c6c7a844c38fc62f82260ceb31dce08bc76141db9be6076c70144a18082070a24cc5050db9125e3568a3c892b0ae48be4491818e186412b84490449120e2a48557091111c65cd9153160111960f4833e848300341204455877206ca10ac5c92096460c84e83ff04290b1e002825f058d11366648449882a2eea223c4d10a9215148ba443789a215242a283310a5245d221ac441232510be18e856482fb0f5c0be44198b7a17b215ec66b0cce0b7415e441583fa066c13d89de87e70ec40e7887906550fa623983e3887a06ca1dad06f15490ece1de83b907ba091c2c190c703650e5607d813e86eb31d406581f122210dce2b485710c7d) (q (ReplayFast.packedGroup 6 0x385a056c8cf042a172430485730c9214ac0be83550aa602b2467c31b063a26747e546499102192216dc0ab06a60b6a352c5790429192618d831d0c923f2c2bc86a5042b003410a46a58c12192418e831b1f961ecc70b816322220c742e4831b1f9611541de86a482c70c6c18e8fcb0af23ff42b184ab095a12a419d863906d60ebc35f822b02c63d82324c99108da12b425585570636172446785ff0aa631dc7ed8fdd1fc23f642fb897f129e25ec3248591127a23cc385831b0b92233c7ec8fdb0bee0f7c73b818b03c224922a9c5570a9e01941ab87b30aa526464c885210a8a172420b49958bee23024c8c61d063644442e482ef08aa3f6c7ee8e09119e3f642fb8587133a0c2443081cf03ae2432467c57f16a111561de845487e30c6c18e83f106d923267ce86e31f311a1e2c486730d0e260a446c1071119012e464804b009a240a464c8cf009e2322466c4790c5d22664a18899009a23324c6c0a70365166618d83ab18a639dc7ee81e10b31262e89f8795012e07fc4f1498995da13e4629493382ca0c92471cc4708f615bc1af42b9818a059441f813704420ae44d442838b0e0a0a2f7c57f141a17bc1ae48a589b60e6a43dc4cf075921be2e381c08cbb19744e945ab8b562baa3fdc3b10ff521b611482af04491fee655832689a313443fd486591b2238c2ec88dc8f8706cc1e3852107491eee82481cb0392388a3dbc1cd0396379a35ac4ff078d060e2e081cb1616060a2f7c3830365152e80281c9008a152c0ce8a510f6e17bc74c454b808a152c2f7c5ef1fc61ad481a454b8b0e065c0ef81991a6a0b7c0f3902f03fe152c6d3872b1fc60c6c3cf47b78f0a416c436454b8b82072402087c30f321e448448825150a0614813819d0f76152c2ef8fe30bea0f543db47bb8f861e448448a85204e1e4c39e83b11fc61eec74c809f206a078443583c9079e1ae480247bb87623f8c3e1879900821eea3e1c1c90f860ec44328fe3063a40142f78e9910db1db481a47c3808217040e481c103be21b43c487c290db01042e081c90382077c02281d70e720154545809d1d3221b43e1c1c90f8521b62e087851036177c84480410382077c81a859d0bce409c2c0819b01320254170881d122629fa432c04120d207242e080410382077c3e1ca85030a409c0ce8581032d1eee2f787b7a2f640123a3c22d21351ad62e2831b0b0e38ac6008635839201043c5871f10d917be1ef90350e161ae4817836106fa409c4e08da68af70cac60387c30456416c54a8ba08a971e643c88739225e422402a8327002e0612188c34123aa0cfa10dc0cd05a90456059856b0ad20c4410d811508450c46059856b0f6d086e65a84b10365060e0e58182834f159c10d8197034e219412a81ab0e4a02cc2b58007001615ec11a8a5a8533117451f422783961c4a10dc865049a02cc2b5821b044e096443785670532470c14b4299816642a4059856b0436089c14381df114a170414c8de71b660c6c8704299914a086c2e080b30ad6089c14381df039606fc3c9905f0f1e152c6db8e0f10de376443282591c2622942e080b30ad6086c11381df0622381c581861d1c220a642fb8e150dc617ba2a5c1df016615ac10d8227050e22942e081bf114a17043a3421b83be219412a80b30456001c005821b160608d40f1887b1bce37c46d9821f86362d0210dc0b3000e002c2b4886504aa086c11581df114a09642b5854b0aea08d431a81e30d6a1eec43d8de71be236cc10f8de890f722940e5814503121e1482d85011b71189e6a4842e8a9702cc003800b0af62194126824304b221bc07889330a960d8443d454b8316262401e8c2d0a96155c31349898166001c0058569142e02dc3138ba30a9e261e1e383a8926702cc432818b04b20934437856b239e24cc01e80b70c4e2c4c5d1893789661c9a499c0b3000e002c432825910de15ac1c98025183e123c3c689158a52025a43dcddd1c52229470b831d19862f823ddc87b1c691b9637287ba914b0514711489b8166001a41accad0a0604f23fac611084a15f43fa4495800a0a6441a911109be125409e4889834e07da43dc86504b238cc122886f1bbe21ec70c845d063a4354717487b9c5e39246dd887b1111222e2b08a0506bd21ee18d887b1c1522260218d1e910f468c0658ba110e604f2442ca970279220e1e789a103e5220606582d490ff0c6c557487b90f60784717487b9bda38b40e5831f1c2214043c890892212373a43cc1451b0121be12b8865816615ac2b387e38fc608923b5c4ff0ed52176204860480c7018c5e04841804a1034060483b845608b41198f9f17b64002341c5f70b120ebc1dc859d0bfe20ac48687188cd715c42b4856d16d206b4341866b0dce16d42558488835706ac0cb46a18b8e1a8240bc04120d9204e2b585691755203618d8c0086230f3c3d44285816600141df909d0ed20a141d382a703022bec1bb83df07ba0c440d9428581660a842b683a305091c3e059909d0ed2412c65a84b10c4b0f840d943478b02429a0f6c43b08d2107206cc6cf016600141ad8347048e06cc87583a68167032405980d901963d0a059c0b303da0364846427b850204620f6c56701b209ec2bb83090e1e203431281ed2105189606c888283db18942fb820f04f615e41188129126a07b2406c27b01b215dc8534809899e) (ReplayFast.packedGroup 6 0xc60c1846d08fe00c41f78303063602b40c184791fc63f74000856307be39dc26987dd048a09640f085aba1ea3e4a269c18308f20c6c7ed85830dbd00c61f7818308fe11b40d9831b08f23f6c056831b1c123f742c184d31cee0f7c4c491690e1615c437985ab0062026436fcf530316081a2d5c70b236e2ba404c85ad0316411a269c1cd033a0c6c3b6879121120bb47a9404d809a234a1f7c18308f20f5c18d8fdd1fb6160c06d870b0b560dfc1c08ecd23ae3f641f78d8a83070c6c18e81831faa3f8426983d70dbe136c1d346df86360c747ea864987ae101438544d386360c740c18fd51fc211cc2338fef06363f84268831d1faa3fcc06d84d30dbe192470946df863606742ae879121120bb47ae44d383be078436f8e80830702b418d831d03063f5c7f88fe308ce11cc7fa84d309a21d9c0ef81e11d061b7e1ef8099074e1b7c3854767863602b40ce8ff1063a3f5c7f1846709a21d9c70a855d0f2242241768f5e8ecf0c74056831b1fae3f8c239846701b6192616987b3074d134e18d831d1fae06741eb870b063a0c6c7eb8ff506c20dfc1c08fe91b1e2d7441187310f7a3b4a0c1c0db0306082c17584d3091e152430144d38306155c8b042eb841600bc5b18bb30c01060e06d80ad0636456c26986491fb63f74371897f0bee3f643f58b1d05d6122c2ab84ab095a1d9c0c142eb8a8a15242a385210a520bac3e147eb86363f6c4bf85f71fb23d4c2c38c8b0916081c294818b12d21d6e2f4892a8c93134c32484db0ae215b423980db0196108c3ad839f0f670f7c288475b874e1d141ad46df841200c416980c08c93134c239846701b61b7c4e7872307ae06cc268841b0c9213d2383c97f0bd225a236fc3570e45106e059841a8cf7314c42e816e8c93141c0b044d3815a456c06d819d06360c742468fcf1fa21b8c4bf85f71f9a06a4269831d06363f3c000856303961c4c4898287051a2cf45d08f9087a30c741e8462f8466325227ec1b3099213f42bb8398814710f405184c889fb003421e84fc899310f445b449f90b21d6c07343ef820e2652103c0010ac644120a6c14d12f625442c788f4829b0534477858b11e505362c8858d129d0496486890f0b1a239a056c125015a17240a682070c2a11cc23c84d906a71d7c3178b82840f053409285c9015a081c0be84c9099a17fc30f917f0c9219ec17781b30a161484294852b0a5a19fc3af856f06a6120417b43538dfa0c741be86ad065a0d4c331896b114e25d44b288e1093e05dc27183ef00fe201c3f583d28cf704940a6820722fe19242e4817d0c3e02b426484cd095612a42578553215219ec00687068cf717fc05d83530cc6253c46088a7002a36943398da286a7408c7478e211b3a027c1a946638b42198c2fb86732055198e81886732041192609285c9029a081c0be8649036614a40324649824a081c2e4817d015a053426484cd0bfe25ec25584a9095e11bc2a988c30c923cc40038ee50016041c6d046498c923cb40038ee10016041c6ce46498bee3cbc0038ee30016188e0838d9e8c3f11fc33d45a1a05a40cc2fb9024899b15fc1bd8577100913260be84ad036614a423f86b915a1081e03280ad06363f7c092814d0a520f5c1ef8351036612b42368fe1040e060e0c184ed191214720c1c31b1ea639dc7ef8fdd1fb600040ce81e11d9a08cc0c143539142188c30f8897174a22aa103c31b1fba3f6c54991031fb1053609280ad040e18540a681498a9e0bbc18d8e090b92262473b8fdd02920c6c7ed81cd0eda1e4c39e81e109e621ac7ec809f19ba294a103c5c9099a1554103424190ca237446388d900a2388a103c5c9024a133410386b30d7618bc2c1854505ba2d244668af9131202b418d9111077a3f7c18d8e771fba31f40f0891f124e187c49442078a0a043a092c207024a185412084c90b921acc28283168483049430a8207015a1d7c26c812589be0c7418d8fcb024a3d847fe800d1c2e073c05690011daa3a943c2905b0b421724103875f10260eac2aa860f06a61924246414d877a043a092c31d1ec20c747fe82410f0a416c0928e17039e05342d0c5c9040e00042b185450a9e1334243860f172d053618e8ffd024a385c0e785c9015a400410384df0ebe185c7cf814d0b420a1c35b80290d79049618e85c906363f2c82583bf021e07a419e833f09520492120c31d0b920c6c7e58ffd0cc6412c1df8529021e07a419f8241016641947fd8a851b21198e18e80ad2002198c7fe4207815a0c6c18e856308a21b84295820711023ff47e585bf2002400c2438b11091a153c2568f610c9215dc7fd8673209a2544429884f1036422436f833d075e0efc6348e168dbf0c6c18e8fcb001a198e70b8ea51da9192618e831b1f963d8484e83410676385c00583af039e3b546c88ea50f121ce45458e8509be0b2a2a9c00501660d02103c60f0cc6198489e80b3040e08ac11280ad028a053618e814d1f3d081e330913d0cc602b418e8207028a3d82103d13d01661724307831b063a0b547fe8fcb1ffe072c10a8b09050e3fec11485f7025224d410388fc86ab00a436f42158002158c0e589fe815b187418d85c900ca137c1e4855518ea08541ab80ad139e1ecc67e8b3310c239dc4258fdc842b172426f855518ea4444324852b0c120c6c18e8fcb0af21ecc10a845502c6)))) (q (q (ReplayFast.packedGroup 6 0x385c8018fff22b6073c3718912810b005418e8ffd06ae1334184814d203d01361de85290366119c25784ad0aa60ebc00a80ad063a0efc1cf839d05b6044c1cd8423063215ac01a800b025201344f888e7120222cc47e80190e95013618e8563038e374c0a6900f200e3b5c8058f630d8218ba00ac0ad0062013414480850a52042c1f183a5077e0ef41cf839d08aa07a416d8113095a12bc2a986d9084615ac01a800b025246dc18e81d713e218844808893116600546cc43a580620134042852902160f8c1d284ab03d2134405343e389520f8a1d2c031014a0132085c085006201341ff83fd0216029626d80a4853f0c740eb89f111260e94486410b806202141fe83ff0802100c1ec8551009a0a24056831d088210442aa86d90ad21da419f81d713e2002c4888903112624342e98e1b1b2a027c7434085809a00c404284ab0952037626d8553084615c41d64085809a00c414f83b90c0a02140658434810b0134018829f08aa11dc296852b0a160ee430283bd077e0a24056831d0db20fa48eb85950b9a021403c862312d2239446283ed05f20f4c0c587ed12821ca406e810a8c470c742f385e50a96247446f88b91e56062c06e893a8b9b26142f289668b2b0c7480d90111c3a12940e6898512ee244434c8847129502160568031009a0a2414f83b90c0a115429583e90a5a0efc18e84a50b2a25a42f3854b123a405c74680ef0baa0212252c4a520351656018804d05120c7417c80ef13e216b22a5c6910bca258a252d0110d8240621f4c0ad00620a7c1de86d9009a115429583b90c0a0efc1d7828900020c748b0896512ea25f44bf8691202e387c80d81cd0bd61df214fc29f074d0e9618e804b0cea386c2fb8e1885f317943ad42eb863a075c4f88905112624342d68674853f136c026428b8ba62432144c28908e6119c22a83d706a20fa426880a4851311cc2338455021215b4595847308ce115426883a6821305f426883a4809b00c414f8285015a0c740268e2b0a963de2026c1d708261654390829f009a00c414682890516042400380b305f2173484b82eb121a475c33d88b30f6217dc31144138e060fe60e6865e8213013401891d7053e0bac005831b063a243445986ff0b5a05d448283df06a23094480889307f2005425281f91ac20dbc6aa81090fb6104a390c04d006202b481a8f312052389414681cd2256001c00591d71dca1f0c6d0467b8d9a3eaa2cac19d015a165481782271ef116b605685e50bd2244c8b288fa8b2b067400085630cf6089c3d1819d044e1c842d684bd053e0134018831b0002158c0e18797034a329443087eb0b2a0d642c18b2a8fd70a7c02680311686075c7808d6d23ae3acc3e1c10711651c8614f819d0002158c1ef81d70cf6089c7b98deb1cb207340f088ff11f60b64657467b9c461c847b845ad874e0a7c018819d015a0ebc1de83b90c3e45848ad85ad108e19ec38182270f4707346f547039c4607247b8467b8002158c0e190b50cc7158c48689131216241434885e50bc240a22d6c947129225144a685e50d2240a4712894b039a156447f429f863a3ff40ce8f61044e0c74026848d015a4014143831d051a3e7c30980c90e0501360268031053e11bc24083df0b0e115459582b990120e9a14fc04d01b600c4056831d200a0a7c8899090853f0c747b08ffd033a0c741138287051a3e7c12b82b8809b013418e829f1ec112162fb8ffe853f013418e829f1c2e3a147fe819d05da073c3c2905b063a1db47ff429f8062003489f417383d21da2026c031050a02b4018846f090a120422a82eb053e456c26986371c4a02b4018846f090a120422a82eb053e456c2698637205240842d6804d02e60a9c2bc8f730cc62b440e581d7121d05ce81481730d0e22742eb85d3112645dc45546378b5a0bac27d86e30cf5013602681730c6e229c37186879d26027c6d045ad85d63a5c2d082851c5201342d68da4809b01344ad467ba04e17dc4ad82851c5618dc026c00b06fa03ac4ec8c2516fe140c02688a68c6f38ac74c8da70b5b05cc04f88a689f740b4371902e89a70bac4b0897f040e3a4480f84d30af20a9c6cf828502e6388c04f88ac850b0a1484844d3a05a1a1c815429f890a15fc14f80af1629081e2eb85d31226261410182bf0db618dc36e4031815a0c6c01884d30e0a1d9c3d187c31e3212148ad8fe10dc613ec73b81e11256062c2c382071ea513ee01884d30e0a1d9c3e1831b1e3212147f086e3015a456c240846f0f460f7c27d893306b615b433d44fb87be0c6c8b081b312fe26242fb856d1fb20d6c2d687eb12c20e9c2e984fb13091fae18d85050e8a28544c286c11fbd1f0e01884d30f461d9c38280ad0636119c239847908f6456c79082eb0dc625fc2fb8f1b0afe1f0c1ef89cf06b615c41bf84d103660e9c18ac0cb06291f0e2bf831b1c9e0784495818b040e3bf233dcaed02ca19ea3d1c31b1fb611ec78e4767815a0c6c7f1847b1e451c1618d8fdd08f63c7a113c0010ac6089a269c31b063a00c478b8fcb018e02b47eb8fcf0002158c45284911f220a3426986df0f45134e18d831d00623c5c7e580c7114a3f3c12282071ea1060e06588a4806300c40c180ad063a0c6c7e784d30dbf072c7a844d3863a0c6c7eb83ef033a00042b187131ea10fbe18d831d1f960a1c14687051f21) (ReplayFast.packedGroup 6 0x17cc41b87410116055c41c87a7073e0e740a4813f016603248518f931d9a26745698fdf15923f8209dc31b07be39dc7ee839f073a0f2409d814986360004143829303c207cc3c9873d011243f403384c51c12027c529413b8d6e0b0435e4085810a0e741cf858706363f8c1ef8e771fba0f2409d80b322da1f1a09dc563027a04e4143815713d503de89e86f4810b00440318587010a12dc1ae4085810a00441ce858706360f7c73b8fe31fba00042b190e51fc204ec09c82f3050e428c7c981e1177902160ab831b07be39dc7ee8063079200440008c3d03c20e0c5258a671fb5018e1ee831b073e0e741fe80110366141427f804d1fc6018c2b785832265018e18d8011073a0e7c1ee83fd0366141c27f804d07be3f8c2828063010a036c587813b02c21abc0598572810b0c6c1ee839f1e3202143ba8fe0810b191437a82dd0da20522031c6b30c120522026c0cb083d004618d80ad009a052c156819506ae0f741ce839f07be00443b382f51fc50046026801102960c6c156819506ae0f741ce839f07be0c541a88063010a1b8c13b8fe108da187c07b82cd0a0a0cb434886c112ea3f7c2fb87771fb10cb6488897d12ee179c34c892913ce252a13bc46708f609da18ac31b0e0a3f7417ac0db08ce09de0d98507083605820cac2ad0636052c0318085009a02b40ca87051fea3f74239847908ce0b4c0d98ff30c0a383c27f91a319da23220cac2ad0636052c03186e1010a013405683150bea09dc17a8fe30dc63f8423685590c0a06542e642f580c60c542f285e7123a02140a585f504ee0ab4239846705a606cc30289e70a0e0bd218ac063010a0c542f5890517c6259218ac08500220ebc000877c855b19240a5c0630dc2021402680ad06360c747eb8fcb1fa21b8c7ea84750c2211a407b814b07fa09dc2ac817909b6065213bc90d0b5a24120cac6910a9625d20bcc5cd12f9052e18d831d1f960c540d940f7880e2f8c30281b312161414348891080c7018c056852b0ac20054683915b0cc20652077c015031d018e042891300c62f8c4bf4063815a013418d831d00c63f5c04289130ab2261407789790d2e00443608fd30bea0004680879310a203dc7e685f71fa103de026831b063a3f2c305801508a22dcc2ba8fd50c9e19c42d886390ada1552077c0ad010a244c2ac89850022013418d831d00c63f5c36286c11f96005447c839d04ee10444b4895512da0fb42c7849d06da1fcc2194063860203bc0568085122615644c286fb002a23e4008804d06360c74629897900c6139c456817707f60eb41a889550aaa005c2c7896d06e212743ec86c921ba201c21985130d8223946c789d7007903be00a80ad010a244c1cf83a112d225e4287851d12f215644c280f703f6235c0eb804501de253415881d481df0ab42738b651716052a008c085009a02b418d831d1fe23f3c7ed847308f2119c7f5915b1fde0b4c37189130ab22f8c4c2897f00220e7c1d0896912f20be434b89e71299004618d80ad009a3fc418e8fcf1fd63f6c23c8fef0dc6456c042891317c625fc00a88f908e6119c169817900220c244aa8351190225a407782f886130c6c18e858f0bfa0fdc42187af06e105e6042831b009a0c747e780ad1fb611e48ad8ff11fd63fbc3718913002a23e4239846705a638346c68179115a027c00b8e7b19022552042c31b009a0cb40e58f53010a013418d832d08e60c22196c31b010a01347ed847308ce0b4c70681c91ead0c2623382d30f6d0216026831b063a1b7c7e7404d8772013413b84ab08aa14b404282db877e032c0f540858772013425584550a5a09dc1de81e9010a0dec1c783bf002a02b41d7831d0ac63ff48028413061217842ef86c10bea40045b982db09190c2618e8d911c2e20ac39c8a8b0d563a12042c04d04ee12ac1d78001063a158c04283bf08aa14b41848e1708260cb4415882d0e721c7c02b81c302822dc2196c31d1ffa3fec2ce8ffe8613013413b83bd03d20cb463685710e4509a618e81d713e21884092900a81bb449c24c83050576448a042c289009a12ac042847f08a9021602684ab015a0efc22a852b010a3884813901f204a40840e686e303ae244a042c0850bfe0efc00a841303ae0492042c04d09560054646818e809b0efc02681f101ba021413442db818607aa134c31d1ffa385c0e68ffb0002075c3418ffe81bb013419a833704d21c2a042c04d066a0cdc1348bb3077e013427f84a9036614ac1ac80ad063a07c48028ffd1c2e07340eb890b12261a4434c891111fe0ad436e404d809a037404241638ae2108a042c3bf009a154c1d78015015a0c742b180850aee1ae476a90051ffa3d8470b81cf05b612b418c883b0ade058c64a86c120010b6e1df84550c0a14b40f54085877a0efc02683af002a0c6c18e808508aa181428581d705b633a46728f611ff627c448288e71216241c48081a109c60fac24e8b8906dd0b6e20b810b8ada0d6a042c015063a12b43858ffd05b63d82026c015063a14a40268455095a02147b08357099a0c240a68f6e810b14a422a84ad010a12bc1de83bf075e0054056810b05b60d5c30f846f0ffe0c248ad814d204e367481090251e5a1b8c770810711890b6e18e85631c2e3fec0e7814d0bea374c3da89010b22243a085c4ad002a02b418e831909da0d5c2be8be3200a)) (q (ReplayFast.packedGroup 6 0x5f414981df187a161c1b08011055a44dc6d08197050a06747128687003a1cbc3c18a511ee50ab6153856713950a4e0ef829285130ccc003417d8022042421c83790aa62a0c19d4109851205f408484d107ba2632144c2890ada15a42b88b7b087210f415683770c990ab62b6835c8237046c576406d80da040a149c587047f00540cb4147847e051a02bc56f00ae1a2c182827f1441015e2b7836b00ae18e213bc4f909fe107a131c00b22150156104840900ba008c060404d8bd617a44bf4011809a00444cd8054842b1f6c3f4405580aa0134008831b063a310c7e541f983ae23ea0f9c6e309f605262fb902680ff179403f88e48287227c45385e5115904ee7968e8f1b3a388409d8ee0825f10e42684055802201346218054823715b489b40e39d263a643718e9680c70c7446a88d1119622bc0698ed91dbe1b0476e4055802201344cd805480af0aec36e4055877e0c747fe8e17039a018c18e8ffd009a0ebc2b180571f3e038c3c888250bc2015408d40e380020c74680828d09be401202ac3b9077e0c7470b8063025e15e402b8f9f097a33a46728ffd075e00042b184df09ae401422a86c5051a33bc363849303861e643c887970e72209483c81a50d3e01542ef82170d42181c1fd81f904c60b44372900280af018c18e8ffd07720ebc2b181490af2015c39b87390f0a20ac2f086bf01c604be26b82a881c7183418e8641045606247b04057863a0efc0a48ed5075e01341dc8ffd00c6038c1438e170022000402b814309ae032422a8be7092608ac097414980c612f41df831d1c2e3ff402683af0ac6400426f90051a0a1b044b385e1105a20a438f81a50aba1a6c2f58ffe825f0c7470b8ce919ca3ff400085631ec2075c0c4890512121e243c285150e72416c40d80550aba177c1fd85e907a1038e18e80010ac6070c3c888250bc21afc071811ba0021b04032900481c70c742bc860d09ae0aa4320822b042a3d82031c3bf063a385c7fe804d075e00042b181cd00c601941d690051ffe15c40718f9f01921dbc09c813d050e070c3c888250bc2177c2fa854b0236198c4b489e705f1046e29986f281c7013418e83ad0ae215a47ff8065200a3ff41df8e17039a0ebc0008563051a070c3c88797104a41e42f0859d042e1afc3608ffb04564004041864120060cdc6019113000d018e18e8e17039a00042b1814100ae1ce43cc882b1a0215742f085df063a01948028fff0d2e17a44b1404d81c60efc0268531073a07ac071804d0a62018c1ce831d02360b6c7ff411b81c60efc02683e10a8e018c1e483af063a046c7fe8e171d0a001418e81e1039a0edc279809d013e3fec6c8838f0071046e071804d0a620e7416d41198882182c20e40e3809a018c1ce801106360c747e580cb010f109420f860b14d5013618d831d00c60134008839d1f960cc47c8839f07fa021c6c480e30166031c7658f1702363f5408c8249028e109c27f8211036608c421d8fd282370c7418d8d891d963c5c0838fcf1f9618442b9811b0afa3f447e68a931329046618d831d1fae36247658f17020e3f541248fd10dda1b8c4628d251281038e031831b009a0c747e78fcb073a0ff4008879d0a76109420f8fd71faa182c27f8fd30db206cc36084b312e226043258647127e19744c2408780220ff41ce804d00c60c6c18e8fcb2216001400486b5083d0136031839d00220ebc18e83bf08aa01347fe8e17010e3fec0718f61025e3644005838d0292046400384b50aa5052603183fd07c9038e0318011073a0efc22a804d063a021c7fd8e171ffa0ebc0718d911ec204be18e8563039e068424287b481c71154005838d000e00441ce8455009a038a043c01107fa0e740318455009a0e2c043800b164a12d41f2811901c6001a08cc08f006d021e008839d00c60efc22a804d063a0e2c76a812f1c2e3ff41e483af1b2205240ab80871d0a024c0b28fff1e4a041c08c8195097614bc2764195918223142f388b482330c745f18b67061a27c408c88b2810f000404f80870a6e1cea0a4c455071600441ce83bf009a07ac071c5530886038a097c3bf073a04bc0f582e9025e0e7c38e881d000e0ce4569412f80220ff41ce8063077a1154026831d02923b54221900101c60ba40648f9f046202cc7fe839f025e3ffc38e881d0fbe433c35d85ff15e60bc2071c063063a400476a84b5096612c421380110192444c7cf8195117a34cc458875301c61e9454c4195863a018c88980b3000a3ff41fe8011020e364401d8fff22c2052c2fb8ffb0b0216ba0a4c0b3000a0c740268493005a0d047fd838d137212e46c881491da9052e4b780df11c1052618d831d2226041c45e88bf1176230c28684e3097e1ff43f887f7086619cc22f404d8872013209dc09f1119018e03183dd073a004461e87450099018e03183df07ba0c6c1ce8011075e30f41238fdd1cee07840a48a4b02763f6a0a4c31b07ba004461e82471fba0e7c1ef8e7703c2018c347839d07fa17442f78a530782141470480bb013e166444a88ab1a0e1a44456413b8d1e0f242b1858914aa17dc549882f12ea24944128d070bb61a444bf406387ba00440318247187902164c189270bce25ea031c39d0022018c042858715f60132042c06307be0c6c7ee8fe31cee02140f0854f0792000418d83df1cee158c7ee813b0dc2) (q (ReplayFast.packedGroup 6 0x18c00580ab001a00140148033009a00bc00e831d0ac63d948098ed91c36075c4f882330ef2243447e82870bce04a422489130e3a136c09f4063805200cc026802f00620074008831d171e018c21e84391eca404c76c8233019e055409489350bd224c4040810a819f00cc014831d002200c40268b8f1c363d948098ed90466158c0eb89f10ef223f426d8287110e04a2031c04d006600bc0188011019d00a60268033005e00c4008802900c6033e160833d068615a42b580b30842108c0f484ab0cfe1a8c268904b07120c841754063809a00c40088029171e00cc053802f063a10f436c8063027601dc0aa80ce80c700c4026801100522e3c094806302ab10f426d81450662119441e4063806601340538031002200a45c7843d0db200bc18e815500c5045619e834307fe0452014c033009a029c018800b015600a421e86d9001a00bc18e80cf83ae018e4f880f6805300c400580ab00520034019804d014e00bc00e81df00220c7416086d9027601dc5d08cc90e4e468c00a85610ea2178c0968063032a05d4276814d019e3b5a0bac04d19921c9c2f18015234600cc053801100620b0436c802f014213441c3826881570134019803103be00442bc844101560cea014c22b006200340268033005e0c74094815513e203dc01491c682ab0adc8d982428277004409d414b870e0cea09dc92f126a174c2eb83551271042e0f08e868213103404c408187b21892026c04d00660c74040801c809b00cc18e8011009a0c847b0802f006204247fe80851c2e073c0eb80f7802224441458902809b00cc18e80f7005e04247fe801d03be00442b685c90746066c04d852705c21bcc026817912ca174c4ab40f780660c74017803102123ff400e81df002200042b181e11d0a1bdc1d583a7200a15b42b483e1032e066c07b819d1daa3d840e58b3f0e263e7c316825920061b8c103897e821300cc18e81df1ffa04242b685c9200a13c40cb819d02163b547b08001063a158c0e58b3f0e263e7c1439196821700cc18e801d03be078474281090b923ff401783a3147a026c17d82bf0a4e1bcc0268f6103962412084c033063a3ff40178031003a077c00881e11d0a0c841d583a90a463d840e5808503ae24342f385f71ff6244c2bb858101ee19b2042c70f212100ce0ef851d002a30f4018803301660a22019c01d03be1f742c3801518860f7407b8031163600441568275060e0bfc61e8a0d06f206cc08d8109006611144ce8343000a042c5ef91a1176205b414d83a3027d0146025889d111e01444494033802a30f4019801d03be00bc3ee858718860f7407b819500622c6c00882ad04ea080c18382ff141a0de40d984e102361b54084828519ae021437e84a7021e1b6c0aa864517be2d140b6813b0ae20eac11d8241029625fc4b0897311ae244c2fc8a12829705d4017801d0022179c28f895b12de229c0a583f508c505560088031002a30f41bc810902362c6c00e810b8c6e134a07bc2e301ee2072052c10b075100be0ef82cd03be0044017823e81030784742402f805e30f4008820b0c6600c4008802f04160c742b486030ed22d8c30083e7081e27c40eb85890b52243c44989031212241448084a3010214541e9821507e100c60ef80a50062089c1688155032e082c3018b63081e02620aac31b063a05547e542d1814a077c166c011002a08fe0cb856d0b022a4c1d44031814a077c28e8031005e30f20bec4db09ea0e9c42f87b2814b007400880a50bce17ac4b2817d07be08fc26d84f510be14420bec01d014a077c18d831d1f96029c7eb86e31faa161430881970062032c3bf40a580220c6c18e817d0ae202942b8801115da13d411f417d83be05f4113851d006208fc0658282847f007418d81e11ced089e00e831b063a078473a417d80220c6c18e817d044e077c18d831d0ada172411f8fcb1f9e065c0cd8031059a0b8c37742cd8b920074008804d12c225fc4b485d70ba60e8c48989851836107211fc01d00220f7c08d915b0e0d089e0ef8011059a15b42e48227047e046a113c1df06360c747e78fd707de065c0ce82271ea10b36008831b063a05f657680a589ea3f2a00ec01d06363f7426d801d063600447ee831d1fa2077c28e803106623e64052828d22223fd2052c31b063a3f4428e819d1eb20c6c1138fea814312c42558726803b028400e81df063a3ffc6cb80a7014a05f4213843d0882406480884a50db20b3409783ff081a259c455808101323a22166c31d1db63ffc053901b00220b347d2833103d20e9a166c2310b4d05f618e8d97014a3ffc0be80ab80220b042bc8b7d01564274255852103d21a8c268809908160baa0bec31d202200447ff82c11ece029c80d9019094a1b640be914d1f4905f618e8f67014a3ffc39391a3002a12ac47b84d103420e1c80440a5863a3ffc00880a5063a3d9c7ff80a7084e110476d82cd001a387418e901904664044252817c859b0c747ff8441203200447b38edb0466109c19f84a50aee18a4804884d0f161eaa149c00501660cfa053c011062d028600e8011063a002c7ff80a1028a0cfa050c31d001600447ff8b8f20320a4c1c484d1074e0c740088fff09a2029c0f480a10662109c7d28edb04620b342e490110b4e406a166c31d002213d47ff42c1898e029a149c4391a5505f66548ea4803b) (ReplayFast.packedGroup 6 0x74c49240158026005c18e831b1f9600640068011002a172482583ff0526001a00ac013002e0c7418d8fcb003215247fe8fff200a341c0168769070e102c2068ffb002a068c2fb84f1025a25f44bf8693129100b6009831d002e401418d8fcb00323ff47ff85510ad215e42bb904b20021b647fd871b10e9006600b831b063a004c7e5800d00224444802801509ae133c0d98ffd005e400436c80190d8200b425884b3067e254c4c085690aee412c7fd871b0b1625f2016c013002e0c7418d8fcb002a135c7fe80112222401426781b3005e400436080190db2003419e82cf213a00b44dc84ab2162159c2b58ffb130219943399002805f15e4221909c8033004c00b831d1ffa401400e90010db21b04494401580260c7400b80112222401418d8fcb003a158c41e83ab07923ff42b4909d1ffe005448d892300321e4c3c785f30be2042c34c892901ee013200cc01d002200042b1886f038a071c2ec802f09e2029a00ac01700260c740088fff1ffa0c6c7e5883d07924444802801d0002158c8588bf3002a3fec2fb8a5512fe25d441c86991945005600b831b063a004c7e5883d0022444485883ab0ad21da484e84b11ffe0f24802800d003a00042b182ab03ba068c03881512352071c0f481c104ce1e4c8cf900280270044009811b15da0f7c2b683a706b61484255801906060044009811b0636005c00c82851fb63f741ef8aed0ada0d6c00a838106fe294c525853d03423d4a00cc0110026046c056831b07be0e9c29080190132341c0b782e515da15b41ad8571002e013c1bb840b1fba3f8c7048133024e050c025889900b60a347c9404f80260f7c008811b15da15b41ad84ab074e148440440198022004c08d83df074e1484576856d06b6133c3514013809e00640098063163601fc2c387dd03fa06c417e8c7c80ff004c0c7404f802603ba00cc0630022002c07582ad0302005403f872a8027018c142801100c6006406780170026369c74c808b003a38ac05d809f112a062c00880630032033c00b8013009e022e1bb83d70149013e6d38e991c56027c8179035003a02ec44a8c8907aa052445340198016226c1534013809e018c06780170b0e022c142888b0176004c0c580df19120f5400c8765017d006600c88a7115a22442d086e3204206847b940df8316161c4458c3d18862c6c1bc871b191a02fc00c88a31152229c45688910b1a191c81240bf817e367447c897f0b1a260a00cc0df013e3a3c07180191cb1037e7148e251c4237ac3718019834223e2009c0630b0e022c14280bb009e033c4458017003a219c009892b112a30f458d892101c602fc04f89ef1c52191c4934013809e018c0678017003a005414285610ea223a449588b5017e004c00c88950d5a246205fcda10dc6369203fc063050a018c0458017017e17ec03f408b87ae2caa03fc01d082623ea027c58304ba013c03f91af0a3901fe00a86d506b9013e2c180630d9e0a14129825904be097432280cf002e0074008807f009e00540c5835d055a310c506891b1242225408f83dd103a05dc1fa88b502da06cc495849b11b6138428b80df0df2118a027c0110a3a23c444880f103ce0a6c0fd88ed11ce013c1468dfc80ff160c03186cf050a094c12c825f04ba091406780170022067428e872b01e2079c862855b053607ec1ea807f0116196c3468c43141a06f41ee83a302da0aa42a0813e811703ec0ce8011024a230c4ae808b115103ee0ce80110ce2163409288a712b62304045c04f155901fe00e80010ac643d47d540638636005c0678fe300c6005403f814d031d01fe00a845106363f8c73b8fdd003a456c7f086e31256063c12280fb05be2ebc0f38853040207fc431897f115a01fc3eb40638636005c0678fe31cee3f7400e800102760f241eb83dd0b0e30f40b18fe10dda1b8c3eb853f106e0a1c14687411f26022404580c9013a055c09f8137099e09bc11d89b9092612e40314163987a161c18d8fe3029a1f740cc90b10cde19a430380f30b25053600e831b0002158c12282590b5504ee008835f0ada0ea2067c0112221005e008817d002d018e008831d12e625b44b08983118a22b428c86fd01be118427540178022005c06584db0067058c27a401789b600441d38011006610e421e8081002e03341988063002a14a41f181e90802100c0a288a505220cfc3b491a500160d8c14f40178066004400b80298196263c27a4017888210f418e80150a520f8c0f48401080600a40948077125a23ac44b8935002e0c22053c01d12ee24a434c90b11309018e220843d003a0c745d08bbb066209cc07a85e3002a14a41f181e90802100c0a684ed007a090c6c980f1100100ce053801106360c747eb803300c60a1c1468f91019a2eec26d813f027a10941d380fb0a0612a4040406389b6158c000801d063a0c6c0e287930f1e3f3c0538fd70022018c07b80cf1fa202ac085c01d0022158c2f885f30ba61a444ac40cf86360c747e8801d12520c7418d8fcf019e17d401882b116a503de15a8c0e819f158c000801d038a1e4c3c780110be202ae1e483a680c7007418d831d1f9e004448b804d12922fcc1d3404d8022250c2eb85d311fe306c4a54033802215c427a4031802203dc01885d50bb2256a018c01112be175c4be402f801a01d2014c31d025201dc09d401d8062))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc189430da122104a168c22d05a101fe03f8da48073159c1bb4037806e00e2026c00b06fa110c02684090619070e0e481c280033d6c4cb8eaf046200021afc11f13920d7c04b816923350fbe1d881a2870b08b41f740918ba20e144c9809122dd03a60748178880318642ba843f046e190207acd691eb23d7c77e80fb1d5d02460d7872501ea02421fed10d02ed0fee2e0904e87d3032c60b84dd106a31d21ebc04107d10c4e1308167027d0a0e14680410625047e0658587023e273c2b88282862708940a04091812200f213bc28d034105f637189ba823f047c26d817d0306032c1fd899b04ee107c1eb83dd06250fee065818302fa136c233847302c2141c0d983d7080a0d6a1fbc5bb01c50fd661e8c4307ba091a092c28d0b8e04921bfc3d706fe1c2a1f8d15b239a1bb21dcc4db02250e7e143805a823f060c08f857109b60ee2141c14502fa136c1418c0b084611cc1cf87450e150fbe10b83eda0f205d21f5c5c706ed09ae13585b087d3171c0e48a2b048a33ba1f3c5c701c50f6e146805a80c30a04030430d817a0c341048beb0ffd0f56513814c87a73f947aa8fe7229a3fa21e8c3070a71035e213845101ad0e3e2a2838e8737083c1cd4389829e0e221b5c31f06d505560068154878f10143b543c384a619aa194c233065103662c180d8877b02cc32b43b98f36238a16dc4db05b503ce2a380f283eb03340fa43b781662a32077c58501dd00a626d802885830ef416041ed8c2207b21dac4110d850126059804881170ee404543a58b0a3a7a163c585058d0e761178cf280fb15fc03e84cd16c60c34344438f819a132c1c791a2871b032c1c6439b845a200a1c7c50302c10e362659094871327d409e43778c6a05da1b8c3db16550dbe6fd90651af50db600480b11a4d0dae33c8fb08597280428182ca86bb0e1c0d9435982ca262a0ddc87f03750d5e6c890651c2d099621389e883d315f413240538c2a13642e4800501660c5c1d68053077a10740f4834086ab15dc1c5876886a317141204343a27e019c500433f845a21fc87f433d8b82090219cc5c102ed0cce0648332866f030c8544035a22201941ee8247077a0ff426f85c90166150c01a85530ade0aa40a3c1470ebd0cd60e4820086671254003432d839a0a2a18ec2f91ef90c6e2e08f7c862b0d9c02f43098726326a17fc3610ff1043e2e4810f07520eb426a82d2821f0f8404082d3021d0bf62808fac810b00348258bff0109014e1dc84ff09b2014a17dc3bf06421c3a0ecc00d077e412c1d5857703b20cfa17cc5c100210bd62de904e84df170413742f383a6082a16eca511b99051e37a82fb05ba2772028c051091e051a138c24904e106560e481948217181c08542f1849202e2085c67d02150bae146822501490ba638f820a85cb09240a042e3849208bc05c42df83c62d62168c12d19e50b36228853a844b315c11242c58cfa090a15fc22f03f50af611680ba856f09140a04221841608943c58287030e08ac11042b190920522156c245040d0aae0e581fa854f1f9c152c78b02ed0a7e0e5828b82ee0a2638f8d0084eb184c15e822884e308b405c426f82da422488b426d83960652000c001076909a6000874684bb000482a42418002205a11fc001192108ee0008c9284730004136422780021e7a112c00120b9084e0008212842b00043c0420d80021a5206bc00101ad082e0008c00840f000486a420380022c8a100c0010ef507fe000912083f7000483341f98002426a0eec0011349074e0008748839f000443b41c58002313a0e0c00110a906f60008a728347000415241a180021d820cac00110410606000870c82f3000438a417780021dc20bac001103105b60008a7e82c7000482b414d800215920a4c0012165000e00080028287000483f4141800241ea09dc00b13960df41e1835a825b000438c41258002421a08fc47b188e031c138411b80020a3402187168217161433386e71a0e066a07dc49f175d03de1b38c7081df184c12c87e281d718345f382250fca0a1c35f869c81cb000428e818f03be091441990d5079231e2071c0011a61037e11a8be6806b160c002835d0f5a11fc01a40cf86f6173a05fc0010f7e172a05dc00122b102e60008d2c815b1ba411c8762814f109c63840a580021c0203fc0010b8620cc596877080c7065c6448b7280b70784000880e806f12d4258803680a718541e38441087217242a6875e80a30ff4162404f80020392026cc2b006d012e292866e808f148402340318f8a04fa016c2af0535007614d8b21027d00665b5842e802f072c0e48e00802b04ac6188fac80271714008d06d000300b400b8013063a005470b8001003a2a5c00b8013063a005470b8001003a00640088ffd00622fcc10083a70c0646b40788127012d007600880508003005c18e80130022006400a81ff1c2e0c6c7e58ffd1ffe073400082ab1ff618048644001813a000400b8013063a005470b80110032285c18d8fcb1ffa073400e855d0f321ce40298141074e07fc62d820d01721034018808d0526125c09b402d802a075a00cc01700260c747fe801700260c7400a8e17003a3d840e781f8802b005c18d831d00263f2c00e80191ffe3ff400a804b209615a43b48387081600b2025c0150026005c18e831b1f9600647fe8fff001a00742008643005b) (ReplayFast.packedGroup 6 0xe348c9843b084a02040da82cb80ce0e9a09ac2e5026909f626d8f091aee0d9c2e281591f1e029e30880a7084505661da8be080270564165906504fa004a196cf4d07b6398a165c15920ca0b240824027804e0402164c4db02ca07ac1658032858f059441f8a010566016414d82d901290566082831b003e041401785c502b2004c02182d50732136c1b38e3b017e3984053919282b3001c007814389b60b244d740f58c2211f4163401f820a00bc00f815905aa3bf40a184491eba11742248f5d0306113412280f482870b5479f85c51ebe0cb414680130082379c26d8eaf02863d6c305838d2326109421d8451010205f41d38f5d068727b4169401f803e041418dc18309210bae2288882803f041416a802f020a007c8328f3f1ebe379c02085c503060baa00fc02f020a0c6c00f8043013e395200fc02f020a0c6c6b481810e5e124412b858117763d5414383690806016c228801f1ca90c6e009804105aa0cb46f3816509b604e4164c34302a200a41d3846b0101041608282c906361fbc219c04120ca37c2164c10520ca0b2220bd16f04f2160439281af166e13b405b8c88881f0194049816a851708d45ba427d808601046d941f782ca03f2081c3cf0f9903f607e8103022e008448a848682e3097c5ef83a50b0a07dc0fe802702e205940f341f784be0e9401380fc82d7444426f81ea82b3419420b410585163dca00fc25702b21b4c0b58105003e067450581f7033209f42b7886d02fd0a2e017828b081e17147a98d6d1e020d9c07784c31eed105e2e282411bcd103e7a98f431ada3c04759840700ca44441e483af1469101e1b383f99ef20a342e282e503ba05047bb8731048a161455587bc87db0a340be428b86a2027c14543c382ca2f64422428b85160d421dac7d303b90e666bb8d4107b6359a1a8c5c501c63962196cf3f1ebe0f6c72a428b805e171414589971ea603dc6b6428b8b8a004c0208deb049e05940ec83c91e863d4c6b68f791a5209743e88f6f20f22da410c82450865093e88884df0685076689f816500ca026c4e481e500ba02d402c83a7075204dc26b85690ae20a6c24b8303055e18ec2598640836b0ed4247852d027104be848815c813f095c0b28845049e30d2027c09f21b20602017c04f005e3d247be8f73025e0dd47c4412f851a3dcc2e081b5025e3e120dac5c10af2110484e83c2825f050c75c40498b820cb2017c049005e042c7b8405388861114154808109aa450a017c0490af2014c0179173021604bc84e8769070e0aa47bc83db083e3962097c053009200bc0859173025d00be024857900a6042c0da86a5005e42743b4844506c23dbc7bc8231038a0294040819d048a2b8a0dac28b025f17140bb871f1bd63de41468085808206d2024c05300920d446f783bf1efe02148888f82810b17140bb87a7051a267c10b40498092014c042812f0b920764164c5c5029a106c6f542319ef20f6c72c408580920d1411885c9010a0a2e1fc8f6f04772aa40d142318092014c097cf751ef2171414681431d6501262e2805300923dfc75b83ed0462085c14683751f0501262e28053068a01242bb858101da446c11d83bf06aa1da484e8387025e13f441e8529005108ee11d814d05160a341cc428b82ee1c7c0a18dc50cb2128211dcdf31f1a01040e6828d20e901262e2805305160efc18b8049059208ec3c78407051a0f6c0a18e3a880f3dec73285f7082d0b267c683db1cc1012600683bf000e0b2402482930992427441e84b101010a2e2e2805305163ad475d86590bee08fc1ba8ebe8517032c16a828b02860a340a68399883637da145cdf31f1a01040e6828d051504862bc855707160386342880480e30594090806d00e20f84243407182ca03840ae8b4f01f9014e0278f4700a615dc03883550ed20d841c383bf07320eac41e85c907923d3c203887c873313447a140539e8e014c03883bf001a2e3c7a140719e8e0a3c6f240539e8a3d2c02983bf00e23d3c18b8f4280e300341df8f450bee17141a2823f02c6071c4318071082e394c00389c5016a0b24149839909624272029c5f70b8a37940e6823f1e9e3d0c02982d4847f08fc36085dc878737c4196c04106590a3e0208202826b3aa40a18f048217032c26d843480ab12e407f404f86c60d14064833318be103c2bb804f0c2609643a681350786042c602404f86c63dcc19983631ef2032484883630666317c20780c9215216047598f771bd635b414780411cb2001c21e8f0108ba03ec0838831048a013c1e487e3033606640ab80970ae2316c02a8320887b03245b4825702ca10ce61a8844883f0f8428d428f879e078414787d708ba20dc6f58f010e820cdc435809f1ad910760838a06883701048bd4417879e28da042c3bf001a021482583ab17fe21c2207c36301920ccc20d8417081e3de220dc0c901dd103e064841b0482103a20dc363019242a48488d6d06d2058c2cf905b1ee637ac2098f7108ba010443781c51e02077c0ce9194882f3e1c20b90911be9105e02082031f010d8e066818309b60b3c08a849123460cc4443838f03e20a441b183a70a520582207d0911bd9103662d89c880330e9c1e48018859f136c8d18331095210f40aac1f1081104561df800d02aa0454167440981020e9a203c7d30425100e1b48826878b00341e291348627)) (q (ReplayFast.packedGroup 6 0x3e4a05ecfd91fb604146c540b1856a2212057c13f03d604e41d582b30ada0b5c14d406d8136025c35483a6805b19dc0168136807f15142a7848700d9000601f8001017a02ba004c619019a047c1b181830922100a000c0af023e004c0048eb10002004c08f8d6b1cae010c26d831b0662468c06b8efe8013004c057811f1eda004c057811f000211247b5910b1d6218640668363004e136c0c18eff08060cc4226800908a2091407d8d6a815f0d4400080470405022e045832f2272187a03ec587188605748cd404d87be013414283bc808f032407786cd0b0e273c89b83df0ae21c2c1af87e30956009412b848b09ae05a40ae8059027100fe199800180022204023403785aa02cc88d40018406011c00085c9163a3d4c10f8e5880030004101804d006d00060678001006b0bcc729400180fa00d40678203008e161c1e88065079200fc2e282ef00ca0f7488884df0b0e02bc0598c31133a44f47aa8997000235a2057c587000e019c09c813d02c20a1c05882b7061d01f61018035019e011c03284df22220f2401f83dd22e60dfc2e4857f05de0f0407990cb070617bc1a9856b100900fe007803f0a6a078472a4035819e080c023807d0b0e019401a84df22220a141ee83f5076607ac05784ef0b4901f60678203008e15dc1bd857f0e16022c03e913d099a03cc17b40cf840645fc023400187aa00047ae40498b0a059412f87b90fc20a72023c047009202f6009811f019641946f490a91a463d42024c047023e004c05e8f511e823db46b58049008e032c009811f1e823db414685c309b6009c77f8f6505ca3dac308853b13da108c234842719ee3d8c09a8f6900ee169a05ec013008e047c7a08f6d0092047c7b680cb09b604ba026c04d016642a2058c587050211bc1288100807f003c29a8e55007e35a2057c3f508de1152026c37d02762d0c045817a808f011c05740378116002c19b837d050a001c2a98293016600dc02680bd0622082425a87fe80fb022c03e86b8815f08c47a1407d815e033c65f807c810b030c003808b18861c2c2378481065e0ae2024c3db1cad011e0248c5f1ef2080c1ef858718861c2c2558f43008e0e0404280b106061c241af408587be1c2c1c0828d06b23c0401585351eae379c174808480570f7c62184510e160094015816f031e055c12288150431011e1ef8c430e163d0c00c8eb307be1c2c1b08f0107f235b200cc16500320c9426780468407004c7b0417b8ada05ea0f7c40d0f290126024801303de0a147b041ef818602cc0f783df01161ec42c38c4302ba03648cd41ef9bd20a3c7b24049802642440f7812f099e135c02483df0116161c1ad8379036504be84890a900920f7c2c3835b025e091c1d340499e820a347b280491bd107be6fb804104063e0a0e2c117007905f61b3805f0471050e1dd8320810f032c26d872309ea276c1f281ef0a520b6c043404f8afa1a042d7403f9bce00fc027410586d20712017c9b10b02048430d40138026032c7b980130646004c08280b3005e048c2e28f772156092422e8a3f21063dbc2e281ff1eea0d1c8b841238b922b4a082c01301963dcc0098c5f005e03247a18f79020a05f414680052156036c02d8e59002201046f5814301623dbc64b825d075e0f24091910e82fb35b47a190ab080e420a017c02f1ea5050e0588005035e0c2c28440ad861602b2082c0c91ef23d0c7bb828d215603de22e817c8027041416a801318be03dc3138e5e81ef00bc009810518be3d6407b86110fde01042198df11ae2136c1b3853b13da108c228846905a6109c1d383c913f103de7ac8f87002210cc6b8802706ce130c78140f586ce052482f834d184631c2041c5810921009e00381430591007e23e825f074a009c07a4019a27e0b1c00740138026007c082802f003203dc1418082814f16bc1d3408389b60b541068083079e010c0f080a7065a14ec2288883069e0a1c3e7813f0e7e4602053cf4f014e040c1668f8e81070b5426d85c51cca0cb430889ed0a76108c0b0845108b2140c2788873147e32b40418e5a841b0b5426d8f091df63934196828d05d614ea07bc019003e041410685c509b6468c198842708a203dc4418287072a2eea07bc0f71a81083600c8105003e004c26d82d504fa0cb4308853b08461144106432d876a0cb42db845d07da394a1dacf070b6e393200cc01f020a0a0c00c4399a34621a4198428389b60cc422891a3041b109c2e2816d029241c482f832b069e02ae1d780aa822311741f640198026007c2e28105005e0064832811104823792088c3b509b6044410686110a76108c2288469084e0a0c22781dd09fe1f4c60983a68507136c1c68398841b060c2e2828282230d1432284030ae2182c39184f507920ebc0888ea91e0a1394218820d0655100e26d8423084a12a42478529088d0ed626d82d51e123d3c6fb8041014e3e3c3088423084e1b2c7c140a7a2f61e94601824908ba0a1c8bc80e88033041426d82d50026007c2e2827d0032359c77d83670986029c7a64019820a004c00f802f003104d626d8183028a0e3433e80810366269c1d34019851a1714003813500310e6604083a7175a0772141c2831be9006626d800f0732184429d89ed0846114425482d300310e666ba8ebd06ce31c405f842723263e2a09ac3450c8a136c00781350c16) (q (ReplayFast.packedGroup 6 0x1604003845d0f520f2461f80b7048a1f8c0fe8199051615c40ce81ad075a0ea40c3817f1a0a019c034822b05220b0a05bc0e7040e369a057cf191d5a321c6418f331e5e35840bb8149039609bc1b387330f16417c0c4819f069a21f4638845308ae0f2c21680d3178a006a056c007002634d4031858101de003c39281af22de470c0f2802f048a093414b8c8901be02b405b80af1dd102de057902d206e165c7f040af8292417c22e8be105fe0ac2056c3771bb902a613585b2805b001c00980a91dca34d401640a9a122018c2c0801301de02a47718dcd1dd23bac756804108ba0ab437540a98b8a001c009802da152018c8488581061a05dc0a6875d0f161c7c0c48185221208ac0ce91b9032e091412a824d03be078c0bf841b005a296c71c8d3b08ba039a031c25722de027a02bcff51da22cfc7f5401d803a015c7b38fa520363b6c59f901080af004c00e80499dca3ebc8148b3f2069007600e8056804327046be401d8002007483280630b8a00842c2804902921cbc03f82bd1f5635f46758f0e80ff18ac1378ee280c734d400e906500420004848805f82da41c401f80631f5a35f476185971982017c7d8406382da41c42c282bd1dc63bac6aa8a191982130402fc427015900fe7ed8ecd1fc62cfc7c94021803a4244832803f00c6029425e807f000217140a680210ada033c02f83651a4102968328007014a15b41d683ab00ce04f409c816701260a6c183830504c206c40c940a5a0ca001c53d85a503ca0a6c09e813f00ce024c1d34063807e00740008063007901fe7cf900504ee400a031c0010b02424483285c50043052482f80211f2635f47d98f0f00ab0d9c5f0403f803a42448328001000e0594163803f09ae0f0c02a8007058e135c1e1825b20ca059484880a5079200f412284bd00c6159c2b781911a360a1c24b829b055e1f9403f40638b8a05243c7881120be018c7d58f931f5a35f47d9836508322b72052d091000e0b1c26b83c3048a12f40b290651392076402c8137050e00f403fc5c501ae03cc0d08da51dd202fc81b4055848a0b1c26b8001014a050c0d980a90792015401e8581000217140a4905f015e035c0798d290e8601fa057c57501c1015658880548153272402e83a8814b160426b856907461e544e481e3031602d430185b30b6212dc1814071911205fa02bc03d00010076000801d007b3e7c8028ed5167e3ff2016c9a31bb9008e73682dc80430af40318ee904923ab200ec021004600b400e90a90002171401e80570b0a040202bc3c9000217140a4814d02ee417c897878b017202940e58189045a3474774403d90f60eb41d480a909ae0ebc6108557090602dc20280991a0e015c2c28b37023a00f40c5866f0cd2181c66b40578002171408080b900e203ec2b380570396068c1e9401d835e45bc017872503ca42a464480a9012602bc00e84cf060a02041848260815321ec4c3402f8aae0e4405b8c2d007900b60118021000e003c027802f000e003c02785c5005a0ea405483c90b8a001c0078001017203040a481770396159c82f878b030a062443e84e906c2110c19d402d8b8a0ebc01680a98b0a02a2016c5c5000202e40bb81cb0f16068c0169027167e3eaa060c5a514f60794049801c805f15dc2c080c1005d013e02783e1010211545cc404f82ba11541d44023804200042b685bb004642a40278101829a05dc080912f0f1609140528199057a067416e4101829a44bc03180a59f563e4c7d6818d1bf9018e15e80a51dd5013e85485690ada0004392916f03ca0914080826100c616ec06b804f1f6203cc1b58fad1bfa1b041f94063835e07a41c88062820345bc0d78725082e09e41c891488047008c2dd856d015103fe1b489c0815300040bb878b005a0af47d6828f1bf900b631582dc8047001c00785710ad216ec2b680210002008c8b4830b018200b41f083a3103a020424480af04ce19bc0498245235606a40bf8153027a0a1c0278fb11bfa1de4761404f8b7602a2016c56d0ad203040ae86f3005a0e9c267804e8183155c340838b1009013e52081b304ce0e1c0e8402d8ad20cbc02784548047001c00785690b7615b40108001153600b40ae810103ca02e40e581770f16008c0c283a7033a133c0cc826104f20c641ae85b4817340bc7978fad022240b2016c56d074602bc0b380930d61008e2b4856d00020cbc22a8b6702422b840ce82ed03b6061a010c001000e05940578021004605c485481f7048a094412d80b9005901c67d58c971f2500b685484cf09ae05942e28071079202040a48117005a417c07f84510b7e16e41a480c10c7a125c54b81368183035c05483651f5502e62678725035e01c40408a1707260712038c9c923620ea2011c0010042059405784cf09ae001c00780490786094412d810500e200741e483d9060e030404a81df0322062c01185c502921e3c2f885f303e61682054c0b902820a341cd4023936215dc1c585b3063202a430d402182ca02bc26784d7000e15b42dd856907461f843ca89c903ca078c4208105215202dc01180210c0606cc2d98171033203fc01684a9095a0524122845106e6214406b80f3175e40b4714904f2049041602481ef0aae01c2080ca9d013503ee64b814d08363882079cfb51dd607fc81c40d79d9a3e4c0ff8fde819f3f847f18f190222) (ReplayFast.packedGroup 6 0x45fc00c4055820e075c4fd401980320ccc00a40538396178200cc0191f5e3d0c00a85c500a63ec40bb878b2089014e8b98fab1f5a072c11d40198032080c02f80b3002a048c029807f00aa08b403e8711205217141784055a2aa38c421585c505c5014e00a917300a601fc037819d00aa4554718909f0b8a056422e8591038101562e4806700aa043c3e584b915f901fe8a8807d205901be037826f20e501be03e8a1104921c42029c5c90c12207c00282fb179a019c02991551c6245442a9836102b100fe2e282708043004c7a04019840600647cf8faf0b8a3eb40e5806f1f5617dc01090a920ca3e4c01f8dfc80433eac6be8369004101be7d6801522e63ec40e583390f16062488484c08033080c00c805f9ffa01f476a403d845a0af40dc81fa8033080c00c8015007a16042e4805520ca017c0338ee31b9a0fec7704067845a01f481482151c45017e7ed807d1d99015602a81cb1fb640a46cf8315215900f600c801500be00f402a807f2222072c11683af1fb6367c0af901e80bf0054003805f22d245cc05f830b02fe019c832916f0826091452b84c113c9019e007814f09be08f409e405f802a019c01e8007002a003c02f824f03c61692033c015017e017c01ed0650079017e0038015001e137c0329111049e019c01280930271006600a90a9061a006402ac07f045a0624844816d0b8a013603e9028803317242c08577219e0062024c5c51cf100fe1b287fa807b470c2e484df02d6103c01e816710ce06ac307823d01621aea01ec16b081e059454e401b802600047b34019a1524244207801a802b00640648019007a01240268015007d01367a18c311ea501260248d35040600f400c80c3009a0154037804101163e7c7c98faf1bfa024481f803d02ee1e2c39985851d8606140ce819904a60db402f8d7d19d63eaa048cfb302ea0534371845d0b361f4c3298a3f15020914857916f1af9022e00c803d040634d4026805500de0a340458585008e0af4839408b811645540488fdc81170a3404580f71fc24544048c22d0375022e172900280ab030c02a404d840600647da8fe3067e455a01ec019009a012401e406f9a6a0042024c0c9003100f61018019018601bc69a803d011601242c2809120fa3eb4020917b044e1e240ef8a5d05d90246146804707ae388a024c03d009234d405c8773011a106c83e408d851a011a045ceeb1f6a38ac209822d010b01040fd404d8b0e0dc41ef9137009a1c2c06c84ab01f101d60e582890671011e0e583390e3e06fc0ef804680df02cc3b4909d09620efc002841f010a46a4225807500de154426782050606075404785a2810b107c0598769213a12c422282a9010204c4192407da23e0ce2039c28d0b8e00e2030c2bd1ba10166115819d1415013e146804e805705dc31a856f0b8e02b200dc02b02ca006a023c16d222a0502015c19b0d620b8400d40258336219c14b83128037026c04a89bf032d006600d80470036161c00380591d663bac76183df226e0064385845b01161c247568025005601fa02cc05900923dca02cc0010036001c2c383df226e0064385845b08da022c030870906c200fc01280590602133c30f86a307020c9404c800f024e078c03981c703aa0c140d8818f048a295c010cfad00423eaa02cc361074e0ebc1698405078e1eec20981d7036608ac28380d08073010401c402587be1c2c2c3913709560dfc0488303001d00662c3913707be1c2c255800706be30fc012801900fa1ac42458059011a135c09c401987be1c2c2c39137010a006203cc233042901a62c282bc80c7066c0cc81df033a088202acf351e1e3ab41468384809f01040e1403983920ff200ec5c71f89006e00e80550036080c031804f1e4a3ffc8af80ef200a3f2c8018ffb1daa1b8c105817502da1ccc0d28329185240041ab8039042a08ac07540638036080c00e804f1ffe015405f805d0b02457c7928fcb1daa4004105843104661d5431a8d6f06ad01762c080ef187201a4125404f8036424470b804105f23ff200dc01b003a0154077804f1a6a01748108fdd20660a64798405d9a6a004c077805d20ca01e403140ad8082065203cc0ad00f211748168e2905ea3f82056c2411c4101e651f8fdb051e3822031cf2f1e32377417a8f2c80bb004c0318007001e03bc69a801300fe05d40a681770eb21f4c398878b015a117403c87a9048a0f2461f80af0ada15bc1d683a9045201740998096815f07f40cc828b033a02f48308b01204501a612a824d00d1013e8488d35009e0904712404f803a03bc00d8d35212242a4009805500c602bc2b6856f009e155c03f8175029a1d643e98731015a1ea403c83c9048a0eb4114885702663172057c01d00aa004c00d90a900c603bc69a807f02ea05340bb87590e621e2c0568079048a06640ce830d030902b68128ceb1b4901e622e80b680c73cbc79680ff1ac10156077800704ae059407e809e805b11743288be0803700740778063005a34d400d8fdd20663cc422e80ad0b3e41941b38da08037004c056807901de018c69a804520ca02bc0a4801b20be3ba46aa80551d9902fe2c082de80d30a5c06f401ba0ca011469a80ef00f205dc0a4816d0e661d743c5905f20e201a48168d111a1a36947f0826f020e34a46608367033e006c1e683cb085210b45e24069a0ca)))) (q (q (ReplayFast.packedGroup 6 0xb5402181d322f6040c3e4878900ae00cc6ac8a751b5101be33e860b0c721ba48e0406183a61cb40bb40538b82014a023c001001a011c02fc1d31a6a05da023c04322f61e240ee8da1205245cc5429020801b000400680471102017c030822f00de01f4019887f0f9101864408d4d1d4e39fc01985c71b0d017e021805f0086018444081d300f61f24019406191023fdc0308fec80bf060c8bd839c80670d9c26d80cb19820c9c21383af0065011e0068001008e017c04781251d3101be741914d1cf5017e88883af1d2a08bc73b8d4706ce21fc3e48326809f05f474c4047800206dc0218047000245ec3d29039051a085c08684c0808f00040db9111075e00340008043008e3fb45e98daa808f3264000400d801a2204014805f18de202c03780471d46013c6de4047a29a3704020804680df3a8450c8ea680bf0034440802900de010c023811b00bd01be440807e801b0214000806f011631bc047822f054e07e40488a191b7a003474d40919d3a00346e0408f9d423a9c4058a18811744441df855f011608bc0fd818903720a92045cea1067a36fa042c00100de010c0428d35011608bc1538047205e407c027800d1c45022e000806f00fe02160219111075e0efc20982bf2056389c2e085ed0e6a05b203fc043025a1e9403f9043051a0434779407f808604b43c485c1039629d41fe81fb051a200a037c06f00f6353403ecd4b229a353a03dc04322f61e243d2807b045e42040c4828d039636b203dcdaf1b5601862e3806080df44441df806f1a9a157c69c822f010901be88883bf0086368c20982be80d316ec2b880f4809f013c0e4909880cf15b405d4029877e136c0a280cb0052028c0b9883c801b00341aa8577062242741c383c521e10186146829e806b0fac6da400180c2000401a8f4880c301840008e691f46072c1008fa480c3000408f8e6b1f5e0784105871f05f90146021812d05460532023c22f0555000600080471cae3a1c03e8e40808f00040218cbb00210006000811f1d26171472c8587057a390a000c0470086000418e4047808604b42c382d103ba1bc4778403d8002397a018c0b3054100962c08024803b00540028047002a032c01e8013000a0054030805122d2136c01881570c22108c213853b08d211444f6801d00ce01040378dc700d23802037c4db0a7611a40188611084627b403f82d3089e0e9c0a8808f027a0e2414d40699bf238140348c7b1c0501a626d838d026a02046ff83a7075e11c2033c45100ce3e5c3e680ab21dd019e2288585039628ac12280e880a301443088f151e223c2c26d8423084e019c897821280cf0cac66083b11abe41946eb4061800e005400284db0c2227b429d842300f60f8c1ec83a6808f161401b403d807a00142c28037002900f600a80cb008e00f48328013000a1cb42c2808d07ae0182028c01f149d011e0028013007a41942c2804720ca017c020807d1ba9011e09687890f321d3c02f403d80a2004c00280150e5a00f4023808d0c2201a476780f51aad011e146872d002600142c2909107ae011c030403d8e5a004c002801500ce00f40378ff0807b072c01e801480ff136c1c681ed13da020416983a6807b161401e806f8b0a184407a82bd1ab900f601e8ed280cf1cb406d8013000a161400a909103ae09ec02f81cb0022010469e8dd50216041c116812913f5017e77a82691c6d01460098005002a001c00f8f3d0b0a1844028804100be019c0468d6301ea3c72033cf3d0c22359407a8f2280bf42446f18de1167e370a028c179025a41e40288219051a0892028c6f11e7500b608f8ede804b182c5a5402180263d9a00ec5c500390016002861d002a047c01086150b92136416a8317075a276c063802c8043005406580150e5a00940a6814900421f4c4288fc11f7e3eec371811f1f46009c26d814503063c4422e8be10f524134842836107923edc33880a68043005408f802500421cb40bb878b039609bc0c4819d0456005430e811f004e136c0c18197033207940f1826100620c1413c816901261b6c0ea899b10d21882012c015023e0094117872d030602ea012c72d00263d9c7b68f651ed61b8c14686c1039e069434e4005800a0092016c3e100a2153c0a34025802a032c00a811f004a0b54396802d203a404c0468fa6805b005416a811f004a00b47e48fbd1f863f1c137819d004e060c789819908ba0ab2016c01505aa1cb40169043207a410414680f7004e3ce2016c01505aa01f40468ef8804b004c7b44005800a220400a4005800a060c00a4005804a001400a80cb002a182c18f8015023e009c26d80a50805009600a80cb002a02fc305811f004e136c0129193084a079421d803102d2123a002c05f002a060c00a860b005a001403380cb002a047c832806d804e100a033c015005a001439681770f1601b47cb8d79150a3e52002c60b088215e42b98067000a2e3c1d080dd0231019e2bc84410c1610d48c783a1224e0cec8e082bb09560c143458372805b0054033802d0e5a3fe47cd808d1fdd00b600a80cb002a019c2ba811f00da3e747c88f971f3208e40e7826f0fa6166c0ce8199048a009c0168f0a80db1cb415e8ecf011a3b4a033c60b0aea15cc2208121213a03b4160808100ce0e9c03681190a5a1152033c3a10296134202fc0150033047c00d4015802a) (ReplayFast.packedGroup 6 0x18c1228199033a01f403381870f121e1c3a9907921020a34440811f1b3603546478ede80fb047c0c3878720f24204143828d07d2387a031c11f00c6019c4f88a1e80c72c1c3d38035041e0014004811f00c636244068d9680c7287c0e58b070f421d5c308807d0422018c073407d823e3b6201ac001041e00d40024009841e003408f800911023cac7938b3f1d55011e12a8046809701f423a804a811715242ab802680eb102c301406388a2109c03a403d80c600f2036c06300d9009e03180268113018c3fa406f80c601ba02ec06300b9021e03181b480b7018c02d408580c60dba03fc06310d901f603189ec80f7018c8de407980c6307a03ac063084101ae031842480d3018c305843b0c7e12b4210404d8dc60132015c5690055019e031906480cb018c8484007800e018e065800a80c3434402140499e1e047c786403b8e3e012201cc03b0071017e01d823e80b700ec07a4059807618d202bc03b19a5014601d8a2a809f00ec0b1404d80761a72024c03b02ed011e0648228808700ec0b6403f962624dc344403d84e6467201dc03b0b8217143968049006e40ec1ba84f7179d00ee65d811f009100de2c08036806b032c30882c109b6108c21c815480670e3426d803303da1022019c4db019607b41a1403191023ea2015c56d16f100a68d18a6b0045009e08f91c48047047c1cc401f8186027a00ec0c7003d005e36b8400802b047c8e540118186009a006c01d0005001600280028017005400140099e02047c77f40038002002c01e40018002000c224800100060034004821b0c32033408f83b909b6060c1f885bb0662468c2488427095206d420191cb20ca0e9c0fa83af00d60044195912f085e3a2411c8e8c80233a047418e4f1cfa39ec71f8d450dc6072c20e40098002000c08a8008801b0004001831b0006000410d8017001a03340778f3d00861864066811f09b60cc41cc84510f1a04fc14388830021005e000800301b6005c02180db0002000c08f802b0086036c00680010006033408f84db0662468c1cc91cb074e11443c681f1027e0a1c44180751fd5005e0668ce305aa161426d838f13da00cc0b08115234d0036000800300520034066811f22be060c24880231e51003601880db0052003418f8003023e00048af818309b6468c21380332396405402183a70396005a019c331234612a41c780cd19c6096413a8631089d00c600680010006191406d811f008600ae26d91a3239609941d340298002086c0014017875e15ea006c00d0002000c066811f00523f4478b849104ae005a014c003023e000408a80291e520cd46ed402986360002006c0010006086c00680db00060004066818309b6468c0148ce31892096413a827f0c62090a014c4db2346047c7ea91cb03e20e9a006c0010006191406d80cd023e136c1cc91cb074e1e3416d813f1f9e0a1c02180748007000406480290002000c0778e968007000406480291d2600c47428001001a171418f80331ca2095c0018e99005636e4832804f0ada15c43f14033805200c47428e93000200342e2845d06663a642618207147e0d9c1228e8f22de351a018c029001a00040188e9701de04ac74840318052000474983331d3203940ce826f1d2100a60068003008634d489240178ade005a011c0430402016c0e582871e4e095c114856f00c500461368f36801b00340008e7706660f9c7f1400d8052004401880331a8e3a4c74c8d351d2203fc7478023001a3a5a011c5770b023a44105826f0f1606740118e5108ba130c8b581bc8067004402f80318b92000430b89b100623a4c748807b1a8d00c602480e2805327dc000402380020314848855f030a01640c4401180163a140058e770016000c0088041050a36e2008cc6f0021003600082590c264724185866d01e2079c17382d9001a411a00bc39f04510036162822280170184001c3330003000400980030046005c006800b1ce611640c180348047002c0c1800b001a1164001801718de0af400580570051005e440800b800639ac001807f0006003400083450b92019488884df13b60f94298800b0166030c5698e931c86394401f8e96801741940f540038046002c0008003001a32647cb8fbb008645ec3cc81d30faa0f3c3b68b170696005c7db8361076e4192011c0430002002c17c80228053422c6e8818306ed008e8bd87a50f120774778822d030633c2005c00b0046038a005c0e30b8a013484540038006002c73582630019008e2e08fac80170144001c00d04c6003400580031d26390c1168e91000e16f41478db900ce00c2001c00d000641941fb80308007010c00683370016001c000917b000606043c487d50e7a008c209819d031200a411683cf22a900a6005887d06c22d1c01d809d0112077c0cb81930ace30b425a8340801b000400680471a860d1473780690196136c0148bd11cce00cc04387c10ae2417c5ca84248053042c0148e711c7a01e46da4069801a39ac023c00d0002010c15187ee801b003403e80470002182c06582d5028a060c0858573010a16ec065817700d21e2c3d3821d1c7d02166a7828d0b8e05dc3d3810d1a7d01f6023800d0002351c03e807f9d323a4459f8e4280fb45cc7498e9100f703fc7474057811a392a027cd47009e39da023c00d008e0004085860b0196136c21284510196)) (q (ReplayFast.packedGroup 5 0x1600484490c3209340008013007e0d8c0028015033a06bc00080090b12010c137908910f24184776805b1aad00560048003017e112404185690c320024089808b005e1342008c255049a00242248003017e05fc0008013010618641158237007e0d8c014808b0c0601840ce801509da0e4c013852100f10016224824d007e002400180bf0106160400e81af0041000600880090b02113400280090036112400c80010092047c018830b00463e4200dc6110b02012c33e8667000645a401b86f2802300242c0811f0036112400c8253000201240118f91006215d433e8037011201bc001847508d210fc0088411081100c608f8fa71f463d040e58031008a01dc760818908621a9c0424031823e3e8c2c08dfb00b20ec44168053006e1b047d440238892006400080490c22047c08580ed00ca008c6bd812900ee3b044f88054803700140048581023e093400180bf0036019c39281af13e2077c016803f003a069c01d8056805f180c05084ec805b00240d780ed00ce095412680bf02fe020c2ba8235002e00bc03484370365006e0048003017e020c02e8003059e093401f8009000602fc04186190036022c00ac009023e180c00a84ec8037047c004824d000602fc12a861902fe067452d822b00c2006a010c03f0c32002400e818b0042022c4024021823e02841cb83ff0211007605480750b690056050839680231d142d7400980120d8c016811f002200547d14011823e00b40088fa5008642240108a751db5004608f802d0012042c0088fa12016000400c804f201a42ec00e8375201d00460088015800200640024011823e042c7d385f700ca27c402f8030801300b408f80110012011400a8fa31f223e947d08f4113aa021200ac0030c320054004c003002200b408f80331f463e446fd8fa500123e82008c011000500b6001802d059e0032016c00d005a00ce2248619023e01b2016c61900290076360828d009900560038449023e136c00e8c6d00d6005425482cb010d008e03d90c4803f1e340998022803b00746688257003e059401e807f00e1007614a804680330074527401180220006000820f001900060008018801307341f7400180020a34004822d110200b2000c039001208b408f8dcb0012083c0028001023e00cc32a4009910200d410780050c22047c0048cbd00e6216c06a90170f120ec4897832b09b6109c63640099102002410780050002047c020828d0066387a020c0090002083c002811f02b600cc4f84009806a083c0028585023e002402081c9197a01cc0288287048a287c1f4901c8013047c0048881203a28648094009806a083c00285850012) (q (ReplayFast.packedGroup 1 0x2001c001001a002408f8083089209541268003017e05fc0088ba1003e00140858575004a00b400b8069000e02040078097013602d40c583970055) (ReplayFast.packedGroup 0 0xb0012000c0008bbb1992160420a4001801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35874 : (runProg 6 (evenMask 217) (s35874,get4 s35874 0) p35874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h41 h50 h51 h57 h67 h74 h77 h82 h83 h85 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s35874 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R Z7779 u41 41),(R u1 Z14 1)⟩,⟨(R u96 Z1236 96),Z4957,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z6038,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z6987 u118 118),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z310,Z3881,Z310,Z310⟩,⟨(R u96 Z1456 96),Z5309,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,Z6254,Z2233,Z2233⟩,⟨Z3086,Z7135,Z3086,Z3086⟩⟩,⟨⟨(R Z562 u67 67),Z4331,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1646 96),Z5507,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R Z6632 u41 41),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7313 u41 41) u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z894,Z4723,Z894,Z894⟩,⟨Z1851,Z5778,Z1851,Z1851⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6834 u118 118),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3488,(R (R Z7559 u82 82) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z178,Z3794,(R (R Z7819 u41 41) u119 119),Z178⟩,⟨(R Z1301 u81 81),Z5035,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R Z2133 u97 97),Z6090,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2959,(R Z7016 u41 41),Z2959,Z2959⟩⟩,⟨⟨Z356,Z4023,Z356,Z356⟩,⟨(R u32 Z1522 32),Z5414,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),(R (R Z6376 u41 41) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3131 u57 57),(R Z7164 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4399,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1723,Z5576,Z1723,Z1723⟩,⟨(R u112 Z2428 112),Z6672,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3331,Z7360,Z3331,Z3331⟩⟩,⟨⟨Z1005,Z4767,Z1005,Z1005⟩,⟨(R u101 Z1905 101),Z5833,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2668,(R (R Z6865 u41 41) u119 119),Z2668,Z2668⟩,⟨Z3555,Z7699,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3830,(R Z7846 u118 118),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1358 u74 74) u82 82),Z5105,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2170,(R Z6150 u118 118),Z2170,Z2170⟩,⟨Z2997,(R Z7044 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z405,Z4107,Z405,Z405⟩,⟨(R u96 Z1561 96),Z5439,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2318 u13 13) u41 41),(R Z6520 u119 119),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3163,(R Z7239 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z671,Z4511,Z671,Z671⟩,⟨(R Z1762 u97 97),Z5648,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2465 48),(R Z6734 u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3388,(R Z7513 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4810,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 Z1959 101),Z5871,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6900,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3633,(R Z7726 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z288,Z3861,Z288,Z288⟩,⟨Z1409,Z5211,Z1409,Z1409⟩,⟨(R Z2211 u41 41),(R Z6198 u74 74),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3042,(R Z7092 u82 82),Z3042,Z3042⟩⟩,⟨⟨Z522,Z4239,Z522,Z522⟩,⟨(R u96 Z1604 96),Z5476,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,Z6566,Z2348,Z2348⟩,⟨Z3211,(R (R Z7272 u41 41) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R Z748 u13 13),Z4619,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1818,Z5706,Z1818,Z1818⟩,⟨(R u112 Z2487 112),(R Z6772 u41 41),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3434,(R (R Z7532 u41 41) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1164 21),Z4875,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2018 101),Z5990,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R Z2759 u50 50),(R Z6927 u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3660,(R Z7752 u41 41),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7783 u119 119),(R u65 Z62 65)⟩,⟨(R u96 Z1244 96),Z4969,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6058,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),(R Z6994 u41 41),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3885,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u21 Z1475 21),Z5330,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2237,(R Z6268 u41 41),Z2237,Z2237⟩,⟨Z3101,(R Z7141 u119 119),Z3101,Z3101⟩⟩,⟨⟨Z568,Z4347,Z568,Z568⟩,⟨(R u96 Z1650 96),Z5526,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R Z6642 u41 41),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,(R Z7319 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4736,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1857,Z5807,Z1857,Z1857⟩,⟨Z2628,Z6839,Z2628,Z2628⟩,⟨Z3495,(R (R Z7563 u82 82) u119 119),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z182,Z3814,(R (R (R Z7823 u41 41) u118 118) u119 119),Z182⟩,⟨(R Z1306 u81 81),Z5055,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2151,(R Z6102 u74 74),Z2151,Z2151⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7020 u41 41),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z366,Z4039,Z366,Z366⟩,⟨(R u32 Z1533 32),Z5422,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),(R (R Z6388 u82 82) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3137,(R (R Z7174 u74 74) u82 82),Z3137,Z3137⟩⟩,⟨⟨(R u77 Z650 77),Z4415,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5585,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2432 112),(R Z6688 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3339,(R Z7366 u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u83 Z1022 83),Z4778,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),Z5849,(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨Z2672,(R (R Z6874 u118 118) u119 119),Z2672,Z2672⟩,⟨Z3572,Z7704,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z255,Z3847,Z255,Z255⟩,⟨Z1376,Z5120,Z1376,Z1376⟩,⟨(R Z2184 u74 74),Z6158,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3006,(R Z7050 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4131,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u32 Z1575 32),Z5453,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,Z6534,Z2327,Z2327⟩,⟨Z3177,(R Z7247 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R Z694 u13 13),Z4539,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R Z1787 u3 3),Z5657,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2474 112),Z6742,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,(R (R Z7518 u82 82) u119 119),Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1101 21),Z4817,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1977,Z5930,Z1977,Z1977⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z6907 u74 74),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3641,Z7731,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z292,Z3865,Z292,Z292⟩,⟨(R u32 Z1425 32),Z5221,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,(R (R Z6208 u41 41) u74 74),Z2218,Z2218⟩,⟨Z3048,Z7119,Z3048,Z3048⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4259,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),Z5484,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),(R Z6575 u41 41),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3235,(R (R Z7276 u41 41) u74 74),Z3235,Z3235⟩⟩,⟨⟨(R u77 Z765 77),Z4647,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1828,Z5726,Z1828,Z1828⟩,⟨(R u113 Z2507 113),(R Z6796 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,(R Z7536 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u32 Z1203 32),Z4906,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),(R Z6002 u41 41),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2797,(R Z6950 u82 82),Z2797,Z2797⟩,⟨Z3683,Z7758,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3764,(R (R Z7787 u118 118) u119 119),Z141⟩,⟨Z1255,Z4992,Z1255,Z1255⟩,⟨Z2110,(R Z6074 u41 41),Z2110,Z2110⟩,⟨(R u113 Z2933 113),Z6998,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z336,Z3987,Z336,Z336⟩,⟨(R u77 Z1498 77),Z5342,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2241,(R Z6280 u119 119),Z2241,Z2241⟩,⟨Z3108,(R (R Z7153 u41 41) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z588,Z4363,Z588,Z588⟩,⟨(R u96 Z1654 96),Z5541,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z6647 u41 41),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3321,(R Z7348 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u83 Z980 83),Z4742,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1863,Z5815,Z1863,Z1863⟩,⟨Z2648,(R Z6849 u41 41),Z2648,Z2648⟩,⟨Z3517,Z7688,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z186,Z3820,(R (R Z7827 u41 41) u119 119),Z186⟩,⟨Z1317,Z5064,Z1317,Z1317⟩,⟨Z2156,(R Z6116 u82 82),Z2156,Z2156⟩,⟨Z2988,Z7024,Z2988,Z2988⟩⟩,⟨⟨Z380,Z4055,Z380,Z380⟩,⟨(R u96 Z1547 96),Z5431,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),(R Z6400 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,(R (R Z7206 u74 74) u82 82),Z3147,Z3147⟩⟩,⟨⟨(R u77 Z657 77),Z4439,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1753,Z5601,Z1753,Z1753⟩,⟨(R u112 Z2436 112),(R Z6700 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3357,(R (R Z7379 u41 41) u119 119),Z3357,Z3357⟩⟩,⟨⟨(R Z1041 u82 82),Z4799,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1943,Z5858,Z1943,Z1943⟩,⟨Z2676,(R Z6884 u74 74),Z2676,Z2676⟩,⟨Z3614,(R Z7715 u41 41),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z267,Z3852,Z267,Z267⟩,⟨(R u83 Z1394 83),Z5150,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2189,Z6166,Z2189,Z2189⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7061 u41 41),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4163,Z472,Z472⟩,⟨(R u32 Z1579 32),Z5462,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u101 Z2332 101),Z6546,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3190,(R (R Z7253 u74 74) u119 119),Z3190,Z3190⟩⟩,⟨⟨(R u77 Z706 77),Z4579,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1796,Z5679,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R (R Z6750 u74 74) u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3417,(R Z7522 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z1121,Z4839,Z1121,Z1121⟩,⟨(R Z1998 u37 37),Z5956,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2744,(R (R Z6912 u74 74) u118 118),Z2744,Z2744⟩,⟨Z3647,(R Z7737 u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3870,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1432 32),Z5248,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,(R (R Z6220 u74 74) u119 119),Z2225,Z2225⟩,⟨Z3052,Z7125,Z3052,Z3052⟩⟩,⟨⟨Z544,Z4279,Z544,Z544⟩,⟨(R u32 Z1632 32),Z5492,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),(R Z6584 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3260,(R (R (R Z7283 u74 74) u118 118) u119 119),Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4687,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1841,Z5731,Z1841,Z1841⟩,⟨(R u113 Z2515 113),(R (R Z6802 u82 82) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,(R (R (R Z7547 u41 41) u82 82) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1215 32),Z4924,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R Z6010 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2810 u51 51),(R (R Z6955 u82 82) u119 119),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3710,(R Z7762 u118 118),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3771,(R Z7791 u119 119),Z161⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5012,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2119,(R Z6082 u118 118),Z2119,Z2119⟩,⟨(R u113 Z2939 113),Z7003,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4007,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u77 Z1511 77),Z5389,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2248 48),Z6292,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R Z7157 u41 41),Z3121,Z3121⟩⟩,⟨⟨(R Z612 u74 74),Z4383,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1658 96),Z5562,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R Z6656 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3325,(R Z7355 u41 41),Z3325,Z3325⟩⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z4754,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨Z1869,Z5826,Z1869,Z1869⟩,⟨Z2659,Z6853,Z2659,Z2659⟩,⟨Z3524,(R Z7693 u119 119),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3825,(R Z7831 u41 41),(R Z190 u67 67)⟩,⟨(R (R Z1354 u74 74) u82 82),Z5089,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2164,Z6132,Z2164,Z2164⟩,⟨Z2993,Z7034,Z2993,Z2993⟩⟩,⟨⟨Z400,Z4091,Z400,Z400⟩,⟨(R u96 Z1557 96),Z5435,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),(R Z6506 u41 41),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3155,(R (R (R Z7211 u74 74) u82 82) u119 119),Z3155,Z3155⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4463,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1757,Z5618,Z1757,Z1757⟩,⟨(R u48 Z2458 48),Z6713,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3378,(R Z7389 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u21 Z1052 21),Z4805,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u101 Z1951 101),Z5864,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2680,(R Z6894 u41 41),Z2680,Z2680⟩,⟨Z3618,Z7720,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z284,Z3856,Z284,Z284⟩,⟨(R u83 Z1401 83),Z5189,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2207,(R (R Z6178 u74 74) u82 82),Z2207,Z2207⟩,⟨Z3031,(R (R Z7088 u41 41) u82 82),Z3031,Z3031⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4195,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),Z5469,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u101 Z2338 101),(R Z6556 u119 119),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R Z3205 u118 118),(R (R Z7260 u74 74) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z742,Z4603,Z742,Z742⟩,⟨(R (R Z1813 u67 67) u97 97),Z5692,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z6760 u74 74) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3427,(R (R Z7527 u82 82) u119 119),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4862,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z2007 101),(R Z5964 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2754,Z6922,Z2754,Z2754⟩,⟨Z3653,(R Z7748 u41 41),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R u96 Z1446 96),Z5277,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R Z6232 u74 74),Z2229,Z2229⟩,⟨Z3077,Z7131,Z3077,Z3077⟩⟩,⟨⟨Z551,Z4311,Z551,Z551⟩,⟨(R u32 Z1642 32),Z5502,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6596,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7291 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4707,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,Z5751,Z1846,Z1846⟩,⟨(R u113 Z2556 113),Z6829,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R (R Z7551 u41 41) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u32 Z1221 32),Z4942,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z6026,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2846,Z6982,Z2846,Z2846⟩,⟨Z3733,Z7768,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3756,(R Z7780 u41 41),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1238 96),Z4959,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z6040,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6989,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z314,Z3882,Z314,Z314⟩,⟨(R u96 Z1457 96),Z5311,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2234,(R Z6265 u41 41),Z2234,Z2234⟩,⟨Z3087,Z7136,Z3087,Z3087⟩⟩,⟨⟨(R Z564 u67 67),Z4335,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1647 96),Z5508,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R (R Z6634 u41 41) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7316 u82 82) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4727,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1852,Z5785,Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R Z6835 u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3489,(R (R Z7560 u82 82) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z179,Z3799,(R Z7820 u41 41),Z179⟩,⟨(R Z1302 u81 81),Z5043,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2134 u97 97),Z6092,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2962,(R (R Z7017 u41 41) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z357,Z4027,Z357,Z357⟩,⟨(R u32 Z1523 32),Z5416,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),(R Z6380 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3132,(R Z7166 u118 118),Z3132,Z3132⟩⟩,⟨⟨(R u77 Z645 77),Z4403,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R Z1733 u50 50),Z5580,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2429 112),(R (R Z6676 u118 118) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3333,Z7361,Z3333,Z3333⟩⟩,⟨⟨(R Z1014 u19 19),Z4769,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u101 Z1911 101),Z5834,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2669,(R Z6866 u41 41),Z2669,Z2669⟩,⟨Z3559,(R Z7700 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3831,(R Z7847 u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5106,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2176,(R Z6152 u118 118),Z2176,Z2176⟩,⟨Z2998,(R (R Z7046 u41 41) u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4111,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1570,Z5440,Z1570,Z1570⟩,⟨(R (R Z2319 u13 13) u37 37),Z6524,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3165,(R (R Z7241 u41 41) u74 74),Z3165,Z3165⟩⟩,⟨⟨Z689,Z4519,Z689,Z689⟩,⟨(R Z1763 u97 97),Z5649,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2471 48),Z6737,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3392,(R (R Z7515 u41 41) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4811,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1963,Z5872,Z1963,Z1963⟩,⟨(R u49 Z2692 49),(R Z6901 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3635,(R Z7727 u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z289,Z3862,Z289,Z289⟩,⟨(R u32 Z1414 32),Z5213,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2212 u41 41),(R Z6200 u74 74),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3044,(R Z7093 u82 82),Z3044,Z3044⟩⟩,⟨⟨Z531,Z4247,Z531,Z531⟩,⟨(R u96 Z1605 96),Z5479,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z6568,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3222,(R (R (R Z7273 u41 41) u74 74) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z749,Z4631,Z749,Z749⟩,⟨Z1819,Z5707,Z1819,Z1819⟩,⟨(R u49 Z2500 49),(R Z6774 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3436,(R Z7533 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u83 Z1180 83),Z4900,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2021,Z5992,Z2021,Z2021⟩,⟨Z2789,Z6931,Z2789,Z2789⟩,⟨Z3672,(R Z7753 u41 41),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3761,Z7784,(R u65 Z65 65)⟩,⟨(R u96 Z1245 96),Z4979,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6062,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),Z6995,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3886,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u21 Z1481 21),Z5334,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2238,Z6270,Z2238,Z2238⟩,⟨Z3103,Z7142,Z3103,Z3103⟩⟩,⟨⟨Z569,Z4351,Z569,Z569⟩,⟨(R u96 Z1651 96),Z5529,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,(R Z6644 u41 41),Z2401,Z2401⟩,⟨Z3318,Z7343,Z3318,Z3318⟩⟩,⟨⟨(R u83 Z967 83),Z4737,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1858,Z5809,Z1858,Z1858⟩,⟨Z2645,(R Z6841 u41 41),Z2645,Z2645⟩,⟨Z3496,(R Z7564 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z183,Z3816,(R (R Z7824 u41 41) u118 118),Z183⟩,⟨Z1307,Z5056,Z1307,Z1307⟩,⟨Z2152,(R Z6104 u74 74),Z2152,Z2152⟩,⟨Z2978,(R Z7021 u41 41),Z2978,Z2978⟩⟩,⟨⟨Z377,Z4043,Z377,Z377⟩,⟨(R u32 Z1534 32),Z5423,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),(R Z6392 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3139,(R Z7179 u74 74),Z3139,Z3139⟩⟩,⟨⟨(R u77 Z651 77),Z4419,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5586,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2433 112),(R Z6692 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3341,Z7369,Z3341,Z3341⟩⟩,⟨⟨(R u83 Z1023 83),Z4783,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),Z5851,(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨Z2673,(R Z6875 u118 118),Z2673,Z2673⟩,⟨Z3578,(R Z7712 u41 41),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z261,Z3848,Z261,Z261⟩,⟨(R Z1381 u19 19),Z5128,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R Z2185 u74 74),Z6160,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3009,(R Z7052 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4139,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1576 32),Z5454,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2328 77),Z6536,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3180,(R Z7248 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R Z695 u13 13),Z4547,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5662,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2475 112),(R Z6743 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,(R Z7519 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1102 21),Z4828,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1983,(R Z5934 u118 118),Z1983,Z1983⟩,⟨Z2738,(R Z6908 u74 74),Z2738,Z2738⟩,⟨Z3642,(R Z7734 u41 41),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z293,Z3866,Z293,Z293⟩,⟨(R u32 Z1426 32),Z5235,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,(R Z6210 u74 74),Z2219,Z2219⟩,⟨Z3049,(R Z7121 u41 41),Z3049,Z3049⟩⟩,⟨⟨Z539,Z4263,Z539,Z539⟩,⟨(R u32 Z1627 32),Z5486,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),(R Z6576 u41 41),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3236,(R (R Z7277 u41 41) u74 74),Z3236,Z3236⟩⟩,⟨⟨Z767,Z4659,Z767,Z767⟩,⟨Z1834,Z5727,Z1834,Z1834⟩,⟨(R u113 Z2508 113),(R Z6797 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,(R Z7537 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u32 Z1206 32),Z4911,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),(R Z6004 u41 41),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2807,(R (R Z6952 u41 41) u82 82),Z2807,Z2807⟩,⟨Z3684,(R (R Z7759 u118 118) u119 119),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3765,(R Z7788 u118 118),Z158⟩,⟨(R (R Z1275 u9 9) u17 17),Z4996,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2112,(R Z6076 u41 41),Z2112,Z2112⟩,⟨(R u113 Z2934 113),Z6999,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z346,Z3991,Z346,Z346⟩,⟨(R u77 Z1502 77),Z5362,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2242,Z6282,Z2242,Z2242⟩,⟨Z3109,(R (R Z7154 u41 41) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z590,Z4367,Z590,Z590⟩,⟨(R u96 Z1655 96),Z5547,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R Z6648 u41 41),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,Z7350,Z3322,Z3322⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z4745,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1864,Z5816,Z1864,Z1864⟩,⟨(R (R Z2649 u50 50) u51 51),Z6850,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3519,(R Z7690 u41 41),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z187,Z3821,(R (R Z7828 u41 41) u119 119),Z187⟩,⟨Z1327,Z5065,Z1327,Z1327⟩,⟨(R Z2157 u41 41),Z6126,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z2989,Z7025,Z2989,Z2989⟩⟩,⟨⟨Z382,Z4063,Z382,Z382⟩,⟨(R u96 Z1548 96),Z5432,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6494,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3152,(R (R (R Z7208 u41 41) u74 74) u82 82),Z3152,Z3152⟩⟩,⟨⟨(R u77 Z660 77),Z4443,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1754,Z5605,Z1754,Z1754⟩,⟨(R u112 Z2437 112),Z6704,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3359,(R Z7381 u41 41),Z3359,Z3359⟩⟩,⟨⟨(R u21 Z1044 21),Z4800,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1946 u37 37),Z5859,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2677,(R Z6887 u82 82),Z2677,Z2677⟩,⟨Z3615,(R Z7716 u41 41),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3853,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u83 Z1395 83),Z5151,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2197,Z6168,Z2197,Z2197⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7084 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4175,Z475,Z475⟩,⟨(R u32 Z1581 32),Z5463,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,Z6548,Z2333,Z2333⟩,⟨Z3191,(R Z7256 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u77 Z707 77),Z4583,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1797,Z5681,Z1797,Z1797⟩,⟨(R u112 Z2479 112),(R Z6753 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3418,(R (R Z7524 u41 41) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4848,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z1999 u37 37),Z5958,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2748,(R Z6914 u74 74),Z2748,Z2748⟩,⟨Z3649,Z7738,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3872,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1440 96),Z5254,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R Z6222 u74 74),Z2226,Z2226⟩,⟨Z3054,Z7127,Z3054,Z3054⟩⟩,⟨⟨Z545,Z4299,Z545,Z545⟩,⟨(R u32 Z1633 32),Z5498,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R Z6588 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3261 u119 119),(R (R Z7284 u74 74) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4691,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1843,Z5743,Z1843,Z1843⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6803 u82 82),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3458,(R (R (R Z7548 u41 41) u82 82) u119 119),Z3458,Z3458⟩⟩,⟨⟨(R u32 Z1216 32),Z4927,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R Z6012 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2813 u51 51),(R Z6956 u82 82),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3712,(R Z7764 u119 119),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3773,(R Z7793 u119 119),(R (R Z163 u2 2) u3 3)⟩,⟨Z1281,Z5014,Z1281,Z1281⟩,⟨Z2125,(R Z6084 u118 118),Z2125,Z2125⟩,⟨Z2942,(R Z7004 u118 118),Z2942,Z2942⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4011,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1514 u85 85),Z5391,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2249 48),(R Z6362 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3126 u57 57),(R Z7158 u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4387,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5564,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2409 48),(R Z6660 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3326,Z7356,Z3326,Z3326⟩⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z4758,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨Z1870,Z5827,Z1870,Z1870⟩,⟨Z2664,Z6855,Z2664,Z2664⟩,⟨Z3525,Z7695,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3827,(R (R Z7833 u118 118) u119 119),(R Z191 u67 67)⟩,⟨(R Z1355 u82 82),Z5095,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2165,(R Z6142 u41 41),Z2165,Z2165⟩,⟨Z2994,(R (R Z7039 u74 74) u82 82),Z2994,Z2994⟩⟩,⟨⟨Z401,Z4095,Z401,Z401⟩,⟨(R u96 Z1558 96),Z5436,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),(R Z6508 u41 41),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3156,(R (R Z7212 u74 74) u82 82),Z3156,Z3156⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4483,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R Z1759 u97 97),Z5624,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2459 48),(R Z6724 u41 41),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3382,(R Z7391 u118 118),Z3382,Z3382⟩⟩,⟨⟨(R u21 Z1062 21),Z4807,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u101 Z1954 101),Z5865,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2681,Z6895,Z2681,Z2681⟩,⟨Z3619,(R (R Z7723 u118 118) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z285,Z3858,Z285,Z285⟩,⟨(R u83 Z1403 83),Z5191,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2208,(R (R Z6180 u74 74) u82 82),Z2208,Z2208⟩,⟨Z3035,(R Z7089 u82 82),Z3035,Z3035⟩⟩,⟨⟨Z512,Z4199,Z512,Z512⟩,⟨(R u96 Z1601 96),Z5470,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u101 (R u77 Z2339 77) 101),Z6560,(R u101 (R u77 Z2339 77) 101),(R u101 (R u77 Z2339 77) 101)⟩,⟨(R Z3206 u118 118),(R (R Z7261 u74 74) u119 119),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z745 u13 13),Z4607,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5694,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2483 112),(R Z6761 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3428,(R Z7528 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4867,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2010,Z5966,Z2010,Z2010⟩,⟨(R Z2755 u50 50),Z6923,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3654,(R (R Z7749 u41 41) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z302,Z3877,Z302,Z302⟩,⟨(R u96 Z1450 96),Z5297,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,(R Z6238 u82 82),Z2230,Z2230⟩,⟨Z3078,(R Z7132 u118 118),Z3078,Z3078⟩⟩,⟨⟨Z557,Z4315,Z557,Z557⟩,⟨(R u96 Z1643 96),Z5504,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z6598,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7309 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4711,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1847,Z5752,Z1847,Z1847⟩,⟨(R (R Z2574 u82 82) u118 118),Z6830,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3464,(R Z7556 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u96 Z1229 96),Z4953,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z6030,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,Z6983,Z2865,Z2865⟩,⟨Z3735,(R Z7776 u41 41),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7781 u41 41),(R u65 Z21 65)⟩,⟨(R u96 Z1241 96),Z4964,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R Z6046 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u118 118),Z6991,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z320,Z3883,Z320,Z320⟩,⟨(R u96 Z1458 96),Z5312,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2235,(R Z6266 u41 41),Z2235,Z2235⟩,⟨Z3092,(R Z7138 u41 41),Z3092,Z3092⟩⟩,⟨⟨Z565,Z4339,Z565,Z565⟩,⟨(R u96 Z1648 96),Z5511,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R (R Z6636 u41 41) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7317 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4731,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1854,Z5787,Z1854,Z1854⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6836,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3491,(R (R Z7561 u82 82) u119 119),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z180,Z3810,(R Z7821 u41 41),Z180⟩,⟨(R Z1304 u81 81),Z5046,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2135 u97 97),Z6094,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2965,(R (R Z7018 u41 41) u119 119),Z2965,Z2965⟩⟩,⟨⟨Z359,Z4031,Z359,Z359⟩,⟨(R u32 Z1531 32),Z5417,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),(R (R Z6384 u82 82) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3133,(R Z7167 u119 119),Z3133,Z3133⟩⟩,⟨⟨(R u77 Z647 77),Z4407,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R Z1734 u2 2),Z5581,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2430 112),(R Z6680 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3335,(R Z7363 u41 41),Z3335,Z3335⟩⟩,⟨⟨Z1015,Z4774,Z1015,Z1015⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5837,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2670,(R Z6867 u41 41),Z2670,Z2670⟩,⟨Z3560,(R Z7701 u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z247,Z3832,Z247,Z247⟩,⟨Z1360,Z5107,Z1360,Z1360⟩,⟨Z2179,(R Z6154 u119 119),Z2179,Z2179⟩,⟨Z2999,(R (R Z7048 u74 74) u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4119,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1573 32),Z5441,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R Z2320 u13 13) u37 37) u41 41),Z6528,(R (R (R Z2320 u13 13) u37 37) u41 41),(R (R (R Z2320 u13 13) u37 37) u41 41)⟩,⟨Z3166,(R Z7242 u74 74),Z3166,Z3166⟩⟩,⟨⟨(R Z692 u13 13),Z4523,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1765,Z5651,Z1765,Z1765⟩,⟨(R u112 Z2472 112),Z6738,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3393,(R Z7516 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4812,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1968,Z5874,Z1968,Z1968⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z6903 u74 74) u82 82),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3637,(R Z7729 u119 119),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z290,Z3863,Z290,Z290⟩,⟨(R u32 Z1419 32),Z5217,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,(R (R Z6206 u41 41) u74 74),Z2214,Z2214⟩,⟨Z3046,(R Z7094 u82 82),Z3046,Z3046⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4251,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),Z5480,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R Z6573 u41 41),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3223,(R (R (R Z7274 u41 41) u74 74) u119 119),Z3223,Z3223⟩⟩,⟨⟨(R u77 Z761 77),Z4635,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1821,Z5720,Z1821,Z1821⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6778,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3437,(R (R Z7534 u82 82) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u83 Z1191 83),Z4902,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z2028 u119 119),Z5994,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2795,(R Z6948 u82 82),Z2795,Z2795⟩,⟨Z3675,(R Z7754 u118 118),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3762,Z7785,(R u65 Z68 65)⟩,⟨(R u96 Z1247 96),Z4981,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6063,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2928 113),(R Z6996 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,⟨(R u21 Z1484 21),Z5336,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2239,Z6272,Z2239,Z2239⟩,⟨Z3104,Z7144,Z3104,Z3104⟩⟩,⟨⟨Z573,Z4355,Z573,Z573⟩,⟨(R u96 Z1652 96),Z5537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R Z6645 u41 41),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3319,Z7344,Z3319,Z3319⟩⟩,⟨⟨(R u83 Z969 83),Z4740,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1859,Z5810,Z1859,Z1859⟩,⟨Z2646,(R Z6843 u118 118),Z2646,Z2646⟩,⟨Z3514,(R Z7565 u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z184,Z3817,(R (R Z7825 u41 41) u118 118),Z184⟩,⟨Z1315,Z5058,Z1315,Z1315⟩,⟨Z2154,Z6106,Z2154,Z2154⟩,⟨Z2982,(R Z7022 u118 118),Z2982,Z2982⟩⟩,⟨⟨Z378,Z4047,Z378,Z378⟩,⟨(R u32 Z1535 32),Z5427,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),(R Z6396 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,(R (R Z7181 u41 41) u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u77 Z654 77),Z4431,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1749,Z5592,Z1749,Z1749⟩,⟨(R u112 Z2434 112),(R Z6696 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3351,(R Z7377 u41 41),Z3351,Z3351⟩⟩,⟨⟨(R u83 Z1024 83),Z4785,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),Z5852,(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2674,(R Z6877 u118 118),Z2674,Z2674⟩,⟨Z3596,(R (R Z7713 u41 41) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z262,Z3849,Z262,Z262⟩,⟨(R u83 Z1388 83),Z5132,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R Z2186 u74 74),Z6162,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3018,(R Z7054 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4147,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1577 32),Z5455,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u101 Z2329 101),(R Z6542 u41 41),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3181,(R (R Z7250 u41 41) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z697,Z4551,Z697,Z697⟩,⟨(R (R Z1789 u3 3) u51 51),Z5666,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2476 112),Z6745,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3399,(R Z7520 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1105 21),Z4831,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1994,(R Z5938 u119 119),Z1994,Z1994⟩,⟨Z2742,(R (R Z6910 u41 41) u74 74),Z2742,Z2742⟩,⟨Z3644,Z7735,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3868,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1430 32),Z5237,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,(R Z6212 u74 74),Z2223,Z2223⟩,⟨Z3050,Z7122,Z3050,Z3050⟩⟩,⟨⟨Z541,Z4271,Z541,Z541⟩,⟨(R u32 Z1628 32),Z5487,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6578,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3258 u119 119),(R (R Z7278 u74 74) u118 118),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z775,Z4671,Z775,Z775⟩,⟨Z1839,Z5728,Z1839,Z1839⟩,⟨(R u113 Z2511 113),(R (R Z6799 u41 41) u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,(R Z7538 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1209 32),Z4912,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z6006,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2808 u51 51),(R Z6953 u82 82),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3688,(R Z7760 u118 118),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3767,(R Z7789 u118 118),Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4998,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2113,Z6078,Z2113,Z2113⟩,⟨(R u113 Z2936 113),Z7000,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3995,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u77 Z1504 77),Z5372,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2243 48),Z6284,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3114,(R Z7155 u41 41),Z3114,Z3114⟩⟩,⟨⟨Z591,Z4371,Z591,Z591⟩,⟨(R u96 Z1656 96),Z5548,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R Z6650 u41 41),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,Z7352,Z3323,Z3323⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z4746,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1865,Z5824,Z1865,Z1865⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6851 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3521,Z7691,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3823,(R (R Z7829 u41 41) u119 119),(R Z188 u67 67)⟩,⟨Z1337,Z5072,Z1337,Z1337⟩,⟨(R Z2158 u41 41),Z6128,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z2990,Z7026,Z2990,Z2990⟩⟩,⟨⟨Z383,Z4067,Z383,Z383⟩,⟨(R u96 Z1549 96),Z5433,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6496,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3153,(R (R Z7209 u74 74) u82 82),Z3153,Z3153⟩⟩,⟨⟨(R u77 Z663 77),Z4455,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R u48 Z2456 48),Z6708,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3372,(R Z7382 u41 41),Z3372,Z3372⟩⟩,⟨⟨(R u21 Z1050 21),Z4802,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1948 u37 37),Z5861,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2678,Z6890,Z2678,Z2678⟩,⟨Z3616,(R Z7717 u41 41),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3854,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u83 Z1397 83),Z5164,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2199,(R Z6170 u74 74),Z2199,Z2199⟩,⟨Z3026,(R Z7085 u82 82),Z3026,Z3026⟩⟩,⟨⟨Z478,Z4183,Z478,Z478⟩,⟨(R u32 Z1582 32),Z5467,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u101 Z2335 101),(R Z6550 u118 118),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3194,(R (R Z7258 u41 41) u74 74),Z3194,Z3194⟩⟩,⟨⟨(R Z723 u74 74),Z4587,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1799,Z5686,Z1799,Z1799⟩,⟨(R u112 Z2480 112),(R (R Z6757 u41 41) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3420,(R Z7525 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4849,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z2001 u37 37),(R Z5962 u74 74),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2749,(R Z6916 u74 74),Z2749,Z2749⟩,⟨Z3651,Z7739,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1444 96),Z5257,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R Z6224 u74 74),Z2227,Z2227⟩,⟨Z3073,Z7128,Z3073,Z3073⟩⟩,⟨⟨Z548,Z4303,Z548,Z548⟩,⟨(R u32 Z1638 32),Z5499,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),Z6590,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3262 u119 119),(R (R Z7286 u74 74) u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4695,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1844,Z5748,Z1844,Z1844⟩,⟨(R u113 Z2550 113),(R Z6804 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R (R Z7549 u41 41) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1218 32),Z4933,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),(R Z6016 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,(R Z6957 u82 82),Z2840,Z2840⟩,⟨Z3716,(R Z7765 u119 119),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3774,Z7795,(R (R Z164 u2 2) u3 3)⟩,⟨Z1283,Z5015,Z1283,Z1283⟩,⟨(R Z2130 u97 97),(R Z6086 u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2946,(R Z7005 u119 119),Z2946,Z2946⟩⟩,⟨⟨Z353,Z4015,Z353,Z353⟩,⟨Z1519,Z5404,Z1519,Z1519⟩,⟨(R u48 Z2253 48),(R Z6366 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3127 u57 57),Z7162,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4391,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2410 48),Z6664,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3327,(R Z7357 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z989,Z4760,Z989,Z989⟩,⟨(R u101 Z1899 101),Z5830,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2665,(R Z6863 u41 41),Z2665,Z2665⟩,⟨Z3528,Z7696,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3828,(R (R Z7843 u118 118) u119 119),(R Z192 u67 67)⟩,⟨(R Z1356 u74 74),Z5100,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2167,(R Z6144 u41 41),Z2167,Z2167⟩,⟨Z2995,(R Z7042 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z403,Z4099,Z403,Z403⟩,⟨(R u96 Z1559 96),Z5437,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z6512,Z2295,Z2295⟩,⟨Z3157,(R (R Z7213 u74 74) u82 82),Z3157,Z3157⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4499,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R Z1760 u97 97),Z5634,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2462 48),Z6730,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3384,(R Z7394 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4808,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z1955 101),Z5868,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u49 Z2682 49),(R Z6896 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,(R Z7724 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z286,Z3859,Z286,Z286⟩,⟨(R u83 Z1404 83),Z5192,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2209,(R Z6192 u74 74),Z2209,Z2209⟩,⟨Z3038,(R (R Z7090 u82 82) u118 118),Z3038,Z3038⟩⟩,⟨⟨Z518,Z4219,Z518,Z518⟩,⟨(R u96 Z1602 96),Z5472,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2340 77),Z6562,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R Z3208 u118 118),(R Z7262 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z746 u13 13),Z4611,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5701,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2484 112),(R Z6763 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3430,(R Z7529 u82 82),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4868,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z2014 101),(R Z5974 u82 82),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2756 u50 50),(R Z6925 u41 41),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3656,(R (R Z7750 u41 41) u119 119),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z308,Z3878,Z308,Z308⟩,⟨(R u96 Z1451 96),Z5299,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,(R Z6240 u82 82),Z2231,Z2231⟩,⟨Z3080,(R Z7133 u119 119),Z3080,Z3080⟩⟩,⟨⟨(R Z559 u67 67),Z4319,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1644 96),Z5505,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6600,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7310 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4715,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1848,Z5760,Z1848,Z1848⟩,⟨(R u113 Z2603 113),(R Z6832 u41 41),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R (R (R Z7557 u82 82) u118 118) u119 119),Z3465,Z3465⟩⟩,⟨⟨(R u96 Z1232 96),Z4955,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R Z6034 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,(R Z6985 u41 41),Z2866,Z2866⟩,⟨Z3737,(R (R Z7777 u41 41) u118 118),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3759,(R Z7782 u118 118),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u96 Z1242 96),Z4965,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R Z6048 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),Z6992,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3884,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1466,Z5314,Z1466,Z1466⟩,⟨Z2236,(R Z6267 u41 41),Z2236,Z2236⟩,⟨Z3099,(R Z7140 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z567,Z4343,Z567,Z567⟩,⟨(R u96 Z1649 96),Z5520,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R (R Z6640 u41 41) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7318 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4733,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1856,Z5788,Z1856,Z1856⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6838,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3493,(R (R Z7562 u82 82) u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z181,Z3813,(R Z7822 u41 41),Z181⟩,⟨(R Z1305 u81 81),Z5053,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2136,Z6098,Z2136,Z2136⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7019 u41 41),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z365,Z4035,Z365,Z365⟩,⟨(R u32 Z1532 32),Z5418,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),(R (R Z6386 u82 82) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3134,Z7171,Z3134,Z3134⟩⟩,⟨⟨(R u77 Z648 77),Z4411,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5583,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2431 112),(R Z6684 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3337,(R Z7365 u118 118),Z3337,Z3337⟩⟩,⟨⟨(R u83 Z1021 83),Z4775,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5842,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2671,(R Z6868 u41 41),Z2671,Z2671⟩,⟨Z3561,Z7702,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z249,Z3842,Z249,Z249⟩,⟨Z1373,Z5117,Z1373,Z1373⟩,⟨Z2183,(R Z6156 u119 119),Z2183,Z2183⟩,⟨Z3005,(R (R Z7049 u74 74) u119 119),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z447 65),Z4123,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1574 32),Z5442,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u101 Z2326 101),Z6532,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3167,(R (R Z7243 u74 74) u118 118),Z3167,Z3167⟩⟩,⟨⟨(R Z693 u13 13),Z4535,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1770,Z5652,Z1770,Z1770⟩,⟨(R u112 Z2473 112),(R Z6741 u41 41),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,(R (R Z7517 u82 82) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z1095,Z4816,Z1095,Z1095⟩,⟨(R Z1976 u118 118),(R Z5887 u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6906 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3639,Z7730,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z291,Z3864,Z291,Z291⟩,⟨(R u32 Z1420 32),Z5220,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,(R (R Z6207 u41 41) u74 74),Z2217,Z2217⟩,⟨Z3047,Z7118,Z3047,Z3047⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4255,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),Z5483,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),(R Z6574 u41 41),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3234,(R (R Z7275 u41 41) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R u77 Z764 77),Z4643,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1822,Z5724,Z1822,Z1822⟩,⟨(R u113 Z2506 113),(R Z6795 u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,(R (R Z7535 u82 82) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4903,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2030,Z5996,Z2030,Z2030⟩,⟨Z2796,(R Z6949 u82 82),Z2796,Z2796⟩,⟨Z3679,Z7756,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3763,Z7786,(R (R Z87 u74 74) u82 82)⟩,⟨Z1254,Z4985,Z1254,Z1254⟩,⟨(R u112 Z2076 112),Z6066,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),(R Z6997 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z335,Z3979,Z335,Z335⟩,⟨(R Z1489 u13 13),Z5337,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2240,(R Z6276 u118 118),Z2240,Z2240⟩,⟨Z3105,(R Z7152 u41 41),Z3105,Z3105⟩⟩,⟨⟨Z581,Z4359,Z581,Z581⟩,⟨(R u96 Z1653 96),Z5540,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R Z6646 u41 41),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3320,(R Z7346 u41 41),Z3320,Z3320⟩⟩,⟨⟨(R u83 Z971 83),Z4741,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1860,Z5813,Z1860,Z1860⟩,⟨Z2647,Z6847,Z2647,Z2647⟩,⟨Z3515,(R Z7566 u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z185,Z3818,(R (R Z7826 u41 41) u118 118),Z185⟩,⟨Z1316,Z5063,Z1316,Z1316⟩,⟨Z2155,(R Z6114 u82 82),Z2155,Z2155⟩,⟨Z2984,(R Z7023 u119 119),Z2984,Z2984⟩⟩,⟨⟨Z379,Z4051,Z379,Z379⟩,⟨(R u96 Z1546 96),Z5430,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),(R Z6398 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3144,(R (R Z7205 u74 74) u82 82),Z3144,Z3144⟩⟩,⟨⟨(R u77 Z656 77),Z4435,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1751,Z5597,Z1751,Z1751⟩,⟨(R u112 Z2435 112),(R Z6698 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3352,(R (R Z7378 u41 41) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u83 Z1025 83),Z4789,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1924,Z5857,Z1924,Z1924⟩,⟨Z2675,Z6882,Z2675,Z2675⟩,⟨Z3613,(R (R Z7714 u41 41) u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z263,Z3850,Z263,Z263⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨(R Z2188 u74 74),Z6164,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7058,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,⟨(R u32 Z1578 32),Z5459,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u101 (R u77 Z2330 77) 101),(R Z6544 u41 41),(R u101 (R u77 Z2330 77) 101),(R u101 (R u77 Z2330 77) 101)⟩,⟨Z3184,(R (R Z7252 u74 74) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u77 Z705 77),Z4575,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5671,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2477 112),Z6747,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3412,(R Z7521 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z1114,Z4837,Z1114,Z1114⟩,⟨Z1996,Z5954,Z1996,Z1996⟩,⟨Z2743,(R Z6911 u74 74),Z2743,Z2743⟩,⟨Z3645,(R Z7736 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3869,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1431 32),Z5241,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,(R (R Z6216 u74 74) u118 118),Z2224,Z2224⟩,⟨Z3051,(R Z7124 u119 119),Z3051,Z3051⟩⟩,⟨⟨Z542,Z4275,Z542,Z542⟩,⟨(R u32 Z1629 32),Z5491,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6580,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3259 u119 119),(R Z7280 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z777,Z4679,Z777,Z777⟩,⟨Z1840,Z5730,Z1840,Z1840⟩,⟨(R u113 Z2512 113),(R Z6800 u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R (R Z7546 u41 41) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1210 32),Z4920,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z6008,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2809 u51 51),(R (R Z6954 u82 82) u118 118),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3708,(R Z7761 u118 118),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3769,(R Z7790 u118 118),Z160⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5001,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2116,Z6080,Z2116,Z2116⟩,⟨(R u113 Z2937 113),(R Z7002 u41 41),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3999,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u77 Z1508 77),Z5381,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2247 48),Z6288,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,(R Z7156 u41 41),Z3115,Z3115⟩⟩,⟨⟨Z600,Z4379,Z600,Z600⟩,⟨(R u96 Z1657 96),Z5560,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R Z6652 u41 41),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3324,Z7353,Z3324,Z3324⟩⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z4751,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨Z1866,Z5825,Z1866,Z1866⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6852 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3522,(R Z7692 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3824,(R Z7830 u41 41),(R Z189 u67 67)⟩,⟨Z1340,Z5078,Z1340,Z1340⟩,⟨Z2162,Z6130,Z2162,Z2162⟩,⟨Z2992,(R Z7030 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,⟨(R u96 Z1556 96),Z5434,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6500,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3154,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3154,Z3154⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4459,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1756,Z5607,Z1756,Z1756⟩,⟨(R u48 Z2457 48),Z6712,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3375,(R (R Z7388 u118 118) u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u21 Z1051 21),Z4803,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1950,Z5862,Z1950,Z1950⟩,⟨Z2679,Z6891,Z2679,Z2679⟩,⟨Z3617,(R Z7718 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3855,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u83 Z1400 83),Z5182,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2206,(R Z6172 u74 74),Z2206,Z2206⟩,⟨Z3028,(R Z7086 u82 82),Z3028,Z3028⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4187,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),Z5468,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u101 (R u77 Z2336 77) 101),(R Z6552 u118 118),(R u101 (R u77 Z2336 77) 101),(R u101 (R u77 Z2336 77) 101)⟩,⟨Z3203,(R Z7259 u74 74),Z3203,Z3203⟩⟩,⟨⟨Z724,Z4591,Z724,Z724⟩,⟨Z1808,Z5687,Z1808,Z1808⟩,⟨(R u112 Z2481 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3424,(R (R Z7526 u82 82) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4861,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z2004 101),(R Z5963 u74 74),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2750,Z6921,Z2750,Z2750⟩,⟨Z3652,Z7740,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z299,Z3874,Z299,Z299⟩,⟨(R u96 Z1445 96),Z5271,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,(R Z6228 u74 74),Z2228,Z2228⟩,⟨Z3075,(R Z7130 u41 41),Z3075,Z3075⟩⟩,⟨⟨Z550,Z4307,Z550,Z550⟩,⟨(R u32 Z1640 32),Z5501,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2375 112),Z6592,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,(R (R Z7287 u74 74) u119 119),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4703,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,Z5749,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R Z6805 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R (R Z7550 u41 41) u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u32 Z1219 32),Z4938,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z6020,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2841,(R Z6958 u82 82),Z2841,Z2841⟩,⟨Z3719,Z7767,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3793,(R (R Z7818 u41 41) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨Z1287,Z5028,Z1287,Z1287⟩,⟨(R Z2131 u97 97),(R Z6088 u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2958,Z7008,Z2958,Z2958⟩⟩,⟨⟨Z354,Z4019,Z354,Z354⟩,⟨(R u32 Z1521 32),Z5407,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),(R (R Z6374 u41 41) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3130 u57 57),(R (R Z7163 u118 118) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z616,Z4395,Z616,Z616⟩,⟨Z1712,Z5574,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6668,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3328,(R Z7358 u119 119),Z3328,Z3328⟩⟩,⟨⟨Z1001,Z4762,Z1001,Z1001⟩,⟨(R u101 Z1900 101),Z5831,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2666,(R (R Z6864 u41 41) u118 118),Z2666,Z2666⟩,⟨Z3553,(R Z7698 u41 41),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R (R Z7845 u118 118) u119 119),(R u1 Z195 1)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5101,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2168,Z6148,Z2168,Z2168⟩,⟨Z2996,(R Z7043 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z404,Z4103,Z404,Z404⟩,⟨(R u96 Z1560 96),Z5438,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R (R Z2317 u13 13) u37 37) u41 41),(R Z6516 u118 118),(R (R (R Z2317 u13 13) u37 37) u41 41),(R (R (R Z2317 u13 13) u37 37) u41 41)⟩,⟨Z3158,(R (R Z7214 u74 74) u82 82),Z3158,Z3158⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4507,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R Z1761 u97 97),Z5636,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2463 48),(R Z6731 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3385,(R Z7512 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4809,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z1957 101),Z5870,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u49 Z2686 49),Z6898,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3632,(R Z7725 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z287,Z3860,Z287,Z287⟩,⟨(R u83 Z1406 83),Z5209,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R Z2210 u41 41),(R Z6194 u74 74),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3041,(R (R Z7091 u82 82) u119 119),Z3041,Z3041⟩⟩,⟨⟨Z519,Z4223,Z519,Z519⟩,⟨(R u96 Z1603 96),Z5473,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u101 (R u77 Z2341 77) 101),Z6564,(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,⟨(R Z3210 u118 118),(R Z7264 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z747 u13 13),Z4615,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5704,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2485 112),Z6768,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3433,(R Z7530 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z1148,Z4870,Z1148,Z1148⟩,⟨(R u101 Z2016 101),Z5986,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z2757 u50 50),Z6926,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3658,(R Z7751 u41 41),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z309,Z3880,Z309,Z309⟩,⟨(R u96 Z1452 96),Z5302,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,Z6250,Z2232,Z2232⟩,⟨Z3081,Z7134,Z3081,Z3081⟩⟩,⟨⟨(R Z560 u67 67),Z4327,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1645 96),Z5506,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),(R Z6630 u41 41),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7311 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4719,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1850,Z5775,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,(R (R Z7558 u82 82) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u96 Z1235 96),Z4956,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),(R Z6036 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6986,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3739,(R (R Z7778 u41 41) u119 119),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35874 ok35874)
