import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s21871 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1116991671687872547) (lf 286731) (lf 286731)) (node (lf 8707709976289488437388) (lf 108861986488346) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16174948497) (lf 3227907)) (node (node (lf 112710479126669) (lf 6715425574329711493144) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622809) (lf 137452242026566) (lf 16711622809) (lf 16711622809)) (lf 14967070875) (lf 3342663)) (node (node (lf 118208171548823) (lf 1114120) (lf 118208171548823) (lf 118208171548823)) (lf 125907840311429) (lf 15638257831) (lf 756683906732064784)) (node (node (lf 810742502202318980) (lf 90169483231246) (lf 810742502202318980) (lf 810742502202318980)) (lf 99740291233317385788735498) (lf 204517485248564) (lf 783713199668355102))) (node (node (node (lf 11208302727) (lf 1117002666804314147) (lf 11208302727) (lf 11208302727)) (node (lf 3288670225) (lf 129753378816036) (lf 3288670225) (lf 3288670225)) (lf 696389) (lf 3211535)) (node (node (lf 43433863536651) (lf 6715371534432717832222) (lf 43433863536651) (lf 43433863536651)) (node (lf 12685107381) (lf 7453376426261984362564) (lf 12685107381) (lf 12685107381)) (lf 14832804045) (lf 3473761)) (node (node (lf 972878684850667656) (lf 129751499767816) (lf 972878684850667656) (lf 972878684850667656)) (lf 118211393151111) (lf 9150666052579048063176) (lf 1134986279256350736)) (node (node (lf 1035927981128999046) (lf 111060204470286) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 130305886871749) (lf 9372063017957968232630) (lf 783718697226534947))) (node (node (node (lf 92918464454791) (lf 1080980466318344227) (lf 92918464454791) (lf 92918464454791)) (node (lf 103366442524836) (lf 111061815083046) (lf 103366442524836) (lf 103366442524836)) (lf 14430036119) (lf 3326235)) (node (node (lf 1187857) (lf 9150512901047276126260) (lf 1187857) (lf 1187857)) (node (lf 12819325087) (lf 127556637229126) (lf 12819325087) (lf 12819325087)) (lf 17114587355) (lf 3285391)) (node (node (lf 1286173) (lf 84671790792716) (lf 1286173) (lf 1286173)) (lf 99135754527527676485861384) (lf 68726792233005) (lf 1116976278524944408)) (node (node (lf 128105521160359) (lf 1228822) (lf 128105521160359) (lf 128105521160359)) (lf 1695823) (lf 13946306040904549089338) (lf 918828887084392492))) (node (node (node (lf 5033271307) (lf 1135043453861691459) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974287310998) (lf 127554489745446) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14564368585) (lf 3359031)) (node (node (lf 5704491033) (lf 7453160220494521352200) (lf 5704491033) (lf 5704491033)) (lf 565315) (lf 876611) (lf 3473785)) (node (node (lf 855771350710796430) (lf 8560172032700990390284) (lf 855771350710796430) (lf 855771350710796430)) (lf 128107668906121) (lf 1657386792259289136) (lf 837755297094647836)) (node (node (lf 1523884) (lf 91269800181786) (lf 1523884) (lf 1523884)) (lf 1712209) (lf 1139548160517701820) (lf 963865983540641827)))) (node (node (node (node (lf 1204357) (lf 1144013269854871604) (lf 1204357) (lf 1204357)) (node (lf 11879702695) (lf 111061009776666) (lf 11879702695) (lf 11879702695)) (lf 14430150803) (lf 3318163)) (node (node (lf 112711552966797) (lf 7527091320773662916632) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107355) (lf 135253487173706) (lf 12685107355) (lf 12685107355)) (lf 16846119067) (lf 3539273)) (node (node (lf 7895918115861830975622) (lf 8560172030501967134728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1026937276696404100) (lf 1108013067185733798) (lf 810727102260609040)) (node (node (lf 1026919682631049348) (lf 108861181181966) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14631403723) (lf 69827109511255) (lf 900806791724818462))) (node (node (node (lf 13355835527) (lf 1144024264971190339) (lf 13355835527) (lf 13355835527)) (node (lf 11879702697) (lf 107763145932836) (lf 11879702697) (lf 11879702697)) (lf 1761367) (lf 3277077)) (node (node (lf 113809185431687) (lf 7896017198347805163550) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685058221) (lf 111063828348996) (lf 12685058221) (lf 12685058221)) (lf 14832738461) (lf 3195235)) (node (node (lf 50031738724379) (lf 78074720927756) (lf 50031738724379) (lf 50031738724379)) (lf 1035941177416278150) (lf 9150666052579047833768) (lf 774702703288090648)) (node (node (lf 31338833174565) (lf 84672461881366) (lf 31338833174565) (lf 31338833174565)) (lf 130305886871693) (lf 8121147497) (lf 1080956277062172707))) (node (node (node (lf 110512261111941) (lf 1144030862041055299) (lf 110512261111941) (lf 110512261111941)) (node (lf 103366442524836) (lf 137450094542886) (lf 103366442524836) (lf 103366442524836)) (lf 1777753) (lf 3227941)) (node (node (lf 97316511015053) (lf 8855392017465150701620) (lf 97316511015053) (lf 97316511015053)) (node (lf 17114325175) (lf 137452242026566) (lf 17114325175) (lf 17114325175)) (lf 14967038111) (lf 3506545)) (node (node (lf 103364630364300) (lf 7231871351402665394188) (lf 103364630364300) (lf 103364630364300)) (lf 110514274869385) (lf 13429788191944845393964) (lf 1143997876692082712)) (node (node (lf 101716168319113) (lf 107762206408726) (lf 101716168319113) (lf 101716168319113)) (lf 114912858300559) (lf 140204578660539) (lf 981879282806915107))) (node (node (node (lf 1155085) (lf 6641530507245635469328) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 108864805060676) (lf 8120639543) (lf 8120639543)) (lf 14564270233) (lf 3408193)) (node (node (lf 151738242007064) (lf 90169080578056) (lf 151738242007064) (lf 151738242007064)) (lf 46734412161093) (lf 1990885) (lf 3309947)) (node (node (lf 999903581552427150) (lf 8560181039900245147660) (lf 999903581552427150) (lf 999903581552427150)) (lf 8560262138234951729288) (lf 132506990739632) (lf 927827290380328988)) (node (node (lf 59926403915789) (lf 107762474844186) (lf 59926403915789) (lf 59926403915789)) (lf 7583965257) (lf 14093884496544902398014) (lf 1116988373153112110)))) (node (node (node (node (lf 11074084997) (lf 1135007169977434147) (lf 11074084997) (lf 11074084997)) (node (lf 12819226767) (lf 91270471270436) (lf 12819226767) (lf 12819226767)) (lf 16309215379) (lf 3547567)) (node (node (lf 918828892453732493) (lf 6715326497336932417564) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16845856923) (lf 135255500439656) (lf 16845856923) (lf 16845856923)) (lf 6241869853) (lf 3342667)) (node (node (lf 1677910025) (lf 8560181037701221892104) (lf 1677910025) (lf 1677910025)) (lf 1468216364308684866) (lf 62129453998121) (lf 900799095143686160)) (node (node (lf 1324087980348203042) (lf 1163278) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 42336231399437) (lf 1684415537923154006) (lf 963857187447529502))) (node (node (node (lf 1122313) (lf 1117004865827602499) (lf 1122313) (lf 1122313)) (node (lf 11879686289) (lf 8707773020082839044132) (lf 11879686289) (lf 11879686289)) (lf 16577667287) (lf 3277079)) (node (node (lf 96217938911367) (lf 9150395803058917769260) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980091053) (lf 135253084520516) (lf 16980091053) (lf 16980091053)) (lf 8523604059) (lf 3342691)) (node (node (lf 120407060603027) (lf 6124994649384040972300) (lf 120407060603027) (lf 120407060603027)) (lf 57729259987013) (lf 8255266891) (lf 837753098071392280)) (node (node (lf 57727112224777) (lf 7453223278585886048278) (lf 57727112224777) (lf 57727112224777)) (lf 121509793800333) (lf 136905708339384) (lf 1144006672785104936))) (node (node (node (lf 6198790635083801870468) (lf 1080983764853276739) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 65424633159703) (lf 107763280150566) (lf 65424633159703) (lf 65424633159703)) (lf 8120901717) (lf 3162407)) (node (node (lf 792713258540826760) (lf 9150539936938691559502) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1441185969646010416) (lf 9224416983027188301898) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1585318752055656528) (lf 3342709)) (node (node (lf 120958896808076) (lf 107761535320076) (lf 120958896808076) (lf 120958896808076)) (lf 119310502125705) (lf 139104127393965) (lf 774704900767768604)) (node (node (lf 8560118009301034123428) (lf 8560199059796312801302) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 122609439694991) (lf 1135045111048782010) (lf 1135001672419213347))) (node (node (node (lf 42334217707533) (lf 6715317487938654404632) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 1605700) (lf 12416639145) (lf 12416639145)) (lf 12765696389844770185290) (lf 3178821)) (node (node (lf 30238650343447) (lf 7231871349203642138632) (lf 30238650343447) (lf 30238650343447)) (lf 1459212463857246274) (lf 15638241477) (lf 3383707)) (node (node (lf 1315075283132653602) (lf 111060070252556) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 58829174317131) (lf 16846348531) (lf 981870486714081308)) (node (node (lf 15906250925) (lf 129752707727386) (lf 15906250925) (lf 15906250925)) (lf 14027448521) (lf 140204511772862) (lf 819754091852234787)))) (node (node (node (node (lf 13221798021) (lf 1080966172667043898) (lf 13221798021) (lf 13221798021)) (node (lf 7583703087) (lf 107763145932836) (lf 7583703087) (lf 7583703087)) (lf 133055269994642) (lf 3293449)) (node (node (lf 43432789811215) (lf 7527082315773431414812) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074925) (lf 137454792163436) (lf 4094074925) (lf 4094074925)) (lf 14832853205) (lf 3359063)) (node (node (lf 119309428007063) (lf 8707773004689676255240) (lf 119309428007063) (lf 119309428007063)) (lf 127007486189767) (lf 136905372803301) (lf 1080943082922598416)) (node (node (lf 127004935774343) (lf 8707754993589701623822) (lf 127004935774343) (lf 127004935774343)) (lf 114912724082885) (lf 140204310323415) (lf 1134993975837745182))) (node (node (node (lf 40134926082057) (lf 1080977167783411779) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686353) (lf 129753378816036) (lf 16174686353) (lf 16174686353)) (lf 14967038151) (lf 3195163)) (node (node (lf 927828394321764486) (lf 9298276000423524368428) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8523341879) (lf 111063962566726) (lf 8523341879) (lf 8523341879)) (lf 6376054815) (lf 3178861)) (node (node (lf 981871590655615122) (lf 6125012663782550487052) (lf 981871590655615122) (lf 981871590655615122)) (lf 57729259970569) (lf 59930564993069) (lf 954846689523949592)) (node (node (lf 92919941079177) (lf 108861718052886) (lf 92919941079177) (lf 92919941079177)) (lf 8707800064226900869260) (lf 69827377979483) (lf 819749694678155308))) (node (node (node (lf 7379454317793767399558) (lf 1135039055815114787) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105015642742935) (lf 8560199068592405823526) (lf 105015642742935) (lf 105015642742935)) (lf 14564384981) (lf 3326247)) (node (node (lf 10403111059) (lf 76974940848136) (lf 10403111059) (lf 10403111059)) (node (lf 1548473) (lf 9224480033421971603530) (lf 1548473) (lf 1548473)) (lf 1810649) (lf 3277175)) (node (node (lf 87421577519247) (lf 129751768203276) (lf 87421577519247) (lf 87421577519247)) (lf 128107668906181) (lf 1135039063399170220) (lf 810733698323603484)) (node (node (lf 8560118009301034107016) (lf 90170288537626) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 936862535504150670) (lf 14020088513050138345532) (lf 810743593928343587))) (node (node (node (lf 9887797121270329483274) (lf 6715371531134182948888) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416622745) (lf 127556637229126) (lf 12416622745) (lf 12416622745)) (lf 138003542139083) (lf 3342661)) (node (node (lf 1252047977422454807) (lf 108860778528776) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 125908377215173) (lf 15369543845) (lf 702640709056036880)) (node (node (lf 95119098552453) (lf 6125012664882062114830) (lf 95119098552453) (lf 95119098552453)) (lf 99740291233317385855918146) (lf 8389599285) (lf 1134992876326117404)) (node (node (lf 12684992653) (lf 107762474844186) (lf 12684992653) (lf 12684992653)) (lf 16174948557) (lf 3162371) (lf 918833285130903604))))) (node (node (node (node (node (lf 548875) (lf 1116991671687995444) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 9224263834251578359834) (lf 1433647) (lf 1433647)) (lf 8855378520966094717072) (lf 3252619)) (node (node (lf 112711552868493) (lf 7822230218754297856024) (lf 112711552868493) (lf 112711552868493)) (node (lf 9150418326558640242840) (lf 127556905664586) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 138003676356811) (lf 3424585)) (node (node (lf 118208171532423) (lf 135249057988616) (lf 118208171532423) (lf 118208171532423)) (lf 1026937276964864197) (lf 16577781959) (lf 774698303698001936)) (node (node (lf 1026919682631073957) (lf 91268994875406) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 120410416455883) (lf 204517216518196) (lf 810734797835231262))) (node (node (node (lf 13355786375) (lf 1117002666804314179) (lf 13355786375) (lf 13355786375)) (node (lf 7583703081) (lf 1343524) (lf 7583703081) (lf 7583703081)) (lf 14564368581) (lf 3244303)) (node (node (lf 43433863667727) (lf 7895963155152276619294) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107373) (lf 108864805060676) (lf 12685107373) (lf 12685107373)) (lf 16980353237) (lf 3514795)) (node (node (lf 118759605084296) (lf 137448081276936) (lf 118759605084296) (lf 118759605084296)) (lf 127008023044231) (lf 9150666052579048063144) (lf 1134986279256612880)) (node (node (lf 1035927981531652230) (lf 129751902421006) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 112713566560397) (lf 9150697582724241866934) (lf 783718698635870248))) (node (node (node (lf 84122371432581) (lf 1080980466318344259) (lf 84122371432581) (lf 84122371432581)) (node (lf 12617973941) (lf 127554489745446) (lf 12617973941) (lf 12617973941)) (lf 16577650839) (lf 3440925)) (node (node (lf 9346855575561) (lf 9298086853637220974644) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325179) (lf 9224416980828165046342) (lf 17114325179) (lf 17114325179)) (lf 14967070879) (lf 3375473)) (node (node (lf 1946378253) (lf 90169349013516) (lf 1946378253) (lf 1946378253)) (lf 114912455614661) (lf 13429788193594314408012) (lf 1116976278525206552)) (node (node (lf 128104447402121) (lf 137449020801046) (lf 128104447402121) (lf 128104447402121)) (lf 43435743043599) (lf 140204713140443) (lf 927836086473162787))) (node (node (node (lf 1812062219) (lf 1144050653250650147) (lf 1812062219) (lf 1812062219)) (node (lf 1107986675685179542) (lf 129753513033766) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16711885013) (lf 3522875)) (node (node (lf 5704687641) (lf 84671522357256) (lf 5704687641) (lf 5704687641)) (lf 581699) (lf 876579) (lf 3187075)) (node (node (lf 999886538786652302) (lf 107761535320076) (lf 999886538786652302) (lf 999886538786652302)) (lf 8560262142083443769540) (lf 13577312604388730732592) (lf 900805692213190684)) (node (node (lf 1523886) (lf 7453232287984164061210) (lf 1523886) (lf 1523886)) (lf 7583965263) (lf 139104060407996) (lf 1080959575597105187)))) (node (node (node (node (lf 1204359) (lf 954863182198366262) (lf 1204359) (lf 1204359)) (node (lf 11879702671) (lf 9076707896060143026202) (lf 11879702671) (lf 11879702671)) (lf 14698586259) (lf 3326211)) (node (node (lf 774704907479523460) (lf 7896026202248525037592) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16845873339) (lf 137452510462026) (lf 16845873339) (lf 16845873339)) (lf 9224371956933029609626) (lf 3162443)) (node (node (lf 7896026202252887867526) (lf 107761266884616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1026937276964839556) (lf 1908841) (lf 819734300642795536)) (node (node (lf 1368103) (lf 111060204470286) (lf 1368103) (lf 1368103)) (lf 14631420107) (lf 69827109511223) (lf 918821190502998046))) (node (node (node (lf 11208417415) (lf 927853678659469347) (lf 11208417415) (lf 11208417415)) (node (lf 11879702673) (lf 7453376408669798318116) (lf 11879702673) (lf 11879702673)) (lf 65426780905495) (lf 3293461)) (node (node (lf 96217938927759) (lf 7896026211044618059816) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685058205) (lf 9076707919149887209540) (lf 12685058205) (lf 12685058205)) (lf 16980353181) (lf 3228003)) (node (node (lf 50031738740763) (lf 7305550241306580729868) (lf 50031738740763) (lf 50031738740763)) (lf 1035945575462789254) (lf 9150666052578913616040) (lf 783709901133471768)) (node (node (lf 22542605918217) (lf 7231817313704694988822) (lf 22542605918217) (lf 22542605918217)) (lf 130306155323589) (lf 13872496543862660726840) (lf 1080956277062393896))) (node (node (node (lf 92919001391241) (lf 1080981565829988387) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 7453367402570055188518) (lf 1499191) (lf 1499191)) (lf 5973401673) (lf 3260709)) (node (node (lf 97316511015049) (lf 9150539922645040398388) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819226783) (lf 9224480031222948347974) (lf 12819226783) (lf 12819226783)) (lf 17114587343) (lf 3178869)) (node (node (lf 120956816408716) (lf 7453232280287582666764) (lf 120956816408716) (lf 120956816408716)) (lf 128107132035271) (lf 139104396091597) (lf 711654505380560924)) (node (node (lf 128104447385737) (lf 9076680872263355498518) (lf 128104447385737) (lf 128104447385737)) (lf 114912858267791) (lf 1144052860663513306) (lf 1080958476085461027))) (node (node (node (lf 42333143932939) (lf 7527082309176361648144) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825541145) (lf 111063828348996) (lf 3825541145) (lf 3825541145)) (lf 16711884953) (lf 3440961)) (node (node (lf 151738242203672) (lf 7231862342004387381256) (lf 151738242203672) (lf 151738242203672)) (lf 11953868503918762827842) (lf 1990887) (lf 3416479)) (node (node (lf 303139) (lf 108861046964236) (lf 303139) (lf 303139)) (lf 8560262142083443769480) (lf 132506990543024) (lf 954848888547205148)) (node (node (lf 11068316686594672459788) (lf 108861986488346) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 5436416017) (lf 1720444884563509310) (lf 1135002771930857507)))) (node (node (node (node (lf 13221568645) (lf 1135007169977540662) (lf 13221568645) (lf 13221568645)) (node (lf 105015105872015) (lf 7231871364596804927524) (lf 105015105872015) (lf 105015105872015)) (lf 16309248147) (lf 3383707)) (node (node (lf 918828892453707908) (lf 7895918118056491204636) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1126004373065261210) (lf 137454523727976) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6241820749) (lf 3440973)) (node (node (lf 3825410071) (lf 108860778528776) (lf 3825410071) (lf 3825410071)) (lf 1468220762355195970) (lf 66527500509225) (lf 927820693310300176)) (node (node (lf 100617059377319) (lf 135249460641806) (lf 100617059377319) (lf 100617059377319)) (lf 59928551710733) (lf 1684412239320891446) (lf 1080950779503992862))) (node (node (node (lf 22541666230281) (lf 1135019264605519907) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 111061680865316) (lf 16174686381) (lf 16174686381)) (lf 14564384919) (lf 3293463)) (node (node (lf 113811198697607) (lf 9297969755648862617644) (lf 113811198697607) (lf 113811198697607)) (node (lf 16980091037) (lf 137452107808836) (lf 16980091037) (lf 16980091037)) (lf 6376087583) (lf 3211625)) (node (node (lf 120409073885339) (lf 82472767504396) (lf 120409073885339) (lf 120409073885339)) (lf 40136939708425) (lf 1941613) (lf 900803493189935128)) (node (node (lf 89462576903014139050622984) (lf 91269531746326) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 130305886822541) (lf 136905708208312) (lf 810742494416699427))) (node (node (node (lf 7379382255801213173892) (lf 1144034160575987779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11437512784544570728486) (lf 7453376409769309945894) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 8120901705) (lf 3211559)) (node (node (lf 936845489248256140) (lf 9298113889528636407886) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1564861) (lf 129755928952906) (lf 1564861) (lf 1564861)) (lf 1827037) (lf 3162487)) (node (node (lf 1302559) (lf 108861046964236) (lf 1302559) (lf 1302559)) (lf 128106595147913) (lf 1135039063399366860) (lf 774704902311346204)) (node (node (lf 8560081976655523119240) (lf 8707773012386257649686) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 122609439662223) (lf 1144052310303523002) (lf 1135001672419401772))) (node (node (node (lf 42334217805837) (lf 7895909108658213191704) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 135253084520516) (lf 12416639129) (lf 12416639129)) (lf 14832853195) (lf 3195205)) (node (node (lf 47830836387863) (lf 8707610875103090622472) (lf 47830836387863) (lf 47830836387863)) (lf 117111747322053) (lf 15638241445) (lf 3506559)) (node (node (lf 1315079681179164706) (lf 9076707888363561631756) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 58829040082955) (lf 2023667) (lf 1080949679992365084)) (node (node (lf 12684992677) (lf 1261594) (lf 12684992677) (lf 12684992677)) (lf 16174948559) (lf 1148555360443547838) (lf 819754092724666420)))) (node (node (node (node (lf 882795696314450053) (lf 918844280247222339) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3288703017) (lf 108862657576996) (lf 3288703017) (lf 3288703017)) (lf 133055538430098) (lf 3178765)) (node (node (lf 43433863553039) (lf 9297969746852769595420) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074909) (lf 2015350) (lf 4094074909) (lf 4094074909)) (lf 14832853197) (lf 3490139)) (node (node (lf 101165338640520) (lf 111059801817096) (lf 101165338640520) (lf 101165338640520)) (lf 113812943986823) (lf 136904835899561) (lf 1080943082922860560)) (node (node (lf 819750800968704134) (lf 108861181181966) (lf 819750800968704134) (lf 819750800968704134)) (lf 130306155323595) (lf 140204310323383) (lf 1134993975838007326))) (node (node (node (lf 1188989885655154697) (lf 1135020364117164067) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8855234388183685070992) (lf 137449960325156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16577716439) (lf 3244315)) (node (node (lf 927837190414786694) (lf 7822239241346715402292) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8523341855) (lf 9076707920249398837318) (lf 8523341855) (lf 8523341855)) (lf 8523604047) (lf 3244397)) (node (node (lf 981886983952629915) (lf 84671790792716) (lf 981886983952629915) (lf 981886983952629915)) (lf 99135754527527676485877828) (lf 68727060930637) (lf 981868287690825752)) (node (node (lf 128104447402149) (lf 111060741341206) (lf 128104447402149) (lf 128104447402149)) (lf 8707854109071898132620) (lf 69827377979451) (lf 837764093187670060))) (node (node (node (lf 7379454317793767399556) (lf 1135039055815114819) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 135802505322663) (lf 8707773021182350671910) (lf 135802505322663) (lf 135802505322663)) (lf 14564384969) (lf 3424553)) (node (node (lf 1237139) (lf 78074452492296) (lf 1237139) (lf 1237139)) (node (lf 1548465) (lf 137454523727976) (lf 1548465) (lf 1548465)) (lf 1810641) (lf 3309943)) (node (node (lf 122606218076311) (lf 1146892) (lf 122606218076311) (lf 122606218076311)) (lf 119310502109321) (lf 1135037413527748780) (lf 810733699330375708)) (node (node (lf 12550791341) (lf 7305649328194964455450) (lf 12550791341) (lf 12550791341)) (lf 999913480378728590) (lf 139105000063196) (lf 819750793317302307))) (node (node (node (lf 9887797121271134789642) (lf 7895963151853741735960) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16711622837) (lf 129755660517446) (lf 16711622837) (lf 16711622837)) (lf 121510733373595) (lf 3162439)) (node (node (lf 1252047979033067543) (lf 111059801817096) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 117111478853765) (lf 1062977070777794724) (lf 702640711203520528)) (node (node (lf 125905692598437) (lf 84671925010446) (lf 125905692598437) (lf 125905692598437)) (lf 99739700883462732043010058) (lf 8120868917) (lf 1134992876326379548)) (node (node (lf 15906349229) (lf 9076680874462378754074) (lf 15906349229) (lf 15906349229)) (lf 14027432081) (lf 3187075) (lf 954862082686738484))))) (node (node (node (node (node (lf 141841429446666) (lf 1135006070465789987) (lf 141841429446666) (lf 141841429446666)) (node (lf 26941189316623) (lf 8560199061995336056858) (lf 26941189316623) (lf 26941189316623)) (lf 14698602709) (lf 3260675)) (node (node (lf 95118293049477) (lf 7896017195049270280216) (lf 95118293049477) (lf 95118293049477)) (node (lf 1531963) (lf 129755928952906) (lf 1531963) (lf 1531963)) (lf 16846119115) (lf 3457353)) (node (node (lf 118209782210711) (lf 137448081276936) (lf 118209782210711) (lf 118209782210711)) (lf 954875284611965060) (lf 16577781927) (lf 783705503086960656)) (node (node (lf 1026915284316102788) (lf 91268994875406) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 119860593524939) (lf 204517484953652) (lf 810734798842003486))) (node (node (node (lf 10134610055) (lf 1135017065582231587) (lf 10134610055) (lf 10134610055)) (node (lf 7583703057) (lf 135250937036836) (lf 7583703057) (lf 7583703057)) (lf 14832804037) (lf 3522833)) (node (node (lf 9961593105864873598986) (lf 6715425577628246376478) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685107357) (lf 9076689904751377694788) (lf 12685107357) (lf 12685107357)) (lf 14832803997) (lf 3539297)) (node (node (lf 1269787) (lf 5682236762817187397644) (lf 1269787) (lf 1269787)) (lf 1035945575865450695) (lf 8855486620552901755048) (lf 1143993478645571600)) (node (node (lf 1384489) (lf 137448483930126) (lf 1384489) (lf 1384489)) (lf 130306960629963) (lf 9372063017957162926262) (lf 900812289283219496))) (node (node (node (lf 92918464454789) (lf 1117009263874179139) (lf 92918464454789) (lf 92918464454789)) (node (lf 12349513892) (lf 129753513033766) (lf 12349513892) (lf 12349513892)) (lf 135804653068487) (lf 3178789)) (node (node (lf 10035389090457605750792) (lf 7896161325630509187124) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819292335) (lf 129755660517446) (lf 12819292335) (lf 12819292335)) (lf 14967038159) (lf 3441009)) (node (node (lf 10478164998020038606860) (lf 7453223273088327909388) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 119310502125765) (lf 13429788193594314407980) (lf 1134990677302861848)) (node (node (lf 97318121808009) (lf 7453367393773962166294) (lf 97318121808009) (lf 97318121808009)) (lf 12322848423588720623686) (lf 139105067229371) (lf 927836086473351212))) (node (node (node (lf 5033287691) (lf 1144052852273938467) (lf 5033287691) (lf 5033287691)) (node (lf 1107989974220062870) (lf 135251071254566) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14564368537) (lf 3350935)) (node (node (lf 5704687645) (lf 7453178234893030866952) (lf 5704687645) (lf 5704687645)) (lf 614467) (lf 194620672196642) (lf 3219847)) (node (node (lf 999903581552459926) (lf 9076680866765797359628) (lf 999903581552459926) (lf 999903581552459926)) (lf 7969930299079227113608) (lf 132507057660081) (lf 900805692213452828)) (node (node (lf 1417261) (lf 8707610884998695272474) (lf 1417261) (lf 1417261)) (lf 5436465169) (lf 2089087) (lf 1080959575597277230)))) (node (node (node (node (lf 9798992004) (lf 1080963973643681827) (lf 9798992004) (lf 9798992004)) (node (lf 12819226791) (lf 129752707727386) (lf 12819226791) (lf 12819226791)) (lf 16309248215) (lf 3350935)) (node (node (lf 918820095555379332) (lf 9150404799263056248856) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819325083) (lf 129757942218856) (lf 12819325083) (lf 12819325083)) (lf 1810525) (lf 3244363)) (node (node (lf 7896026205551422750854) (lf 9224254817156718952456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1630279) (lf 66528037642313) (lf 837748700024881168)) (node (node (lf 1324083581899038754) (lf 127552879132686) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1679437) (lf 66528440148023) (lf 927828389891694622))) (node (node (node (lf 13355901063) (lf 981896874993221699) (lf 13355901063) (lf 13355901063)) (node (lf 16174686383) (lf 8560181053094384680996) (lf 16174686383) (lf 16174686383)) (lf 12618104422856315822102) (lf 3326229)) (node (node (lf 113810124972175) (lf 9297978760649094119464) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091061) (lf 127556503011396) (lf 16980091061) (lf 16980091061)) (lf 9298154428528259072156) (lf 3260771)) (node (node (lf 10404369013426366930954) (lf 7453124193896525578252) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1035945575865442438) (lf 8255283307) (lf 810731499300347928)) (node (node (lf 57727112241189) (lf 6125057705276382412822) (lf 57727112241189) (lf 57727112241189)) (lf 114912724033677) (lf 136905775456473) (lf 1116985074618228776))) (node (node (node (lf 110512261177481) (lf 1117010363385823267) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339772698647) (lf 8560172046994641551398) (lf 31339772698647) (lf 31339772698647)) (lf 8120901719) (lf 3309861)) (node (node (lf 114908697059465) (lf 9298113875234985246772) (lf 114908697059465) (lf 114908697059465)) (node (lf 17114325167) (lf 8707908148962381332554) (lf 17114325167) (lf 17114325167)) (lf 14966972575) (lf 3277173)) (node (node (lf 120958896808090) (lf 8707610877302113878028) (lf 120958896808090) (lf 120958896808090)) (lf 114912455614601) (lf 139104396091565) (lf 711654507528044572)) (node (node (lf 128105521160329) (lf 7453376400973216923670) (lf 128105521160329) (lf 128105521160329)) (lf 122609439695047) (lf 1144052860663513274) (lf 1080958476085649452))) (node (node (node (lf 24740957921293) (lf 5829873772398985314328) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639513) (lf 127556503011396) (lf 8120639513) (lf 8120639513)) (lf 1794139) (lf 3522881)) (node (node (lf 151738242203676) (lf 7453223270889304653832) (lf 151738242203676) (lf 151738242203676)) (lf 1459208065542299714) (lf 16242229476) (lf 3539325)) (node (node (lf 319523) (lf 9224263826554996965388) (lf 319523) (lf 319523)) (lf 8560262142083443753096) (lf 132506722107568) (lf 963856087936163868)) (node (node (lf 11879686309) (lf 111061009776666) (lf 11879686309) (lf 11879686309)) (lf 7583965201) (lf 140204578889919) (lf 1135002771931029550)))) (node (node (node (node (lf 11074117765) (lf 918836583665786938) (lf 11074117765) (lf 11074117765)) (node (lf 855780697969049742) (lf 7453232293481722200100) (lf 855780697969049742) (lf 855780697969049742)) (lf 133055538446548) (lf 3178761)) (node (node (lf 1171471) (lf 6641602571436743295004) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 1933420) (lf 1548349) (lf 1548349)) (lf 8389369941) (lf 3359055)) (node (node (lf 101715094462601) (lf 9076689871766028861448) (lf 101715094462601) (lf 101715094462601)) (lf 1468220762757849154) (lf 1621361843598065704) (lf 954842291477438480)) (node (node (lf 96218610196615) (lf 107761669537806) (lf 96218610196615) (lf 96218610196615)) (lf 59928551661581) (lf 140204444672215) (lf 1116979577059827742))) (node (node (node (lf 40133852274697) (lf 1135019264605519939) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653521) (lf 9076707901557701165092) (lf 11879653521) (lf 11879653521)) (lf 135804250415303) (lf 3326231)) (node (node (lf 113811198828687) (lf 9150539918246993887276) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564735) (lf 8560199086184591867974) (lf 1564735) (lf 1564735)) (lf 6376054863) (lf 3260777)) (node (node (lf 120409073901723) (lf 7231799293808627335180) (lf 120409073901723) (lf 120409073901723)) (lf 57729259986953) (lf 68726792478797) (lf 900803493190197272)) (node (node (lf 97318121824421) (lf 8560036930209727168534) (lf 97318121824421) (lf 97318121824421)) (lf 8707854109071898132676) (lf 1121531562716496056) (lf 810742495423397932))) (node (node (node (lf 7379454313395251101828) (lf 1117024657037197347) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101717107859607) (lf 8707755006783841157158) (lf 101717107859607) (lf 101717107859607)) (lf 5973286937) (lf 3260711)) (node (node (lf 936845489248256136) (lf 9298276019115222040654) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1564857) (lf 9076861044835752968266) (lf 1564857) (lf 1564857)) (lf 1827033) (lf 3211639)) (node (node (lf 17044242358287) (lf 111060070252556) (lf 17044242358287) (lf 17044242358287)) (lf 128107132035269) (lf 1135039063399366828) (lf 783712100156727324)) (node (node (lf 8560118005452542083208) (lf 9076707893861119770646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 999913480378728646) (lf 2072701) (lf 1144008871808172067))) (node (node (node (lf 9887652997286160605194) (lf 6198817661073102192664) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16711622839) (lf 137452107808836) (lf 16711622839) (lf 16711622839)) (lf 16846135515) (lf 3260741)) (node (node (lf 47832447000599) (lf 91268592222216) (lf 47832447000599) (lf 47832447000599)) (lf 125907840344261) (lf 15906676933) (lf 684626310546522128)) (node (node (lf 1315079681447600162) (lf 137448349712396) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 50033081278475) (lf 2056435) (lf 1080949679992627228)) (node (node (lf 11611185293) (lf 135250265948186) (lf 11611185293) (lf 11611185293)) (lf 14027448465) (lf 140204511576254) (lf 837768491234181172)))) (node (node (node (node (lf 9597689991) (lf 954873077803057219) (lf 9597689991) (lf 9597689991)) (node (lf 3288702993) (lf 111061680865316) (lf 3288702993) (lf 3288702993)) (lf 133055538446482) (lf 3244301)) (node (node (lf 25840603750411) (lf 7527091322972686172188) (lf 25840603750411) (lf 25840603750411)) (node (lf 8389107765) (lf 2048122) (lf 8389107765) (lf 8389107765)) (lf 16980353243) (lf 3318163)) (node (node (lf 118757524684936) (lf 9076707886164538376200) (lf 118757524684936) (lf 118757524684936)) (lf 118210990497927) (lf 128108474212521) (lf 1116971880478433296)) (node (node (lf 1035927981531660455) (lf 9224263827654508593166) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 114912724082829) (lf 140204310192311) (lf 1144001175226966046))) (node (node (node (lf 1188989886728896521) (lf 1135020364117164099) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1482805) (lf 107763280150566) (lf 1482805) (lf 1482805)) (lf 14967038103) (lf 3277083)) (node (node (lf 927837191354318991) (lf 7896026217641687826484) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819325111) (lf 9224281872839343685702) (lf 12819325111) (lf 12819325111)) (lf 14967070935) (lf 3309933)) (node (node (lf 981886983818403986) (lf 7231817308207136849932) (lf 981886983818403986) (lf 981886983818403986)) (lf 99135754491495030974873608) (lf 68727060930605) (lf 1080947480969109528)) (node (node (lf 128104984289447) (lf 127553416003606) (lf 128104984289447) (lf 128104984289447)) (lf 8707854107422429315212) (lf 68727731871803) (lf 900814488306475052))) (node (node (node (lf 1006739467) (lf 1144046255204073507) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 111061815083046) (lf 135801968320663) (lf 135801968320663)) (lf 16711885015) (lf 3391789)) (node (node (lf 1269907) (lf 8559928836122088685576) (lf 1269907) (lf 1269907)) (node (lf 1515697) (lf 137454792163436) (lf 1515697) (lf 1515697)) (lf 1777873) (lf 3424633)) (node (node (lf 122606218076303) (lf 135249326424076) (lf 122606218076303) (lf 122606218076303)) (lf 128106595131529) (lf 1974385) (lf 819740897712562204)) (node (node (lf 12483674284) (lf 7453223280784909303834) (lf 12483674284) (lf 12483674284)) (lf 999913480378695822) (lf 139105000063164) (lf 900815587818102830))) (node (node (node (lf 86321394720901) (lf 6641602569237720039448) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416524441) (lf 1622086) (lf 12416524441) (lf 12416524441)) (lf 14967070923) (lf 3211591)) (node (node (lf 1252047979033116695) (lf 127552476479496) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 125908377247941) (lf 16577798375) (lf 711647908310794256)) (node (node (lf 125906229469349) (lf 7305604285601620901902) (lf 125906229469349) (lf 125906229469349)) (lf 99740291179273090748661770) (lf 8389304373) (lf 1144000075715338268)) (node (node (lf 15906218125) (lf 7453376403172240179226) (lf 15906218125) (lf 15906218125)) (lf 16174948553) (lf 3195139) (lf 1080962874132037667))))) (node (node (node (node (node (lf 1106053) (lf 1135006070465912884) (lf 1106053) (lf 1106053)) (node (lf 1360121175547961382) (lf 8707773014585280905242) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 16309215445) (lf 3293443)) (node (node (lf 112710479093893) (lf 9297969744653746339864) (lf 112710479093893) (lf 112710479093893)) (node (lf 11585104751533025091610) (lf 1654858) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14698504347) (lf 3490121)) (node (node (lf 6715326495144419672198) (lf 7453367386077380771848) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1026932878649892996) (lf 15503777959) (lf 810727101253836816)) (node (node (lf 1026919682362613892) (lf 107761669537806) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 13826097355) (lf 2023543) (lf 819741997224189982))) (node (node (node (lf 11208351879) (lf 1135017065582231619) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 8560172045895129923620) (lf 11879702701) (lf 11879702701)) (lf 120960776315076) (lf 3178773)) (node (node (lf 96216999387271) (lf 7822230222052832739358) (lf 96216999387271) (lf 96216999387271)) (node (lf 16980091067) (lf 9224263857341322543172) (lf 16980091067) (lf 16980091067)) (lf 16980353229) (lf 3162467)) (node (node (lf 50029859676187) (lf 6124958620587021942796) (lf 50029859676187) (lf 50029859676187)) (lf 963883583378350214) (lf 9150634525732254580904) (lf 702645109250031640)) (node (node (lf 26940786663461) (lf 6125012669280108625942) (lf 26940786663461) (lf 26940786663461)) (lf 121509793849485) (lf 2039929) (lf 918826688061136936))) (node (node (node (lf 110511187370117) (lf 1135023662652096579) (lf 110511187370117) (lf 110511187370117)) (node (lf 12617949348) (lf 1359910) (lf 12617949348) (lf 12617949348)) (lf 9076798002144061472918) (lf 3195173)) (node (node (lf 79724190736521) (lf 8043735278220454035508) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292319) (lf 9224434995226674561094) (lf 12819292319) (lf 12819292319)) (lf 17114587351) (lf 3482023)) (node (node (lf 121506572230797) (lf 91268860657676) (lf 121506572230797) (lf 121506572230797)) (lf 128106595147973) (lf 13429734148749316948012) (lf 1134990677303123992)) (node (node (lf 128104984289445) (lf 8560172038198548529174) (lf 128104984289445) (lf 128104984289445)) (lf 114912858300615) (lf 139105067032763) (lf 954857684640227372))) (node (node (node (lf 5033385995) (lf 1144052852273938499) (lf 5033385995) (lf 5033385995)) (node (lf 3825655861) (lf 137450094542886) (lf 3825655861) (lf 3825655861)) (lf 16711885001) (lf 3375425)) (node (node (lf 151736094523416) (lf 8559982879317617229832) (lf 151736094523416) (lf 151736094523416)) (lf 1613893) (lf 1892581) (lf 3244411)) (node (node (lf 999903581552459918) (lf 7453376395475658784780) (lf 999903581552459918) (lf 999903581552459918)) (lf 8560226109437932765320) (lf 132506990739664) (lf 918820090991370268)) (node (node (lf 59927477723173) (lf 91269800181786) (lf 59927477723173) (lf 59927477723173)) (lf 5436448841) (lf 69827243728991) (lf 1116988373152940067)))) (node (node (node (node (lf 9463472261) (lf 1116992771199516707) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 137449289236506) (lf 11745419407) (lf 11745419407)) (lf 14698602643) (lf 3449251)) (node (node (lf 918828891648401540) (lf 9371765728147973521432) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16845889723) (lf 1900648) (lf 16845889723) (lf 16845889723)) (lf 8389369947) (lf 3293515)) (node (node (lf 1253401) (lf 7453376393276635529224) (lf 1253401) (lf 1253401)) (lf 12027664488512367419458) (lf 66528037642281) (lf 900799095143424016)) (node (node (lf 1324087979945549858) (lf 129751902421006) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 59928551710789) (lf 69826975031351) (lf 954849988058832926))) (node (node (node (lf 13356032135) (lf 1080976068271767587) (lf 13356032135) (lf 13356032135)) (node (lf 11879686313) (lf 8560199067492894195748) (lf 11879686313) (lf 11879686313)) (lf 14564384967) (lf 3211543)) (node (node (lf 113811198713999) (lf 7822230229749414133804) (lf 113811198713999) (lf 113811198713999)) (node (lf 12684992669) (lf 129755526299716) (lf 12684992669) (lf 12684992669)) (lf 1826911) (lf 3309923)) (node (node (lf 10404369013426501148682) (lf 78074720927756) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1646665) (lf 7315742795) (lf 810731500307120152)) (node (node (lf 57727112241161) (lf 7231862349700968775702) (lf 57727112241161) (lf 57727112241161)) (lf 130306960629957) (lf 136905708339416) (lf 1134999473396146216))) (node (node (node (lf 110512261243017) (lf 1135024762163740707) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638307581975) (lf 8707745999584586399782) (lf 34638307581975) (lf 34638307581975)) (lf 5973385289) (lf 3326245)) (node (node (lf 114908697043081) (lf 9298113886230101524552) (lf 114908697043081) (lf 114908697043081)) (node (lf 17114325151) (lf 9076843030437243453514) (lf 17114325151) (lf 17114325151)) (lf 17114587295) (lf 3309941)) (node (node (lf 990895282651873420) (lf 91268860657676) (lf 990895282651873420) (lf 990895282651873420)) (lf 128107668906183) (lf 132507057627309) (lf 756690503801831452)) (node (node (lf 6789194545579406164104) (lf 108861718052886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113813078204559) (lf 1144052860663316666) (lf 1116987273641484332))) (node (node (node (lf 42333143965709) (lf 6346382606463792283672) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 129755526299716) (lf 12416639157) (lf 12416639157)) (lf 67626072629275) (lf 3547567)) (node (node (lf 1237015) (lf 91268592222216) (lf 1237015) (lf 1237015)) (lf 1459212463588810818) (lf 15906709733) (lf 3359103)) (node (node (lf 1351717) (lf 8560199054298754662412) (lf 1351717) (lf 1351717)) (lf 1663051) (lf 1085497268139327664) (lf 981870486713819164)) (node (node (lf 11879686285) (lf 127553684439066) (lf 11879686285) (lf 11879686285)) (lf 14027448525) (lf 140204511772894) (lf 1144009971319816227)))) (node (node (node (node (lf 13221601413) (lf 954865381221621818) (lf 13221601413) (lf 13221601413)) (node (lf 3288719377) (lf 91270471270436) (lf 3288719377) (lf 3288719377)) (lf 119861130461330) (lf 3211529)) (node (node (lf 25840603766799) (lf 7822194192156302082076) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 135255768875116) (lf 4094124061) (lf 4094124061)) (lf 8389369885) (lf 3457359)) (node (node (lf 119307280507017) (lf 8560199052099731406856) (lf 119307280507017) (lf 119307280507017)) (lf 118211393167559) (lf 136905372803303) (lf 963849490866135056)) (node (node (lf 127005338443943) (lf 7453376396575170412558) (lf 127005338443943) (lf 127005338443943)) (lf 100344827939109294114947140) (lf 136905775308983) (lf 1116979577060089886))) (node (node (node (lf 40134926016521) (lf 1080977167783411747) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686377) (lf 9224281854147646013476) (lf 16174686377) (lf 16174686377)) (lf 119311441649815) (lf 3162395)) (node (node (lf 783713206245908614) (lf 9298113870836938735660) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4228309039) (lf 8707773038774536716358) (lf 4228309039) (lf 4228309039)) (lf 8523604055) (lf 3309929)) (node (node (lf 837756402579759250) (lf 7453160222693544607756) (lf 837756402579759250) (lf 837756402579759250)) (lf 48933166948361) (lf 68726792478765) (lf 918817891968114712)) (node (node (lf 101716168335525) (lf 107762206408726) (lf 101716168335525) (lf 101716168335525)) (lf 8117504253868195217548) (lf 136904768684216) (lf 819749693805658147))) (node (node (node (lf 7379454317793297612932) (lf 1117024657037197379) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 135802102669479) (lf 108862791794726) (lf 135802102669479) (lf 135802102669479)) (lf 8120901657) (lf 3309863)) (node (node (lf 936845489248239752) (lf 9372062995410194464846) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564849) (lf 137452510462026) (lf 1564849) (lf 1564849)) (lf 1827025) (lf 3252619)) (node (node (lf 34636696870935) (lf 127552744914956) (lf 34636696870935) (lf 34636696870935)) (lf 114912455598217) (lf 1080994217999302828) (lf 783712101566103580)) (node (node (lf 8560118009301034123400) (lf 9224281846451064619030) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8191291231262545068174) (lf 8389615725) (lf 1144008871808360492))) (node (node (node (lf 9887797112474236461066) (lf 6641539518842936737816) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12416622761) (lf 111063962566726) (lf 12416622761) (lf 12416622761)) (lf 14832853147) (lf 3293509)) (node (node (lf 47832447049751) (lf 107761266884616) (lf 47832447049751) (lf 47832447049751)) (lf 112713432342661) (lf 15906676901) (lf 684626312694005776)) (node (node (lf 99517413531813) (lf 82472901722126) (lf 99517413531813) (lf 99517413531813)) (lf 58829174300683) (lf 8389599317) (lf 1116978477548462108)) (node (node (lf 15906218149) (lf 137449289236506) (lf 15906218149) (lf 15906218149)) (lf 14027432137) (lf 140204243140798) (lf 900818886352863267)))) (node (node (node (node (lf 10134560903) (lf 1080973869248479299) (lf 10134560903) (lf 10134560903)) (node (lf 7583703085) (lf 127554355527716) (lf 7583703085) (lf 7583703085)) (lf 1744981) (lf 3326221)) (node (node (lf 43432789794827) (lf 7896026204447548293148) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107741) (lf 137455463252086) (lf 8389107741) (lf 8389107741)) (lf 14832853149) (lf 3375457)) (node (node (lf 118759605084310) (lf 9224281838754483224584) (lf 118759605084310) (lf 118759605084310)) (lf 127008023109831) (lf 132506789159081) (lf 1116971880478695440)) (node (node (lf 1035923583082487942) (lf 8707773007988211138574) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 121509793849541) (lf 9372063017957968363734) (lf 774711499381112872))) (node (node (node (lf 1188989886728962057) (lf 1144027563506122819) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 434213) (lf 108862791794726) (lf 434213) (lf 434213)) (lf 16577650887) (lf 3293467)) (node (node (lf 927837191354310790) (lf 7822347327737772490804) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819325103) (lf 8707908146763358076998) (lf 12819325103) (lf 12819325103)) (lf 14967070927) (lf 3342701)) (node (node (lf 981886983952621714) (lf 7453178237092054122508) (lf 981886983952621714) (lf 981886983952621714)) (lf 99135754527527676485877768) (lf 62129722466349) (lf 1080947480969371672)) (node (node (lf 101716168335497) (lf 129752439291926) (lf 101716168335497) (lf 101716168335497)) (lf 8707854109071898083468) (lf 13946297033705294348346) (lf 918828887084204067))) (node (node (node (lf 1812045835) (lf 1144046255204073539) (lf 1812045835) (lf 1812045835)) (node (lf 1107989974287311014) (lf 9224281855247157641254) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 14564384921) (lf 3359023)) (node (node (lf 3557007385) (lf 82472499068936) (lf 3557007385) (lf 3557007385)) (lf 104466222612656) (lf 122060556402896) (lf 3449251)) (node (node (lf 105014031999119) (lf 137448349712396) (lf 105014031999119) (lf 105014031999119)) (lf 128107132035209) (lf 62129722695729) (lf 819740898585133084)) (node (node (lf 1425580) (lf 90170288537626) (lf 1425580) (lf 1425580)) (lf 999912930287337614) (lf 139104999932092) (lf 927837185984806947))) (node (node (node (lf 95117487743109) (lf 7822194189957278826520) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711622825) (lf 135253218738246) (lf 16711622825) (lf 16711622825)) (lf 16846151899) (lf 3293511)) (node (node (lf 87421443301523) (lf 129751499767816) (lf 87421443301523) (lf 87421443301523)) (lf 117111747289221) (lf 15638257863) (lf 756683904920084496)) (node (node (lf 125905424130181) (lf 7305649321597894688782) (lf 125905424130181) (lf 125905424130181)) (lf 99740291233316286277107722) (lf 204517485248596) (lf 756691601501478942)) (node (node (lf 130303739076749) (lf 8707755000186771390490) (lf 130303739076749) (lf 130303739076749)) (lf 14027399313) (lf 3219847) (lf 1080962874132160564))))))
set_option maxRecDepth 524288 in
private def p21871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c5958bc1860e11645dfc4a109bd2ef622e85b2977713c42764bb986620c4a5dbc33506252ed612581a503412ece0dc81808b0716a42c14bb181f618c43024baf84e209825d6c4f90d652eae1fd80d4970b12ac159815096bb0ec41854b55878619f2599c309065e0c4a372c33306251aee35d83288dc7092c0d146df88520f0419646d78562178a03cc0c315ee187403c46cd8daa164a365c4f906151b1e27c801906151b061c782f08d770f041be46b380320622351c37d065e0e34183469d8692008c0294687871e0bb22f5c2b90bd5063e0b5818e8cdf004c5ae42f185c20bc2175c2e105d50bbe17082ee85db0b84176417182d605c2187c2e3061d0c4e171831282e705ac0b9437d85ca0df21bfc2e506fd0dee172837a86f30b941bc438185ca0e02331c66f0cc519963518686800b199400246418cca190231ac6650c6918b6332862c8c3f199430f463f8d3a18fa319c69d0c6518ae34e862a8c331a7430c46978d8e1a5a341c6df0d051abe36086cc8c7b1b0431e46298d8218a2350c6d70d75187636b861c8d3f1b9435946178dca185a305c6e30d95139635784e489a31a8426844b18d3e1342002c60b000911c625885b9091e11c2598c16d031d06360b6818c862b0b8c18a422387d2088a2b1c4c91709021604285628dbb12fc36e4b2780322d52226c16b0899184e01686128d871184598466d802a1b0a335c277164d196e24f8b3285a30b4433586df0cb5184616884d10c2219b2333c66705a12ea60ac80b8960300a419646f1818e023a1efc16d16010f661ef84d707b1196617186588cbf1bc432f465982da19625d3c28503ca07825d2c20f004e02fa5d1c1fd03c12e860ec8045016d2e361078b8c973f083c01381a28bff0a440f145438bae150a024c01f00910c462ff8310973b10ac18a405b80c6016a5cdc3a3070d2c4e0108b12973316a42c94b4b890e0e2a36cc6c10db105d60b581748de7004c583469b85c60c422f4c16b169511c623885e90d361a8c3794b97803206125cacae10ce52e4e0a1807483230b8c0b681909723009406c815902192e3e06c8159027d19f6171867c8ca7194c0c74b8d804a056405f46b18d62139258ec01100192bce00e8b128d57005c18346238d562bca300c16d1639016e0aa80a5000a1804311405980b6001c02c4563855e0542111c2230a22158a5c5c23101a50da6200823901a90d9e1b384dd06d12e2615985e08dbb0fbc36e4b8787ee126c26f4b85820205a25c1c3ff01a52e0625185de96ff15c45b14b4d802613c45a64b7d89ea0c1a5bdc4f506152de626984d707752dde22d84c516eb0fc426f4b5b85ba0b545ad4b73804a02da5b8c45f023d2d060128b408cb319640c74b6f860a0c2427a83ba96a3083c0f14689868e2d42312c6250cde1a225b6c40900192dae00784b896d3003c0064b67890e0e225b2c1e501252d8e27e84ec96c3004c1a4830696bf0cb419384ff06d92d761a4805696b7141c10a4b59879e0e2a5abc40b07112d5627c830896a719ac1684b5189e21482330c6f10cc12d3e013800c8dab1b9436a4b4d86ba0c1a5a5c2f1167605ca353c67105e114ae35384e48a5314ac27385288dc31b84342c6c70d092d2600a800c968f010400646c58d061b7c3624b4580222baa5a1c1cb03092d0606c800c967f0bcc2134b3d95ea19ea59dc64d0cef1a7433b40498092003259cc2ed0ce3139433886e30d4d2cde27b8554966b0b94032837c962f056409c46998ca2185637186148323194c0c846598cb22c5c189461388820cb22c6c02d065912e606e800c889b08fc0ba442d8996137a15dc44d0972162415d82d10cce184c34c842c856f113413482b70b1a0b442d5860f0cd52cc61fb8b3096670aac098814c96630bcc1b24b2f897e137a2d2c3f1097e1bac2d284df0706118418546ef87fa15ba375c49909360c2a36ec38307ad19a633482d08b4b0fc42d284de8d4b105c20c8575091516961a283d686370c6c00645a18b4213ac2d246118c221a92307c60f0db91976375865c8bd7099c2c782d10bd6199c37886ee8c7318e4317c6e50c5d2cb623385b48c771b5c31d4b2b89e20c22594c57109d92c9e0bb8b2585520902591c4ef09d92c8625385e282c30b040b046e78dae1b9a58fc34706491b0e0fa808a8d2b1b0c37886948d731b8c35c4b1d8ca60632354c6a909c92c6e32a86318d8218c233fc69d0cfd2c6632286508c1b183432c4b178c1a1a02310c6e50c412c5633f869d0cad181630280049627004c0064b1181b60032346c6d70d192c3e02f8b0d85e217ee33885fb0bf317e4002464f8c1a193a585c01707460c2a584c05f15d92bc60028af102e9189e3718626825b017c0a1812c960f007c0064b05868e1482329c4e50ca61b943544b038742154a580c1ad031d2bfe00b800c95fb050c07646ad8d5a1392322c6e30c89186e371861a8c031b5c3004afb818e007405d4ae795ce0e02347c69d0d1d2be6014800c8c070dfc346860315ef18040024ae795ce1a32345c68b15eb1b8c3384af385ca1392304c4e50d5e181e304860700092bc632286e30bf12bbe03381e907262bb60a1807a95d70074006467d862a17fe33e85ff0bfb17f40024ae98dca19f2573c60315cb1aac2724ae388821072570c6e50ca52b7e0b681908ac30fa411185110ac1) (ReplayFast.packedGroup 6 0x19743e5455f82da291a129cce502da13cc64f81890376005400c8947072a28f210dc28b054e0a8414482a519ca07cc2c3855f0436094c29f865d8a8221622afcce502da13cc64f8189037600544f08a49128e050c2eb877884a70a2c15382a1054a33940f9816d0436012c1078a46843f01b44a3421b852a0b4c0b687c30f961ecc3e887b705a2099c3ea82b904a61984333855f0bae2b6a025c2d9052a0b6c169816d19c207ac40688370ee61ff4168826710ba0ae412986610cce037c10d821d01ca1cf43d4871910821194025812283d70a54169816b043e14f40f588051076204432e826705a219a415c886499c301a4670853d10661de441d806d07de034c3904ce180d220dc4178ce107de034c38c4d03999632541fc882a9a030a94045486386660bb242ac4cb0bed2136407884d0b1e218a2c5c80d10ba162c42a41bf804206fc0cd4c418a0e310201fc111007d33fe2428bde99fb078c15181de99f7082411981de85a3132c2fa426b851204dc0d9c2af03c100ce0b5816d006609ac16881b299f3070c6244cf7871600bc1c38cc919eb116c5c3413b82a204ea679c28b03c104ce019873c812307f45d18091054a04cc0a64cf1873e0d1426f4cef8a0e00bc6774ce783be0af41388ce699df067c13881e3057a33a667481e299db13240b4410587b200bc16384cd07b20f6c0b4850707e204141954ceb83f20782674c1df19cf08bc15182de99cb05ac5114ce3837614042934ce18ee601b43e54cdf8336337615e81e299b707b40ef4cd9804e333a66bc31707ad33560a180c30df1334e08880c30de93346061870e999f083c05b4ccd8aaa155c15684a70bbd332e1f9822d0ad933262838328998f139c2ad8cc58aaa330e1fc856c99830ff42b34cbf8992058a31ac0fd062a18d43404cbd88b232ee26284de99730b04261813502c90e06298846f07012b9e1728ae6996f031c00786f1196b0234659c2af029932c606b8caf8456077a2cbc597166516d622e85b4995b036c2218573083132ae0f181df054608c41004ca987420e1a653c2b10aa21782652c46b0502048a651c45b08d2042a650c46b023d327e2798182993b0d642934c9b890a0e22355c3b30d5532660ef82bf03c1325e24d84a108351b7e049808d04620352123c6210c5e029436f80fc848b091c16c8244992b15b42b3822d192707c40ef4c9183be067c0d181f104e20b7a647c5fb05dd32361c68c8b87820e1a44dc28503c5221e466888701c2226a644c05d0c0d2cee1778b3b02e5321e1d18b4c976b0b8430448938776005c1da4891990e0bc2439c89301e221ca438c89101e621c2464c0c700a5209614881e08dab209446445938d3e1b5428a8bb50b25321e0b586708ca705b43294c858406320e0d7818c904b14f445746f1801e1bc2312c625067d1fde3fb857910491516350854499030cbc1774c7f805e06822dfc1e107120a1423685be98fb080c0ef463982aa018c097863901f931ee171860898f3007425c4c778042003228ec0510a3a014a187c429061d31d6017832a98e707d400a818498e3008400881b900ad31ae0088c6a8d731ae42a44c6f8aea13b2636c1ad031931ae0dc818498d308fc0b94b19835a05c458c818c8c070b943014c6780462da22c8c5a90b2131960a8813898c710841774c61884e106262fc67f0d35317613081a098b7018c3034c5980460caa62bc1fd03bd315633882ee98a713dc2764c518046003232fc13700fa02da03cc05d00f1081e32f8206989f05c4626c64715c22cc2625c3a9070d3126010819e988f0cc45ee4b3d967a1a6a5eec69b17ba19ea59cc3311671122e24c848a988b00641834c43845a15aa620c02f034530fe1658166987b118422c8324987715d424480dd083530e611580d68dc7080c3714c3788be048a5f9c38f17e530d620f846d0835303627981cb06a630340c2832904662f62619c0db138130c61288b30985f10a4616c41f083130ae2148c29883e1052613c48901ba2f7a612c2db05ba090a611c42105e130860b280be983f0aa411382de8d1b0b943464c1d8b521602377c01909f21bbc11b830718370fe42b74c1987260e3c4a8494987260e3c4a446d9846615aa32ac6d90ca930562808c14982f0fcc1944c158376067a609c27703ad1bbe00c84f90dde08dc119818498230fec5c54c0f88421b02606c4f303960d4c2924c0b88520caa604c38d0615301e2148314980b139c1944c0389fe0ca2600c2d703b12f2e1ae8bca97ff1104309832b07e20cac5ef834f17c91a3657b8bdb0d1a1aea5fec575083610642178be497f7174c2e582a70bc52fe615685e2966709d42d946a387861a8a132c41b082a00242148b3284c7099416a82628d471a8c34d4bf786620bb25fac20315bd2fce1bf846d0836107c1784bf1835e2cc25f7c4f1068e0c1a35dc32f0d752fb6128897697d711b42148bde97d309fc2d94be797c2106a5f2c47508fe137a5f1c5d10bc60b4c2fb46b98d7214aa5f0c00906152f7e2ba841c97bb2bd417646238a02188a5edc5fb05d9188e0e0825503410df61be868d0c452f661f9856a97af0b5c16e826097ab00bc5e24bd380260d241844bd186860ca25e7c4ff068e0ca25e6c1ab02e12f2e0098b2a97930fbc1834bc589fe2f125e3c25115bd1a5e34b84d0978b0d1c1954bc389e2)) (q (ReplayFast.packedGroup 6 0x7cc0f682df057a0a3c160828d058616c40fb81f51056157c0dc817702f209a40cc800d040e264466780d707ea2e92103c5690abe310416f82b5012a0344258821709a6135c25784d5098a12fc2f0814f06d6086410380970fd61fbc3ed87d90fce1f8c3f08267053a089407b82ba840f1e043c987890f22112c10342178abe310404a84b107b20f7426d84dd07de0fc42f0814f0712103c06d82190242085c14d8497012e15e43cc426999ca157c0dc81f303da0b7c15e8c41058207d45cf80d104d2137426a83dd132212c6258878d0c221bf2258c4b10e0a028c38944b1812e18443ef42698abe33940f981ed05be0af40d1802b03ea06e45cf80d102ee0a3c160828d0b6207dc09085dd042e0a6c24b85790e421e6440882690e89125e3c1872d0e0e09a43f8429b8e3a1e54407874104d3025c0788976842f1fac3ec85790fcd081e10b83ed040e21944028779109e204414d85ea840f081c24b848f0edd081e0b682070961099e13382691001086638c87050e161be438787210e3a1c5c10c829f0a1a0ada2d8c55f188220ac2d88b9f0346002c2db8ce509b2137426a87c908ba118c2e483dd070e1a922d8c5050b6120ae2af8ce509e606ec280882b0a461ecc41987fd03be20360f6880c8ffb08240ed87fc906707840f181f303da20be10682de905733942af8cfb09e61ff40f9880d03c6083416f87b303ee310c1fe8ce28f6714040dd84f304f609d43d98186901b07cc28081bb09e6076c60a819d000e0af40c3826f05bd1ff60dd87b789e6163e0ef81e10f6e327c106826f0b1d1f460fa87d08fef07dc27b85568fab13fc27980110396008c0c281f7181917d63e585f48fa3077c0f08c9907c91d6625387588be708ac05780d28b9307d40fb83be898313042e485f28f970b3416181e28f93119c2318b268f7f0b1466e4763859a21523aec01909f2138a3accca70cce1782365c6cb070d1d46116856e8e0712f426f845b08b22c9a374cb77098a2c9c22c84de8d97006427c86cb0712311423084bf09322dd2330c3870c830e2c194832d0c7f12f467a463783ee13dc2ad461f899230fa308c09b01321e022e0cc9904290f9600a81f518e6012c1f281888b1f0a8416f4547800e138e0f081df030a062414a82a109c50f9615083e489c70afc1f2c22905bd0cde2548150852b062413b8184843b151c30f86be839300440e4818682fb0ce4176404b83ea005463982770311010620d8459088d0006308816d0b1e33940f9804100960f0414a800109c607841c3838b050a0a9414482a1054e0a2c1c6846d13c206245248015002200644a388ef147a050c096875d0ea21d643bc86370c7e099c30d8af50dd201dc17682f10b820f9410e8337092a05f2308c58f19ca07cc020800102da138c5208611050a0a24150828b13c20624524846f002a00644a38a3d072204b41bf86410d2118463348ce48b1f010467286110b1e065467e458f99ca07cc020858f0cc1197638187210a7a1c622c7cce50082184432e8b9f03e61edc0258ce503e605fc2c78019002a0f0416d81e1054a0a2415387bf0572256c3b187c90e1e1f2c53488f9067229e23e5c901066a2a3a3b1c98d12f6236c4c4833502861d8a3e4c0c312011efe1e0821f06ce1554196845b06da0fdc29fc53f152919760cb865c8c2307cc1298182857300bc664421f87fa15b20bfc01103721efa0bec4bb05721842020cce50082139c10f81a102fa13dc16d81f30be22e7c0f082a5051207ac068817f13e2263c47f8cd512b105fe672804103e6087c2f884e7173e0b6c0d0817d03c20a940f580d105160a9c0bf800d09e613dc2b484f900960f0416c82d30a7e0ee41c5849b077e135c26e83f70bea16dc664840f09ce13a42d18ce509f213cc3e5884d0f921fdc47e8a79066629b23e5ca9f12ba1f0e2eb87c28f9316a442647c38fa21de40368720843f33940f984f909e613dc02583c105b20b6c0b68a4503c2087c152828905420a9c14581d713c229240c085d7002a1de40a18946843f33940b68a3d148a07cc16d82d319fa078415282a7051629242eb87d10ef2087c4a3839500da20cc39083b907f60e2c24d83be843f339433680c70429010667284f309ee0b6416d816d000e07cc67e81e1054a0a84153828b030206545228a4903ae175c02087d10ef219b410f87208f7f061415481868f6f06ec28081850f67001c0d04773805e0cb2025cce502da07cc02584f70cd20a8415381830ab615541c68cfd1a061cf60dd8a468cd307cc0f04667854e0782330c18904a70a840f0404b99ca07cc16d804b17b215ac2b487c307f21004279882b0b161c4c03889590a82094c156883a8097012c67e465d83e6077a2f8cc6b037216d627381a0877b0fbc1ed43b9877a136c1dc453f8a7e20bc3df853d1065162e0f9858a8b1f0b6c06880d5002a0fec0c482ab0125162e336801505560622025cce503e607840258a94843700445d941eb8cda0054049818107f606e406a404b85160a9c15082a519ca07cc16c82d3043617c429f81eb101a1f2c42e855f041e012c2c7858b109616d40dd8c9e83d733940f982a70a7e0a2c16985f105420a940f5853d0f861efc3ea83ef0abe083c54e85b90f9212fc1c183da83d714fc16d87790fa220ec0f58ce100da02bc390453f8cba14fc29d87d08cbb) (q (ReplayFast.packedGroup 6 0xcc459d41f983f233ca5aec3a709bd2d562428c9b0fb60e9c5fd4b1788da0e341c44aeb81da11340a08b648d47019435141eb83ea07aa571c2e117b52b6e15e8260953f01945aa465f800e197a4aec4ff17fd08960dc822487cb0afc1f2490399ee1dca46dc34319e123260b586068bd30b842f4489b85c61e0237ac3a10de922461068cde90cb1e24658485d99de310242cc4f1193921561048cda8f1b003c464445785c62e72136c45704d90756013878c83a7075416e81d28e0b0d64382470f83ee1c3a427c0db15c50e060338380909b13cc671466f804619ba3f3c4f70fcd1dce28387728abf13fc2af456789ee159a29fc2cf0a7d212e2838c748b2f11742cb46ab89ea1aaa260c2c3098121062538ca6907713e462246238056188a042c4a5010920de2558b88905711b4214841c90430ce417748118342068c0db81b5105d203e13e811e900b0fd406948018a0e13b2124c2a104911fc621583128fdf114c28685aa8fd712742ef45c5854e17142ef47e7802a07fc0c247e387e20e1a136c26d0b5507760fb81dc8fc32bf431385f88ddb182c2c245938b52164a331c6630dd91f7e2b9843f08391f6e1d483888b6b14b42da47d98a5e18223e1c5e30ba11ea61d1801717360e241b685a5060d1e8606d800b0012070c28081a100ae149c1398ca08f33002c2428c9b082a12843cac4b109bd089e11382008f27127c65941938ef2064a3c8c46502451e36107819e8f1308c406b478780c600123c1c3a107111e060b680048eff0f1c1c5477986560fc4196476f8a6e16123aac11d0e97117c23284148e8b0e241f7838a8e830e6c5b3456380260c12080c56308be040416a811e8e67126c1dd469f8d3e191a396c34918b11cae0048b168e43126c59383f70e051c76108820b05bd1c6600b8b5c8e2f0e8c1c2471389aa135c5af470f89ee151a385c1e30ba608442fb470787de15d464b857517be32f420d470588462caa37fc6290c951bf60078aea8df30b8444846f5995212fc1c4452589fe0d1c27885248d6f07a40b8465d8406226a308c029079e02e22f9c32f00a517c62eb8421047e16122f0c57309d916d62eb86b88b630fd42f9459d84ee09bc0d0444b867216a4177844b0a29159e00a81ff031104de09b849f02a1157e1a98023065114fe26781688963118422c832a895f0b24263859d0bed125e1568b80889719dc35b436d879e0e1a1b4c50516510d9e22e85ae857700ac12c81a2853f108417780eb053b18b433c429b87fe035213dc3f5097e0f7210cc4ab029904ce1f98566807300541d481ff011d00ce0d082c504de307a000cce50abe00e4104820f000200cc41981e103ea0894099802f105609ec27c821884f73394000855f006620cc01c820903c2083c0fa822501a204cc003802b053909a627c8186826733942af80390412083c0008033106607840fa8225026609cc0d08507105609a413c8187003208661b380d1151e256c4c88a7d12020cd466841338abe3394019883304d200e4104820f03c207d4000822501a220ac14d81a10a0e04cc547895b1322240410c80c306ce1bfc00c850f030e09ec38e41338abe00e4104820f19ca00cc0f081f5000220cc11280d1105607dc2b4813312010a6e2af80390412083c672803303c207d40008833044a034414d42698abe00e4104820f19ca00cc0f081f5000220cc11280d109ce0684139829e844b0084008822504f209cc2da818684cf07d40f0422580a22e0c638419386da0caa000c55f007208341048ce5036e064c00082de8437264410bca87078629f201cc1e3006720ac2af8ce500660824106820f03b600e416f800105420a9414482a70516064c10d818303d613dc0688569042e23fc48287c311b1085e10b865d12b6030c4c84217931e256466a89f08073157c67281b70072081c1b480d101aa005463984db07f6060427b8bf90a7d081e010821b04de17c201ccce50abe085c0db803900420044028403999ca157c10b81b7105600e400a8c730302139c27c826f034200ac017820683330ccc5ee403999ca157c10b882b007200ac0cc403999ca157c10b8039053e0a5201ccce50abe085c0db8019053e060c137827b0342141c2828367044a23f44ab803913190896133826911f223dc4818331044909a601c826884cf23644a9826712b90a7e2af8ce5036e139c0d0829b84aa066210bc1b704f209cc0c08183000e16d2019c55f19ca00cc0ef81f5042e001c013802b005e008414d41338e3204cc3d4429b85ba03442af8ce5036e0a6c0ce84e7053b061c13c819885370b740688ce50abe06dc415826f04e6061c27c8367043109a64c4899304cf0cd4112c5a910410866480895b0072264210bcce50abe00cc0db882b0336067c677826f04e6095427381c9030e0064103c367120229f454789c1066a0444399403981861bd438780390dfd0666480899112b6334c4e0403383be20ac2af8ce503e607b40fa81f705be0ad415e828f05820a3462085b10332066c013802b004203442b489910962081c1ee84d309aa13142f0814f02420dac01942078962157c0ce85050336008401580271882136c26b84dd07e217840a78121088e00ce10c8207044a00cc14d80970f0e1dfc3cc874b0f22143c14f82b680671fac3d087550e560a7c01942078fc6025c3c9419999ca) (ReplayFast.packedGroup 6 0x28f2692ca2109f229ba68fc03b0002349c69e8b888fc3017c0b5823f0fc131d61ca8b0c98e3278451d897a961f0e545874c5580be00125c4c947147624a20d9c1e9089905260a482a5036520160298057046a2012467c39500be2b8a466c2330add0abe02e800480770abc27c84f1074600ec04a80dd18e204c201dcd1f007523162eb88ce910712141c5467588423152336cd25071517c6198867f0cee34e224fc2030782016a0f5cc99093e33c40f542af855e29c21d3cb8900c605541e08af715e20e2c31d81e508da0784142812e855f0abc0fa849f01ba099c67881df193207ac1cec1f503be127c06e826719e219b41158c9909e6002451d80c7015e0e2c242829305b2341c0ebc1d703010abe157839d074e0e3412280dd043217c44c8842105e219e4316864f1446108406d8009047e34a422680ed021e07940a081df0116310c05580af07161214207840b0bb6231446688830daa26fa2f8c0dd055e0e3410c8001061a0b8c04a8c7508420bc4586867500c61abc4f889f70be22762103c65715bd07ae336822b03ea002410a8bab03d6081c68382428433002427783a9189607f45d18c571996086265ec38d15d514d6210823f0a691506210823f0a810abe1868389070e00ec157847d012a32f2691cd270c32348a5c4c063171135060d58c4d989a05ca5c4caf11712016a69fc0630c1134f619880630dc62b8c3408c8b871a322c34d4d3b86621a0433c8d398d3632345fb474b993612141c6874a893f00241d38389093e024a62dc2e318b5139600084e49a6f14b45594d27835a193432b8d2182e22e246364ce7834609c40cf40a587820292667c0c700a11b8e17187868c43095c0d140a58016188431780a50dc603f2623c9f301b2270251dc4e71473083c5cf81d519ce2d424dac1a500a119ee0cf81a304e2076228eca1f035e284201dc9910a3a34844808a3914760e1c1e083890012036c20582af018202bc01d832f066a0c14556403b8016139c34d867b0c2a191401e803b188e06940d8819f022226d251dc4f114e128e66908389070e333c1e0800100120abc0578c9b0816315c17184fb060a0cbc34d8ae90d5228e42968a3a9a430e1c1e089010666108459e429f82220a7a68dc20f03bd311e00481ab179a348401e413180120e241c382af07ea035436f82db0262346a3a5c38b0782311a157c0090e960226047808d055e022228ec0dd0a391d2e00483890262023228ec99101ff13a40638d2701fe347c28e8d3707160f443a58b5c9a6f0e0c6924c7197360e8c1c484bf001211cc2058c7109be0d6c2b140ff8016031c6938d1f0a3a03fc08b80b907a22d7228ec00b00121472693c0c700120e246938cb69a6b06c460fc8c9183d1bfe07586ff18d134ce1998c629a63117c08e4afb95f6134c26b84d5196e34b417a836309de0ed2696c0c7001600246964d2f86661a6a14fc333053d34b63c6880f901e015268acd2b1a2a32da695c4d309b60f52694c23f084203ac14ec29d05e1047e08f80509a4b002c6924d099a1231a2693c49f01192c8659085d09a4b031c57d84c301712bee0058afa9a470cd40d8803e9a430794060808e9a3f0e8c1d484fa95d7002411f8aea8bf717ec4104afb818e2bec68ec0b905960592667c4f1145102260a68089199d346e0a68081199f127c1c4411f8236047c23480549893022c04784a90299122e25f848a8b2f00bc2af81c3189206842cb8cce9a33110419548dd835a06ac46e4d1796ba137c1e383868ce314bc3384d1587de0ed2689c3cd16b92eae0458bab0125344620d841d1a1f11642134d0d8b0a182c685c0010a55342630c864c9a0f0aa41294d0582ea152435086489a070cc41708c5497eb2b845fa81de8cb7196c0494cb18d020c4a62ec52f196106f616b82dd037a31721afc00f0386033c1af805499f70af416f4b5d873a2d7267bc3cd08721c4a638c39d070e0fd46384cf3857a33ca67ac2d305b60b6413081d9034133be27484e719dd33ce15f8c4099e30a940a64ce58b8e339210cc55901260a9c10c4cef885e12c420c4ce5854e177a671c22903b133860d8844a99770e2c3a28cba96d7134c26a84269153136c26e8426914b00840d04881917a22940798880914f130c0b1488580422daa43bc877115203c444245418a5a150243bc0f701ea21da441c88301e6229a66ac41919aa107266fcbff084d336e1658168999f0c5c6678cda99bb08ac06a4cdb862e2f642944cd58932109a669c43909bd3346217834f1095333e1168528999312742ed4cbd87ea0f7265ac76f06a6157c0e183c71892068462185970a5132ce13f85b69963019c3044ca782d61ac432781ab179a2e243004ca18c9e31a264ec1ab18d131d62748b55090a0e2c3a284cb07b931c665a808e98b30ccc1774c4588f20e2221bc02d069e10dc1954c1f8c9a05ca606c3a918961f6c25f83dd09b60fd40484bff893212841c44bdd835a19525edc067000919561288b310caa2e6259ecb3d05dd2c1e06d800f160d2ece0d58bcd031a2e260f28c7c8e0f121464d870707152d9624c84de8edf008c1a9832a8a73019c4bd45358a8214d417886790cea193c357876f02e914d629c853502ea2d942c2454182d60b8435686b10df21abc32785850a8205d25c1c89b0d612d96357864a8d4f0e3c3534b5f835a)))) (q (q (ReplayFast.packedGroup 6 0x10841228cb501da062c06e8131087e10244fa826304a222ea098c00b06560cbc59d81ab035a238c3b7837481db05bc17380ed01ba278401d8cb509ce002c2468a3b00ba01946a188a70432198427d8cd1026103b6210823f02d60b8430385f915e22c343268627071a03b457580731a8532d606e89ea8263344c65a8130991f04440754c85867200fa63dc52f14b9091e00581a1033e092c1234c718076295451d8998976b0f4c1e584de8f33002c273832d0ef213a43cc4b9d8cee1a3c35dc6bb05d91e661e6879896bf05ac5da4afb800200124ecc1ad1a41233e02f89709197017c49648c783ca080c58c48c585c20e5402e8b0c825f0b8403181550c0a2c3431e838d07120e1c23683c1025e197402d488789ce002c03546738ce6120c23c8d168b2f165c3b747d980c62b8a36ac2e116191b061c7852f09ce002c34646978c7a04ba123c203048d19ce1c58d130711127e330849f10b9190e1c58435070d190634b83c485a301ac4c242c98b460b24168443587060ae431f8772853f10d4195406b86da0f3c320403b80d613e414f862d053e01ac27984f700760004315826d0fb217c21dac4d909ba0ed465b429f80760a7c03584f914d603744f4806709ee05bc692852f074f000463d429f80d613dc14f84f302de00ec1718001151a2a1406e83310842190c611429f853e0e3c17180010ce6019c1d3467380020a7c1c7852f00d613cc4d48374853f00ec453812501de01ac279830d00022a0c198842105de233c59e86730cf225541e08ae10dc6262c0fa8afb1476077c47d8c85148101ae14f806b00760b8c0008a1d144213d427780dd1432287c4ec84210662190e0338c8e853f0a7c619462d81b626da315c0db137d0a7e035829f0c8605ac17184e7001618ac27a84ef14da037431680670bf2191463481a5035a28f40cf82030a7e28ec4c3462b82d60b8c273800b14de18ac06e862d00ce17e43228c69034a06b4522819f040614fc51d898e8c870a7c0b5806b05c6190c1988421047e0bbc59e8b5f0cf20f0c5ed848c8c8705ac17184210d8213bc1ba80670fc218142fc8b0d0c86255a360c42102d603744f880670fc218142fc8b0d12b2190e3148645197918b64f484f513e118ae27884f515190a7e035862b0076229c09280ef02d60c341718a8509ea29ac11f833108420a7c1778b3d0fc223ec33c83c112aa1b8c57d898a8c5700ec045ca8509de2a0a035c08b000200ec50e80dd00d627622f8c0db137914661608164828b13a40b0408b81160514680408b811613c401d88a70a5e0dd40b582e30a561824322806518d206b4246c0dd18e10dd606e89ee811700ec045837514d605144db80d913d10dd61ba838f188e019c0b585f086eb00ec136c0db1375022e2998d01011613ec28580ef02d60b8c31580dd12a227a4033823f0c0e2bc432681e518d2077c101853f130e28ec4628a3d035623da045cd01011605160b5806a811734041c7853309f6142c0b5803b05c6002411f84211a5209143608b0d021e19cc33c806115d218b43278d4301da1134575814103ca079c04583fb076a1234250849b094e051444388c70c861b541ba860f0a322e7413688ca9a0300ec54348a781ba27b2349c28f03c51a0e2748bfa86830d0434186928a7f0b8c1e1805a82c3229c0b0853f0ba531d66808c488cc728ec4c042878cc60a1a59ccc7509ee2ce263acacd09e628c24cfca5b1476267a59cc4ef145d01ae033806a93530b8c59c429d853a2bf2462c03b061a2312353c4210d4d231668a8afa8fb30b8c297838f167101ae17187d8807700ec03580dd135231d44628d3d00be276427c89e898eb308c02f894309ee2562611c9d909ee27c2462c2e7135201ac01d85331846017c4a184f312ae0cc42108b3d07820e2c1c38473090a102c66483bf118a257a611c53305ce0374035803b13b213cc4f7833108422cf41e0838b070e11cc242840b19920efc4fb88c587ee23124d4cc2309f226a45384c2380d6288a4d4cc7509e613dc000803b05c600144d4867912ae308c5464c75800201ac01d82e3128626a450f84ef1442108463a4c23872a308a655c3fb18db347405d4b8980022c324d4c2e3000a34ea2f8c2e3074f108458642af834a043c2f8406b874e036c03580dd1352017c0b582e30c0e193415781b3136e13d44df43a780d600ec06d893280d72e240b582e3007603bc035862b01ba32ac27a8c6d00be17e432286071a4e06cc522823f14760e9c4c74c6d82d605bc00589f1047e07a40d98af10c8e01745708c7118da25ea655c0dd05c601ac5c4862b02d627a402f823f0c0e0e9c6938d388c5705ac65584f109ea03744f7862b151932ae0b580dd13d229b402f84ef0bf229bc32281b28c5708fc3154b8980d603bc0b5816f00760b8c00580dd1a8635144a884f5047e0e9c4948b89035a31a43238ae118db31b410181df19fa32ac10080b701760b5c6a3c4cd02c935164a884f112ad347e1e08c068c57017c0f48af08be30cbc02b406b82d60b8c2f8806b055f0b8c68f864d01ba05ac17181b313e213bc4f78d3b055e3512035c62b0cee181c11f806a9a3f10843f0406b884203b403582f08be300ec6a385f11a3d351e01d8d4709de255a6a3c03b0a6a25626a2cd2718e1347e68f8d4381ba24ea69ec94309f2254269cc9871476) (q (ReplayFast.packedGroup 6 0x20425483ba9a2b12ac2f14d138556054267dc26f19f51a665f881af0d323212440c4ff09d921de43b8880987f0f6408284cd187e3102681c79507b909a600c826898e32ffc6384d01801e31da667c54f0db132f605b8d470175066e013819a996f119c2d7416b82d6340a5c0c5570aa60ac45c04cb589d60e2420d841d094231c622c8cba86230cd41884c5d8932116462ac4bd09bd2fce5f9830886ff01841c8837e98531d14216838a982f18fc1cf8b7707152fce185863f08352f0626283da8d0f2f0418446718ce21a1a5edc34b182e148232cc3a3060d0ffe1ff87888bd70ccc0d58658896f12dc2f54a078042281a3ccc79919fd2ebe1718606837b14040de4b5585ca2f6a32fc0090cbd2576016895c8b2f141c2cb4b3b8aea2d52112c2dd04491c8639086c689c713dc271435f80420d7a3c6c01d0f191a76009869c886f13fc21b476f89fe1dba02ac00f018e007402a4b398a5e2fca410cb9f03aa2d4410982bd175d18865f88b95104103a631480e884271414013820f0c42084a587c1ad189d2c3628184ec96030d4c2934aeb87fa1b6256ec06313410bb664682ec806713cc01948a58a02070c4524ad7839600440c3421383aa083c1098ce895a70f3c580406b805201aa519c67f1915283e5bf8a9a83ff00240ff4a0d87220cc44ab45d58baa07942ad4a0782fe06e463581ed13fd277e00089de8b4f169c293421384b6084c0d149ff91220b7a4fac52713db08dc2b549df85c23152019c5010065276e5cf81d50f7e2eba4ecc531157126d6570864513b1267e2988a0e931301944bfc05d12a92536030895a8cb714c454e456783f60a240f041ff8fb60ea40ff865b0acd25061fa823501a917ce08785f2859f0b3c2fb418f835a18340c7492f86a20c9a462c391129922ee569853115b91f6602e894089c700240fb84e28dc30f1c1e684df08f70e9423d8388873b140c59442d180c627ba10cc5f70b9504be61987d90dc20b4427f8503048e08640978a9b151e14b412881ad153a2cc45ca839c8fb30b442838a468dc3091c3708a868dff183432789d8873b13ac2428c9b07160e341ce449f8a5e19e4348849e8de3002c0048cce8dc308640b582e118b91b0603181550d82181234bc06302aa1a5c30242c98592167a360c63101f91aee3e889268d4f017c031892e8ceb07942a446638a5a2b5a2fdc1f5031114ae1a5856a89f7167416f449f871e019c35d4033982a06ec0c380330309123616185f68827129c1df4339841e21720b6c16d1a7d086606e82d1067208644f9439d873a0bc210cc4eb00020014511812f0a5a2a743e8848512b60e2c10c839d863e30a2097c00105c214ac3588af50f0e04bc4c8433f97fe105219cc00101ba0b844f98c5d150d0b4606e89f305a20004002800b09da1044209832b065a0e2419783cf071a1f644c842d1800a0b44296852f09da15d454542d1800a13b4000800b05c21044195832f0ce907ae20884ec825f002c1e7836d07160e3420782ed065e0c9a052c10f01d1001661980a5000a13dc0f5803b05c232d453d806708420e3c5c440a5814a05b401d81eb196a001427b8a7b0842086453b8953025e0e744c4421985c22c3a0f5c1eb000b001451141eb85c2037427b81eb043213cc00084e700162a344f8842100ce2f6c2fd8b0d0cf223fc1c6839105de256419781f50652077c37883c10406016c4c7429d8542090a076c00101d907ae10c800103d6091e06e89f2843303744f9842100022a1c443812f132107ae03386c081ff0ce457140ed85c21a9a052c0a501da03fc52084e700160b4207fc03b147d03b60528a4100020374210812f13cd029605280ed01fe13dc0f5899f09ee221c4c741eb884207ac27b800101ba001417084e71672281c03181550bfa17ec12381b9123107ae27b800101ba04bc50640ff81fe03b6052800101ba00ec07684f7156e27fc210812f18e103b600080dd000a00ec51589db147625fc210812e814b03b410c80a514762642052c00105c2139c0058095084223140f5806302aa1e1c2fe8679014907ae06e89ed1a8621740fa81eb04cd086607f80ec82631b8419f40ff800a198c000800501fe001417084e70016127c51940ff81ba277a076c001007632d453b8421147604bc4c440a585de0cbc195832908520292075c23f08420a72002c2e101de03b409280ff0262123411f8421000a1f840338991110e2554075821911f503ae0b782e70012031c075838d011e32dc0fe84d909f60d4c696448d81da1bfc0338004853b0e4414e40eb884208fc00580091a5217a408789b4800b108417087e1084208fc0b582e10016002430380050bf22c3432686790c4e0e3463482ef01d62bac0d2832f021e044424646ff826203fc37f888713211bfe4c58a3b148104c6076816b05c21e1c0318679026205ac17085f90c4e181c326800b001208fc21087e118d22c3417780eb034a06ac1c6832f021e2bac246c05711b104c60b582e101da018c2fc86270c0e19342fe87870cf2055407f84e70016002411f842118d20bbc07581a5065e043c088824700ae23ba07fc0ed024a05bc170803b047e10843f0813112a6018c033898914ee28ec07f8a3f11f208660d581110dfd04c6210816b05c200ec3f08b0d0c0e17e44a9838d0c9a189c57540ed82de03bc01d84e7047e) (ReplayFast.packedGroup 6 0x146a27dc24510050a86150802f0a0e33cc69e84fa9b3710e43c9c42509bd18ee02f863a811b02343c9808e888b140c2224bb98662366c5dc4dbb89e20cac1948d7b1b7313c46af4db787f21a1a6dac0db0866045c0854b8f8e562e3c15281509b6700ec0064ca5804a2bfa2d1c10b194a168a057c3f5015d15c628285708b17162c624414d83ea1f440ef8005029a00326d8c3fb0aad053641281f91892029c1158bab01aa136c0a64daf80be0b8c31d4dad8012001c6d5c503087e1e5620e8419065a1de425f84990f2936a62b9843f19a933ee1508cfa8a5713fc293852b0a45357e26286869a9713c4009876f17962d842af8459094213146bd84de991f0d1c27f84f1087e15cc1958325000e002c6a58bc908391ace00c84f90d66061411e81a5191e00fc20f8d5e9b4f15cc20d841908e610c426f4da5890e0e8c1cc839f0846137c6d08da3899a2d2a6d0c13f02720a9419b4cdd890e32d45f08cdd001a3684179831d082d36861cc839f0612108c26f8439079a0c9266ec39f000e0bdc195842f1975218e1ca8862815f02bc66e4d9f8a0e31fa35ac23501a114562d48c1d0d6a1452463c825118e17fa09ec13902d204f234fc69f0a29366e2148c2d05dd040e081813e9aef30ec24488250522021409e4cad83c2077c14682891aed0bb633f867705da1a6a5f0c4e9090e2f8420e41a189d2110c0d08cac960b11045824d7784120b7a28dc51b0839354660289d508822aea602c43f088627325f0c4e9090e31c420d4b0589d21074016851a8dbb121420d43d7897e002c00386dd060a0c2c1f884e907ae10642398b76853708ac14d48ab88b60c5c6cd489980462d841a48c0490d712fc1ed45dd85260afc0ef44c389861772434c86910f201cc036886a90d321bc434807111311e0603382e50f01228e212887d11420c5c1c48d2a91430c14181800910ff13a420d487d882a105c2748be084ff13c46a58b050a4a001c13f8bbd178921ee15382de8fdf0a8c389c28f05bd147e11b851f043d199e1ac8b2a8263143409887ee86cb0d941e9871289870ac433341678986059a43cc87910fa0384457487981ca037c43f4169858205a2395c72b168121d625083f709bd11ae1fd8d76850311ac14085b281e721d4079887b01ee21e2079c0f101e622aa43ac8a310ea03d445045958b2a2ef22d2cca909ea1e0c2d28d509b3b108c26f47179616317438b4d9b87e20daa6ccc3870b4a0e226cbc251085603ea6cac3f51a51364e65a8745088200b41e783cd082e2ffc681446788ce2dd2222c445065936460ac81068a3b14740d581b11485363e0d688fc9b1b0b94304489583562252312c62502cd362e537839115092cbe28387730ef22cba5e4c4bf0932108c5da84df0b4a2f226c4c4eb08312e5e084810d08ca2e5a6c3c02502b2042268cc02d1a31361601d84ec891713fc0168613109e11044ae8437097e122c3bc847709bd360e56f8b1b01f93606271800c9aff12ac159814c9afb08fc4744d7b87de35e61aa830689171064245841c97e715d45914bc389e20c1c1d68bc296cb0cc41754b1597e610622dbcb150629146e273832d097e1de420c8cef16c90686273802b04ba06842d1851b04fe118c2db455387320e1a18dc3a109ea001c0058ca906360c1a119c3a109ea0c0c1a3834506861bd43c184df093a154c2ad8233043d35de04187889aeb0b84657c2f117172bd468540d381a62e2c6574d7382122e5e13981228633036c009834908820c9c19584e709d60c64184884f192e0fbc2118b2e966b0f0c59a4b1f89fe2c7a18cc4e706320c1a44fc4f9172d21ce439889e9ae313d41844d6f8aea10526b6c4ed064600325ddc4ff17752c362b98b0c9ad710fc3b9440b8012102c18540e78222181431480e6968700445a145c58b8a155234bc52d09c9197634b865d00b535a623786969acf0b8457d4d65883e1b526b1c05f17113586070872e9abf0cbc5934d1d83ee34726aec4ff09e231ba6adc6071a4d356632b8d5785ca01843034d558a5e22ea6a9c64518d1225e02f8606861f0f04187489585c606343038656840f181c103486f912a21bc07188968c7704b431d8af699630b8c6584d5187422df26a7c501177535360d58c1e9a970d1c5954d49803200326a3c0c3028621a2658cafb1961314e1c78b88911f0e445c445718ae2314a446c42b0cf9222e446888b0b12223a644c69b15f61a025c4c2e108422e22000c00119110c4600083108ce300043384b8380022e0a07fc00101fd1b0600086c08f0f00043c349a9800226a2578c00115e114fe000853e98b7000462d46e380021b8a5d7c001175d2d560008b548b6b00042da46b980021ae2304c0010c112a7e0008a9e95cf000457346038002180a346c0010d190df6000837c976300045d845fd800217f22fcc0010bf12bde0008af68c0b000430246b180021ac2356c0010d592b960008ae48d530004354405b8002016a33ec0010cf91a5e00086969a8b0ccc5714079800201e2571c00115c5181e00086068dab000436a4ad789e62b5a6a1c27d16e134fe232811c8d6b1abc35a4d3d834208a40d14d3988be119420c4d29846a035a5a1c4f31685349622c84a309bd1896163810b02c5177e15685de818b114c01b85130c4a0312690c3ef076e0ee425385549a3b13dc0c2408187f6))) (q (ReplayFast.packedGroup 6 0x10fc24c8418916b121c65a487b91e223ac43d81b1149905f65ca817c8bb311f42ec48b381ee0e2a458c3a50736137a457c1af0ca9221e60d88cd05b6312243ec4211ae921ee0d588ea869f0d3c26f41b5836a06dc16f40fb807e04441978c0b01f515e62bc88bf118215dc461457990f615e4468487b8af615f446a45798af2234a439cb0509d9198e67c8663117521a62d788729023271c4e58583135d1ea603189268f1b019c03289248f0b252c49f8937125a25cc128863881970b7c38e80ca830300440f68180819700740658cbc8ec7018c1d34499805e1262396c4210b051bae29886b08dbf0b94408468380ca0f0c437467b800a004463b44c3800a130a2e9c0290971130e21f851a861f0e3420f8387061e1062256c64d0cae2eca175c67f0cee322c17543ff8cf22ce217cc017075a0c1211ac45f01ed081e15f887a81fb0fec07b40a3804a02fa026c04d07fd020e0418c1081432e6c1e482f8813f0b5c11a409d85c602746c180fd0c6a18c40508604813b0b8c04e8681062a028c04f8206813b183444d809d15bd111600287a8865b1d141c483a509bd0be60028b0b0cb22e6c5ff846105eb0f4426f4145800a2c2c1d18b568077002c0a2800500120ca422288db09be1bac1c24005800a13e401d8a22811303045c98952807700ec0448a7c846b08d465e429f853e0bd445a857d11710bd62bd8579116d0a7e45988b10aee22ba14dc4d908be1e345b74145868a0a7a06ac06705ca356a044c0d5110e022400284f1148e2a3c0a0ca8705ca03746d889f281ab264404480d5000a13e406e80db048a05044f989c1028a05543c240d5800a13d426184f90282091406a4141800a13c406e8a4713e636d454740d5952a2a742eb823f100d0226123812510ba0834104800509ce036c0a08553165e0f3419f867b01120d24660872c811328ec00284f109ea13e4273800b0012035467a82df16360e8c0444141848e2174106800509f2091451d800b09ce13d417c832d06522f446b58439081e102421782f506920a6c2fb84df0ba6130c256823f028213a406d800509ce002c17c832906920cb4207875505ea102409284f509e204cc54a89c115e224043fc80e68ba713a406d8755024a001427a80090b96174c6bf81db0dbe0fa434181e912b51a0e11f886912b10be600284e700163454425877905ea0be4435887c8cf7001427a8b2f067e121464d8763073e1a0a0d1c1a319ce19ec16b826095e3019c56e43b187620c12307c05f15e116ae30785aa998333041cf842f09bd345618b8cc1098a0ef2660c00500120c14204884a85670acc68a47f98ffe1fec3fc872f0a7603844038d7f0eb504ce6608133065108b611685689b73069402a4db580c6356a6d8c0671ab51e1611f87849b5b14bc6d2c0671b1900160028a709b2733c426d80d49ad30b9429786b098eb002463a4af183d22bc266bc00b018e33b416080b690230194303425784ae2042597c4e700160ca4273800b065a0e2c31f838693eb0e2c5d28cb916a114864fa852096370b7416c820110eb17740f045d988e6137a2dec3ef1abe131466b42878b7a0a1c2ec46c381f62c6c56f436590ea0bcc361802906c9126624c84b1165d31fe0dd8c7e81ff01841c880fe96cb0cc45b28c2f062532260d8817286cb135c1b2487981b6364a437c2e3191119c6172867081631224058414d802a05321f4c87910dd09fe27f827e82630fa409843eb85ca35a2062c3eb0189289e5138bac967f118459f4d559aaa36e266ec0dd19b9361e06e8da48917036c2454b2f805e2cba6c0c01f1b6935de0048d768dbb15d436e4d7b81b2361a6aac4f11af52c0e27a8b028633008c18c4cf986de355232cc0170cb1257606d895c99cb15cc6d64be181ba2f82582c0db160921d623088749927127467244cf8a0233e2167c4cf059d2e0e1718b8296f708246494b1d8e1e3602513c01909f22dec24b855a8d8b008c58e45ff8032289c41d45c18016002419dc4ff0bfd08ae11585c084470fa428882230d8a0cea141c245050531561f983da970b2e142ad49ab880236c2098c45302610a0e0e98282926b08fc50d4873848a0a0a438cbe517bd21b6263848c8f971f2c2fb43b789b213741db40f78936315207ac87310e203dc07a886c8c7726ac31d89349b8f0fe464a48f191d624240d688f09b8b140c21f83248e071b2c1cc839f0e061ba41c54dc3805a1de212dc2e11911095e12d825705bd36ee0078af8999f12141c2433f8a0615cc21f84ed0f320b2462f8473067d317e21f83cd078e140c26f846708c60cac0058da6968f0fe46674a338ae610720b4c4cd016a05a218dc06b0636154c3c186f5195208cc24c8d0293530b8419889a9146613922c5c0c703ea162a0e2c0150fce07fc5a38038830307140c043e589ee2e8c1f28c56866b0cd462f8cf28ccf118c3334ced803a031c65e4a279a3a147c3fb437d80c20e441be4a13805e141c0cf45ad89fe0d1c27885210b5a118c13f431185c60c422ffc3471b7502c66bb82910bfe003409f80b109270b2c676439789260f9c174839691d723ac51381af1425328661281828da30064019460380c2180a2c1c23f0b0606b465086d09b8301846c64bc3802e2f0a6dfc3cb00520d0c1934dbd8732137a69ec33118c533ce17184e48aa70f1c2a9451b89d2) (q (ReplayFast.packedGroup 6 0xff4244824919720a1423682e5029e0484003802f00520c140e9878507f6025a090c489080a04a4220842f0872137c390842900de088c21f836706860be41f4824907fa04840a78cb9050a11b4172813309ce0c7c283830303a60fec6368785012f0a7c17d822d0806076c093809682670d0c17c8bd102660fd41f784010807053c172829f05f608b40ed8201045e16a404b89710286282a200c2e5159a28bc11f87f887fb0d0c0118bd30ac6139c1f78bd087d30b9416e82d90ad2080414f827904de09dc150866f07fa274456783e914b209443dc43fd85ca0ff42008a35142a26c445788ec880310040f48ad514b62f744e94401926e25cc5ee894a87fb1f343e7850f0f3d0a7e172829f05f60fa42d48ad5146a07a44b943e9959a28bc0f4896e85f72114401857d10c10b2e17082e5138a2aac525825104c6204c405857d0fe50ace0378575025210e421f82b5085e137c11182e505c22fe436b85e305b60b641598bbb14d50ace094843f085e16cc03782b3080a110411182e50ad202ac1a1872105f22dc416582fb07d2143442187ff01ca1dd21f4c735103a03843b242fb959a28bc4b782cf83d20fa2165c845100603943bb4223825201bc1118575087210fc24282b597f621b45f1429789fe0d1c27885208463137c25e8cba845b1c542bd85770e122fe439142238aea04a423c822d02af172c40a85d0825304a42ba822308ea055c2e5822d894e326a0abc2230aea11d426c84d302520b9417082e31542109461d841b13fa002400280db0e320c2c4e6844712ce129c25485870286173c3be87710ef6146423881570e99088e2ba812900de2fec242892684430c2c31f830882770d5c26f412b801200141844129825200141118c6e825308c42f2806f05ca0b8417184290e0e2a8455d812909ce13c427c8ab506ce28ac2c886d30c8a182c17182e5156a16a455b823f18d211346448c1d034a06b429e890f14a6215c010822d033d04a6171823105ca1c1c0378ab705c22a8426385e5085204a461d8489083e116421284df052e21b42fb82cf05a604ea094c2e30e0e0b941708aa1046201bc55b84c70bca10a4110841f08b2101421284df052e04ac1678128852f0b8c1728abb05c22a8400b83ad060e0ff41aa8ab50b5e16a42c8883110ae1b4c29d860b0afd04ae17182e513fa08c44b3814b02861dc4095886d0ec1088638382e305ca27f42ba82e1154201bc55b823108362c5423a84c10e42005c5158967029607a411f81430eb61d4c154822082530b8c1728abb05c22a8422c842509be0a5c00b83ad060e0d540948ab4852f0b8c17289fd12ce052c143c1430e9908ce0628425199e2dd418341298b5e04a2118c599124e2ca4113c0050e0d088e2cc84c70f95088611381e2836331b406b8c3905ae3082062c39f1b7901be39c87e3018a01ba094c5a90f2d03c61d2839b01ee32ea062c439116202ee1c38389078e176205cc4ff17e501be03780ab85ca0b84554406f8fc61ce403783ab075e334a037c7e3046613d45b0806f06060d1c220843f00e70c0c65b8d31065e1b1c1728071015601cc17281b113a208fc08888f10e5d02ae17288ed123a245c11f85a909f501c6172807111da2474055891680e30b940388073945e26c451a85a902221d0a038c2e500e601c44e880ab8d3e31a2039c2e505c63544038cd09007d01be27a87e30e7201bc18383431b3501be20f807109ea1f8c5b082330e7214cc17280070012005c17d801918060ca415c84eb0a06074c2208439084a10143aa84df0b5e031403780f1017201cc10180ab024e02ec38087110a261c7a05dc9ab0462034405f851903c502ae202813d017610040588b8080e716bc29982e105c601cc09e80ab01761e8c3ee87e90802114c11187e481730b8417186fb0e9e1c9c3b2840108aa088c3ba40ab827a04e405584030aca02e2039c2e5024e04a4039814313c504a60a189dc824f050c5024073835a2c6403987a681e325144b7894b0b0625ca037c7390fc6300c19485030b5e10e426f84eb08821d5415c81d30a660b9406084030aca02e409e8cbf024e080c10a80f1056a0afc0f081e50a9a01bc4a2896f1632252a037c0c100de1c344168835052e04a42488286824f0b9404b897100de20b440d878b0e6e049c01a88e4818b02145c2409785c61d3c3b287770e9a1d5c1108097018903c61728cdb042a0b4c16281510ebe1c9c3a680f1137502e605d80b918da0b2c2b382df04c621a23b3c1110ded01c627a87e3062e0c0c18f840709d901b6038806d00de1f02038c76700e21d4a40ac43f10d908ce119855318ba1e0a3f1c9270fc623aa386c8150e1a01bc3b047e38e720e843f185d9070a13144e3c8a309bd1f8e1d084f50fc6101463847e38fc60c0a4d7c84901c603844048d130ef91a7e2d4869e927f0eac1ab892d80262df2493c2e305ca2ae2492c7470b721d22478c6c704891ce617282e308b6117422c845f11e213d46b88b270606004c1d0842f121e10cc4e681110e721d0c2bd82450e5d23c621788eb85c60b8455148d586da126c5ac48d383ee2eb2468c4f50aea0ebc212847517cd230e2108d0c918315d426f8be5087a107245fc019163922ee427844109d6163245cc52f1b190ffe34883fe8933141c20c849908390d3e27f8779069e0caa45bc5050fbe) (ReplayFast.packedGroup 6 0x2ed426f8bcf17a20d0c2838b2703a5038e01e8123009e01c40d2809700de0b9421485db00da10fc6cd8bb506860ae40148bcf03a632cc41d86ef07f60fa41fe822301c6175c56c865514bd038e56a865514b501b617282e30566273201ec071012e01bc17282e30882036c0128abd156e00f420284250bb6175c57f8967171e27f40a58454807b01c401280db007a136c57f82e505c601bc2208ab7012e2af402785db0bae1d1c42380e101c61dec6898806807b0b8c09182e50882243c04b8abd01de354421e807100de0ec426f813300320b941718ab7034a259c51586b70c961abc32486a10c8e185c0f484e10bae08fc2a48c1d071a2ad42788303065e00f4036822f04020ac4154406d80da12ac3e94133804a2c42091c04f00e2048c099801308b6116414d413380e2013c09181331b36249a099c31d04ee249a091c013003a0d5c0668052819f13e42eb8470809f117c13e80ab009e048c12480cf1a8610f4120404f84fa117c0918d4308860b9417180ab0266259c0e5804f17961002099c4411a8501c603880aa82270b94171864080e308b4217844100e2366c6a181130d3a0fec1fa8898822708b421780711b360d0c2208d4300de025c21285db080e044c09982e50d6a0d741668035044604445dd836707fa1d0c2d48ad90bae2b5201ac747006a209a166cbbb05ca025c48f806f1232175c48e8367059a245a1aec2e50e461bdc1118111123e175c48c422393a6175c4eb4071845a10e42178113026609dc35a8223068e0d0c26f8cb700e2129c09382e511f60b944aa82e50186262a093c1270e2901c6089822d04460d1c65b813304ee0cbc22081a50d8e350c0384223822608b409982770d6a0d741118303000e10e420183bd179d100e089822d026609dc35a835d04460c0c593843903a60ef415c42238882350c003812b164e025c03784e709d213c4180832908360d9c0e98cc908060fcc111440385ca0fa41fe84030e861cd4286873e88070b9420188230e3e20c442b80350a762462201c5771086143440e43fd95a2175c56643e985ca1d1c4308723104e216c01a850d122d0d760958b2704ee2cac184830503a613a464b82b907de2dba13bc01306920ff45e9812b060a2dbc2748c96845b044c0d282e505c62aec116827717962ad41ae840106ce16a4197804f108a1d0c071851486bb0b94171806f156e025c2eb8abc84ef08b417282e30266259c4cb806f156e025c55e890f0d6a030c13b85d70e4509de38a809700de20dc37d80e501c21c2437b8277186d08b617282e30266259c4cb806f156e025c55e8113084a176c2eb81cb121e1ad4061872283970b94171806f156e025c55e85d7084a176c116840109e2072a116c2e505c62aec1ae8cb707d1072e00982e505c601bc55b8097157a175c2708401060e072c1c68a2b03d204c611f8d04822704cc04b806f05ca0b8c2c3843f0876110c2188c05157a2adc4cb8967045a109415984df0bb6350c01880130bae0d5c3a38827022604c418385bd07f620f439180990136100c3cd4131834a0b9417184e109e213e46598a2b10c207a435b81310a8a1922116c2e505c604cc21f896700de2adc04b8abd086215cc1168013179632cc2eb8471000a13e420d8a2b199207a443088470fa615ec117820105530aa4403447185ca0b8c4b3857306160c2458a83f70776037425384a913fa11560a1877a850f0554143422d85ca0b8c099843f12ce265c6028443121e1ad4061822c88a70b941718ab7157a175c3918cc90bb6129c20d800517cd04ce12481328763137c14f83b109e20daa201c4930fd90ace17182e5121e2adc55e85d705c22a842128d3f0bb60aca124c43f124d04ce124813301560c7606789268483036c17182e5157601bc55b8097157a175c18e84df084a0ec41208bcb196e12741f4c2cd15690c761d68357169a1002120c42510fe0a7a067c42f088210e41a483b109be033c6a1869c82670b9417082e3121e241c217843902660ec412084df075a20ea120c4390482074c01783b108050926018824907d210bc21c831d01560ec426f83ad1076074c01784028763005c21283b08807005c217843909be2db417c431d84920fa40558133863a10e421780170686137c099829e87d300c404b806f05ca0b8c55e8ab715762ad4200845b06d6136c1b385db07d1100617182e5156a2aec0378ab705c22a8404b8abd06ce175c2d488611992176c25184a711410fa62eb82cd8b522182124c249124d0b2e2ed85d7056704443a3429f884a1c62124c439015609061a38bc2845b350c3b342238ade1d4411b8a128267001400641298252215c41185110f5904a609487a50a1a1eaa094c5130a1e207a04bc129087e15d404b84db08ea053c25384a317fa00145f38132829f174443685ca8267088c05541278e3e15dc39141218f2e15dc3cd4097825210e421f8575044601bc17282e1056a101404b85f705a60b5409082410e4229aa090c129012e12bc21c843f0bee0b34620806f0aea0ad42e184050882088c0908bbb059504860948097087210fc2fb82d50b2a0b5c169806f0aea0ad42e18405085e137c11180ab06861c8417c8201053d025e0378575025210e421f82b504460acc2e680ab17760a2c094842f088210a40378223087e101439083670872137c1a182f907d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc0368035006e0c7c1e68383079e025c170807315662654077842f09be129c25480ab027a27e40b185d702aa1e6a01bc03500da10bc459403585c20204027803d012e0f841f783f707f200d44208037156500d601a82e505c61e7c3e687c50f7a12ec04d4037806e01b41f783f707c20b84040803d006a10fc55885e7007e0b9417187af107a209c04dc3c50d2a158201fc03d05c201b403983ef07ee0ae4528843f1562094404084290b7616e41c580ef07f60fbc26b848713f218e401f8994806f0fec1fc83f707de135c170806d0102013c01e803510b61f343d5881f10721c6c2dd85b9006e206442881db0fca026c039890b132a03bc243802318d903de1fb83628103020404b84c70be9020602787d701022d1c42f4081812e013c3eb884110ce01bc01e82e105c602042eb8aa68103013c3eb80350f6200f41708081070618fc41f88290a2203dc0148c03155903de28883e305c20b8c0418725006e0cf433286c90ac1020604b804f0fae210443380350f6201bc01e82e105c62d644298083091e1c941f6838b062e20a463880370a22212419e844f0d0a134425985d70f3a2434080805880df0b84037803d155d013e036803d087e0b8455881e503c210fc0ef82bf009e01ca036c8eb007b0e641cf803d16ee18fc1c54055874603746d0403d807a11646cd803d0942116426f84c905fa0bfc6af8c5d006a025c03782e505c603dc1d18abd156e102421e806d0bb6273402a85d7132e20f43cd809902aa1c8c4fe8081027103de01e84a105fa0bfc6af8c5d00de0e2c1dd403d871a025c03782e505c62c9c07e803d01ee2cac003801711262f3c4b384a9094e28ac55e8ab703d2175c09840f7807a03f4095806f025203dc3998b79083613ac2748329000e1a1a07bc1290256005c18484e9083610bc07b4129807a04ac0948017061213a420d8401086203da094c06f0776325c2b98400807b03f41c585d908ba08d424383a3073e05a40718b27071a00d404b806f029600f4171817703be1d440948a2d12d207a455f41778f8e1ca4070875282d308c401a806f08ba14a462186d903bd04c6270877b108e039468240fd898a04ac593809700de03f41cf84a9094e325c27486870026091469584411a6204c41728a37136223b408887470bae28c2098c23f0eb635843fd40fd898a01bc26f842f086203f44498d55080103f626284df085e10cc22f845d02562c9c1c68035012e01bc1d18383196a2164122803d07060b8c0f081df02d21d446d0812902962afc4b482cf145900f617184e103ca23340948ac3157e28b42eb8130806b025c0378035007a03f42628177032a05ec1d1839f070603145bb86e908ba10cc0958cb5083613a43438013039608bc10082d9032d072e1c181e103be05a41148da11636065e29081d882f700f407e84c502ee065401a817b08b62ddc2ec88a2832b11643c9417b807a20ec181856309e2074c01e817701fa131401a80e314760f720bbc0fd006a00f404b806f07e20fbc41d817711420c0c17c8563090e13c458d8ce302f505de07e83ef006a10141c440fd812e01bc01a803d01fa116c22c838b02ee2e6c278848702562c9c1c38301001a2c6c0bd8229032a07420bdcce903be33f416b820082ef00d401e80fd09ba116c22c838b081a121c593809700de088438b801309da05dc0e98197163630046744177807a03f422c803509ba116c1c58221081a121c38b8013164e025c0378d4f1636073c16b822919d103f601e803501fa0e6445941239592175c56240fd870e00d2071c42f087203140678439085e03141e383171b36176445040cf8aa617641c240bb888a2bfa01ec03d11d601ce1708441139101c606e88b4807b0b841718aa3087e00f41708ab0807f00a4636403d91d610e421780ef006a02ec01e807303c60784114803f081a10d407e8383019e139c19184ff00e231b40bc8b5b03a1033e114866100d613b4011821502f60b540e7403f806a01cc0f080ef007a025c037842f01761d6421c8b5d19761d141c58c71063e0c8418b80ab001a05e43358b1b007d02ae00281ea80e700d4077803d012e01bc21780bb0eb210e45ae804f05a60b5416b85dd040205ec0bc817700e232ec3a2838b18e20c7c18b81eb007d01c6206840f1ad9013e21780bb01de10e401e851900e2025c14982db05b2341c0278cfc80e32d6407e8610809f025c037842f01761d6421c82150a0e240c21a83c7062e32ec638803f000a1044400403f80de0b8464b8bbd09d2148417d85a914d900f621780bb087203742438b59197612a409e40358156013c04b806f05ca0b8c091803509b210cc217890f0446273201ac12300e201bc07184db084a00d421f803d164e27b413f803e807b048c07184db019e0a7c03880350052134c01e831700e60bdc2e981b0824304843c7407381c6109401a843f068e033c01e812300e5033e0388035024613c427c803f8672074a01ac0e3084a136c269803d0246013c0d2809700de0b941718abd156e243c4e68447076215cc6948967019e28ac35b86470c2e00fc00284f10836114c1b58cc90bae00d201fc573084a00fc197812b192e0c0a067c2e505c601bc55b8097157a006406740e385ca00f417180710246038c0e589cd121e01bc027809704470b941718ab705962af20e5c4390052) (q (ReplayFast.packedGroup 6 0x204443d80f285a70b4c4c8442d890a19cc59d87db0712135416142d380c61b52078c249077e17442e584d30919015e24284eb03160b4c078870716760e24004800b07160e8c49a84cb14d2142402b842c81e31214275870719361d140788783073e09040958c17082903c6383893500160024169818b01e21422216c599082903c6242838b193613ac2168a6900ae10542cc84310b9603c41244057871a107c5ff8b3f047211942f481a5035a06ac02b8910885b10ec5b5841485a7121427584fd085a2cec3ed83890716132c161c5f705a60b0c590444781b61c1a216c48509d6111c383800919360e2c3a287830e0a0e7c2168bfa888f13f424284eb03161254383838901b60b8c122838b0e8a24d41e8809909b20efc223841516ee117424d84a780be254a24dc4fd09d6053c2a583f90a51111e1c583d1024a31c4232870b0a3221dc4dc40998472111c04c4495890a0e2c3a283dd09aa2dac2628098892310841de41578dba33fc2ba84850fbe10e40ab42b580be11e20abc2b50946055a1f0c25107c1123e0318478844f089c637447985d2349a238c0db1181119e030893c88bf19fc34786a288b70c1c5ea8bcf07e62f0222cc57510e511561c8868c88a719f45f58ae685772084015820f057633f4648444980ca0742222c1c31601041608281ca887b1b341944435975e1932209c01d15fd0fe60d283f888232bd41a0440f86460ffa206c5731645101e174865688070bbc191867888030ca44da83408007000c37543fd8006230a1fcc003183d0fde001860e87e3000c69a43ef800618ea073c00301cd0fb6001865c87d3000c34b43e38006225a000c00300010f8600186c082db000c0b643c580061e1a1dec0030fc10eee00185b4872f000c35c438380062ec21b3c00311910d8e00185fc86bb000c2fc435b80062bda1abc0030c090d1600186b08687000c35643418006342a19ec00315c90cae00184e48653000c354432380062bea03cc00300f1016e001805a863b01944c84317834a169a183c5250d1216b45f4430580063532180c003194d0bfe27a84ec85fb0e440308b9c81f706ac07d42fb871e2cd217cc3330ce10bde00186a915c20bd663e8bc685d3000c30342e587222fda171c0db04c50b861c88603186a1be2110c02904420caa167c06111c625ec37e893a859b06ac15942cb820e187c08542c9805e0032159c0030ca50ac60018395195d06862828573034213b2154c57309e62d8a14ec003171634ca14dc1111b2d08861108328850f2ed4193427f8ae622da13bc41f08da08d2134c12f18a104ee1ad813a84930e243a2841281f72cc432b86190c6603ea029c46508c2014a120c575077e0eec2118c2917f508e61f78bbe846b110406d841684631b7420b84870bb908be4078052813b094404e422d80061802111c39705d20d0209bc137027d08862178bb4843b16dc59841eb8c4a04220edc573083631c451941d1800618220e7c3db10d604a20e5c44101b600b407041698ab605a42ac419785b608520bdc5731b4e11f420d417787e632a20b4c4ef1995052e00b809281cb13d4581878301ca155a098c3c905e9039615887ea819f0394067412789fe3252091c035071104866c4819e80e7001428d400380e6000c1718a7c822700240028306821b3664183404d83ee289a001c00301ca033c02640e588460d140958303060a001c67740cf8aa6033c2ec83cd138d03866b9810c818b13e43e840bd8222247204dc4a11b3902665f28d6e812f00945d4406d8936128420b4003800601361728a868007000c039403780460c9a001c0370732000c1c5803588461762001c003006a00dc1c5847d11b60c940958d8880070e7c1cc83a1074600dc01a838d1696220c062814b07161d6423e85d90892108c026828503c2000c2fa877d0136212423480e5164e0484404400385c6000c27080970ef61dac2dd8495158e280c4b6806d043a2bb204bc2e3012e02642dd8d070486211c13c80e10e8d026617180970b76211c0728806809b108c4418b4b009a1f1c3a987bb0bba341c07287b4809b108c4418b4b0226076c151829305aa0b5c160824304022c9c3e48269009a02f404c411382261d82090cb1b1649044e40b80e50fea341c121827901c21cc204cc131024e048404c8578818b07941d083a305c61d744a982e314f60b8c0f48a1a80db1da43b683e3096a044a01bc0c5074600dc37a84cd09a601b41c1803502d236840a582e312d6280467f81430bb6048c3bd4169818a0e8c01b83d1099a134c036838305c625ac4cd805501b6052c5008287139d04c6171899d133224ac4be81430bae1dea094cb6b082d03f660d8239110d00de01b80c580da23aa01ec4a919e100de01a838300da0e8c1d0839f018a00f4211835b08ce11a420b8d6f082a036c06e85730bb600da04bc96d0286280a01bc14b05c617bc01b8acb12da025c501403782960b8c07e8129026200dc4b58143140104c6088891482530b8c4e7406d870600d41e6806d00e50406281857318be0b2207ec9250e75026e4d78748812f050c01b408180460f3c1e68383075222c41a8832b09d632d420a800908ca2012039c2e114e101be5e28297000e199a036c8db007a0312027cbad052a0a7201fc2d305861f0a01ec4230256105a01bc76d0efa16243bb4035807a) (ReplayFast.packedGroup 6 0x11e42f8437f855e0e0c4e080890882309c1bf8a8e87070abc0448a7901620dfe06a89f286f715d44278475088236fc1bd43778dfa2422157c2af007e09b44dd8a770aea21cc220850308320ddc544434d869a0c9a1bbc41f0b050abe044803f150507362978aae81f311e4463806713e503ae4ab86fd11f9032e0448a8e817303e447d408981d6091c075800501b602e4033808916fe002c004889b06c60ba4340862f15c212b46198a9b08be24043f882af1b2d022605c80eb017a091c0028b7f00160494033857501b622040658a7f04a20d8c1ae8ae10c362b7c61882030356077c0f188f903ca0a3c66b80891979032e06d89b8817303ac0028b7f007e2a24075803f017a09b411f800516fe062c05c85c114ee09442158d41048a0b8c47d88bd08122f2a05cc00516fe02e406581cc817329dc05c8291950a04bc53541cd94d623ec1368a8908560a42065c00516fe229c092800b001229ac1368a8901b610ac128837700be25540fc80cb05aa073467686f10406043c361437787da32c41c180c70be50dce297892081d702c4075429b80c20dfa102c72b094a2e3a0ccc37706e6066207cc9551b7629da075c03f13e602f40758af31aba03e405e8af3040a019c17484ad120108162788b7f007e02f45798a8911f612b431983e312aa329414d89ba81f303e453b40eb94e2081401f89f3017a122c2ba83ff12021bf4075895a891715d41ff848b11f50ffe25682910cee0ffa245c6fd07db12444aa420593e602f41f680670916127c2ba895d0172081424788f6840b00a427f8795087e019c25581ab05d2103c32b82048957019c20788fe893f122c4f983ed01f3019c07c448b817a122c55180bd091602f44f983ed0dfa03ac4b54495871a17521bfc3230d220e441bf8c350da9122e27f855f06a61dbc1e58575044210fc5fe84750946053a229c0291789104e5358955082623ea148c4ab0dc902f605e89f301ba0a42216ca9f0852309a148c0bd016227ca081c68b05e102c62448c271aee0a440588103001902f605e803f085a263406a898a844f00141ce40bd88a60fb405e803f00ce0c3400280db0436089c4bb888d141d089e0028c33044e283a229c3ed017a019c191800b14fa170405c84ff14e2101e24f8a9487ff10a46168c5887b3004c2ba84f5127e234458a837b884611c20b3c575005a213c220847f083207ac5cb879105aa059a05ec0bd13210c160d682b7880e30c214cc67f176d08164df8c31152d02f621680bd07fe00fc1f6806311361a441e18575153e10a420e846d06f60e34229852f05d219341b18ae1061a142c1ec8901035622545e68305166208140f28299096e0adc54a8bf309de155c2ad85170b86235a1f6c03f150d03e6174864d01f102f61ff803f017a0fb453e4483887e1f7c6d4841909ba21ac61e43ed80c6055619180b91ad22a5207ccc9d122502f60318575157213fc24580f909060fb40aa83570c6202f420c841d0f2a001c53584f117922c7a1f6c9d5191e271207cc575091613fc0318483092a05541e283570cf218c405e8419083a107c23682ef065e0c941e083ec817b10a421f80bd01f112562ba848b11c2123e11f83048907018c4dd836315c230c40d588fa87ff00fc1ff8a87078615d42418495153e10a420e848f08da0fb44de4495803e2da454384830786018c2ba889b08a62a7c34186910a5e10a4197841d08da0dec1c68a0d14e224b454a4483878615d42418a9f0852107423683ed1381120e031801f16d20f0c2ba889b153e1a44214841d08da0dec1c68b4d14e20e444ad43ff87fe10b222fc9c118622a6a216c48f151d0ffe1ff8d4b14f90ffe01880630aea00fc22f832306b6187453e848b01721dbc214843f09060ffc577842c890726fc1f08a9688bf29dc2ba848b0ede10a421f89bb07c22a22216c8f718ce254220ac45f06550bee29782fa860713d418142ed89e20c0a161c06700c6232a095c575090a04aa141c4c5063e0f7201fc03f1445055e2ba8881017200140ab42658e0e00142ba839d085900fe38380dd007d04ae1c58389092a0e7c0958b77082900fe01f89f2810f2d04043872a847706ac62741ef85862fea07ec351170d0326646886e80af0ccc176405389fe01aa01fc18b024a015c1868265095e120c26e84850aea1c1c64d87db1b0a0024005803f01fa142421884151676118c23280530b3617b40e9828303f20b7c38e80c903de08ea01fc4850fb615d426c84b3007e2cea029c0c700a512ce26a84fd0bee2cea241c4b3070e0e2c2418b5c89670f440988b5d188912be1328057090a0e2c3a2830d07ba132c59d44ab8cfe12b222ec66d0df909964ad805700be099402b805f08f212ac22e8a6c8957015c02f8707193612ac002838d16fe2e2453944ab86461a04242870707160f0422b845d0c590996383800511361a04242857519361254132449b9b0a1c1a24ac39909420e842428240891b131c5fd445d890a15d464d838b071a0f0436a8c2b0cf9089e21583e08277005c1d18d990cb1044e579813b0225058e00985a48197032c38e869280af089c02b8c9b090a13ac1c5874502c60c7c1e6809b08290b4e67f8157087210bc4584163871a13ac281842d090a213c0c5826316b213fc092838b0e8a0c7c1e6841502c6107c5ff842708ca090404081d305a6))) (q (ReplayFast.packedGroup 6 0xd420c40ef805a036c11c40ab90961dcc1e688da810304ac67f4007932202040428007150e27041308071001209842758276800f020467280ef14e2288c54d8157057227cc0428a8700e22d9c24380090e0e2a74003866102a21d141e6852d027a2a5425480ab0dc1055e0048085150e03bc0038a4702c2055c4f9415196ce0e3403884870012001c3308745079a04f437c84a9083e05420b0c07102c1055e283800702ae198213bccb508fa11cc0048007088207ac69c85d91a2e006c1e3834c82c3121c5b386430e8a0f340b040ab9a0602aa130c009000e110411ccdc31a32184c1e6834b090e09dc2ec4161827a12a4681815189be02ae21784168103020411380ab14e2288c5238151186605844e041519322054400280dd13e60ae45868a9a82a303bc54e8991047227cc243800d04c214b45a58a95079a159c23d87db02a204f211cc2b904722a6a15cc06305d2195c12883e118620f7c21481ab151e1dbc4804261890e2d9c1c686f9083e105c1908b4a8473140c21f85730fbe0cfc20c847d070e0c9461e8b8682c300b400640ab8a0e264453882c901ba27cc1e286790156212c1978c6282af21741e082fe81e70f141a240818aea0984113803f090a055c42782b905a6001406e838b0efe326c637839d02c20f3414182e31ade091420f8bff04720904232808101e624c44d683bd134d03ce0e980f310ee14746be42d38e0e089a15cc4850aea00bc40084c3000a1e6436e8439029e349416983c7070909861328227810a2a1a0a3c011163902164c8819f010a140c130857506de2ca411384f9090502160cf8261010a0ae40a38a9b05ea27020a3c5750882036c016884f184e11fc0f58d39028e33521ecc52f15290e0e5468bf111fd0da610a8154846f00640fb85ff1a3a2cdc11b8cc285eb1b7c32b82f482cf00b406d844102ce13ac20e836908310bbe20882ee86ff07dc1f28d210fed0bd60fb82f484c3021413082b580f6288a07cc531134901be07c82b500de2c7c1f980e0869f136426a842f069d0da620f846d15ce0d041e08af519020c9a13bc46903d50216523802f04c202142618368810b291c130827701090bfe101805a84ef2644283857504ee0bfc15cc06511722a5213bc50708b227041b782770852019401785070dbe0d8c36d8a9b0b262e64197824b0572310405883c10406016c4f94085810a2a3a13bc02f0a0e1dcc3bc83db10d62dac6b742758ae6130c2764261833e26420e0c015097106f60018a98833f196c2244167865619dc68c8613065e0f04177827715cd05560fb81de828f110406d8319184e059a082ca3d063223ba042c36f010a051c3ea802f038200cc672819f09fe33440824147810a13cc27f8c6f028e06f4297808502aa260c5248a3d0dbe323c1a3883b0d7a0e341c182b4837b055404287d5130623bc5228a3d00ca323c1a3883b06ae0d7415a86290c2a153c359414786de051c4d94155810a13cc27f8155037a01944c141bd871e14bc191868d0d7e0dfc5244155810a13cc27f81551492291429883e50e1e11544a34105820a184a0cfc02f038213fc0dd819f058a13cc0de826104de09d464f81f70a550e0e2ae854286ff151c2eb86748677006419d415580c2019435d408582aa02121bbc61b06b9055605889f300ce0552111c3e70445013e27c804e8467108c11940f981c603e21b2c061111d01be26e806e81cb0e84072409f8452027a01dc50300750d2e43c88ba860f036c1ec42b589fe0c1a157c4231b3501562438054852f11841b2427f8cf6281a136c0050f4109ae2b98daa846b13f420641cf80c21e320e0c50118fd056e66e8b6682830014205407b82de01ea07ccc8f09fe0c1c21c80f9000e31545e740f9868e13c46db8bee81c313fc183829717b20b742d94085810a291a06ac53114cd02161b78085191e0502042ccd1005e13fc1b7808513e6035422080db0b1a1dbc61f80e081ab264427f8a71153a00bc298806701aa27041f5868d050a0e445d1895a81ab0f14203408599a200bc27f836f01ba09fc0068085037a056c24c8b230872165c06a80f90381056e06e827f19a200bc27f81ce810b00bc06e800d09fe11042c68dc30c460f6c4358cad02b604e40428234839f13a407c8bdb088a037400680d50872120409440d589be035400d41c186960ae41f9885d0a52083424981c104d60b7a0a3c44109fe370c309802d178a036c0e74141805e141c22d40f98b662ccc0e08d9e81ab0374269814708ee04f2065c3cb17a102c606e80b08113031c63a407b81122a3c03d803f028102f64a886fd11ed01ee03d80d50196348c06582af04da02f401f80f908250abe136807b011202f401f838301f215d41ff80ea84db0abc06540b986ee258203dc07b01aa02f401f826d056a03e40d680b912aa12b457c80170c32321453542b580f60abe05882b513e509b603d803f01f229da03dc08914f2035405e8029011200fc54180b1001a27cc672806715220d7417482510c36195c5988bc70356080c07588fd03be050c57981e500f60e4453640d5811200fc15785f1188e035413642af81120abc4de803f01f226ea157c2af01960dfc05e803f07da03e45358ca512a90fb605e803f01f20e0e2ba895507fe1bf447d437f817a01a415a89f30912081461d42af81120abc1bf8c4700ce) (q (ReplayFast.packedGroup 6 0x287c28e844a80df02ac00180db000e00a4220857508320dec20f8bdf08da1264039895d01762d2466a88a908c20edc64a83270fee0f04056806f02060de205dc0070006110406d8575093225740558419083e00a4135809f142e299447a8ce114c102b62978a628157000c06d8007088215d420c837b17be11b4613807312ba00a458280ab169200b466a88a908c23254193837f0782073457340ab800e000c22080db0aea126420c837b14a201ec514409f800e000c06d84410aea10641bd8499005209ac66a8d81022e0d44084832702be02b412f827100b102260b3800280f3019c0b3406f92922312001c0070052000c28182748077050c073402d80ce119a011c23f07f9000e54d80030046001c19c8029005a0cec0558019013e003458e8a47007626ec499862b007b018445c403b800e00642e98029067600ec4aa8a8311f628240d7805f056d00ee12880070032174c014833b007600f403082e906c60d6c1ae86570c2e18743138bf1070627bc1c986b303ca2bb201ec957127606bc01e403b86e6370446c402d800e000c19c8263004601bc03c802d150e02240038029069e047427984ff18de008c4e0865b04a200ec0fb82f6807729c41dc890112b60e440888888805b000c003833904c601bc03c8089004600b44dd825102ad00b600380030672098c0378079011202ec01681f703be080c01d89bd11be24cc641839102f900ee5e386570076355c4ab403b84a21a64480402d817627045478251019614bc60c803b0059032e34c88fe817726dc4a888f714da094406f40898046001c00885d3163a0ee45388269137e27c44ac82510286362c0a4889c80f3008c5208a3d06ca251a037c0070052014e5a480050fa100f603382b680072a6c0018a22807705f45f84003807a01bc03c80cb000600ec05d4003819600f4044800700de01e4014800309fe2a1c03d865b06560d041a286450c1a2ecc47b82fd11b1000e04480cb00de01e4543807b0cb603844de8003138500f6511800700de315c10580cb00f600f427a801700761aac1d9821f17020c2a01ec0cb00f601bc62b8203011200f4029865b06820d14322860d17662f1c46f403d80de315c101808900f2032c07a803d137503d603d865b01c226f446f81af0459022651180ab00de022403c80cb017613fc277876f0abe0d4c21483c1150e01ec32d80f5136e0df449940f5868a18341288c31062e10f205dca8700f6196c6e0807b12be255c001c6ff000502265d181fd011101be05d806f01ea2a1c0038029079e0db45ac847d169632ac0d840f5950e001c0558029079e0db45ac88d508fa2d2c1df80cd18d901be03789c081bf35645f8406f819605444e080df000e02ac0658a2304a20dbc03d866300de29c206fc0bb0156032c53889c101be0d944a140df84a2037c547807b04a20f7c587860d03d2000c4af40df80f62a340c781bc8177032c0038029025e040402980df01762a1a070c2510279014e003802909fe014c50e89bb11f6094407d40df825e04044e0803d8196062c003802904c609440ab83cf00e60db45ac88d508fa17d40708b4b03c2345c01e8cb90bba10bc12282d9064e046c59680f510ee037c445415791f629ac34c8a828203001c0558dbb01ba0404148412f819604bc4e080cb02a3288c128836f00f6198c1668900827b0acc1668d8e825f0dbc00380ab1b7603744f983b500ce34b41a9813d137e04bc4db413d827a04bc5108305151904f650c830514d902260038dbb01ba0222080c3cf08b9032e00380cb148d027e0e08015169207d40028185013e062207ec0110b15008e03c800700520f3c035836d16b2235401140ef802a17ea011c47d09ce01c463687d100460fec1df4079800e00a41e78b4b00f1038e06a8a5c81c3001c01483cf16960db467b846b18d9033e531852d14cd032e28389da8157001c5798005000e00a41a48af317a610942118409050d01be2af835307820df41598db912b500ee0038029069e13fc01d8347178a2f3c15782ed00de0882029c053000d008e0038029079e154c0118b59017611f40d8409f813e304a03cc38716b2312c1cd847d0bb206c4217892e80e7001c1e7888280df0ebc070403b8052032a016c8ff11b2108415840079322089c0168023019e0e8c1c680070eba0794480807912b500b6113800700de110406d802d007601ca037c06f13e6089c003848716ce01c406e8be116961d143e883cd027a12a41df85c909be1c3c2b381e1085e12c4118406f844e001c092806f0882036c016807386961b140068cf708e609840f584eb1a723182037c00700e60494037809b03ee02ac54a8a470a5a05b2055c0731539026e0ef81e1057e065c2ee4085864e11f407e4073844e001c13284850e0e326c1c5877f000a138c63783bf063e12846b7406f844e217432182030782016c4e0403b890e0d2a01bc01111f5001e003803700e6038c06780ef0076008c1d183a1073e02ac131808100de074c2ed8985130202145f68992810b23741598c4f115a14dc4d14073806e02144d0403794460544003822701de00ec54d815b13820ae44f94023819e038c2a9802300260d2401b807306120f3404d403b81c6033c1d18081073e154c080803b1b8a0bcc0bd4151800e089c07180cf0156291a077c0e30aa6036c07784eb109e) (ReplayFast.packedGroup 6 0x5c4c84117953a14b454a41138226256200bc017033e045a00bc117002e10b40284117802e030c54340e18786045a068c4f101c1005e4f9899100a2005c06886e30d022a1c1e189011a5e29c2068c30d042e018c371890106221a44543813b153a2a3c2ba8d4e81772a2c1f48a8480ef29c469d8a8e802f01440318901002e01dc1868245019229bc11f8c0d16f625440a480d11a8d01de03186e30cf2316c699823f07e229b4280813507d229d200bc901061a02ec00b806318b60d5c1ae864d0c7a186c0a5895900ee113205dc1210175052e62d830d002e256c32681b28283002c38340b7816e2bfa09fc37104b504ee1e18380826b15d424d408d81ba2c4a01ac501038622942678d0106be0824002826d0ad613b41b085230ae62cca00bc01707462e6c05b8aff07122d9c1eb803507ea0232089c52d12e9042e296892281bf0a945d540cd890a326c1c58745071a037a03bcba700ed02de002813a813319dc1f4407f84260102028c00314f901060018a7d14460264020820f03be079405889f300ce10d4226404594de039c47f4041800629f404c804101ba27cc033865b03a1010604c865b041e010437e8af3099e0cac33b80cc808301445a7820f01320dbc0018027008a042c0d184eb16a2077c0208cd900fe02da020c00302ba04d4020841c8217140409f40cd951e256c1728a708133026454380cd0aea121464d838b07a2083c0f181df051e154410c40cd9446000c01380cd01ba036c085820f0576078c0ef89f519fa14040f283c1052622440d281710c8e193c574811314fe2a4469d8a72822729f422b89c082170014004800301760e8437a830b084a044a066c0cd00a1026654380030282036c0858575090a326c1c5874507a2026426c81ee82831c1c085413f804e083c6738b9f0006011456d8b50827b0dcc48d413987223512097c05f01930ccc0648d44825b29a447c895314f203fc53b40b7841e2e9466c83f5016d04a60b28ba480a3083c0138b4f03c628e467e850105260b5416b889105822e82007c0c7001e014205bc027016e365406b8bd7033504761c68d7481bf0a0c6b28d6e8197036c06540a18e0e028409540b5816a3682066c10b00e20aea061c00300a901de0318143018604b458b8076805b00b409f407d88c6167a022c0df00fa056466c811d008a033427581d481eb159c5a5848716ce1d0419b81391b460f72066cb8d02b203d425f8cd9019a0f52091c29f076607f45d18cf1029504863838145025503862b9801701ba2c5421180e1146612041d883ad1af1038621d80e1178504765d28cd902370fd4432407d82b22d045d28cd907ea01f41ea84810e55045e0328a9f10562b9a08ac0dd090e076a03cc7830dea0e8403c8473008e108c1ac830280ab03742438b4b16ce1d141ee8da3098a0154094410b804e2d441078a3903be33f4038850105260b5416b88910582076410080c719b104163ed81fd0752315c1158090812f219404b410381ca05dc1ee40e786660ca45748313185e0bba043c08701cd04062808bf281f715d45ef841b029e128c68740f5840a106a073c48702b236845b34087890e021c5b340e186aa065206fc0270971032e28285730056097422185a2817f0e8464d40bb874232a43c186f501ca05040bb85d907ba00d4013830306b222ac28f8ccb024102b61f183e88157108c438409f80be0d5a044cc4b18ae0ea40fe8168810b0e8427a8013127e048c185407981ca05dc64a406f992605a2024c32b0cfe19dc5b24047826222c41c340438a62248a016c28918c900a603280611251001e38e81e28007000c06d8441000e00a4021802d079e2b4c1b6832709d60a5c20c402d805a2a1a021c0070006036c5a280070052000c06d826b008e00b4220876f00860c645358a41151228743968a828087000c220800700520f3c5ac808506d900b6024818b008602244f9802d00de000c32d8078808701240c580070052000c06d826b088202540188043013e019c167409f800601bc32d8167005b01240c5806f005a022432d89f30f020d12044c0070052000c06d826b088205645a08d7b172209cc12f82d7058a0af405f8b730cbe0f2c06b40738a622aca016c00301b6001c6dd8319088200a413580490316010c016806f13d2196c53a846f15ce0f04309832709d60d4466a404382b22d046bd8b91022a010c12f82c516e501260038003088200a406d826b011201cc1b7806f01c6059c03380ad13e5011e001844110961dcc06d8007005200340248047142602d40844089800e00a400180db01123524044809f06de29440018441000e00a43b980ab086e305405a81ca81130dbc03780070006110403980e30112114c1a08645020a14746348a10815b35ec5c882730f7e097a055c00301b6110400380290a0e1dcc425819307a6136425884691af61a9204fc0030632022652880738672001a037c0070052000c06d84410aea25740398419083e0dec0378a6b0112027c66a8d390216092c541862111f5022600180db00e611042ba8499148201be00180db000e11042ba841906f601cc4ae802900de2d2466a88a9076e32543fb83d9000e000c06d806f088200a45a48c270112019c030893a81130224055406f80de01ec055800301b6001c01484410aea106420f849912ba09ac04f88e9144a)))) (q (q (ReplayFast.packedGroup 6 0x2be0578a47042603da057c16f0082291a02ec05d06cd024665486f5017e01e4081408998ae02241d487db189612740488105018e02ba05ac0b512f2017449c40b580be1ea2023c04708e60cb2056c1530c69001e0f98006806f326c242857518de1d1412485d101ea35bc2e5859910d9007601b801d0fa200140fa81df04ce13cc64c8015031602ec05a80ac81771bf410a8c25030102d616c8d0702b902b60028be10e0e1772053c1df03c20afc10a8229194100de0018036812709f40c1405b811e030a01bc05b006e13cc0a5801d03ee077c0c581e1057e085410184e302ca1c1c5388421011e21d468382a7030618dc0d2838d05e22bd4328818c811f121c5b380b5169500de02d803708420074049808f14f62a040798952811f00740498421011e029c08b8d7506560e345b3818e814f10840798a9c811f029c4ac895f00ae057c0a788d8806f016c00e808f003a00dc049c2a902c215d4242817d19361d140784037803a00dc05d80ad02a20cac2438b6701261d145ff83be81771c0c365875d071a01140f28117152a0eec0c2832a80b7016c54740ad93d229bc0568a74806f25440b2803680b7016c00e8a7d084234f41988679167a0f045a580b193e6277c4ad40a792b20fa44af409980be0ddc58440938cfe0f8c4f480dd090e2d2c68f8416811f29a400c86cb0eba05f40b2838d03ca2a041dd8a7a80b700741b78a71003205f40b28a9d023e2a52022c0dd090e361c20b403792a2256400c86cb0eba05f41c681e50776257a00fc4f901de012c0698242803b000c00e83e503ea00dc01e801f14ee29ac02280b10fa20534504800509e62d1454180cd1315011633180bb0cee0a7469e88fb16862a0a00fc01d07ca00dc0018099003e29ec4f5808f14d1007e04c801d007a00dc0fa83e5002a05bc02281f90fa2014c0ef8c490406029c02d814d003e024c04fc0650a71024e002840f02ee308c29f89be80b70014537805b130d011600e803707ca198c0fa801514e2011400280ef0096090c155811d0125011600e801507ca00dc3318044813300dc00e83e5000602c404f8a7b02da0264540409f803a00dc06e80b107ca198c00a8045807a07d4538829d01da2d0c022403d89d21f4201bc0c5003b0074001803d09ee07dc0b48a7712aa29ac21081931412017c6b3809f0cf208f469980370311064e0018a77163a02c400888fb02920a720b4c01d02c7256c1b28a70807b00f400e8a8512aa058c53580b1072a358c504403d82d200740c98061007a362c5c48a6e832725444ac808f127505a600e80030162198c0b481930726065443e8a68832b02c4331801d02d201845c141938cc6362c43e8a6e803b006427c819303ee234c00e82950cd2090a0c9c113150e37044ad418f92b20f8c4f8418592be0f8c4fb417d89f2020202ac00318f201520bbc98f18a6261a0b6ca7b181e29a2076c8ff01da23da0b1c955151629ac0b18a8482d325644a88c1910f900e60e28038823b108408e408f871e019c5c44039802a07fc04780390fce312c57c894082bf175c29686ed0681027e0af809e82cf15541cd8c9480fb101403e84268257036c37940818aea02fc09580810db905961d086ca82c71084079416180121c1a04bc3870736025a0afc62915f9057616d82a303ad056e0018ac88217042c4904157933e28220a8ca750a5a29ba051c71d05be057c051411b8586073c504410d999a15b466184db0bbe18da054c71d0151028e051811b16e502a608681de811f05440ff8b49189602a401c404583ea03840ab838d071e023c02280c7131d055e07380e1009223f45a2898c81d703ac4c640078fde001a0a8cc4b007209ec3ed410782b20094083414f847a2b5a0a5c1ed038e328209ac05f1705049e293828100b1048e54482511375047e2968a870d961d742eb838d03ca0e5a086c1e303da0a3416f40f989ea048a068c00301a1013e2278222803b0064027400f803a003a043c0d9010d005e112801680ff01fc00b40418082005a07bc16f002d03d6250824081e714b415840e58aa60c6c09380e481a70a2467540cd8dc601da046cc8d15c5020e679842b053101de33c86811771005e00b8a2280b714bc0704017802e264201ac0f91341005e0668051002e00d402d80770162020c0694077910a037418680f480b7033401a8051011a005c18680770106086c02d80d382922d7a02dc10100b501de1868c0d02762ebc32686cf00ee13bc226823f08422e2424a858480ef04ec1918076819b0234538405b90de0cc45474035952a02340288017006a016c041c06301a6262202dc3230d2229c417d8a86806b023400b8051061a015402d8083019a26a4079806300ba27bc01a893a81e70744066c52d1539020e4f48d3701e5016e010830d090a04d4383844719360e2c3a2850100120f041ee84d501ee08bc04181df040603344f4805b0c59033609a80cd0e960b42069c88513e502360468990810310942428081091a08ca046c017011a043400b802100a227cc186821b023e018c06981490ec5034e437832f01a5052632d8a8681a7004c6b884230d5624fc18380d3045d047e03181d102270f64543410d802e0144010801302c600340908db301b60514086814916360e6408980d3047e01741fc811e82930cac0e88c5b0fb104ee03187d8802f) (q (ReplayFast.packedGroup 6 0x216000819081070004041407580020ca2018c4f7006101ce05a800680bb1914026c0010681010e000832a808300041804035800204d2018c1bb10aa07dc2c7402d83520934626402b80020e9a012c001084205aa00bc0011b49001e0e88001800200ac29880031592000c000802514ae000c000802b005a001c03f810107ca2b044b580ff117e2a8a000c02b002e00d4018802b000200b403f81f7104a346c02081b702aa227c10189c913f214fc4ca404190aa03cc0214035806200ac016807300fe215438781f709ea013446986d119863332018c02b004a03540128a51005a009445f80ee805700ac0188035004a290201ac02b00620104016807f03ee346c27b87d1023620944bf8034808721540ee8669105d0106016807f03ee346c38784f710aa00ac018800103be078410687fd011a0a9c10381b50306167467d82a10a0a26ec53b821b111a2a22018c02d006201d4069807e806300c4020802d03ee077c2718039004a253c02f805b13cd01060128a168063001c012802d1422059451e80c9000628fa015c0af004b0074511800300f600b453e802501220522012c07b000e052404b8084802f005c0cc8006802f005c003400180ba000402180411481000603f8025008600b40008031006e0104504809d0056001c5548003010e0ccc2108402808301740158043000200b4298809301c6055c0398031006e019c4ba804102b5024e04980ec804b00b427b81f70e1e138c000885503be078410780f304aa00941654093805a13dc3e8802b02c5010609c8006806f1f4403f403189ee0684020402b805a024c1d783ab0056036c2388433015500ae01580430002055a015c02b003a00b404983b3008600dc511402b8056010c071402b80fe00ac00c8033000600b404983ab000e00c468e823709c6234c24b82ad164e06d41b58259194500de01b809d80ce233a049c043005a017404980e3009a01fa049c0ed0bfe00b202ec01d056a0524021c447005a0174021807980f21692021c02d00ba2c742238001000600b403a80890086001a042c007003a12b451140438086288c25680850125025e02b8a708127001c500805713f102165118037005a01d404484a7005a01d40448007144612b401b8057017d010e021800680bb0174016844700ea0224003803100360394048802c80bb00b42238075011200040b2800300b901d6016809d00fd0176003803100360074021c9e714ae253c0978a50806f123c003402584f2024a000c037004a079404281710c9a00b40fe80430002256a021c043132100de0428007035600c401b805d0175010e03a8085000e00c401281e5005a159c0fe81f108f6028c04b81310232010c12580af0476001a03ac075010a01ec0a44085806e288a03ac007006200dc02e80e3000e00c401b80ef00bb032c0204025904a077c0f0828d00ba0b7401b807f042a0564012803700fe03640168007006205245238a2308f6022404b81ab02620f041e781190212010c214824b043a29f202ec1df104a00dc03f802d0ace001c38e8a230292022452384ad132201744ad4037805a00dc03a81f7195901d601b8075005a159c05480c280eb007401681f7104a038a01bc02d006e09c413e8043036e0b7416a8368808703640834037805a13dc06c870f03ee20940c1826f04f2364401681f709ee0274053402d805a01fc08b8037022500fe00a81f504ce2eac6c98c48805b045c0168113006e03ba016c113003a00fc08b4017866604fc6a240078086005c003802d01c5010e00b807f00ea07dc27b8c6b008501d60038663002f001c03a801700fe02743e8867b0109005e003802d019e022403a4011837219ec13f8011030e005c137820f0335027642a81f709ee077c0f087fd011a081c0db810d0305023627b81f7198a18da03ac02d000e03dc03a80cf010a06e4010867b02fe004413f84b9002e2d444488292810b001c0854075805a03dc00384e303ee13dc0ef81e100b60afc1498d07054e060c31b8b3707361cf464a402d803a00b2037c06f03c10166215809c809f0694093402d820a14b454a890100a202b403f8089010a29c4082802d1446040c07b86a706ae0ba4326862906b6187405684790a5a04941b7807f000e0234197809b12b607940a1807502e2026406081a5009e029402c4105800e2a72081c0ad005a030c4f940f580060242016c02d015b001c0a4408793b22af2016c90100fe001c5238a23022e02240428a7112b600b424889f2805b11ec0018115010e121c5a580dd14fa2a6c4e0802d078210ac12880ac817f017c4b14043800e010c48d4007817e01fc05f800701e206dc07a81611a3903d601b800681e3215407840bf800e03ec07a80bf006f05040298036817f02fc00340fb803a00fa07ac0f5017503de0578a2281eb001c069c1611639001e07680d301da215400380f181e620ca003c0ed036e001c0788855027a1c3c0fb84e309ee05540f08183113e1ff42ce8571198e171c07d40f385161c4a078c67b04fe1f4400b400781da03c442a8a3b041e2d440ef81f7000e04f40df8cfb039103c607680d3803a034c0a388f481db03b451140ef942e03b603d80ae81a731ec53140cd89fa1782055c57501561062063c01d144503163e88946811b023443740bf807e02ee0578a16806f1c1c0908005006d) (ReplayFast.packedGroup 6 0x11b423e80470012000400e81331b02006a004c009004e0fbc1288aa512ca36bc4fd40278842029200cc00b01ea002c00a82350006000407d8115011a15cc23e85f5008e13742188063013213b423180790b4207940fd824b0f7e0a4c0f18b0f0406021453c40158002002c0c58089018602844c8400980122b7a005c051002a002c000801d144603ec0268075008619145708bb30032005c01380ab004214d4014c06b11fd009e1f181e913e100864a8895f0a82256200cc001003a288c07d818b0136079422640158016000400e8a2301862f845a58b67090e01c41e083c9071a013403a80930c8a2bd45748ae10dfe0c5434d8bb308520cbc02f806d083e337c23183bf05e2148403480b08017000400e8a2300160004020804d006a19140d989f100aa23fa005c001003a288c11f8019000203ec0648041009a025c00a86450dce175c0af8175083e07940ef80a304060e8c0058bcb11b100660008959019201041d18a8d169a23fa00ac95f1526321c482401180820002005c957035a021a000c00701ee00040158855003200440138a3b0cf60084005811b03ea005406f8874804f0064000802b004e005405b809f15ba2822013c001004e006442a802b023600ec05b402780220064000802b05aa0b64025829316a2046a008c019000200ac07882d5036e008463980110236009c68d820f0336095465e878909ae0fd4094402180020b6400c8855005628ec33d803f0235006600088550032140401881bb09e631cc01081f3101a00a416f820d033a0b1c05e402989e600cc3d98aeb109900860008019037621543db4019800200ac00c8d1b005200bc010831d043629dc47d80a7150500a600080191a3600ac02980288033000401581f5002200dc10780b7003205e4509812d129a23ec0488a6a806f07d40158029931200a44c540018006000452b401f83ca005e02e844c800303dc00b8a5100562974000894f003e024c5aa89e6800300ac00040178056297400b803d0086355c4a740178056297400b802b14ba253c0fa83e514c60e3c17c804911ea2d0c530402b81ee00dc03f80c3005600dc02c87d100fe01ca01bc037007201643e84039815e00ac50b40378056023c4f0802b0072023c01b8a67008601145b3838d0776079402d81de808b19fc0018a5511e6279402b8b4b149e0f046038044811f010c01583e3128d0016002808e80b7001402d40bd800a04da05cc00501d501de0028076816b001405a40b7800a2d3a024c005009102b600280ac8163001405c40ab800a02f204cc00502f5025600280aa811b00140ed406d800a01b2041c00515e502060028cb480ff00145a2406b800a1bf202fc005082d0036002800c8073017c049864f00721134511405f80be0794035806f80de0e2203ec1e1074a371c2e24079800a078465a806f1926059a037c38700de077a035c38d017d019e00284d91a21018e002847309d2139c26e807c80bf00ac07a8a508073001401581f702ca00e40ef81e1006e016c43a82a70c6e0e3405f8a3c806f0014383402b80be00dc0318991147201c4015406380fe025406180b68057001403f801110aa00aa02fc07f00b32f84035403b804e346c0bc81f313fd00ce0db850101a900ae0138b4f1a36083c0bc81f31122066c16f825513ea32f41e480d6802f0014060400b906601fa004cae100e90016002800b019a2a3c004800f803a034a005c00314fa2a6c004801d1446005c6198251085617ac02c80dd0086024c0468633034a365c08789911202003c0584009815e014406e800b13c2284401588ef000a138c52280c518660014004805f0076050c191823d019e19e40c4841f10c6079451e8c09013100ae01580dd13c20014031805f0196251a005c07f01b6002c03f80671536020c619400b8016002403f8033005600141ba805f006e255a033c00b0012001442a80670312094c42a850504ad019e2828080802f29c406c816f002e01fc06e8079148a278407a8a5d00ce00aa03cc01701ba01e44f980f901c501e64f88007006a019c4ac81451509005e0018a7b000603744f58079002e29da06cc0dd000605bc06c89eb126a02bc03d83f715020fa44a982e9028a019c53b40d982de01fc12380e5047e0fdc4a3814501b1039612380e51b5a2a1a072c14501c700d44ad40e19aa6013206dc00501b6004205dc0bb12ed01e60028078810307cc12b40798102002403c40db837231ca06cc01714b9034e0648a22816f01ac3e880a18276001a035c4f914e201ac33d8a3b09e6001427480a1016e264405680d311cd0286035800314762804069899a80d700742798a4300d6028400e8a3f016f001427483310086012433f830f05d5028627c801d147901ae00e84f914a202dc00286c509ce01ac0a680a0816f0074273806b00e502860fa809a80fb01f40bd4081828202840b080b7010103563d985228107020c48040d380c6001a000c00114b9033e08880e906ad00ee02f803a819703f44c24045808a2d9a000c0011b81032600084008047000401140c180020a6a05fc00110f902ee0008414816b0004070404980020122056c00101cd02ae00082e08153000416640a780020cd2052c0010df1028e00085be813b00041a1409780020cf202ac01300a9024e00083448123000414e408d80020aca043c0010459))) (q (ReplayFast.packedGroup 4 0x2743578007001a161c004807b000600b40b98175035a069c007824f150229e411a8a7b03ce175c0af8b530b0211442d5400f809a1914004817503ca00045fa8074800f00342b98001001201ec00280b5001e001c17380ad012a005411a80210a6a00a44c7400794e200140038061001e024c5aa89f3001a15cc05a899112b62a3c04180d0801f003c00040158012004405c400d800a001c00480011536094403080650152256c4c8806b1201001600280090126000400686ff15050036004800d150a000403d8a8b002a29ac11f80e102be06ac20f8bcb11f50056173800a801b003400480150a6600940118017017e022c24a401580020024535807515c2005c07081e5035a06ac0ef8a8311f6080c11a812b02462b7a006c005000629da005c001001201ec001800d14e22a7453e857300162a3c11a854115290036004800d14e20004002807501262b843278a8715362ecc128890113822c1c1b2895a801b0004004800314fa0214101800c8017000437f80768013031c000400580020074511800b000200540c5808900120014006c01f03bd002600580f50002005400180fb0032062c044801d002e07940ef81e100de21d41018211071a0b6412f828500120e941c58081026202cc2d88067001a13a403e801b010e0d8402740098002) (q (ReplayFast.packedGroup 1 0x40288003000a002c0268645000e04ac0088900800f31a40d681ab137a237c2788013010602ea001c00d00020074003800312690036000804d0c8a) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21871 : (runProg 6 (evenMask 217) (s21871,get4 s21871 0) p21871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h50 h51 h55 h57 h69 h74 h85 h89 h105 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6517 u25 25) u55 55) u89 89) u119 119)
  have u80 := (R (R (R (R Z6518 u25 25) u55 55) u89 89) u119 119)
  have u64 := (R (R (R (R Z6519 u25 25) u55 55) u89 89) u119 119)
  have u128 := (R (R (R (R Z6520 u25 25) u55 55) u89 89) u119 119)
  have u58 := (R (R (R (R (R Z7727 u25 25) u55 55) u89 89) u119 119) u122 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s21871 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4457,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1147,(R (R Z7457 u55 55) u119 119),Z1147,Z1147⟩,(R u112 Z2076 112),Z3321⟩,⟨⟨Z288,Z4979,Z288,Z288⟩,⟨(R u96 Z1458 96),(R (R Z7704 u25 25) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u105 Z2334 105),Z3651⟩,⟨⟨Z545,(R (R (R (R Z6835 u25 25) u55 55) u89 89) u119 119),Z545,Z545⟩,Z1757,(R u113 Z2605 113),Z3987⟩,⟨⟨(R Z930 u81 81),(R (R Z7091 u55 55) u119 119),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1897,(R u58 (R (R Z2968 u50 50) u57 57) 58),Z4197⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1218 32),(R (R Z7517 u25 25) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u58 (R u10 Z2156 10) 58),Z3384⟩,⟨⟨Z316,Z5196,Z316,Z316⟩,⟨(R u96 Z1546 96),Z7733,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2385 112),Z3761⟩,⟨⟨(R Z616 u80 80),(R (R Z6874 u55 55) u119 119),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1809,Z2675,Z4041⟩,⟨⟨(R Z986 u81 81),(R (R Z7148 u55 55) u119 119),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1956,Z3048,Z4257⟩⟩,⟨⟨⟨Z173,Z4657,Z173,Z173⟩,⟨(R (R Z1355 u89 89) u122 122),(R (R Z7580 u25 25) u89 89),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,(R u105 Z2230 105),Z3449⟩,⟨⟨Z353,Z5629,Z353,Z353⟩,⟨(R u96 Z1601 96),(R (R Z7783 u55 55) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2430 112),Z3823⟩,⟨⟨Z671,(R (R Z6942 u55 55) u119 119),Z671,Z671⟩,Z1844,Z2754,Z4109⟩,⟨⟨Z1024,(R (R (R (R Z7349 u25 25) u55 55) u89 89) u119 119),Z1024,Z1024⟩,Z1977,(R Z3131 u57 57),Z4335⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4723,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1409 u89 89),(R (R Z7619 u55 55) u119 119),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2279 112),Z3572⟩,⟨⟨(R u10 Z472 10),Z6771,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2500 49),Z3862⟩,⟨⟨(R Z771 u80 80),Z6995,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1864,(R (R Z2865 u55 55) u64 64),Z4147⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z7412 u25 25) u89 89),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2030,(R Z3208 u128 128),Z4397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1175 85),(R (R Z7464 u55 55) u119 119),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u105 Z2113 105),Z3326⟩,⟨⟨Z293,Z4993,Z293,Z293⟩,⟨(R u85 Z1500 85),(R (R Z7710 u25 25) u89 89),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u105 Z2340 105),Z3660⟩,⟨⟨Z560,Z6842,Z560,Z560⟩,(R Z1762 u97 97),(R Z2626 u119 119),Z3999⟩,⟨⟨(R Z934 u81 81),(R (R Z7119 u25 25) u89 89),(R Z934 u81 81),(R Z934 u81 81)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3005,Z4213⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4587,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1232 96),(R (R Z7527 u55 55) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2189,Z3417⟩,⟨⟨Z333,Z5241,Z333,Z333⟩,⟨(R u96 Z1556 96),(R (R Z7744 u55 55) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2389 112),Z3767⟩,⟨⟨Z628,(R (R Z6890 u25 25) u89 89),Z628,Z628⟩,(R Z1814 u97 97),Z2679,Z4063⟩,⟨⟨Z991,(R (R Z7296 u25 25) u89 89),Z991,Z991⟩,Z1960,(R u58 Z3054 58),Z4297⟩⟩,⟨⟨⟨Z183,Z4671,Z183,Z183⟩,⟨(R (R Z1359 u74 74) u122 122),(R (R Z7587 u25 25) u89 89),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,Z2242,Z3491⟩,⟨⟨Z382,Z5634,Z382,Z382⟩,⟨(R u96 Z1605 96),(R (R Z7793 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2434 112),Z3831⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z6961,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1848,(R Z2759 u50 50),Z4119⟩,⟨⟨Z1029,(R (R Z7358 u55 55) u119 119),Z1029,Z1029⟩,Z2007,Z3147,Z4349⟩⟩,⟨⟨⟨Z247,Z4755,Z247,Z247⟩,⟨(R u32 Z1420 32),(R (R Z7688 u25 25) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2286 112),Z3615⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R (R Z6795 u25 25) u89 89),(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,Z1723,(R u113 Z2508 113),Z3871⟩,⟨⟨(R Z775 u80 80),Z7003,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1868,(R (R Z2888 u119 119) u128 128),Z4159⟩,⟨⟨Z1114,(R (R Z7434 u25 25) u89 89),Z1114,Z1114⟩,(R u48 Z2047 48),(R Z3234 u64 64),Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1188 85),(R (R Z7490 u25 25) u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u105 Z2125 105),Z3339⟩,⟨⟨(R Z297 u69 69),Z5061,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1512 85),(R (R Z7721 u25 25) u89 89),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u48 Z2352 48),Z3670⟩,⟨⟨(R u10 Z567 10),Z6850,(R u10 Z567 10),(R u10 Z567 10)⟩,(R (R Z1788 u3 3) u51 51),Z2647,Z4011⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R (R Z7124 u25 25) u55 55) u89 89) u119 119),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z1931,(R (R Z3020 u51 51) u57 57),Z4229⟩⟩,⟨⟨⟨Z141,Z4611,Z141,Z141⟩,⟨(R u96 Z1241 96),Z7541,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u105 Z2218 105),Z3427⟩,⟨⟨Z343,Z5440,Z343,Z343⟩,⟨(R u96 Z1560 96),(R (R Z7764 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2404 48),Z3774⟩,⟨⟨Z651,Z6919,Z651,Z651⟩,Z1821,(R u49 Z2698 49),Z4079⟩,⟨⟨Z1005,Z7312,Z1005,Z1005⟩,Z1968,(R (R Z3100 u122 122) u128 128),Z4311⟩⟩,⟨⟨⟨Z188,Z4695,Z188,Z188⟩,⟨Z1380,(R (R Z7593 u55 55) u119 119),Z1380,Z1380⟩,(R u48 Z2254 48),Z3498⟩,⟨⟨(R Z400 u80 80),Z5820,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z7807,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3849⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z6982 u25 25) u89 89),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1853,Z2780,Z4129⟩,⟨⟨Z1037,Z7371,Z1037,Z1037⟩,Z2018,(R Z3156 u117 117),Z4361⟩⟩,⟨⟨⟨Z263,Z4909,Z263,Z263⟩,⟨(R u96 Z1444 96),(R (R (R (R Z7693 u25 25) u55 55) u89 89) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R Z2316 u41 41),Z3632⟩,⟨⟨Z518,Z6808,Z518,Z518⟩,(R (R Z1737 u2 2) u50 50),(R u113 Z2551 113),Z3881⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z7012 u55 55) u119 119),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,Z1874,(R u113 Z2930 113),Z4171⟩,⟨⟨(R u85 Z1125 85),(R (R Z7439 u25 25) u89 89),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u112 Z2061 112),(R (R Z3259 u119 119) u128 128),Z4421⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4539,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1210 32),(R (R Z7512 u25 25) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u105 (R Z2133 u97 97) 105),Z3357⟩,⟨⟨Z309,Z5118,Z309,Z309⟩,⟨(R u32 Z1530 32),(R (R Z7726 u25 25) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2375 112),Z3716⟩,⟨⟨Z601,Z6858,Z601,Z601⟩,Z1797,Z2665,Z4033⟩,⟨⟨Z972,Z7140,Z972,Z972⟩,Z1951,Z3042,Z4245⟩⟩,⟨⟨⟨Z161,Z4635,Z161,Z161⟩,⟨(R u96 Z1247 96),(R (R Z7557 u55 55) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u105 Z2226 105),Z3443⟩,⟨⟨(R Z348 u69 69),Z5506,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1579 32),(R (R Z7772 u55 55) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2408 48),Z3810⟩,⟨⟨(R Z666 u69 69),Z6933,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1834,Z2744,Z4095⟩,⟨⟨Z1018,(R (R Z7344 u25 25) u89 89),Z1018,Z1018⟩,Z1973,Z3108,Z4323⟩⟩,⟨⟨⟨Z192,Z4713,Z192,Z192⟩,⟨Z1403,Z7606,Z1403,Z1403⟩,(R u112 Z2269 112),Z3506⟩,⟨⟨(R u65 Z443 65),(R (R Z6720 u25 25) u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1648 96),Z7817,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2477 112),Z3855⟩,⟨⟨Z761,(R (R Z6987 u25 25) u89 89),Z761,Z761⟩,Z1858,(R Z2784 u117 117),Z4137⟩,⟨⟨Z1041,(R (R Z7400 u25 25) u89 89),Z1041,Z1041⟩,(R Z2026 u119 119),(R Z3182 u64 64),Z4369⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4940,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1451 96),(R (R Z7699 u25 25) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2329,Z3641⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6830 u25 25) u89 89),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1752,(R u113 Z2558 113),Z3977⟩,⟨⟨Z921,Z7069,Z921,Z921⟩,Z1892,(R u58 Z2959 58),Z4181⟩,⟨⟨(R u85 Z1129 85),(R (R Z7449 u55 55) u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u112 Z2070 112),Z3317,Z4435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4459,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1148,Z7460,Z1148,Z1148⟩,Z2079,Z3322⟩,⟨⟨Z289,Z4984,Z289,Z289⟩,⟨Z1463,(R (R Z7706 u25 25) u89 89),Z1463,Z1463⟩,Z2335,Z3654⟩,⟨⟨Z556,(R (R Z6837 u25 25) u89 89),Z556,Z556⟩,(R Z1759 u97 97),(R u113 Z2615 113),Z3989⟩,⟨⟨(R Z931 u81 81),(R (R Z7096 u25 25) u89 89),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1899,(R u58 (R (R Z2970 u50 50) u57 57) 58),Z4201⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1219 32),(R (R (R (R Z7518 u25 25) u55 55) u89 89) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u105 Z2164 105),Z3385⟩,⟨⟨Z320,Z5202,Z320,Z320⟩,⟨(R u96 Z1547 96),(R (R Z7737 u55 55) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2386 112),Z3763⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z6880 u55 55) u119 119),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z1811,Z2676,Z4043⟩,⟨⟨(R Z988 u81 81),(R (R Z7163 u55 55) u119 119),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1957,Z3049,Z4259⟩⟩,⟨⟨⟨Z178,Z4659,Z178,Z178⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R Z7582 u25 25) u89 89),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,(R u105 Z2231 105),Z3454⟩,⟨⟨Z354,Z5630,Z354,Z354⟩,⟨(R u96 Z1602 96),Z7786,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2431 112),Z3826⟩,⟨⟨(R u10 Z676 10),(R (R Z6948 u25 25) u89 89),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1845,(R Z2755 u50 50),Z4111⟩,⟨⟨Z1025,(R (R Z7352 u25 25) u89 89),Z1025,Z1025⟩,Z1990,Z3134,Z4337⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4725,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1410 u89 89),(R (R Z7623 u55 55) u119 119),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u112 Z2280 112),Z3596⟩,⟨⟨(R u10 Z475 10),(R (R Z6782 u25 25) u89 89),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2501 49),Z3866⟩,⟨⟨(R Z772 u80 80),(R (R Z6997 u55 55) u119 119),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1865,(R Z2866 u64 64),Z4149⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7415,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2038 48),(R (R Z3210 u122 122) u128 128),Z4405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4487,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1177 85),Z7466,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u105 Z2116 105),Z3327⟩,⟨⟨(R Z294 u69 69),Z4996,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1501 85),(R (R Z7711 u25 25) u89 89),(R u85 Z1501 85),(R u85 Z1501 85)⟩,Z2345,Z3661⟩,⟨⟨Z562,(R (R Z6844 u55 55) u119 119),Z562,Z562⟩,(R Z1763 u97 97),Z2628,Z4001⟩,⟨⟨Z936,(R (R Z7120 u25 25) u89 89),Z936,Z936⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3006,Z4219⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1235 96),Z7531,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2209,Z3418⟩,⟨⟨Z334,Z5357,Z334,Z334⟩,⟨(R u96 Z1557 96),Z7746,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2390 112),Z3769⟩,⟨⟨Z634,Z6892,Z634,Z634⟩,(R Z1815 u97 97),Z2680,Z4065⟩,⟨⟨Z992,Z7297,Z992,Z992⟩,Z1962,(R Z3077 u64 64),Z4299⟩⟩,⟨⟨⟨Z184,Z4677,Z184,Z184⟩,⟨Z1360,Z7589,Z1360,Z1360⟩,(R u48 Z2247 48),Z3493⟩,⟨⟨Z385,Z5635,Z385,Z385⟩,⟨(R u96 Z1606 96),Z7796,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2435 112),Z3842⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z6963,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z1850,Z2774,Z4121⟩,⟨⟨Z1031,Z7360,Z1031,Z1031⟩,Z2010,(R Z3152 u117 117),Z4353⟩⟩,⟨⟨⟨Z256,Z4829,Z256,Z256⟩,⟨(R u32 Z1430 32),(R (R Z7689 u25 25) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2287 112),Z3616⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z6796,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R Z1734 u2 2),(R u113 Z2512 113),Z3875⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7005 u55 55) u119 119),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1869,(R (R Z2890 u119 119) u128 128),Z4163⟩,⟨⟨(R Z1116 u21 21),(R (R Z7435 u25 25) u89 89),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u48 Z2048 48),(R (R Z3236 u55 55) u64 64),Z4413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4507,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1191,Z7491,Z1191,Z1191⟩,(R u105 Z2128 105),Z3341⟩,⟨⟨(R Z298 u69 69),Z5067,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1515 u89 89),(R (R Z7722 u25 25) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2359 48),Z3674⟩,⟨⟨(R u10 Z568 10),(R (R Z6852 u55 55) u119 119),(R u10 Z568 10),(R u10 Z568 10)⟩,(R (R Z1789 u3 3) u51 51),Z2648,Z4017⟩,⟨⟨Z967,(R (R Z7126 u25 25) u89 89),Z967,Z967⟩,Z1934,(R (R Z3023 u51 51) u57 57),Z4237⟩⟩,⟨⟨⟨Z158,Z4613,Z158,Z158⟩,⟨(R u96 Z1242 96),(R (R Z7542 u55 55) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u105 Z2219 105),Z3428⟩,⟨⟨Z345,Z5441,Z345,Z345⟩,⟨(R u96 Z1561 96),(R (R Z7765 u55 55) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2405 48),Z3794⟩,⟨⟨Z654,(R (R Z6921 u25 25) u89 89),Z654,Z654⟩,Z1822,Z2734,Z4081⟩,⟨⟨Z1010,(R (R Z7321 u25 25) u89 89),Z1010,Z1010⟩,Z1969,(R (R Z3101 u122 122) u128 128),Z4317⟩⟩,⟨⟨⟨Z189,Z4707,Z189,Z189⟩,⟨(R Z1382 u25 25),Z7597,(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u48 Z2259 48),Z3500⟩,⟨⟨(R Z403 u80 80),Z5821,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1643 96),(R (R Z7808 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2472 112),Z3850⟩,⟨⟨Z724,(R (R Z6983 u25 25) u89 89),Z724,Z724⟩,Z1854,(R Z2781 u117 117),Z4131⟩,⟨⟨Z1038,Z7372,Z1038,Z1038⟩,Z2021,(R Z3157 u117 117),Z4363⟩⟩,⟨⟨⟨Z267,Z4915,Z267,Z267⟩,⟨(R u96 Z1445 96),(R (R Z7695 u25 25) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u105 Z2326 105),Z3633⟩,⟨⟨Z519,Z6813,Z519,Z519⟩,Z1749,(R u113 Z2552 113),Z3885⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z7014,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z1881,(R u113 (R u105 Z2933 105) 113),Z4173⟩,⟨⟨(R u85 Z1126 85),(R (R (R (R Z7440 u25 25) u55 55) u89 89) u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2064 112),(R Z3260 u128 128),Z4423⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4555,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1212 32),(R (R Z7513 u25 25) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u105 (R Z2134 u97 97) 105),Z3372⟩,⟨⟨Z310,Z5125,Z310,Z310⟩,⟨(R u32 Z1531 32),(R (R (R (R Z7728 u25 25) u55 55) u89 89) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2376 112),Z3739⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z6859 u55 55) u119 119),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1798,Z2669,Z4035⟩,⟨⟨(R Z983 u81 81),(R (R Z7141 u55 55) u119 119),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1953,Z3043,Z4247⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4641,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1250,(R (R Z7563 u55 55) u119 119),Z1250,Z1250⟩,(R u105 Z2227 105),Z3445⟩,⟨⟨(R Z349 u69 69),Z5591,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1582 32),Z7774,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2409 48),Z3813⟩,⟨⟨(R Z668 u69 69),(R (R Z6935 u25 25) u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1839,Z2748,Z4103⟩,⟨⟨Z1019,(R (R Z7345 u25 25) u89 89),Z1019,Z1019⟩,Z1974,Z3109,Z4327⟩⟩,⟨⟨⟨Z193,Z4715,Z193,Z193⟩,⟨Z1404,Z7607,Z1404,Z1404⟩,(R u112 Z2273 112),Z3510⟩,⟨⟨(R u105 (R u65 Z447 65) 105),(R (R Z6737 u25 25) u89 89),(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1649 96),(R (R Z7839 u55 55) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2478 112),Z3856⟩,⟨⟨Z763,(R (R (R (R Z6988 u25 25) u55 55) u89 89) u119 119),Z763,Z763⟩,Z1859,(R Z2785 u117 117),Z4139⟩,⟨⟨(R u85 Z1070 85),Z7402,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2027 u119 119),(R (R Z3205 u122 122) u128 128),Z4373⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4946,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1452 96),(R (R Z7700 u25 25) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2330,Z3642⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6831 u25 25) u89 89),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1753,(R Z2574 u122 122),Z3979⟩,⟨⟨Z922,(R (R Z7071 u25 25) u89 89),Z922,Z922⟩,Z1893,(R u58 Z2962 58),Z4183⟩,⟨⟨(R u85 Z1130 85),Z7451,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u112 Z2071 112),Z3318,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4461,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1154,Z7462,Z1154,Z1154⟩,(R u105 Z2110 105),Z3323⟩,⟨⟨Z290,Z4985,Z290,Z290⟩,⟨Z1466,(R (R Z7707 u25 25) u89 89),Z1466,Z1466⟩,(R u105 Z2338 105),Z3656⟩,⟨⟨Z557,(R (R Z6838 u25 25) u89 89),Z557,Z557⟩,(R Z1760 u97 97),(R u113 Z2616 113),Z3993⟩,⟨⟨(R Z932 u81 81),(R (R Z7103 u55 55) u119 119),(R Z932 u81 81),(R Z932 u81 81)⟩,(R (R Z1919 u69 69) u97 97),(R u58 (R (R Z2971 u50 50) u57 57) 58),Z4203⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4581,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1221 32),(R (R Z7520 u25 25) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u105 Z2167 105),Z3399⟩,⟨⟨(R Z326 u3 3),Z5235,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1548 96),Z7739,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2387 112),Z3764⟩,⟨⟨Z618,Z6886,Z618,Z618⟩,(R Z1812 u97 97),Z2677,Z4047⟩,⟨⟨Z989,(R (R Z7169 u55 55) u119 119),Z989,Z989⟩,Z1958,Z3050,Z4275⟩⟩,⟨⟨⟨Z179,Z4663,Z179,Z179⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R Z7583 u25 25) u89 89),(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,Z2232,Z3488⟩,⟨⟨(R Z378 u16 16),Z5632,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1603 96),(R (R Z7787 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2432 112),Z3828⟩,⟨⟨(R Z695 u16 16),Z6951,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1846,(R Z2756 u50 50),Z4113⟩,⟨⟨Z1027,Z7354,Z1027,Z1027⟩,(R Z1998 u55 55),Z3138,Z4339⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4729,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1412 u89 89),(R (R Z7628 u55 55) u119 119),(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u112 Z2281 112),Z3613⟩,⟨⟨(R u10 Z478 10),Z6785,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u49 (R u1 Z1678 1) 49),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3868⟩,⟨⟨(R Z773 u80 80),Z6999,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1866,Z2882,Z4151⟩,⟨⟨Z1095,Z7418,Z1095,Z1095⟩,(R u48 Z2039 48),Z3211,Z4407⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4497,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u85 Z1185 85),(R (R Z7479 u55 55) u119 119),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u105 Z2121 105),Z3328⟩,⟨⟨(R Z295 u69 69),Z4999,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1506 85),(R (R Z7718 u25 25) u89 89),(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z2348,Z3665⟩,⟨⟨Z564,Z6847,Z564,Z564⟩,Z1765,Z2645,Z4007⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7122 u25 25) u89 89),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z1924,Z3009,Z4221⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4603,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1236 96),Z7533,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2212 u41 41),Z3420⟩,⟨⟨Z335,Z5361,Z335,Z335⟩,⟨(R u96 Z1558 96),(R (R Z7755 u55 55) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2399,Z3771⟩,⟨⟨(R Z643 u9 9),Z6893,(R Z643 u9 9),(R Z643 u9 9)⟩,(R Z1817 u97 97),(R u49 Z2686 49),Z4069⟩,⟨⟨Z993,Z7307,Z993,Z993⟩,Z1963,Z3086,Z4303⟩⟩,⟨⟨⟨Z186,Z4681,Z186,Z186⟩,⟨Z1368,Z7591,Z1368,Z1368⟩,(R u48 Z2248 48),Z3495⟩,⟨⟨Z386,Z5636,Z386,Z386⟩,⟨(R u96 Z1607 96),Z7803,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2436 112),Z3847⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z6966,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1851,Z2775,Z4123⟩,⟨⟨Z1035,Z7362,Z1035,Z1035⟩,Z2014,(R Z3153 u117 117),Z4355⟩⟩,⟨⟨⟨Z261,Z4904,Z261,Z261⟩,⟨(R u32 Z1432 32),(R (R Z7691 u25 25) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2295,Z3619⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z6798,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R (R Z1735 u2 2) u50 50),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3879⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7008,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1870,(R (R Z2891 u119 119) u128 128),Z4167⟩,⟨⟨(R u85 Z1122 85),(R (R Z7436 u25 25) u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u48 Z2050 48),Z3250,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u119 119),Z7493,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u105 (R Z2130 u97 97) 105),Z3351⟩,⟨⟨Z300,Z5089,Z300,Z300⟩,⟨Z1519,(R (R (R (R Z7723 u25 25) u55 55) u89 89) u119 119),Z1519,Z1519⟩,(R u48 Z2360 48),Z3680⟩,⟨⟨Z599,Z6854,Z599,Z599⟩,(R (R Z1791 u3 3) u51 51),(R (R Z2652 u50 50) u51 51),Z4023⟩,⟨⟨Z968,(R (R Z7133 u55 55) u119 119),Z968,Z968⟩,Z1943,Z3031,Z4241⟩⟩,⟨⟨⟨Z159,Z4615,Z159,Z159⟩,⟨(R u96 Z1244 96),Z7544,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2223,Z3430⟩,⟨⟨Z346,Z5491,Z346,Z346⟩,⟨Z1572,Z7770,Z1572,Z1572⟩,(R u48 Z2406 48),Z3797⟩,⟨⟨Z660,Z6922,Z660,Z660⟩,Z1828,Z2742,Z4083⟩,⟨⟨Z1016,Z7326,Z1016,Z1016⟩,Z1971,(R Z3103 u128 128),Z4319⟩⟩,⟨⟨⟨Z190,Z4709,Z190,Z190⟩,⟨Z1394,Z7600,Z1394,Z1394⟩,(R u48 Z2260 48),Z3503⟩,⟨⟨(R Z404 u80 80),Z5835,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1644 96),Z7810,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2473 112),Z3852⟩,⟨⟨Z735,(R (R Z6984 u25 25) u89 89),Z735,Z735⟩,Z1856,(R Z2782 u117 117),Z4133⟩,⟨⟨Z1039,Z7375,Z1039,Z1039⟩,(R Z2024 u119 119),Z3158,Z4365⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4921,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1446 96),(R (R Z7696 u25 25) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u105 Z2327 105),Z3637⟩,⟨⟨Z522,(R (R Z6814 u55 55) u119 119),Z522,Z522⟩,Z1750,(R u113 Z2554 113),Z3973⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R Z7033 u55 55) u119 119),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,Z1886,(R u113 (R u105 Z2936 105) 113),Z4175⟩,⟨⟨(R u85 Z1127 85),(R (R Z7442 u25 25) u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2065 112),(R (R Z3261 u119 119) u128 128),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1215 32),(R (R Z7514 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u105 (R Z2135 u97 97) 105),Z3375⟩,⟨⟨Z314,Z5129,Z314,Z314⟩,⟨(R u32 Z1532 32),(R (R (R (R Z7729 u25 25) u55 55) u89 89) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2377 112),Z3756⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z6861,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1800,Z2670,Z4037⟩,⟨⟨(R Z984 u81 81),Z7144,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1954,Z3044,Z4251⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4643,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1307,(R (R Z7578 u25 25) u89 89),Z1307,Z1307⟩,(R u105 Z2228 105),Z3446⟩,⟨⟨(R Z350 u69 69),Z5592,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1599 96),Z7775,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2428 112),Z3816⟩,⟨⟨(R Z669 u69 69),Z6936,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1841,Z2749,Z4105⟩,⟨⟨Z1022,(R (R Z7347 u25 25) u89 89),Z1022,Z1022⟩,Z1975,Z3115,Z4331⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4717,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,(R (R Z7608 u55 55) u119 119),Z1406,Z1406⟩,(R u112 Z2274 112),Z3528⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z6742,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1652 96),(R (R Z7845 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2481 112),Z3860⟩,⟨⟨Z765,(R (R Z6990 u25 25) u89 89),Z765,Z765⟩,Z1860,Z2840,Z4141⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z7403,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R Z2028 u119 119),(R (R Z3206 u122 122) u128 128),Z4383⟩⟩,⟨⟨⟨Z284,Z4953,Z284,Z284⟩,⟨(R u96 Z1456 96),(R (R (R (R Z7701 u25 25) u55 55) u89 89) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u105 Z2332 105),Z3644⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6833 u25 25) u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1755,(R u113 Z2603 113),Z3981⟩,⟨⟨Z924,Z7073,Z924,Z924⟩,Z1894,(R u58 Z2965 58),Z4187⟩,⟨⟨(R u85 Z1131 85),Z7453,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u112 Z2073 112),Z3319,Z4453⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1170 u21 21) u55 55),Z7463,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,(R u105 Z2112 105),Z3325⟩,⟨⟨Z291,Z4989,Z291,Z291⟩,⟨(R Z1490 u21 21),(R (R (R (R Z7708 u25 25) u55 55) u89 89) u119 119),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u105 Z2339 105),Z3658⟩,⟨⟨Z559,Z6840,Z559,Z559⟩,(R Z1761 u97 97),(R u113 Z2617 113),Z3997⟩,⟨⟨(R Z933 u81 81),(R (R Z7118 u25 25) u89 89),(R Z933 u81 81),(R Z933 u81 81)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z2999,Z4205⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4583,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1229 96),Z7525,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R Z2188 u74 74) u122 122),Z3412⟩,⟨⟨Z332,Z5240,Z332,Z332⟩,⟨(R u96 Z1549 96),Z7740,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2388 112),Z3765⟩,⟨⟨Z622,Z6888,Z622,Z622⟩,(R Z1813 u97 97),Z2678,Z4051⟩,⟨⟨Z990,Z7294,Z990,Z990⟩,Z1959,Z3052,Z4279⟩⟩,⟨⟨⟨Z182,Z4667,Z182,Z182⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R (R Z7584 u25 25) u55 55) u89 89) u119 119),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,Z2240,Z3489⟩,⟨⟨Z380,Z5633,Z380,Z380⟩,⟨(R u96 Z1604 96),Z7790,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2433 112),Z3830⟩,⟨⟨Z706,(R (R Z6960 u25 25) u89 89),Z706,Z706⟩,Z1847,(R Z2757 u50 50),Z4115⟩,⟨⟨Z1028,Z7356,Z1028,Z1028⟩,Z2004,Z3141,Z4343⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4731,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1414 32),(R (R Z7629 u55 55) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2285 112),Z3614⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z6787,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,Z1712,(R u113 Z2506 113),Z3869⟩,⟨⟨(R Z774 u80 80),Z7001,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1867,(R (R Z2887 u119 119) u128 128),Z4155⟩,⟨⟨Z1113,(R (R Z7419 u55 55) u119 119),Z1113,Z1113⟩,(R u48 Z2041 48),Z3223,Z4409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4501,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1186 85),(R (R Z7485 u55 55) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u105 Z2122 105),Z3333⟩,⟨⟨(R Z296 u69 69),Z5001,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1507 85),(R (R (R (R Z7719 u25 25) u55 55) u89 89) u119 119),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2351 48),Z3668⟩,⟨⟨Z565,Z6848,Z565,Z565⟩,(R Z1787 u3 3),Z2646,Z4009⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7123 u25 25) u89 89),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,Z1930,Z3018,Z4227⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4605,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1238 96),Z7540,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u105 Z2217 105),Z3424⟩,⟨⟨Z336,Z5436,Z336,Z336⟩,⟨(R u96 Z1559 96),(R (R Z7759 u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2401,Z3773⟩,⟨⟨(R Z644 u9 9),(R (R Z6897 u55 55) u119 119),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1818,(R u49 Z2687 49),Z4071⟩,⟨⟨Z999,Z7310,Z999,Z999⟩,Z1967,(R (R Z3099 u122 122) u128 128),Z4307⟩⟩,⟨⟨⟨Z187,Z4685,Z187,Z187⟩,⟨Z1377,Z7592,Z1377,Z1377⟩,(R u48 Z2253 48),Z3496⟩,⟨⟨Z392,Z5772,Z392,Z392⟩,⟨(R u96 Z1608 96),Z7806,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2437 112),Z3848⟩,⟨⟨(R Z721 u80 80),(R (R Z6967 u55 55) u119 119),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1852,Z2776,Z4127⟩,⟨⟨Z1036,(R (R Z7366 u55 55) u119 119),Z1036,Z1036⟩,Z2016,(R Z3155 u117 117),Z4359⟩⟩,⟨⟨⟨Z262,Z4906,Z262,Z262⟩,⟨(R u96 Z1440 96),(R (R Z7692 u25 25) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2315,Z3620⟩,⟨⟨Z512,(R (R Z6807 u25 25) u89 89),Z512,Z512⟩,(R (R Z1736 u2 2) u50 50),(R u113 Z2549 113),Z3880⟩,⟨⟨Z883,Z7010,Z883,Z883⟩,Z1871,(R Z2892 u128 128),Z4169⟩,⟨⟨(R u85 Z1124 85),(R (R Z7438 u25 25) u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2058 112),(R (R Z3258 u119 119) u128 128),Z4417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4527,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1209 32),(R (R Z7497 u55 55) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u105 (R Z2131 u97 97) 105),Z3352⟩,⟨⟨Z308,Z5095,Z308,Z308⟩,⟨(R u32 Z1522 32),(R (R Z7725 u25 25) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2364 48),Z3684⟩,⟨⟨Z600,Z6857,Z600,Z600⟩,Z1796,Z2659,Z4025⟩,⟨⟨Z969,Z7137,Z969,Z969⟩,Z1945,Z3035,Z4243⟩⟩,⟨⟨⟨Z160,Z4633,Z160,Z160⟩,⟨(R u96 Z1245 96),Z7545,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2224,Z3441⟩,⟨⟨(R Z347 u69 69),Z5492,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1577 32),Z7771,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2407 48),Z3799⟩,⟨⟨(R Z665 u69 69),Z6924,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1833,Z2743,Z4087⟩,⟨⟨Z1017,(R (R Z7343 u25 25) u89 89),Z1017,Z1017⟩,Z1972,(R (R Z3104 u122 122) u128 128),Z4321⟩⟩,⟨⟨⟨Z191,Z4711,Z191,Z191⟩,⟨Z1395,(R (R Z7601 u55 55) u119 119),Z1395,Z1395⟩,(R u48 Z2261 48),Z3505⟩,⟨⟨(R Z405 u80 80),Z5836,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1645 96),(R (R Z7814 u55 55) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2474 112),Z3854⟩,⟨⟨Z736,(R (R Z6986 u25 25) u89 89),Z736,Z736⟩,Z1857,(R Z2783 u117 117),Z4135⟩,⟨⟨Z1040,Z7376,Z1040,Z1040⟩,Z2025,(R u58 Z3163 58),Z4367⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4924,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1450 96),(R (R Z7697 u25 25) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u105 Z2328 105),Z3639⟩,⟨⟨Z531,(R (R Z6829 u25 25) u89 89),Z531,Z531⟩,Z1751,(R u113 Z2555 113),Z3975⟩,⟨⟨Z920,(R (R Z7057 u25 25) u89 89),Z920,Z920⟩,Z1887,(R u58 Z2958 58),Z4179⟩,⟨⟨(R u85 Z1128 85),(R (R Z7443 u25 25) u89 89),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u112 Z2067 112),(R (R Z3262 u119 119) u128 128),Z4429⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1216 32),(R (R Z7516 u25 25) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2136,Z3380⟩,⟨⟨Z315,Z5132,Z315,Z315⟩,⟨(R u32 Z1535 32),(R (R Z7732 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2378 112),Z3758⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z6862,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1808,Z2673,Z4039⟩,⟨⟨(R Z985 u81 81),Z7147,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1955,Z3046,Z4255⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4647,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u58 (R u10 Z1327 10) 58),(R (R Z7579 u25 25) u89 89),(R u58 (R u10 Z1327 10) 58),(R u58 (R u10 Z1327 10) 58)⟩,(R u105 Z2229 105),Z3447⟩,⟨⟨(R Z352 u69 69),Z5625,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1600 96),Z7782,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2429 112),Z3817⟩,⟨⟨(R Z670 u69 69),Z6938,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1843,Z2750,Z4107⟩,⟨⟨Z1023,(R (R Z7348 u25 25) u89 89),Z1023,Z1023⟩,Z1976,(R Z3130 u57 57),Z4333⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4719,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1408 u89 89),Z7611,(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2275 112),Z3536⟩,⟨⟨(R u10 Z471 10),(R (R Z6768 u25 25) u89 89),(R u10 Z471 10),(R u10 Z471 10)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3861⟩,⟨⟨Z767,(R (R Z6991 u25 25) u89 89),Z767,Z767⟩,Z1863,Z2853,Z4143⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7407 u55 55) u119 119),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R Z2029 u119 119),(R (R Z3207 u122 122) u128 128),Z4389⟩⟩,⟨⟨⟨Z285,Z4959,Z285,Z285⟩,⟨(R u96 Z1457 96),(R (R Z7703 u25 25) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u105 Z2333 105),Z3649⟩,⟨⟨Z539,(R (R Z6834 u25 25) u89 89),Z539,Z539⟩,Z1756,(R u113 Z2604 113),Z3985⟩,⟨⟨Z925,Z7086,Z925,Z925⟩,Z1896,(R u58 (R (R Z2967 u50 50) u57 57) 58),Z4189⟩,⟨⟨Z1140,Z7456,Z1140,Z1140⟩,(R u112 Z2074 112),Z3320,Z4455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21871 ok21871)
