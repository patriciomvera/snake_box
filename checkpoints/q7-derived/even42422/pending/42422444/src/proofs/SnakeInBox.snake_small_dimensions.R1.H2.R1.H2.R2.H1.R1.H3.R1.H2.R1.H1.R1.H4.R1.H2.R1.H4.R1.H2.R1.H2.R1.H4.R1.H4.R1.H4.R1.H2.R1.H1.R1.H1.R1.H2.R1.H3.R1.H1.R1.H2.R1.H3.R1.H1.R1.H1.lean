import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s39050 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 128105521160359) (lf 1080981565829988419) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291179273090748661770) (lf 725164211797442572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361843598065704) (lf 738668411462385678) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 81000834017446539126980612) (lf 3293523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 6862900449926877265948) (lf 11879686289) (lf 11879686289)) (node (lf 1522263958689046594) (lf 1157540564095877158) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727597867093) (lf 8560172040397571784730) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691241497) (lf 3309947) (lf 3691241497) (lf 3691241497)) (node (lf 67624059232283) (lf 7896044219945569435678) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 134151224066156) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 8560199068592405823526) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999887088878043278) (lf 981891931754414110) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1564833) (lf 8855401025763917086774) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 9076743914961557405704) (lf 8523604047) (lf 8523604047)) (node (lf 1056895) (lf 16509747308) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11208351879) (lf 3440941) (lf 11208351879) (lf 11208351879)) (node (lf 12483674284) (lf 6715299469142098378768) (lf 12483674284) (lf 12483674284)) (node (lf 114912724082885) (lf 738678859104550926) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255283307) (lf 111060204470286) (lf 8255283307) (lf 8255283307))) (node (node (lf 43433863553039) (lf 3539297) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950966136868) (lf 6862972507520915324956) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762974726248130400632900) (lf 141301337702450) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 1044919783193903130) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 32437673631771) (lf 684626310546522128) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107771) (lf 9372026940224896368670) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 9076428662987640897544) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13946297033705294348346) (lf 884786) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1351717) (lf 927836086473351212) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 9150566947541339553850) (lf 680003) (lf 680003)) (node (lf 761945) (lf 6125012663782550487052) (lf 761945) (lf 761945)) (node (lf 3293443) (lf 1126015363751706706) (lf 3293443) (lf 3293443)))) (node (node (node (lf 84122371432583) (lf 3375425) (lf 84122371432583) (lf 84122371432583)) (node (lf 846773498580074636) (lf 7896026197850478526480) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1504246261309063182) (lf 1157559254183215118) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 17114734823) (lf 9224317870850037137422) (lf 17114734823) (lf 17114734823))) (node (node (lf 113811198697607) (lf 3309933) (lf 113811198697607) (lf 113811198697607)) (node (lf 7986405415) (lf 8043681221830785957916) (lf 7986405415) (lf 7986405415)) (node (lf 14832804037) (lf 1157559257807093828) (lf 14832804037) (lf 14832804037)) (node (lf 1684415537923153974) (lf 115459727441956) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 102265185861787) (lf 1135014318145765392) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091037) (lf 7896026213243641315372) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 7231871349203642138632) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 1126035154961088562) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30239724216359) (lf 1135006070465912884) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 9372081009808703979598) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105553) (lf 9395650572) (lf 2105553) (lf 2105553)) (lf 3244301))) (node (node (node (lf 5033271307) (lf 3490121) (lf 5033271307) (lf 5033271307)) (node (lf 105015105872015) (lf 9371702677753190219800) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 11006148641) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188991568) (lf 7453232287984164061210) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 97316510998665) (lf 3228023) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 8043555122140730982430) (lf 8120639529) (lf 8120639529)) (node (lf 135254830145746) (lf 16510099574) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372058511608756486326) (lf 91266713272358) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 121506572230797) (lf 900805692213452828) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292319) (lf 9371864822732938641460) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 9076680864566774104072) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609204125884) (lf 115462277578826) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 31338833174565) (lf 1135017065582231619) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 725157614459142152) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 8560235083095773691916) (lf 16443547813) (lf 16443547813)) (lf 3326231)))) (node (node (node (node (lf 548875) (lf 3309861) (lf 548875) (lf 548875)) (node (lf 101716168319113) (lf 1135026965952036954) (lf 101716168319113) (lf 101716168319113)) (node (lf 981897982156300482) (lf 10805673996) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132506789388457) (lf 7453232281387094294542) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552868493) (lf 3473749) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 7822131141761518780444) (lf 16174686353) (lf 16174686353)) (node (lf 133605361361107) (lf 141298385125414) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675407239156768820) (lf 111061009776666) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 152835740385304) (lf 3416479) (lf 152835740385304) (lf 152835740385304)) (node (lf 11585104751533025091610) (lf 9297996769550045495326) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564270233) (lf 137449758998636) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979499) (lf 945847188461338662) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1318945) (lf 819747495654899752) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 9150666024534118629430) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 1125974681821478920) (lf 14967070927) (lf 14967070927)) (node (lf 2105599) (lf 137455463252086) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541129293829) (lf 3506479) (lf 22541129293829) (lf 22541129293829)) (node (lf 1417261) (lf 6862891436130552741904) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 882794047180668942) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722712141) (lf 134149948997646) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961448981879765196810) (lf 3260771) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12685058213) (lf 6863008536317934354460) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530437) (lf 141303619682354) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040563618513108) (lf 1098962979259252762) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50031738724379) (lf 756683904920084496) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 8855256902879259574312) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139083) (lf 639585917232857096) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204713140411) (lf 945866977925742642) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10773096719422698307588) (lf 1116987273641484332) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 7748326142271943819276) (lf 1827037) (lf 1827037)) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 3506497) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142112670088899641358) (lf 9371864802941729341456) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972619) (lf 747686059164614682) (lf 14966972619) (lf 14966972619)) (node (lf 16174932143) (lf 9224470993237368012814) (lf 16174932143) (lf 16174932143))) (node (node (lf 927837190414786694) (lf 3441009) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1107989974287311014) (lf 8043708243428550230044) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 17248632906) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 135250937036836) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119859250970779) (lf 927825091357073432) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341883) (lf 9372026947921477763116) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 9224119709167897591816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019261) (lf 13154222148) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1324087980348203042) (lf 981891933365026870) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1026937276696404162) (lf 9372081014206750490710) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 194620672196642) (lf 7748515293456293724172) (lf 194620672196642) (lf 194620672196642)) (lf 3211535))) (node (node (node (lf 1155085) (lf 3260747) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 9371765728147973521432) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 1157552658589745188) (lf 14027448525) (lf 14027448525)) (node (lf 16175145169) (lf 9076545766473557393434) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252850316) (lf 3342711) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 8043591150937750011934) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 945866983227408458) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393785) (lf 7748515307749944885286) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8117414157133615939724) (lf 756691603313459230) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 9297996782744185028662) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 9127690248) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 135253487173706) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57728185999399) (lf 1135019264605519939) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044949476249731208) (lf 88519813251080) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577798375) (lf 1098955282677858316) (lf 16577798375) (lf 16577798375)) (lf 3490073)))) (node (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 1144046255204073507) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 1157540562351046668) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 909805195020877838) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112161729937549) (lf 3440987) (lf 112161729937549) (lf 112161729937549)) (node (lf 1378133375302656034) (lf 9150296715071022415900) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1089990970819895490) (lf 1157562554328760358) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664576213) (lf 134150754304026) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 3539325) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 9371864810638310735902) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978075) (lf 6051162634893771505672) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732002875) (lf 13153894450) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270353) (lf 981891932425502760) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 9372080996614564446262) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 639588116256112652) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 9224317903835385970762) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532865974057410572) (lf 7526983229984559317008) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8117504253868195217548) (lf 909815644944941070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 909805197302775822) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87420906365063) (lf 3211625) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098981675520925860) (lf 7379535384781250838556) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804051) (lf 13153894433) (lf 14832804051) (lf 14832804051)) (node (lf 9298262528114529304756) (lf 7231871364596804927524) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50031738707979) (lf 900799095143686160) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107373) (lf 8043681228427855724584) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 9224011622776840503304) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578660539) (lf 1107996566926999602) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125905692598437) (lf 918829986596020270) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868503918762827842) (lf 9372062992111659581512) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1826977) (lf 7231862344203410636812) (lf 1826977) (lf 1826977)) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 6715317487938654404632) (lf 11879702695) (lf 11879702695)) (node (lf 999913480378728590) (lf 10335035418) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17114456239) (lf 7453223280784909303834) (lf 17114456239) (lf 17114456239))) (node (node (lf 9346855575561) (lf 3539313) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252682399910) (lf 9150566931048665137180) (lf 135252682399910) (lf 135252682399910)) (node (lf 12618104422856315822162) (lf 15570575464) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 135805995245751) (lf 9224281854147646013476) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478020867438799962124) (lf 711654507528044572) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228243487) (lf 9297996778346138517550) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 945830694041829384) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658288700) (lf 7748542345840383574084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 127004935774343) (lf 963872580610580538) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532535098593321028) (lf 9372063014101892137072) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (lf 3440913))) (node (node (node (lf 42332338626565) (lf 3359055) (lf 42332338626565) (lf 42332338626565)) (node (lf 3288670225) (lf 9372026936926361485336) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 1125990077601628196) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 945840589646479386) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295474329) (lf 3449251) (lf 14295474329) (lf 14295474329)) (node (lf 16711622837) (lf 7896026205547059920926) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 1157559258209747018) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 111061815083046) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6375596059) (lf 837756396606275614) (lf 6375596059) (lf 6375596059)) (node (lf 516145) (lf 9371846809433940754486) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 7748542312855034740744) (lf 16980353181) (lf 16980353181)) (node (lf 140204578889919) (lf 134154512400466) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 89464347826477860678565896) (lf 963883575726948419) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 945844441561317384) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 6125012664882062114830) (lf 16577781927) (lf 16577781927)) (lf 3277083)))) (node (node (node (node (lf 4630618117) (lf 3424553) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123400) (lf 1144050653250650179) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59929625469003) (lf 141296640294924) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855486620552901755048) (lf 7453367389375915655182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 25839664226315) (lf 3440993) (lf 25839664226315) (lf 25839664226315)) (node (lf 33538661834789) (lf 7379454319987958022172) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610195) (lf 1056818) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028053) (lf 8560235090792355086362) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14564139161) (lf 3441023) (lf 14564139161) (lf 14564139161)) (node (lf 1126004373065261210) (lf 8855419026968287068190) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694811) (lf 76974940848136) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243499579) (lf 1126007667169984562) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319057) (lf 1144006672785104936) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 8043708259921224646714) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 7748272099076415275020) (lf 17114587295) (lf 17114587295)) (node (lf 3227907) (lf 1098989367538319434) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061028098951421956) (lf 3424565) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11611185293) (lf 6715371526736136437776) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989720716) (lf 1157552657113350158) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13429788193594314408012) (lf 8560235084195285319694) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 113810124972175) (lf 3178861) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691405351) (lf 8855274910680699322396) (lf 3691405351) (lf 3691405351)) (node (lf 134704738771141) (lf 1044942876494856260) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827109511223) (lf 107763145932836) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10404369013426501148682) (lf 963849490866397200) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685058205) (lf 9298086847040151207976) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356763) (lf 9002704737087451774984) (lf 138003676356763) (lf 138003676356763)) (node (lf 1144052860663316666) (lf 1108000964973576242) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 125355869667493) (lf 1135002771931029550) (lf 125355869667493) (lf 125355869667493)) (node (lf 11953868503918561476612) (lf 9372026965513663807564) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1810593) (lf 91268860657676) (lf 1810593) (lf 1810593)) (lf 3260681))) (node (node (node (lf 900812294652502150) (lf 3342661) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433767) (lf 6862900447727854010392) (lf 1433767) (lf 1433767)) (node (lf 7583965263) (lf 1157552657918656538) (lf 7583965263) (lf 7583965263)) (node (lf 139654084542638) (lf 9224110711864247484442) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 79724190736521) (lf 3309941) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 6862945487022662680606) (lf 3825639465) (lf 3825639465)) (node (lf 122060287959250) (lf 16375513121) (lf 122060287959250) (lf 122060287959250)) (node (lf 9372063017957968363702) (lf 882796790993535014) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10537361549) (lf 878297595318222876) (lf 10537361549) (lf 10537361549)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 7748515291257270468616) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606975708) (lf 9002956971651933814852) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1035927981128999046) (lf 963880277192015939) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107132035269) (lf 141302814277665) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 137448349712396) (lf 16443580645) (lf 16443580645)) (lf 3211543))) (node (node (node (lf 42333143932933) (lf 3162451) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702697) (lf 6346391615862070296604) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 1157532867514368038) (lf 14027399313) (lf 14027399313)) (node (lf 16577880275) (lf 1107970178647736346) (lf 16577880275) (lf 16577880275))) (node (node (lf 14228357272) (lf 3187075) (lf 14228357272) (lf 14228357272)) (node (lf 9150418326558640242840) (lf 7379535385880762466334) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384981) (lf 1157559260223012968) (lf 14564384981) (lf 14564384981)) (node (lf 136905775325369) (lf 134151559610406) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86441664369572614550798350) (lf 954849988058832926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 9150512902146787754038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 9076707886164538376200) (lf 6376087583) (lf 6376087583)) (node (lf 17114783935) (lf 134155988795496) (lf 17114783935) (lf 17114783935))) (node (node (lf 128104447402149) (lf 1117009263874179139) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829040082955) (lf 1157559253780561928) (lf 58829040082955) (lf 58829040082955)) (node (lf 62129453998121) (lf 693632415188598798) (lf 62129453998121) (lf 62129453998121)) (lf 3440925))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 128104447402121) (lf 1117010363385823299) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233316286277107722) (lf 738678858970333196) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789404873) (lf 747675606824828942) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017453136196747268) (lf 3342675) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686381) (lf 7379409283991684235292) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157712302146) (lf 1044926383820439590) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 68727597867061) (lf 882790196608270362) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838725145) (lf 3342715) (lf 5838725145) (lf 5838725145)) (node (lf 34638576115739) (lf 8043618172535514284062) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885013) (lf 141303619682412) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302006923448) (lf 909818391442309158) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 999903581619609754) (lf 1116979577060089886) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105535) (lf 9150548930943806783542) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 1044909887589253128) (lf 6375989279) (lf 6375989279)) (node (lf 1056893) (lf 16778215532) (lf 1056893) (lf 1056893)))) (node (node (node (lf 91268995678343) (lf 3359023) (lf 91268995678343) (lf 91268995678343)) (node (lf 1425580) (lf 7895891089861657165840) (lf 1425580) (lf 1425580)) (node (lf 114912724082829) (lf 747686058359308302) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742795) (lf 115458251046926) (lf 7315742795) (lf 7315742795))) (node (node (lf 25840603750411) (lf 3162467) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416622757) (lf 8043564128240474112028) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429731908) (lf 127554154201138) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664461493) (lf 9003056027753991962650) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 50029859676187) (lf 684626312694005776) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074925) (lf 9372080983420424912926) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439179) (lf 9224002615577585745928) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946306040904549089338) (lf 16375513138) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 29140078370853) (lf 963864884029186092) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 9298140900131284402234) (lf 1614019) (lf 1614019)) (node (lf 761937) (lf 7231817308207136849932) (lf 761937) (lf 761937)) (node (lf 3318163) (lf 1126027458379612264) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454791) (lf 3408193) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 9150404794865009737744) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1107974028549603342) (lf 14027448523) (lf 14027448523)) (node (lf 16175128751) (lf 9003056021156922195982) (lf 16175128751) (lf 16175128751))) (node (node (lf 113811198828687) (lf 3342701) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 9371846795140289593372) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443482325) (lf 1126007669787672644) (lf 16443482325) (lf 16443482325)) (node (lf 1684412239320891446) (lf 127554355527716) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119857371906203) (lf 1143993478645571600) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341815) (lf 9371765739143089799212) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 91268592222216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084829) (lf 111063828348996) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10846928735012546469922) (lf 918841538581725238) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8412670172896167502018) (lf 9372026969911710318676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1712289) (lf 945832893065084940) (lf 1712289) (lf 1712289)) (lf 3260685))) (node (node (node (lf 1812062219) (lf 3539273) (lf 1812062219) (lf 1812062219)) (node (lf 12819226791) (lf 7379517368183718068248) (lf 12819226791) (lf 12819226791)) (node (lf 7583965257) (lf 11007172644) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132188794928) (lf 7748380193164053757978) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639513) (lf 6862972508620426952734) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 17248993398) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 1125991174495420454) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 918820090991370268) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325175) (lf 9372026952319524274228) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 111059801817096) (lf 16980353243) (lf 16980353243)) (node (lf 2089087) (lf 127556905664586) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 1144024264971190339) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 1157503178686709768) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 945832894810177548) (lf 15369543845) (lf 15369543845)) (lf 3408153)))) (node (node (node (node (lf 1161964990027087876) (lf 3326245) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 128105521160357) (lf 1117024657037197379) (lf 128105521160357) (lf 128105521160357)) (node (lf 113263389532354) (lf 17248124940) (lf 113263389532354) (lf 113263389532354)) (node (lf 128108474212521) (lf 7748380186566983991310) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 32439284441139) (lf 7895918118056491204636) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056162730178) (lf 1157559255793827878) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1675405039931916340) (lf 115459056353306) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 152837887868952) (lf 3441021) (lf 152837887868952) (lf 152837887868952)) (node (lf 12685107355) (lf 9371783745845017919518) (lf 12685107355) (lf 12685107355)) (node (lf 16711884953) (lf 141304022384748) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979483) (lf 9002956955159259398182) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270367) (lf 900812289283219496) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 9372026953419035902006) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 9224470989938833129480) (lf 17114587355) (lf 17114587355)) (node (lf 2105597) (lf 8560235117180634153034) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133315338245) (lf 3162419) (lf 40133315338245) (lf 40133315338245)) (node (lf 59926672416781) (lf 8043483056850111528976) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 1157532865903755278) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 135249460641806) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961593097067841052682) (lf 3309923) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702859460773) (lf 7896026204447548293148) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368595) (lf 141303753916466) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040563618513076) (lf 1125984577426128922) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 32437673615371) (lf 774698305241579536) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107757) (lf 9150404808059149271080) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 78074452492296) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067032763) (lf 1044946171204288562) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10773132748219717271556) (lf 1135001672419401772) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 46734412161093) (lf 9371864833728054919240) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 8559982881516640485388) (lf 1827033) (lf 1827033)) (lf 3449251))) (node (node (node (lf 110512261111943) (lf 3522881) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702695) (lf 9372026932528314974224) (lf 11879702695) (lf 11879702695)) (node (lf 122609439694991) (lf 1157516374034399258) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114652879) (lf 738675004639838234) (lf 17114652879) (lf 17114652879))) (node (node (lf 927837191354318991) (lf 3457393) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135252682408119) (lf 8043735265026314502172) (lf 135252682408119) (lf 135252682408119)) (node (lf 65427317907539) (lf 14094180434) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775308983) (lf 137449960325156) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 963877532842246168) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 882780298319118344) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727329366109) (lf 134153572876356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 100617059377319) (lf 1116992771199623222) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276964839618) (lf 9298239996915272777818) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892581) (lf 9076680866765797359628) (lf 1892581) (lf 1892581)) (lf 3244303))) (node (node (node (lf 15944059559947) (lf 3293515) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288719377) (lf 8043618169236979400728) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 90170758889508) (lf 14027448521) (lf 14027448521)) (node (lf 16175145137) (lf 9224119719063502241818) (lf 16175145137) (lf 16175145137))) (node (node (lf 7674638256168252850312) (lf 3375481) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 6863008537417445982238) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 111061479817290) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950812216) (lf 882796793678037030) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1302559) (lf 878294296917508126) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 7896107283534492270646) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 134149546344456) (lf 14832803997) (lf 14832803997)) (node (lf 14093889002893577273406) (lf 137452510462026) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 57727112241161) (lf 1144026463994478627) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296242312) (lf 10805641224) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257831) (lf 1125976880844734476) (lf 15638257831) (lf 15638257831)) (lf 3522841)))) (node (node (node (node (lf 2483101701) (lf 3260711) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123428) (lf 1144046255204073539) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928820162635) (lf 1044923633632083980) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835670185) (lf 945833992576712718) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112161730035853) (lf 3318163) (lf 112161730035853) (lf 112161730035853)) (node (lf 1378133375436873762) (lf 9297870667660967264284) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1089990970954113218) (lf 107762944606258) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664576181) (lf 135250265948186) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330573028833030774792) (lf 3359103) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16845889723) (lf 8043708244528061857822) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 6124949611188743929864) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727731871803) (lf 909834881834975282) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319071) (lf 1080956277062393896) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 8043681238323460374586) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 7231763265011608305676) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 1044946171472969802) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686309) (lf 7600770206279531741200) (lf 11879686309) (lf 11879686309)) (node (lf 936861435992506508) (lf 1157536164438687758) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930605) (lf 9002920913168100835342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96216999387271) (lf 3260777) (lf 96216999387271) (lf 96216999387271)) (node (lf 1499191) (lf 7600896313666168111132) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 13154656324) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040562678857908) (lf 91270471270436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404224882845128286218) (lf 918813493921603600) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685107357) (lf 9298059825442386935848) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 693629112761401352) (lf 122610245066907) (lf 122610245066907)) (node (lf 138005018534075) (lf 1126010965704917042) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 125906229502117) (lf 963865983540813870) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 9372081006510169096264) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810649) (lf 90169349013516) (lf 1810649) (lf 1810649)) (lf 3383707))) (node (node (node (lf 756688309946753158) (lf 3227973) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879702671) (lf 6862891440528599253016) (lf 11879702671) (lf 11879702671)) (node (lf 1712209) (lf 10805788698) (lf 1712209) (lf 1712209)) (node (lf 139654084739278) (lf 7748371185964799000602) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 82209907429036952849072140) (lf 3178869) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 9298140883638609985564) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 17248878696) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 9224317882944665042980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958042) (lf 878288799225069596) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341871) (lf 9371783754641110941742) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 1125974681821003784) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672121417788) (lf 909834884116725828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100617059360903) (lf 981891933633462330) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101460473106039078920) (lf 9372081028500401651824) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892547) (lf 9396125708) (lf 1892547) (lf 1892547)) (lf 3457297))) (node (node (node (lf 24740957921293) (lf 3440975) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703081) (lf 9372062965723380514840) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 1157562554194542628) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 1044919782925025306) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295670937) (lf 3473785) (lf 14295670937) (lf 14295670937)) (node (lf 12416524441) (lf 8043600158137004769310) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 1126010968322555978) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554745) (lf 115459861659686) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 52228882915343) (lf 878304192522305566) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056831) (lf 7896125297933001785398) (lf 1056831) (lf 1056831)) (node (lf 6376087639) (lf 8560199052099731406856) (lf 6376087639) (lf 6376087639)) (node (lf 17114816735) (lf 135254024044626) (lf 17114816735) (lf 17114816735))) (node (node (lf 97318121824421) (lf 1080977167783411779) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081294923) (lf 1157552656710696968) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 84671925010446) (lf 1908841) (lf 1908841)) (lf 3293467)))) (node (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034107016) (lf 1144052852273938499) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551710733) (lf 1157559254048997388) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 7748515294555805351950) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43431850270731) (lf 3473761) (lf 43431850270731) (lf 43431850270731)) (node (lf 64324987412517) (lf 8043537106642709839900) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 2105394) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028021) (lf 945840591391571994) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972878685320454280) (lf 3473791) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124085) (lf 9150566932148176764958) (lf 4094124085) (lf 4094124085)) (node (lf 67626072629275) (lf 7748263089678137262088) (lf 67626072629275) (lf 67626072629275)) (node (lf 67627146502203) (lf 13556596786) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 303139) (lf 783720897659125804) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 8043735281518988918842) (lf 1597507) (lf 1597507)) (node (lf 9371950412022486253726) (lf 8559928838321111941132) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3252619) (lf 1126010965705195594) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143287027277828) (lf 3473723) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12684992653) (lf 9297915697060171284496) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 88520216379406) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 945833994321805326) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 113811198713999) (lf 3195245) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258023) (lf 9150422815860589019164) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368581) (lf 1157552660737228868) (lf 14564368581) (lf 14564368581)) (node (lf 66528440148023) (lf 7453367401470543560740) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008792731) (lf 981863889644314640) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 9372026945722454507560) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 9224065665972369047560) (lf 138003407855819) (lf 138003407855819)) (node (lf 1135045111048782010) (lf 1126015363751493682) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 125356406538405) (lf 918833285130903604) (lf 125356406538405) (lf 125356406538405)) (node (lf 117111747322053) (lf 9372062994310682837068) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 7453232280287582666764) (lf 1777873) (lf 1777873)) (lf 3293449))) (node (node (node (lf 900812294652559497) (lf 3375433) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226767) (lf 7379409281792660979736) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 1157559254988521498) (lf 5436465169) (lf 5436465169)) (node (lf 139653413453998) (lf 747682203894595610) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 97316511015053) (lf 3342709) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639449) (lf 7379454321087469649950) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 16375881844) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372063017957968232630) (lf 11140481062) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12684861595) (lf 878301993364799516) (lf 12684861595) (lf 12684861595)) (node (lf 12819325087) (lf 9371765743541136310324) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609606975676) (lf 9076743947946906239044) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1035927981531652230) (lf 981894683016511560) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 137449759055994) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 7748542315054057996300) (lf 15638241477) (lf 15638241477)) (lf 3227927))) (node (node (node (lf 42334217805837) (lf 3195219) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702673) (lf 6420178592157042720796) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 11141390374) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 1125984577425653786) (lf 16846315731) (lf 16846315731))) (node (node (lf 116560313417880) (lf 3219847) (lf 116560313417880) (lf 116560313417880)) (node (lf 1531963) (lf 7527109338470707314718) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1157560359734657128) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 135251071254566) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014032031887) (lf 963857187447791646) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564861) (lf 7896161326730020814902) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 8560235080896750436360) (lf 6376054863) (lf 6376054863)) (node (lf 140204310257855) (lf 135255500439656) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 97318121824393) (lf 1135023662652096579) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979607051) (lf 1125988426656464904) (lf 58829979607051) (lf 58829979607051)) (node (lf 66527500509225) (lf 9002704740385986658318) (lf 66527500509225) (lf 66527500509225)) (lf 3490077))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 548869) (lf 548869)) (node (lf 97318121808009) (lf 1135024762163740739) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385788735498) (lf 747686058225090572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608430249) (lf 7231871352502177021966) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 7526983236581629083676) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846519874) (lf 1157552658723962918) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528305913909) (lf 9002893898167406329882) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838921753) (lf 3375485) (lf 5838921753) (lf 5838921753)) (node (lf 67624193450011) (lf 8855274911780210950174) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 135250735710316) (lf 14564368537) (lf 14564368537)) (node (lf 9445854496202495295672) (lf 9002920926362240368678) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191210140627843104910) (lf 1134993975838007326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 9298122883533751631926) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 9224416946743304585224) (lf 8523603999) (lf 8523603999)) (node (lf 1056889) (lf 135256305746036) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1122313) (lf 3440943) (lf 1122313) (lf 1122313)) (node (lf 1523884) (lf 5829873768000938803216) (lf 1523884) (lf 1523884)) (node (lf 121509793849541) (lf 88520215904270) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255266891) (lf 127552879132686) (lf 8255266891) (lf 8255266891))) (node (node (lf 43433863536651) (lf 3195235) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702591025317) (lf 6862999529118679597084) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230546) (lf 141302814277682) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664330421) (lf 9076843004048964386842) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 32437539397643) (lf 702640711203520528) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094074909) (lf 7379517376979811090472) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 5682236760618164142088) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140467) (lf 16509747250) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 29139809902597) (lf 981891932693938220) (lf 29139809902597) (lf 29139809902597)) (node (lf 1663171) (lf 9371927876426256826426) (lf 1663171) (lf 1663171)) (node (lf 1056857) (lf 84671790792716) (lf 1056857) (lf 1056857)) (node (lf 3326211) (lf 1126034055449444460) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110510650499207) (lf 3440961) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189316623) (lf 9371765723749927010320) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1125988427059118094) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734799) (lf 1098956382189486094) (lf 17114734799) (lf 17114734799))) (node (node (lf 783713206245908614) (lf 3285391) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322663) (lf 8043699236229295472668) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443416773) (lf 13556596769) (lf 16443416773) (lf 16443416773)) (node (lf 1684415537855774774) (lf 11006738468) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 981886983952629915) (lf 711652308504789016) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341807) (lf 8043618180232095678508) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 7453232278088559411208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 115461874925636) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1324083581899038754) (lf 927841584031490102) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 954875284611965122) (lf 9372081013107238862932) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9445732885817342951584) (lf 1125976880844259340) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293453))) (node (node (node (lf 5033287691) (lf 3162443) (lf 5033287691) (lf 5033287691)) (node (lf 11745419407) (lf 7527091320773662916632) (lf 11745419407) (lf 11745419407)) (node (lf 5436416017) (lf 909817295487451172) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161131920359472) (lf 747682207786909722) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 6493974569610265067656) (lf 3277175) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639157) (lf 8043564129339985739806) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 16778535034) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393833) (lf 107763280150566) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12684861581) (lf 927827290380328988) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 7896044233139708969014) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 115457848393736) (lf 14832853149) (lf 14832853149)) (node (lf 14093889002893577470046) (lf 13556875338) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 57727112241189) (lf 1080976068271767619) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874766045380) (lf 725164211529007112) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1099005867796758692) (lf 9002956940865608237068) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 1135039055815114819) (lf 128104447385737) (lf 128104447385737)) (node (lf 119860459299010) (lf 909815644810723340) (lf 119860459299010) (lf 119860459299010)) (node (lf 136905372803273) (lf 747675610717143054) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 94568470151309) (lf 3424599) (lf 94568470151309) (lf 94568470151309)) (node (lf 11289668611578937106466) (lf 8043492070646436053020) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 981902380739748034) (lf 1157560355305472038) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675407238955171892) (lf 127553684439066) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 152837888065560) (lf 3473789) (lf 152837888065560) (lf 152837888065560)) (node (lf 16845873339) (lf 8043681222930297585694) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 1157560360539963508) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 9076743931454231822374) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270365) (lf 918826688061136936) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 9298276005921082507318) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 5682236762817187397644) (lf 14967070879) (lf 14967070879)) (node (lf 2105593) (lf 945866979670638666) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541666164741) (lf 3195187) (lf 22541666164741) (lf 22541666164741)) (node (lf 59927477723173) (lf 6862900443329807499280) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793800333) (lf 10805690382) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 137448483930126) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593105863934074890) (lf 3342691) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16443220149) (lf 8043600157037493141532) (lf 16443220149) (lf 16443220149)) (node (lf 121510330785989) (lf 137449758998578) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618382004) (lf 9076897047244492931098) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 50029859659787) (lf 783705504496336912) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107741) (lf 9371765736944066543656) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139035) (lf 7748272096877392019464) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578857179) (lf 111057922768946) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10773132750418740527108) (lf 1144008871808360492) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336097181701) (lf 8855365006862502707272) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827025) (lf 9224065668171392303116) (lf 1827025) (lf 1827025)) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702671) (lf 9372080975723843518480) (lf 11879702671) (lf 11879702671)) (node (lf 13893197967) (lf 141297579343898) (lf 13893197967) (lf 13893197967)) (node (lf 17114652847) (lf 7231862351899992031258) (lf 17114652847) (lf 17114652847))) (node (node (lf 927837191354310790) (lf 3482023) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135252279746726) (lf 8043744272225569259548) (lf 135252279746726) (lf 135252279746726)) (node (lf 6376054867) (lf 14093918290) (lf 6376054867) (lf 6376054867)) (node (lf 140204310421719) (lf 7748542328248197529636) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 33537051025421) (lf 981891931351760920) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 9127215112) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 135253084520516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 96218610196615) (lf 1135007169977540662) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 9372026973210245202010) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 111060070252556) (lf 1990885) (lf 1990885)) (lf 3260687))) (node (node (node (lf 42333143932939) (lf 3342667) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288702993) (lf 9371846792941266337816) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 141298250907684) (lf 16174948559) (lf 16174948559)) (node (lf 16174948529) (lf 882790193923768346) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 7527091324072197799966) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 141300801044554) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 9076680881059448520742) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 2080595983) (lf 783713201077731358) (lf 2080595983) (lf 2080595983)) (node (lf 516157) (lf 8855337975369133785142) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 135249057988616) (lf 16980353229) (lf 16980353229)) (node (lf 14093889002893308837950) (lf 127557442535506) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 57727112224777) (lf 1144026463994478659) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766045320) (lf 17248092168) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 2023655) (lf 9224470992137856385036) (lf 2023655) (lf 2023655)) (lf 3195163)))) (node (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 8560081976655523119240) (lf 1144046259834699888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 1157552656979132428) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 1125977980355887118) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918828892453732493) (lf 3375457) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 9371657643955939688476) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 409633) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 137449289236506) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416393353) (lf 3383707) (lf 12416393353) (lf 12416393353)) (node (lf 138001528610971) (lf 8043735266125826129950) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694859) (lf 630578717978099720) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243630683) (lf 107759387836466) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1319069) (lf 1116985074618228776) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 8043699252721969889338) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 78074720927756) (lf 17114587343) (lf 17114587343)) (node (lf 3195139) (lf 9076843030437243453514) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3326259) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686285) (lf 7895918111459421437968) (lf 11879686285) (lf 11879686285)) (node (lf 990906280989769868) (lf 945844441963970574) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 9076707889463073259534) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113809185431687) (lf 3309929) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655847) (lf 7822257242551085383708) (lf 3825655847) (lf 3825655847)) (node (lf 14295916741) (lf 13154394180) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 11006263332) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033204142090) (lf 927820693310562320) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091067) (lf 9371846801737359360040) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 84671522357256) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052860663513306) (lf 115455969345586) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 98967590600869) (lf 981891932828155950) (lf 98967590600869) (lf 98967590600869)) (node (lf 11953832472922519257092) (lf 9371900864724097204300) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1810641) (lf 747674507313201164) (lf 1810641) (lf 1810641)) (lf 3178761))) (node (node (node (lf 900803498022609030) (lf 3260741) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226791) (lf 7895909108658213191704) (lf 12819226791) (lf 12819226791)) (node (lf 5436465229) (lf 17248239642) (lf 5436465229) (lf 5436465229)) (node (lf 139654084739246) (lf 738675008532152346) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 82209907429036952849072136) (lf 3228021) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 9371927859933582409756) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 1319020) (lf 135804653068499) (lf 135804653068499)) (node (lf 135805189939383) (lf 1098968476817391652) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736280076) (lf 878294296783290396) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 9371864819434403758126) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 107761266884616) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 9224281871739832057924) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1035927981531660455) (lf 1135009369000796218) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12101532535098593320968) (lf 9372081032898448162936) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1990851) (lf 134149814779916) (lf 1990851) (lf 1990851)) (lf 3490065))) (node (node (node (lf 42333143965709) (lf 3457359) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703057) (lf 9372080980121890029592) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 141298384650278) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 84669643505690) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295670941) (lf 3506553) (lf 14295670941) (lf 14295670941)) (node (lf 16711622825) (lf 9150404802561591132190) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 1157552661676752978) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456473) (lf 127554489745446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228112399) (lf 900806791725080606) (lf 4228112399) (lf 4228112399)) (node (lf 499761) (lf 9371864823832450269238) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 909801898767892488) (lf 6376087631) (lf 6376087631)) (node (lf 17114816703) (lf 137453047332946) (lf 17114816703) (lf 17114816703))) (node (node (lf 101716168335525) (lf 1135020364117164099) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829979623499) (lf 88519813726216) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642313) (lf 7748326143371455447054) (lf 66528037642313) (lf 66528037642313)) (lf 3375389)))) (node (node (node (node (lf 9597689991) (lf 3506473) (lf 9597689991) (lf 9597689991)) (node (lf 12550791341) (lf 1144052856904466556) (lf 12550791341) (lf 12550791341)) (node (lf 59928551661581) (lf 1125988426924900364) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 8560172033800502018062) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 25840603766799) (lf 3490145) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464596172608782372) (lf 9371702679952213475356) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 64327672045651) (lf 111061479538738) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 9002956948562189631514) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 9298140884738121613342) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961290) (lf 630578721870413832) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13946306041455445885018) (lf 14093533234) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 319523) (lf 900814488306475052) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8043744288718243676218) (lf 565315) (lf 565315)) (node (lf 778329) (lf 639588120148426764) (lf 778329) (lf 778329)) (node (lf 3260675) (lf 9224471026222716846154) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083120300036) (lf 3506491) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 97318390243469) (lf 7379517363785671557136) (lf 97318390243469) (lf 97318390243469)) (node (lf 1504253957957607498) (lf 141296774512654) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 13429734148749316948012) (lf 9002956941965119864846) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 96217938911367) (lf 3244397) (lf 96217938911367) (lf 96217938911367)) (node (lf 7986405427) (lf 9297996768450533867548) (lf 7986405427) (lf 7986405427)) (node (lf 16443449557) (lf 107762944933956) (lf 16443449557) (lf 16443449557)) (node (lf 69826975031351) (lf 7748515306650433257508) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073885339) (lf 1116971880478695440) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 9372062974519473537064) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 7231862342004387381256) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052310303523002) (lf 135247849947186) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 125356406571173) (lf 981891933230809140) (lf 125356406571173) (lf 125356406571173)) (node (lf 125907840344261) (lf 9372081008709192351820) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105561) (lf 747674511205515276) (lf 2105561) (lf 2105561)) (lf 3326217))) (node (node (node (lf 1006739467) (lf 3424585) (lf 1006739467) (lf 1006739467)) (node (lf 1564847) (lf 8043492068447412797464) (lf 1564847) (lf 1564847)) (node (lf 5436448841) (lf 747687708901818404) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 7231871359099246788634) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 3162487) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639541) (lf 8043537107742221467678) (lf 8120639541) (lf 8120639541)) (node (lf 135254427492562) (lf 16375619700) (lf 135254427492562) (lf 135254427492562)) (node (lf 9150697582724241866934) (lf 909818389160411174) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832345243) (lf 837755297094647836) (lf 14832345243) (lf 14832345243)) (node (lf 17114325179) (lf 8043618184630142189620) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 882780301003620360) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 9224317900536851087428) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1384489) (lf 1080973869248479299) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 725156514947497992) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 909804097791148044) (lf 15638241445) (lf 15638241445)) (lf 3277079))) (node (node (node (lf 80999653353768227677749252) (lf 3227987) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686383) (lf 6641539521041959993372) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 17248337958) (lf 1728595) (lf 1728595)) (node (lf 1126035163149394130) (lf 107762474844186) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 14228553880) (lf 3244411) (lf 14228553880) (lf 14228553880)) (node (lf 33539064487963) (lf 7600896314765679738910) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885015) (lf 1126027460996972648) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 137450094542886) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606218076303) (lf 963877533244899358) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564857) (lf 9371900852629469298742) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 945830695786921992) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 137454523727976) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104984289447) (lf 1144030862041055299) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291233317385855918146) (lf 725157614727577612) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1621361844068098120) (lf 90169483231246) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3522845))))) (node (node (node (node (node (lf 286731) (lf 3260709) (lf 286731) (lf 286731)) (node (lf 128104984289445) (lf 1135026961187029059) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410416455883) (lf 88520081686540) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789388489) (lf 91268994875406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112710479126669) (lf 3424597) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 7600770212876601507868) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 91270270517286) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 9224254827052323602458) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921759) (lf 3391869) (lf 5838921759) (lf 5838921759)) (node (lf 67623924949019) (lf 9150422816960100646942) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 141303753916524) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 9224281855247157641254) (lf 2056315) (lf 2056315))) (node (node (lf 999903581619609742) (lf 774711499381112872) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548465) (lf 9298140897932261146678) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 1098953083654602760) (lf 14967070935) (lf 14967070935)) (node (lf 1056881) (lf 137455329034356) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13745036271621) (lf 3457327) (lf 13745036271621) (lf 13745036271621)) (node (lf 1523886) (lf 6715317483540607893520) (lf 1523886) (lf 1523886)) (node (lf 112713566560397) (lf 141296774037518) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930667) (lf 9530343438) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 43433863667727) (lf 3228003) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187381) (lf 8043591149838238384156) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230532) (lf 17247862834) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 134705544077493) (lf 9224416956638909235226) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 50029725442059) (lf 711647910458277904) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107765) (lf 7896026211044618059816) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 6051171642093026263048) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140443) (lf 16778215474) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10773132750418941878306) (lf 1080958476085649452) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1728707) (lf 9372026955618059157562) (lf 1728707) (lf 1728707)) (node (lf 106390194915959185433296928) (lf 7453178237092054122508) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 3473729) (lf 92919001325703) (lf 92919001325703)) (node (lf 1360121175547961358) (lf 8043618164838932889616) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027448463) (lf 738678859909857306) (lf 14027448463) (lf 14027448463)) (node (lf 17114734767) (lf 1125977980356362254) (lf 17114734767) (lf 17114734767))) (node (node (lf 927828394321764486) (lf 3408241) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 104465954168998) (lf 9371864809538799108124) (lf 104465954168998) (lf 104465954168998)) (node (lf 9003002018649834406084) (lf 13557309514) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 134151425392676) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119859250954395) (lf 783709902542848024) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341791) (lf 9371864818334892130348) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 747672312182259720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 127556503011396) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1324087979945549858) (lf 963877534855512118) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1026932878649893058) (lf 9372026971011221946454) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 876611) (lf 107761535320076) (lf 876611) (lf 876611)) (lf 3162383))) (node (node (node (lf 5033385995) (lf 3244363) (lf 5033385995) (lf 5033385995)) (node (lf 3288719405) (lf 7600878297068635340824) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 1044925284308811812) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 9002758790178584969242) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7674566190327676371080) (lf 3309943) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 6862999530218191224862) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 17249026170) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393817) (lf 7453367402570055188518) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14832345229) (lf 981891931620196380) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 8043618185729653817398) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 127552476479496) (lf 14832804045) (lf 14832804045)) (node (lf 14093889002893577470014) (lf 134153975529546) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 57727649128487) (lf 1117004865827602499) (lf 57727649128487) (lf 57727649128487)) (node (lf 972891882211803272) (lf 738678858701897736) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1908967) (lf 9224317869750525509644) (lf 1908967) (lf 1908967)) (lf 3473689)))) (node (node (node (node (lf 1589382) (lf 3211559) (lf 1589382) (lf 1589382)) (node (lf 128105521160329) (lf 1135039060579942512) (lf 128105521160329) (lf 128105521160329)) (node (lf 119860593516738) (lf 945844441829752844) (lf 119860593516738) (lf 119860593516738)) (node (lf 136905372803241) (lf 9529868302) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112160656195725) (lf 3359067) (lf 112160656195725) (lf 112160656195725)) (node (lf 1378131176279400482) (lf 8855148809891132719132) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1089988771796639938) (lf 1125991177113255974) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905641320629) (lf 10335649818) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 152837888065566) (lf 3506557) (lf 152837888065566) (lf 152837888065566)) (node (lf 138001394393243) (lf 8043699237328807100446) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398278171) (lf 1157562559697469558) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732002907) (lf 9224317884044176670758) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 270361) (lf 963862685005930536) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 9372062982216054931510) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 6124958620587021942796) (lf 14967038159) (lf 14967038159)) (node (lf 2105585) (lf 9076743951245441122378) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40133852209157) (lf 3227955) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926403915789) (lf 7379409277394614468624) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769924) (lf 17248141326) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 59930564993069) (lf 7748542316153569624078) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961593105864873598986) (lf 3178857) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443154597) (lf 9371765730346996776988) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206611) (lf 141304022384690) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150688575524852891828) (lf 9224470999834437779482) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 50031738740763) (lf 900799095143424016) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 8043618178033072422952) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 639585921125171208) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578857147) (lf 1098989367538040882) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 99517413531813) (lf 819750794189783086) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412128261) (lf 9372026963314640552008) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105567) (lf 6125057699778824273932) (lf 2105567) (lf 2105567)) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 3178821) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450159) (lf 5829873772398985314328) (lf 1450159) (lf 1450159)) (node (lf 14966972559) (lf 882794047985975322) (lf 14966972559) (lf 14966972559)) (node (lf 15503843503) (lf 90170288537626) (lf 15503843503) (lf 15503843503))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 8855419025868775440412) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 7986667603) (lf 17248698450) (lf 7986667603) (lf 7986667603)) (node (lf 140204310421687) (lf 909817291930681380) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 51129237069837) (lf 1134990677303123992) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 8043618181331607306286) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 909801896485994504) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658419772) (lf 137452107808836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 127005338443943) (lf 1144021519950659638) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 9372081016405773746266) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 115458116829196) (lf 1876163) (lf 1876163)) (lf 3408145))) (node (node (node (lf 15944059559941) (lf 3391821) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583703085) (lf 9371864807339775852568) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 1157559255659610148) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 10335174682) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 12147990681) (lf 3424633) (lf 12147990681) (lf 12147990681)) (node (lf 12416622745) (lf 7600878300367170224158) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 1098989370558283850) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 9224254833649393369126) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 4228112411) (lf 878300893987373086) (lf 4228112411) (lf 4228112411)) (node (lf 516153) (lf 9150485880549023481910) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 137448081276936) (lf 14832738461) (lf 14832738461)) (node (lf 17114816759) (lf 14093746258) (lf 17114816759) (lf 17114816759))) (node (node (lf 89464347826477860678582280) (lf 1144026468625399884) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443753096) (lf 909815644542287880) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892519) (lf 6051225688587089690638) (lf 1892519) (lf 1892519)) (lf 3244315)))) (node (node (node (node (lf 2483134469) (lf 3326247) (lf 2483134469) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 1135043453861691459) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 42336231399437) (lf 88520082161676) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 107761669537806) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 6862945485923151052828) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 1318962) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028069) (lf 9002920919765170602010) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14563877001) (lf 3408255) (lf 14563877001) (lf 14563877001)) (node (lf 16845856923) (lf 8043744273325080887326) (lf 16845856923) (lf 16845856923)) (node (lf 50033349713947) (lf 7231754255613330292744) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243630651) (lf 1098986069003108402) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1319065) (lf 1134999473396146216) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 9371864826031473524794) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 7453124193896525578252) (lf 14966972575) (lf 14966972575)) (node (lf 3219847) (lf 9224416983027188301898) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992677) (lf 8043492064049366286352) (lf 12684992677) (lf 12684992677)) (node (lf 990904631520952460) (lf 1044923633766301710) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792233005) (lf 9224281842053018107918) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938927759) (lf 3342697) (lf 96217938927759) (lf 96217938927759)) (node (lf 34638307680295) (lf 8043618171436002656284) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416787) (lf 17248583748) (lf 16443416787) (lf 16443416787)) (node (lf 69827109511255) (lf 945846087204618276) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10404369013426366930954) (lf 954842291477438480) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058221) (lf 9371864816135868874792) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 7748326140072920563720) (lf 122610245001371) (lf 122610245001371)) (node (lf 1144052860663513274) (lf 1098993765584617522) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1026919682631073957) (lf 1080959575597277230) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11953868501719538221060) (lf 9371909871923351961676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2105565) (lf 7231871351402665394188) (lf 2105565) (lf 2105565)) (lf 3211529))) (node (node (node (lf 900812294115631238) (lf 3293509) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11745419407) (lf 8043483061248158040088) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 909815645750247450) (lf 5436465225) (lf 5436465225)) (node (lf 131956832059566) (lf 9002749782979330211866) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 82209907429036952849055752) (lf 3277173) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9372026939125384740892) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101266) (lf 2105452) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372063017957968363734) (lf 1125990074984267812) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10478164998020239958028) (lf 774704902311346204) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325111) (lf 9372026949020989390894) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 7453367386077380771848) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245757) (lf 945863681135755332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1035923583082487942) (lf 927851479636181059) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485861384) (lf 88520216551438) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 133056343867586) (lf 135249326424076) (lf 133056343867586) (lf 133056343867586)) (lf 3522833))) (node (node (node (lf 42334217707533) (lf 3539279) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 6198817663272125448220) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 882796797234806822) (lf 16174948553) (lf 16174948553)) (node (lf 16846348531) (lf 1098962979258777626) (lf 16846348531) (lf 16846348531))) (node (node (lf 12080873624) (lf 3539321) (lf 12080873624) (lf 12080873624)) (node (lf 16711622809) (lf 9371765731446508404766) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 141302814310504) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 11140956198) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858207) (lf 927828389891956766) (lf 6375858207) (lf 6375858207)) (node (lf 466993) (lf 7896134305132256542774) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 9002920909869565952008) (lf 8523604059) (lf 8523604059)) (node (lf 17114783967) (lf 15570141288) (lf 17114783967) (lf 17114783967))) (node (node (lf 92919941079177) (lf 1144027563506122819) (lf 92919941079177) (lf 92919941079177)) (node (lf 50032947060747) (lf 141296371859464) (lf 50032947060747) (lf 50032947060747)) (node (lf 66528037642281) (lf 8559982882616152113166) (lf 66528037642281) (lf 66528037642281)) (lf 3391773)))) (node (node (node (node (lf 11208302727) (lf 3522857) (lf 11208302727) (lf 11208302727)) (node (lf 12483674284) (lf 5829855753602429288464) (lf 12483674284) (lf 12483674284)) (node (lf 100344827939109294114897932) (lf 725164211931660302) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052578913616040) (lf 882783599538503694) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43432789811215) (lf 3514795) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136882) (lf 8043555121041219354652) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327135158341) (lf 115459526115378) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 9224317877447106904090) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 17044376608779) (lf 3539327) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094124061) (lf 9371927861033094037534) (lf 4094124061) (lf 4094124061)) (node (lf 104575551798932480008470554) (lf 9002641686692668473352) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13946306041455445753914) (lf 15570108466) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 417827) (lf 918828887084392492) (lf 417827) (lf 417827)) (node (lf 614467) (lf 8855419042361449857082) (lf 614467) (lf 614467)) (node (lf 778321) (lf 9002650696090946486284) (lf 778321) (lf 778321)) (node (lf 3285391) (lf 1044950569519480914) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152083657170948) (lf 3350935) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915460010125) (lf 7527091316375616405520) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322848423588720623630) (lf 1098966829294845966) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13429788191944845393964) (lf 9076743918260092289038) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 113810124955783) (lf 3260781) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228309031) (lf 9371783744745506291740) (lf 4228309031) (lf 4228309031)) (node (lf 134705007206597) (lf 141300398391364) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684415537923154006) (lf 111061680865316) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 120409073901723) (lf 1134986279256612880) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091053) (lf 9372080988917983051816) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 90169080578056) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 137447141638194) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 1080962874132160564) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 9372026966613175435342) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777825) (lf 9224119711366920847372) (lf 1777825) (lf 1777825)) (lf 3178765))) (node (node (node (lf 1812045835) (lf 3457353) (lf 1812045835) (lf 1812045835)) (node (lf 1433743) (lf 6715371531134182948888) (lf 1433743) (lf 1433743)) (node (lf 7583965261) (lf 882795697723179044) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 91269800181786) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97316511015049) (lf 3211639) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825541145) (lf 6862963501421172195358) (lf 3825541145) (lf 3825541145)) (node (lf 135254830153943) (lf 17248977012) (lf 135254830153943) (lf 135254830153943)) (node (lf 9372063017957162926262) (lf 945847186716246054) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 103914386186381) (lf 878304192388087836) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292335) (lf 9298059832039456702516) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 9002893888271801679880) (lf 14832853205) (lf 14832853205)) (node (lf 1153060609606779068) (lf 1126007667170312260) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 26940786663461) (lf 1117002666804314179) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 1157502079175065608) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 9076707888363561631756) (lf 16443547845) (lf 16443547845)) (lf 3293463))) (node (node (node (lf 81000833945388945089052676) (lf 3277139) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686313) (lf 6715326497336932417564) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 909818394999078950) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 7748515301152875118618) (lf 2007157) (lf 2007157))) (node (node (lf 14228553884) (lf 3277179) (lf 14228553884) (lf 14228553884)) (node (lf 67624059232307) (lf 7822257243650597011486) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384921) (lf 1157562558757945448) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 7748542329347709157414) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 855771900802187406) (lf 981871586225709086) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564849) (lf 8043744286519220420662) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 9002956938666584981512) (lf 6376054815) (lf 6376054815)) (node (lf 2105473) (lf 16375513196) (lf 2105473) (lf 2105473))) (node (node (lf 101716168335497) (lf 981902379597906006) (lf 101716168335497) (lf 101716168335497)) (node (lf 99739700883462732043010058) (lf 1157503178955145228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621357445551554600) (lf 7453223274187839537166) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p39050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e243c68b8f0b7a0e4417190e7209a29a2872c7890f1a2e3c5be84ef0f162e44340878f1716335c3188b750c662d0c3bf839507161bbc47787ab0fa243945f990d517f229142ec82750d661aa487085d1048206bc30b50e58f121e345c78b7d09de1e2c5c886810efe1bbc47987ad103623bc3d587d10f1e2e2c66b863116ea18cc5a185c10b6e0e541c590e521c210e412083bd07c2068467c81f10d6606bc59650e180d20224522819121c1439e17082e3165a014453450e584e609d4596804f1489438e3c4878f17161e2c5c883bb16ea18c45fb83e119ed438623380d6a1bf0c9c3aa50dd865a1574377875521b723b486cc909120d435e0798a68a1ab17041cb8395011203b2869c4a5211a23b2868c80910af224c42b50cf8f621faa866c2af0d55432e2e4884f219323e445150c787160e0c3cd8318a18b0e7c0328400a1871214860c00b10fe23143ce50bf8bda194a85ec78f0f161e2432985d10e6d1ed647c87b4a17709fc0d78210869713a43c282d706961aec1bc86ed21262112834c47120d1417682e8156a1731e2432a50b7870616bc0c250b58bb60f2a847c5a7211e129a859c5a70ed2421c44a50a1832a4282858c3a709b142862b290a0a15f20dc15050ad8bc606ea855c5dd037542a610e808ca14316242e2509d874611ac2c490a1213a17142038501079519be3c784770cdd429e0e68210a14b16bc2d88398a1471e3c33750a18abe15841e5509f90860de284ec46b08a1426e2038450a1331234247867b0a91425e1d183c8a11342241bc5049a0921b5a36dc6db0ba21b7a84ac6770dad3fce3d888a08fb33fcc3ec50938f5623ba82ec5a70fee242444b4151a0ba054214ec343053942460ca856f011605a2847c897211b2424442489d8f5e22742d349138b4e22543d989130ed9422e2d58450a1132104843c91512251fb63f6908391f61f62769ced30a2e3b4214ec31b05a60a2c1bc9083053942164848836a10720dc4848842a103141c381507f827221f43f7c8e30fdd41f62ed83c8a0f713141585079835e090283bc6130e0941d61ab8226a0e70eec2634c7398e231cc1cc5071832e41342de8398a0df055c15087f920db23c441c506b8cee175a834c3bb07cd419e33985d6a0cb06bc831c337056141862f585d6a0bf0cdc13f839882ff064c0bf505d8ff60de43d78848a0b715b43b050598eea195282bc2a303ea06ea829c0f720a603fa816c3a32059406e80d87d8a0ab0bcc829c505209941462f781d4a09f065c284811aa09b065c08d504b83260d6c0bf50498ba617c481a5047a036203a822d01910f9410e1969032a08317b42eb503f874a40d2408c0af102240f647187caa0770e9420750398ede17b43705037874e40d6011800e8edb1e043b650338f0615741bc8157108640c648487f6a05f1e1c332837911962334423502d896a1242815c005000204e43f8879f10d21012814c87d11fb238c47e502784720232812c2290119408e2f085d69103245443847a391021a343d188d8917323e445c4fed855e06f25e7cff90389229645285c896b317b436e4b5790261f7646287dc96ab1e3c3c5878916b22d5c3188b54975317041cb8395011203a2384c78b0f121c2438887170e362f3a387c6791fd91c263c587890e122e943878ba88e131c543848ba28f331e6400550219fb2203280fcfc50fdd407600587a18f461e823d3c7a7102d1e6e0df879b0cee3f962f68fec9f57018c0b68139015e1fb43e4c8fb0f911e6e3c7878b0f12326c3cd86530cb21744121873719930bec433c2b90f2f06743cb81c88f37326c3c7878b0f121e6c39c873505f6174432a824319c6067415d8fe51fbd1e6e64d81bf07060e44164850d0f3614ec4334b8d8bce1852433cccf19c60aec433819d0f161e2417d87370ce6089c66f8243171a07243cf881290cf0aec0ce84cf1fed1e6e286843b19361e2c3c485b70b5e151433d873705f63eac6718c551992019c7ef882f0f36219c202862319ad2e263c7878d0bf217ec5c4501b91f621ea80cc8e310cd405e02f90158772404e42787930f231e440055011847206f2807c01b03593f7e0ce8fdea01b060c57b500b8f3e3f72405c7a7101540261d284270795120e1d08482a00f3eec43c4fb780163edc0d6500587421a0c34082911fea120a801c8931101400603b8c189ffb3ff42e44fff8b92120c7fec8a91ff7231443f4b8d87421e343c5883110fe0a3c5c684829ff3172440788fb11493fde1d0848505263fd6440889310653fce47d882c9fe307940e34fef833a0aec7e5c5c91f960a4a7f6c78d0f120e441c182c70db12e36342868717191e5e4078797105a0a4a7f5c5cb0f1e1e347f4c5c10b7a0f9c30f4fe7808e046a7f2c1c91fc73ec44164fe1851e20b43cb880f038d3f7e15d82929fbb22a42e44fdb90563f6647c88009faf3f547e585c89fab0a6c14847bf91f21efa7e9c4b501fd3f461cf86231f793f3e3c6878b096e1aa27e6c2911f9722a47e4c8c510613f1e201800b10ce3f1647187989f8701140754fc181b200740644fb39f661012435c89310d53efe1cf841508053ef62018fb39f66219a7ddc8f9109d3ee60058fb7900223e43c84fb5803a003a7d9c79b114f229c2e44fb191f6203a7d7c78f0f123eb612c86549f570e7c6644fa9833a07227d3c19f051d) (ReplayFast.packedGroup 6 0x29240aa819104ea172414a878b0f1a09bc3c4878f17722ef43198b47064e27b45dd85bd0b5e22a43cf887f103e0a2c5cb821d16aa0d2c26b8bb6903f1254655881f1941241e1c883830bd617a46458d0d11930b2415d815490bf1e343c48bbb0f162ef43a4c68319bd13a63c6878917761e2c5de878f177233dc3198b4709d217840d98cf90d062d82274c7890f1e2ee43c58bbd19ee189c4f589ed0f1a2eec2748cf90d061d043408cff0e9219ec33b8cf5194a33ec805828f906221fc147881f8d7612023a4c78b0f121cdc17d85c91f9a3292274c78b0f1a13a486646b391461722274c67f0f121e2c5de8cf7182a06844f6878d177619cc33a8cff055e1d245b0826f098a125416e8cf50efe32ec00c83b90542213c41b87930f5221e4476848109d21bba356c0f5158d199e3fb89090fc519863d688ca8c3f0084075461d89ee437204ac14b045218cc03980951831107e30f85cb0c390f5e466885e84df1acc2e686ac82ef0e541c88fb5043105563c7878d0f161e243bf8b9117162e3c20f8b7108c613cc2fa815514d2063c17183d7168609bc319866711921eac3f2811302ee01a43c4815514d2107c5b885c1072e0e54012803301da29120bbc7890f1e2e2c20f8b7108c61e345c785f50f162e441eb8b430c661dfc137866711961eb444d8847118e1ea43fb89071a061a0c5ad815514d20b8c0c78af709e603d40bb8aae87af1e240aa8a6915ee1e3c5c5878d171e107c5b885f50f162e444e785c1072e0e541c8838b197e1a0c5ad83d716ea18c467b881f048203d4330800f011e009401b80eb165a008485d481f8f1e1e340d981af0c3d19863c4878f17161e2c5c886310f1a2e3c20f8b710bea055453482e309e6118c3bf8661031e403446443d78f121e345c7815514d20b8c0c7841f16e213cc3c78b8b08c62df41eb8069011602245578a4504ea43843e787d30f521eb43fb8847113605da1ebcb7d0f121e345c7878b172232fc3418b5b02aa29a4171878f1716107c5b885f509e6118c2e085b7072a0e2c21c8241075206840d783d7165a218c13981f10f62207a65fc7890f1a2e3c0aa8a6905c6241c3c78b8b083e2dc42fa84f308c61e2c5c8877f0b8216dc68186ef0c6223cc5ba87ad10be2df41eb90e7075210e25bec78902aa29a420f8b71004a00cc86a8a4482ab2bdc3c4878f17161e345c7841f16e217d4279878b17221dfc1ca838b197e2df407980f116b62abc19382dd0dde055447682410f5206848574b7d95ee1e243c68b8f0f162df45c84cbf920e2bdc3c4878f17161e345c7878b17222d0c3198d0316fb1a0c65f490795ee1e243c78b8b0f1a2e3c20f8b710bea118c3c58b910efe19fc5be85d90c2a174435590d7168609bc319832b0cce231c3d489070eaa157407a8aaea1af2df42ec878d0f161e3c20f86150ba21aac2f5861f0cfe2bdc3c4839507220e2c85d81af004a090486b90e780d21e243c78b8b0f1a2e3c20f8b710bea13cc231877f05c61bbc47787ab02aa063c3e88aaf010a291413a80d682ab01a43c4878f17161e345c7841f16e217d4279878b17221dfc86e81550c6229140448b7496fb19fc57b87890f1e2e2c3c68b8f083e2dc42fa84f30f162e442e085b719ee18cc3188b4316ea2df421c80690112022c5228aaf02aa0b8c16e8a69197f03cc5ad4b7d898a2bde3c4878f17161e345c7841f16e217d43c58b91139e2df43408af7079241f42ef8cf895ef1e2c3c48b910f1a2e3c5be86810f1e2e2c20f8b710bea273c2e085bd0b6e0e4465f8b75087201a487390e31a0618cc5a18089011629145578af705c20b8c5968a69001e011c82650e78b6e17043c4878b17221e3c5c5841f16e232fc5ba843900d21e345c785f5139e0e541c88cf70c662d0c044808b148a2abc57b82e105c60b745968a6916b606bc10d8047001d438e3c7878d0f16176435485d10c2932fe31883ab197d107e3c4878d171e1e3c5c5878b1722273c2e085bd21c600948738b750c62107c5be86811a060f9c437c5df0795107e3c4878f1716439c5ba845f0f162e44318855921c600943c68b8f0efe17042de90f107520fb42f990eb21ea291413a8667118e1ea4437841f00ea2abc07a84c516b61a0c68150f58f121e3c871802521e717041cb839501d602cc05a8658a1e3438c01285c10b7a0f9a873d0e3004a17042de90e707cd05563c5878917220cb42ae878f1716119c13a81910f1a2e3c3bf839702a92bde3c5878917220cb42ae878f1716119c13a81910f1a2e3c3bf83970d0213bc0aac6ef11da23bc3d487ab0fee1f4444c815501a6169c08e8173012e42dc57b50e78f121e2c5c890e70f1a2e3c3bf83a907762df434084ef0aaa43c42f986ef11da1ea444284a6a1e3438c01290ef8b8216f41f650ed84b2076a871c7890f1a2e3c3c78b8b0f162e442e085bd072a0e4487185f30bee2cb48768bf707de086c31986310bc62d0c5ba81af07762d6c359868317f143ae3c490eaa1db1e243c78b8b0f1a2e3c87185f7165a012c875c9cf001d43a606b90e58fa240363d587e5022505de3c5878917221dfc2d783970706157419685a702aa0de40bb811d2019438e3c4878f17161e2c5c885c10b6e335c319863116862dd487390e521c610e4034808901162914557819104ea157419690e10f9e1ea43fb8156a1cf)) (q (ReplayFast.packedGroup 6 0x2543c687890b7a16bc1c88383003e18742e585cd058e055436c87491192137c34a4749903e1e3c3c687890e9218c45e84749803e1e3c3c687890b7a16bc1c88383058e207c0aa86d90c62232426f87488c3b007c16b80950f1e1e343c485bd0b5e0e441c1861d0ce219d426b82cf103e055446486950c622f443a4c6bb178d1a563c6878b0f122f5435d8bc88c3b1e343c586ab01ea1aa216bc78f0f1a1e2c3c482d717a62f5434a8b3f0bee334c34a861d0c3e1e2c3c4878f05ae2f4c04a878d072a0e2c20f8045011e090440f86a78c6a2d2a34ac61d0c3e007c3c7878d072a0e44109804b0bb22e3230fc2af0bc203dc02381ba8c3b0b5c1c8861d055e414a30ec0950c3e023c30e461f8f121e3c879461d8f161e243c78bd30b820e5c1ca838b01da09045268b4b00ee18d460c42d7872a0e441c5838305ae03e407f82af20e202541ca838b0082023c34a42d7812a0e541c582d701ee18740238041011e187c2f086958482207c0a8c78f0f12054230fc78f0f120e541c581bb0c3d18761ca839107160e0c83842d7896e0034451867f012a1e343c485bd0b5e0e541c88383055e1a9c07986950e92241c01084d920920b2c0aa82d71152086a16bc5bd0b820f9c3c7878d0f121dfc20f89090c62273c16b89eb166a2b0c30e8a6c93d717d466949cf8f1a16f42e083e70f122ec45398b3d006e2fb2483c78f0f1a17042de8395072208444838fe907dd241e1c8839504221e3c3c68789083e242431889cf176229cc59e85f9120d273e1c88395042224243c7878d083e1e243bf89cf166a2b0c53682e10c3b17dc30e49cf87220e5410887890efe13cc2fa8c69190a2fcc0f18a9d14c20b8c86e49098f1e1e3420f878917a229c459d8baf0bf6241e01b8bf28e93007c1c88383058e05542de85af09b200741cb8187012a1d2440f48c999560ae464647498f1e1e243188bc7020e2c8230fc81f048205463188637169102563c7878d0f161e244f7809502a21ec43a485d91146003c30f841f0c2e17447f586ab0d52011407a808e8c3f17042de861f011e13a402583e689d317643c7878d0f16438c30a80f509d122a63c7878d0b8216f41ca839104220f9c2f5861491471314437461f8b820e5c1ca83910086187c10847498f1a1e245dd878b177a02541c8838b05621d245b0485f87220e2c83d483787c20f1a3d8c0950f1227bc3c58bbd0f1e2ee41ca838b04822d1c319800f103e02543c7878917721e2c5de838b072a09045a386330f6229244f7800f183231b41c88bf701a230f401082111912078c59b481f994e0e441c1801f19121f5e16382b902a91ec63c4839513de17041cb80ed1f6a03a23c9c25703ad0ade3d887d682a302543c9878913de0e2c1ca8241001e1e345dd878f1772207c59b85f717b209cc17080690f162ef43bf85c1072e20dc08e8159158e023c1968151056e007c30f42b7994a0e441c18c85056e210e1638154906f1e343c48bbb0f1e2ee440f8b370bee329462c8837190a1e6c8638cff060e2e5a41bc78d0f122eec3c78bb9103e2cdc2fb8c590b5e0e5c1c18021030630e40b68b10903f02543c483950722086c109801f13de003a3e7c2e321c91e4e3c489ef0f1a2eec3c58bbd0f1e2ee45a3863319ee17d42fb8bab166e0a3e427800e812b1e243c68bbb0f162ef43c78bb9051e2cdc2fb8095168e06e431985dd19ed025611c809489d31744355428f812a1e243c68bbb0f162ef414786830d022d845da81af01ea024a147c09500d206843c6878917761e2c5de828f149213a456380930aba0cb40d78b6105ba063483744e9812a1e243c58bbd0f1e2ee40428792851f1e243c58bbd0f1e2ee414781af168e18cc1578d02851f1e245b0878d0f122eec16e878b177a0c9c3c78bb908ce09d40c8809500d206843bf85af072e0e0c15088370f521f3c42180d306f2025c0ba8187162102560d0878d0f122eec3c78bb9051e17d42fb8bab166e13a452480950322207c0d7885f16c121fe15090850fc5217e3c6878917760b743c58bbd064e1e3c5dc85f7166e17d45d582a1106e1ea43f1885f004a014453784f70225217e2f990ee909f17042de804b07d9207e04a87890f1e2ee43c58bbd0f272d1c3198d030d5b17847f640958f121e345dd878f17720a3c2fa8bab0bee2cdc2748a490f162ef4341868116c22ed40d78b47012a1ab2274c5c1072e0e5402780ec851f1e343c48bbb0f162ef43c78bb9103e2d84464828f035e21fc5a38ac70c66340c07a868117690a3e274885f0f12207c2ee89eb13da1e345dd878b177a1e3c5dc841f0c2e0f342e885e9120e1a045da839107060b240aa89cf051e322415d8d06851f1a0431387410b92228c45487930f3e213c1d8890918f2323425a828f190124263c587890576242468749cf8f161e246538c750e8232bc484c737062e1e6a483c4e90f1e17743c686171192241c65448c98f12207c1578b6090ff1e2440f8b6109d21e2c5de878f177217041cb8395035e08345a380ed012a292242fc5dd0f1e1e342f581f90c2d207e27485dd0f1a1e245dd878b177a1e3c1c88383052a1a0c40f8d030d56329c2e886710c2e341c0fc88c91911207e3c687890f162ef414a84e90bba27ac4f6878f177217041cb839507220e0c313885f0d56174433886750c2e08340fc80ed0592) (q (ReplayFast.packedGroup 6 0xe5c0c18b210202040c3c68bd109ee047c286878b17a60cb42ae818d14220bec1468bc30d02054c3fc8c4d0f563fdc21fc8870949047e3c4878f142a047c007428d8f121e3c1c185af072e060c590878b17a628543c68bd10efe16f42db84f705c6040c0808bc702aa121c26d85470d6a1b5436887070bae0a3433f8683098e2d8c2f1885e851b0cb42ae875121b61baa0e9c7a90d6a23b43754175898e10e43a4411f8f121e3c1c185af072e060c590816d02e628541ca83910716047c0ba809508161f4c525807517fe0074010907117be084454e8a7082eb0fc43c78789080e05d45df411f82da052c2de839103a6047c8268aaf0c3e310208fc78f0f12284c508811f0b820e541cb817301d2292c0b68bff00de002c3ce879f106204840a58a7101ee040414a828d184d074e3c78789142a0e541c8838b07060074010907114e2074c081810103a217745e381550bd21b442eb41758f121e3c1c185af072e060c590817102da05cc2e0839507220e2c524890512161ecc3d58871087e007401080ed20e208445258a71167605d4484443f8f121e3c0b985c1072e0e540748a4b08b610fa524c7890f1e05cc3c58bd30f1a2f442e085b7072a0e2c524824108722d242748af716c61a0c637822f183513a6196855d0efe16dc2d7867f0bbe13a45394af787220e2c1584a498f161e243c78bd3065a15743c68bd10efe0e441c58a490eaa2d8c33f82b0958f178c1e44ac3886a054404a42a18d060b741504a9d80622cea4f6c7890f1e17041ca839702e603b452588850fee1e2c5e9855d031a1e345e885b70d0213bc53484a700ea0ea44f64a618aba23ba4f6c4390f6123be0c6815691532f1c35d8154908b131421c4843831e1574534481b919a206a3f2c2390371168e0c789ec8ab31e2c3c4878f17a615742aa8ad701ea2f0a274c78d0f1612cc33a86a888c323c43f24375908a0de20b9c1730f121e3c50a800e865708e4111426d8f1e1e343c483950722179c30a85dd214e19520f7c78f0f12194a0bac27100621e243c6878f17a20b8c27b877f0b8216f440c88ef07da17cc0f786ed037e29820b9c7890f1a1e3c5e88a9d14e20b8c27b80690f162f4c50a838b02e60dd4196832706562b5c5b18b4902b203d48488085012a292c23087d1004a00cc0188baf1676213c0d790b50c1622a20b9c7890f1a1e3c5e88a9d14e20b8c27b80690f162f4c3bf839702e6168c2ae85550ab22b5c5e1809502b203d4045808716c62d24525868304da13a485b8b2102ea1bbc2f987d1006600c45d7884f16751f460c790e882eb063c47787ab0fa22114069817506f113a63c587890f1e2f4c3c68bd101ea2d8c3418a710b7a0074010906903a62ebc274803317f105ce3c4878d0f1e2f4454e8a7105c613dc3bf8173003a00840e985f310861bb4530c6b503a1210e3c4878f153a29c40c780690f162f4c2d7839707220e0c47687a90fee29a456b815903062c84080884287e72f0c07a8b6283a717042de8395072208641f6890883a31e3c3c485bd0b5e0e441c184df059e2f1c082815482e71e243c6878f17a22a7453884f7031e01a43bf85c10b7a16dc2d783970706061c590817303a6040c5e3845109b2137c5df86790afe074424384b5179a10bc04a83f314c233b4619905d02a2027c56b80851495074654e878b0f121e3c5e9878d17a22f0c07c868102b207422bfc5c10b6e1d247e785df085d074e3c4878f0b5e0e0c1cb818716422a7453881d302062f1a0e9c7890f1e16bc3c68bd1153a29c417184f70efe16f426c84df08fa1ad40e9867f096e1bac8698bc283a716bc2de87890f1e2a745388383072e061c59084df0d6a136433c878d17a20b8c27b818f00d21e2c5e98a150efe04040aa857f0daa124485c81d3004600940898a6f0fc61a0c5b187a901ea1fdc5348ad68aff1e243c785af07060e5c0c38b210f162f4c3c68bd10b7a1364243853d17861a040e8cc5b02da31020b9c7890f1e16bc1c18397030e2c843c58bd30f1a2f442e085bd0af2160c2bf8bcd177e2f1c26c8451090e14f42038bc303a21a0462d817318812abe3c587890f1e2f4c3c68bd10d021a0c5e180f316c52a761ca839107160e0c83880690f1e1e243c58bd3142a1e345e8800f008e01245228041003a2cec20f80f11642292c1708bd9187209c40ba816d208631640ac8ad694e7151c383875094df0b8c375811311ea1fa644f87e894db00840074a69865a055a530c78f0f12117c22a8bbe94931a0c86f46958d2a32da3ebcca919160e441c187d68c3b1ebc0c787e9022503c63c7878901e217d430e40f18f1e1e240788bae8fa717041cb8395016a03a23d6c7ad0fa529162de85af072e0e441c1904d003a061a4f7c01f001d27b6089866702ad27ae36289cf905a237e47d88de8e9302543c7878b0f121d2450a8a1d0c62335a483c3071f95228e3ce800a903f06747f0474983a2003a353c3a311451a565f683cf19a505463c7878b0f1205443538bd28c3b17ec59d42d78bc206ea0e8c00d114618743a482d701de1a5404a878f072a0e4440f821903a2073485c481f8b8216f41f787891212273c31889eb19ee03c62fb8b3481df1e343c580f101de09ba3a4c00d11460b5c30e85c10b7a0f9c27446958f161e243c68bd50f1e2f4c2e085bd07ce13a44f58bb28c3b) (ReplayFast.packedGroup 6 0x25c3c587890f1a2f5404a85c10b7a17d42fb8bb3167e0fb41dd804f004a07bc0288bbd149a29d422f819105c613dc87280d485c3095c113428f85c207c2139c427011d09b6426886283df02543c5878904e609d459f804f149901163c58789051a1e2c3c4878d17aa02540f78bb30bea334c3c5878904da009404a878d17aa07bc5d985f508c61dfc0228a4d04ea19943c587890f1a2f5427980950bea118c467889f10c20f52136c0950f161e243c68bd503de2ecc2fa83970b8216f41ca839101d6293408d8a7500662fcc3c7878d04da107a0f7c78f0f161e242e085bd0b5e0f2452681ef08a20a3c1f685e7087e42e2147c0950f121e2c1e48a4d08ce09d43c68bd50efe0e5c2de85af0706012c0248187167e29d459185f705c213dc33288cb119a23cc37686b5051d10fe1e4878f0f1a17042de839507220fb41f385db0c2e07341088c2f087e2fb40688c0a887f08e4213809083df1e2c3c48bc1087e0f2452683970b7a16bc1c883830236061c53a8b23013e2f8c0188b3f109e18140f7443f812a11643c4878b0792293413a81910f1a2f543bf83970b5e0e0c012804b030e2cfc59185f7013e199406a8431919e0fce44f87d487930e5c2e083951f8501163c7878d072e17041ca80eb008a010c20f42a184ea119c069428f8206137c5e441758f161e241c88383059605d2146ca1d001d05d60ba8b9083a319c42ec85e90bad05d63c58789020a2f220b9c89f0ff5054633885d6823f177c2eb40ef81de2b5455f812f152903be0778b0b02462e9207ac6311a1503c61dd843881df04a40908b1e812b1e243c78a15001e1e243c6878f17a203c456b811f01ea03bc538818f012a00943bf84f714de1ad42de85af07220e0c00f82cf09be22a207ac11f19bd025608f8173012a054460d4095812a05cc2db878b0f1a170407a884504dd03d63c7878902e616dc0788ad701ea2f0c2ac878d17a203bc53882e309ee025408f8a150efe17042de84390752177c25383c9110a0fb43d485f311da1bba0a8c7890f1e17041ca839702e603b4525811f17f2034462087890f1e047c50a800f00421f5a04ac7890f1e17041ca839702e603b4525811f0b7a0e443a48bf9012a2cec018904d14e1047e3c4878f01e22b5c3c58bd30f1a2f44340868307e502563c4878f0b820e541cb817301da292c04a878b17a61e345e8817516c61a0c3a48cde812b02540b9878f0f122d240a8900081e305cc3c587890f1e2f4c3c68bd10b820e5c1ca839107160e0c08f80ed20e2292c53880f1012a01d45ef803116761d2460d868316c605d40a88c1882eb0e541c5907881e317040b980f10b6e10d208fc78b0f121e3c5e9832d0aba1e345e8802502ea2f0c0e8828d14e213dc08f428d83a203c43c587890f1e2f4c196855d031a05cc3c68bd10efe17042db839507162abc0798b6302a61fe43fd87ab0f5e20e448782a10eaa06841208ac283a303c40b9878f0f1217042db85af072e0e0c08e8183164204840918ba7179a15242a28733051a29c4557857f096a306c6608cf10862105c04a417581e21e2c3c4878f17a60cb42ae878d17a21dfc2db85af072e0e0c34084ef02ea04740c18b2102462f342a485450e0e11f43a8890b0f5610fa0bac7890f1a1e3c5e884ef0f162f4c34080f1065a15740c681730efe17042db81530ff21fec3d587af110e243c2538755075210c404a8749083a306a08fc18d05c6044c333815281e31e243c6878f17a205d45e184ef0f162f4c34081d1023e0474196855d031a052c50a877f02a6003c07c87f7008e01243d48b3b01e223b417086ee82eb074408f878f0f1212945e6853d02e617042de85b702ea1e3c3c48a150b7a16bc1cb8383001e00740c384d916422f1c0818a71155e131466f41d189d21e3c3c4811f023a187c5e185210f1e1e2408f811d0c3e2f0c0e8878d17a20e541c1838b072241c453882e309ee17041cb817301da292c2528bcd0a7a15043c58bd3065a15740c68a150efe00c40a98b3b0fee1ea4476828f0be61bbc376867f0d6a19f230fc7890f1a1e3c5e8839507060e2c1c8907114e20b8c27b85c1072e05cc0768a4b0f162f4c196855d031a1dfc2de868113da054c3d487f90fc623b43d581130dde221c01985f3094e2ebc1d483ee83a31e243c7839507060e2c1c8907114e217041cb817301da292c08f84a5179a14f450a85bd0b5e003c274852100622cec427860509b207445e38103164114863c4878f0b820e541cb817301da292c2de8bdf00ea41a43d844e98f121e3c1ca838307160e448388a710b820e5c0b980ed14962ebc0198bec894b143425241d18b5e0e0c1cb81870f1e1e343c485bd148a008453884d90dae0742252c11f02961e3c3c48a150b5e0e5c1c1903b0286061c05f800e83a70e441c182c70be20b2a08fc3f10f1e1e2408f8bcd0f121e3c1c185af072e060c590857902461e2c5e9832d0aba06341c581530fea1ecc44785210e0e1c4c18c8ba6823f1e2c3c4878f17a60cb42ae818d02e617042db811f03a629c4557815318b61fec3a487af121e13a421c41d3823e1e243c783830b5e0e5c0c18b210f162f4c3c68bd10b7a16dc0818101178e055425281d31786121c2a384db0da21cda0e9c2e309ee0cb42ae818d0efe0e441c1868102a61fdc0e982ca894b1e243c783830b5e)))) (q (q (ReplayFast.packedGroup 6 0x5a60ca816888170e9420541878326061a0c1c19303050f161d183c487970e8c1e5448f874e123a246c3a70919122e1d3848a87870e8c1e14491874e1242249c3a7092510261d28408881b0e9420647618f161d82382c78d0e091c0e3c687028e031e3438046ff8f1a1bfa0c0c193030106160c981848ebf1e243be475d8f161d7a3adc78b0eb91d663c5875a8eab1e2c3ac43eb83320faa146c3a305191c5e19e90908e2323c440c470f8e7e1cea384c3790b4e3fcc42546df82b2051a368c84106f117061bc884d1095024606c80908b7b06747f845b781b20312057c063015d16be03383c9882a3f421cbc243044d0e5648a882287230bec11482248717095c01080cc8707067c7fb41c984ae00840ed4177874a175a0aac317044d03d60f28176812b0e9c2eb404581ea3ebc0228155012905de0cf83c882ab03d4387409581ea3ebc02280f50f1a1e242de85af07220e0c1638396808b03d47d78c7d0b821e2407a878f0ca616bc32a825f08a202540aa8faf07060e44164819d0486338c6738c9b0576072440b880f107e23ec456882d008a14f436882fb0f2d01160ce8177008a3f7a0e9c8111f5105563c58789062e074c39c40958b821e2407a878f0ca616bc32a825f08a20e947d7878d0f1616dc1c58383012a0e5438781d10dbe31d46258c811916067c7f28677063232442a381548dbf1e343c585b70b5e06743cd90c70a8e339c64d8c5519be333c0aac3070a322e848028ba2812b17043c480f50f1e194c2d7865504be11447d7878d0f160e5438786df18ea32040cf80950cee1b6436b87350e6e0acc264850d05f63fda04ac0f50e1e31d40cf8c81189632141d2878d0f1617042de85b70b5e0e2c1c183191922151c1838519081a02545d08ba30bea40145c98c8b07ca05541dd86710d511b7e07a8faf072a1c3c3c687890b6e16bc0ce879b218e151c67387090fa620c43ea464f858e1b6a1e4c29b034d0e5e26c86de872b03d47d787890f1e194c21d86550486097c38b8c7d033a30bc62a806302da20440e441778742333a0aac5c10b7a0ef41f240f58bde0f240bb85d30f1a16f42d7839507220e0c2f385ed04320b2407a864f072e003c38b84df0086055441c87110d6e338a388caf1013e2902327c177012e1e721cbc3c907220e0c16485d3072e16f42d7800f0e2e137c7f38aef14ce040c5bb40f58bda03d40bb80970b8216f42d7838b0706114432787fb044e1c4418c43c98bde31f42f68ce30bce334c1c185ed07220b241e487a90576326a1e4c177012e0e0c3fc85ed07220b2432785d30f1a0e5c2de85af001e137c38b818707921d540aa86b716f220e657a809f148520de37286c29063132415986da8ff31fe42f68ce2881f14f42074801847210e23fcc22702ee025c3c787890b8216bc32c84510ff231f23fdc0f50ba21e2c3c4853b0e691fe635a80f50b7a16bc863871189be1c423fbc8c511c91fd60cd900e8fd71c843f1c8c511fd1e761cb85af0706061a0e9c5410f3503d62f781d301e91d563c7878d0f3903d63f1838307220b242de85af09ae05dc04b83970e2e061c3aa815502ee025c3c7878b169a2e045c28af10c9e2ddc04f8a410fd6089485e8b6517521c3407a8b728fd72d343c58b850f1e2e0417d821d168218cc653879719111f8e2f3875502ee025c2d783970706061c38b824304460e4416485bd09ae1e3c3c685c1072a1fac5c08b8301d208e410987e319a51fae520809d15e11f8e2fb8b2682ef17bc0bb4293833e0a4a36ac1ad0b92432440046d18daa1b443c581550daa1c345c340958f1e1e2c04a8bcb0e1a2e7a022c0450b911f5e7d8885082ef17b40bb47d59936333c1d08ce7120e31523e9cccf0742339c62a85190f5d1f3e0cf8fca83a71e343c485bd0b5e074a3e5c1c90f43002c3d088148f67067c48347ab8b92002c3d088aa82ef30bc2f381768eab1eac671417787060e4416485d302ee1d5438b87a919a51ec6121879683a7074c26c86da8f57133c66747178f56232415e8c748e23174c2e8853d09250116388871700891ebe7fe84848f531e3c3c687a917122db42fb8b6e8f570b0446447a98f1e1e345948b2b0bea2c923cfcff9038d1e765c08b270bee2e0a3bfc8ad0b911d562e985c10b7a1d267da83ec8dab1e2c0aa8b670e162da2368c7190e26011234ac5d30b960f1a348c6210ccf06745e74665813e028457240af82da02bc0058fc50f95187e0c682df022509b608983d504da1faa2bfc6910d42175a2adc28101d1156608a80fc87d711ec14480ea87d30fa42dd83ea8a430d043af44f388d2426a274c4710ac21712252c7870cc9118e0cb818688bf1e2c178869b0e0110fe1968752851b176c41b41ef8b5216b421a417589f6163c23585c482af064403a855b02ad04ce005901f0265046e33a83a7096e1242022c045023600743c587890519046e3c58789143a003c0f780450f161e243c7878d072e17042de85af072a0e4401083e702362ecc53a8695083e08442ee86150bd2137c0ba41ef8f161e2450e800f0f121e2c1cb8391008a16f400e811b14ea00840f785af07060b1c5c881051792136426f85e90e1d07be02280970f161e243c68bd5012a17042de843f178a13bc66985f50bee2ecc59f83ed009e014401281ef149a29d40c884670f9e035221fccd3008a) (q (ReplayFast.packedGroup 6 0x2b86843876a958b2b14587812117292b7e29f814294f329e4570812915bd32fe06c805499770c5c1124153921e05cc0a94cb78336432a3cfc19d0f3d32be15c8fa699572e8c0908ad299531f240564ca790d62022652c517090532862e7800e9937006c1da4c91a126203a646cfdd19173f247d34c899fb206b2642c411044a103417d850d0e413206121822298fb056407f47ed82da018c09c87ed021d1ebe26787ae98f300745d44c759fb21fd2637c53d081931b65808aeb020a2962634c4270815316e25b848e98b310e42064c558e9a1c22626c67b0bad225e15e8896963f2c7c31f4c4b80360ee2620c1e5038930f60fb81b885a3006c1684c39a00e12025efcbdf052122de3d388b698670e7c7de4c2f906a1f525c2c1dd17091afe37286be985743440d64c2783ba2fb260dc2fb0e6d30664198292982b1f8c3914c11a1b21fea607c411092a2232605c51509092ffe0ce88a697f3413407e4bf7880e150a5f9c2b90f9d232602e88c897db006c0d448a980ba22a25f1cfa717bf3fd42414bd990063ec40e34bd58f42071a5e9c1f710212f4623081128c3b18741bc4811803e075a1bbc1911022203c3d6846101aa0ddc0894bcf82d20ce407e4bcd8ad60ccc0b44bcb844e102c061818586ca06125e4cc29185617125e3c67b0a7e12425e2d00309092f0e267848097830acc56a4bbf882a0ee42018bbd892a14342484bbb856607625dcc2bb038d2ede33d902c976b0b040e34bb38bce175a5d8c53f15ed2ebe23690a297570af41494ba9874e003a3c5c2f50f152e9e19b827707312e9639e87370ac62d225cbcc11181e0e625c8c26320b12e3e24f868c971b0aec7d34b8b8dca1a225c4c47321452e1e20d84151b6d2e1614a81ba96fb0aec0e381dd16f92e0e10681ba97031fdc4094b7d95aa06ea5bcc5eb16f129c62678a7096f307e40eb4b77a1121daa5bac3cf11952dc62f1866f050e0a0c0dc4b6f84162db615282d696d312545b2c50d09052d8e23a855a96c312d42474b5b882a0ee25aacfc911452d367dc81a896971cf439a83350ec12d2619d8760968f0bac3804b438cf6124424783c50a622c9a5a0c67b091d0b461da90d103510b36168837d05992cfe1218fa8967b0af43e74b3b8966425a59bc1eb038d2cd62588490965b177c25983ca965712d43c74b29857a2282593c4fb09bd2c8e29285310b892c8616085bc963f22e43594b119fb222b2585c4b3091d2bde33d849295eb036c0464aef854e1aba56bd01307692b5614a8fa6958700543cc4abfa08a120a557c73f0c752a763398a958bb2175a53ac2bd149129ce1f0878e94e30b0408748ad83c622b2537c0132039221e1608fa8907b221c47347ff8ffe20f2424c849102129a62088a67892a0f2a526c4fd0e01292e1d185db0bad292614d8fa6948b22ac39b4a4383c6199a50ec3cf1a69285644385c8942303f4357850b0e0527b608687dd1145245600a901c92174074484c8331f4d23e617382ca861f0c3c47c49078ce61cf439d87750eae0e62482c2a503ea0b5a47fc5e3037923ee23a80ea91f30c541cc48f18a1603f2476c2a90379239647690d90ea1238e7d3868b11af206441548d3885a0f2a466c361030d232e20a8015076923260688080918b125414a86ae916311b445848bd8ec6196a458c287214522be0f688ad802606a2455c33f0ec122a606880110f321f0404048a18536227e7d3889b9fb606b2429c853106218fa44cc0170351047e1d18673023d225e45288df0d85225644e891c91271cfc32e8638911f0564049488d8bc60f2a443d00309012216822840290eb120480383b890e319cc81147d99f4e1f64086486f8cba18f2430c83510d9217e2fc863c90bb145c242470f8a1a1c3a136c4f504d91b560cd86d4909f0e9c84c418d831a40ca30fc4f10c3d21361798fe6887f1e0c21f484b831a29a241fc2ed20bd1e363c6907687630e741d843b9873a0ee2377c7850ddd1bb63c286ec82a706340a947698f021da23b5c7810ed51d963c087648ecf1e043b343b3873a0eca1dbc39d076d0ed61ce83b48dd71e14375474f8f061d3a0d4c19b035106b60cd81ac8357066c0d541a78336069a06bc19101ad034e0c880d28227063c08947518f061d423a9c7830ea510061cf840088070e7c20143ff873e0ffa1fec39f07f910161cf84048cc71e1c33147fd909a1ff23ffc89f0ffd002e41f800a906b20fc41a47e1907e1f823dec83f0f791fce44987f28fbf224c3ef47c591261f123ddc8930f7521264668874904f2334413484791e22232422c8f1110d2106478885c9073231446b47f1918a1fc2418c8e311791f0647187c0904723ec45847b791f61eda40cc8f911a5205e47c88ae8b9322ac2e445a79142169a408c89b0b4d203e44c85a68ff7225c2d347f9912a169a1bcc84906f11e96423837880171e9400547958f2a002a240c3a1090112161d0848483170e8c0074179831605e206ac19101a91f560cf8fd48523067c14841c7833a071a0e1c19d038507160ce81c488c7164c23144f38b1213ca3c5c78d210114863c585208ab706642ad42a183220a823e9c3a310dd1ea61d190b48f3b1404834479b85da42ea3c7c3a320f91e263c5905a8efb0bb483240ed833203b2073c19901cd03960cc80e481d7066407543c787460f1a074c19901d1) (ReplayFast.packedGroup 6 0x19c6028c0102aa307464b862517e545b63108cea994f06640c98ca722d7097c062516785723ea2653cca722cd45a612f8226a2cf331c0338c52a2cb1bc435551638bda19e42eb51618cf21b82653cca70b8616e421a4ca7804206540c98141003a06640468229082214348138317043a032c21d8ce5198e318c63d8beb0c4a22b465383fca2bf1d0458f515d8332064c0ca80cb080e023a8adc38f0726086c00f8212a2b30cb43a851578bb21bc430d4b5596aa0a4a8aac49501f52c9624a8a63852a03ea51ec199032e2c9453180311479454e1e78bea817711bc05d515185da0b940ec512d879e1b941db912d0c0123b611b88ec946b14642424a23946a0404511514f80b2014c27d84790b89138613a84670949137627085ab09b9453627d84d6a2970e8c2d685ab07c945262cc8186a28f229446f86c4a28b0e741cf8f42a28314642414695884e1a5211ec23d047e0e62803c481200e0eda896c857116943be226840aa1cf13f437f50e18f6a00f285bc49501f141460ac8140a09307dc00f85dd0bd62de40dd8c3d1a5307641af82e5008900de8778259006d345611c8224979b415c1cc4037806e089a497c49501f924a62b1875c806f43bc80f80370496095410e892921c20e62494d0b721de07d4490c2a3036900de87790b7179a088c11c892f0042007c87790b703ea00dc49481d4806f0e3407290b721de07d4873819f05ca0ba40dd85e307d200dc68a89211a5100de0cf8e0f033e00dc6e0492fa16e43bc8248bcc9253172c82b492187d2067c6a6803781a22484497803712512f365e68222916317bc4584bcda1de42dc80f823704660e641ab905121de17bc85b901f046e08cc1cc835d21ce2f342dd912c979b43bc80f90b7046e08cc1cc823903ee06bc188904d01fa2f3407b513f8eba1ac2873d0ef216e407c2ee81f90bd6450430b913f2286439c111913d846644f2873c21d21cd450e1128227046e08cc12a8398a283407c85b90ef218e439c89e8ffca27f07e42ee82f1037544f611b85eb03f2177410e81d506ae06ec1728398a1cf177487351038472440a89ac46d226944ee1758398a273177489bc5e920d544d632490432145440e8818222a23f15b488f40bb84f602ec07451338b2e050a898c49f201d44be23990bea25b428c32a512b8b161cc43af512986ce0d7411351278a0e140c563507586be41d2892c73922471cf43398760a243178c882511f9f9e438c3ae511d86c61d7a88dd0f90815446632991178cb6445613e90a2a227161c2e284fb09f22b1a888c1750b1e2b1c27c85c4a1f3178c87c50af8b0e42ba881c25d044a08e43f290fb220606f2887c317221b194439c4c1198221d42885c515090544161128223037206f4880832f22094426285904ca2070cbc8815107862e051a882c359220709e41cc5101837a0bb40dc50ff854608240dd50fd879e0ed287dc2390fca0bb40de50f9878e113467b840ca1ef2bdc24884f909bd43d61518398a1e7034401e50e983ee43a2878c0210bde09940ed50e1a16e4384877c19f033a3b6a875c5670b893f0e1548fc2a1d306e419b81baa1cf07e40dc50e5846e0892871c3350449438612c8437846e088a219c4370b6a10ca86fc3330449437636c86e109fa1c1286dc7bd10b1435e27f904ca1ab0bb407e50d38b12163c249509184ae00842f7909105c143462f58a9ca19b14ec57b50c9844e0cc411150c784960a0c11150bd84b2088a85dc30b02b6050285cc5ef216942de0cd819f1d6942d61018810a16717bc32d50af89f613a2853c40521434114242509d84b2075a84dc25902a942661868224a123075c844c22306ae4216173905ea0cb419411350818b26061a83ec597030d41e62c68186a0ef09642f7906f1ffa41c61ad8186a0df165c2cc865aa0d308ec11250658446417e13f83310731417612b802120b717bc0eb505983f217ac30d504983ea415c2e581d6a08708cc111500d80424032819c199032e007c0fb8052a04706640c9900ca03f067c64b500fa0160ee2806c2570189402e8038482a00b078c0e28b1196222032800c195032e03e27fec259044d3fce2c981809fe313e47f6c58f0b893fae2f6876f0dad22c632a865b1162075a7f4c35b0b1a04fc0c14fb3873e3eca5eac19d05722f527f3c27b04453f9627e87029fc3179c54e478d85ea1e3216ec2dd0d061baa369c59106c61b4c3af4fd5844e088c198828104813f3e19f875c9f9b0a2407648b783d6180445b81c69f97142c27f86da8c0f181c8514603a1461d743018fc5953a1d827e1c16501ed3ef628587049f5f17740db46938d26175a687c3dd0c35343629d840c9a1719dc8204d0784460d641124d038ac2159c2484cff8126023c14080ea99f703fc07c82ef209933e6214840a974f080416181d8808b01145d34907808a241a591c04516450c3e022830e89d301142744175808a05d267bc045213933d602290a0907f011441f45c5808a17121ccc045073133c60b682bd15e133b635e848499cf104421d840a99c707740e14cdf85f6089a642c50d207518ee31d86390452321266bccab1639334e0918abc96a7017480e4b5196a22d4c3858b4e999f1a34241900311b1330641a8290996f08a41114b958b0a0d548594b0f8fba042253fccb707712956545810114a9294653f810314a1))) (q (ReplayFast.packedGroup 6 0x23cc5688121163523ce52e86b503121e1417184f70dda23cc47b86610b82335c38681710332064c51b84e104d62c643238ae499af06640c98c91024228dc270845b163219145894c918332065451584e108b62b3c3228ac88e8716e41c487070eba064c0ca8b5112ce2b4c3a1874703a234025a8c1210aba2c7252ec193032a065c52e812114ad1c363c282e309ee3244376470b8332064c0c48195032e2c0c5238ba3156e29ac5d087830aba0b8c27b86ed11e623d433084e1173e19145cc858308b622721bbc5b907121c1c3ae8199032606542e18393032e03bc3c0870d0e162c0c5238ba3156e29ac2c2855d19ae09d4138826b173e2cbc5a890a30c1e18443248ba117262e6427b803308ca027c1bb4cd7832a2adc2dc83890e0e1d745d1855d065a064c581858506aa065c5358199148e1e040c485c30726335c2e0891f11ee1db435a917b173e428c2f9917d174218345c9846509ea1c228bec5b907121c1c3ae8ba3032e29ac27b86ef0e8233528bdc1890b8223440cb8a6b0332291c2df838f08ce138438485f309ee1c0c5d04cd783262c0c2c28355032e29ac0cc8a470f0216fc1c7818905be0b5417182db165e2d9c5d08b5d0f5a2e7c2338cd70e0643e435a86cb17361db45ce84e51129335e2f98613094a2e4c46784f511391eb62e183930c1e428a3d2c0d50f5a1e92386c193032a1c643868cd68e17064c0ca870b19a7334c58451798ca21cf28bbc277048145d62e98fb4a2e3161c26c41358fde04d28adcfe10ebd43e6178869f0e0940a614080ec9fff018c00544bf897212fc2e2462d8c5a1a327fbc16d02113fc62068469207533262b08434997b0f3c0f688af0bfe208c4014cb98bc612d41e54c87905e21f41488483052a31c624a80fe98d716643af4c5f8ac229fc2389112881f0e942074c2f84b609341cc4c25835a307e1c882909827101c87c4bc988d219ec681867b15ee3fc42484ac789521e3a53fc3a3158d28fe24190290e411ffe1ce8a7e871717a452541798ada1d5204cc3a11ffd01b61a383090ffe05e2003c0070b7216c4617847d0a8a150c0ca8193062e0502035c22f1131001e003806b199206640c9900c80d702642038c56800f02642038c5718f602642038c2f071e06640c981950702065c003850d1812017c6298c9702820bec16382b91fee2944036806b147d02668b6809881371dbc85f4099881610441c58199032a000404c8c3700ba304c1398cb917921a441dc4099871606640ca85c30726001c004809b04e6428c04c8bfd1876017c60f8541188a309431088a50efe3ec441a8c5f22e6308a62fc2b918433ea41498bf58486337a04cc38b0b860e4c04d90a3033206541398007001201740318099182e30042a08c1d184a18844528fb122e6459c6024bc990aa3fec617850d09061a4624a9000813733242058411071616fc2d88199032a170c2dc8197204e026c5e48c210d222fd416881dd03da2f8451d805297eb16e42e185b10b7e2f241e683cf22b62f82348c199032a409204dc09903320654813838b0b860e4c851840b0822000404d8c6b197a1a441da88511f6231048b98c868d2332f41e683cf22b62fd204dc09900c606640ca90270716170c1c990a3081610448b9869118e2188404d8c8f0a82312204dc38b071e0e4c2e190a322e6084c0318c5f013531c6003800900021acc7dd917098bf1504629409b8c4202640cc83890b7200043ae8c7118820794406809b1fb218b40d446918012317c6278c770a8207943488cc2a2e717bc12c8656a2e30ed41e6915322b706640cb8a3b00a90e2e2f383a50716456c617850d19c22a7426784852006001c0048ce519aa18842e4516f899e0e0a8aec4c90705456e617838b22b606640c9915d19920084063515d87020e3c167847d0b7e16c426b8199032a30246708c7b099e0b048ae515b83320654139902722b50e2e1d28c2f08fa16fc0ca85b9032e07442f4838b1496131c07c515b8b720e24617847d0b7e131c1c78195032e456a1c5cc2f0b7216c423e86770a8e0e2c23e85bf0b7206640ca8273098e0e241c78197204e456e15880faa0430a6c519c741199d0e2e0c98a3307163326604805d185928ce0cc8193032a302463d8c9700ba30b4065824319920502052c2fb028102660cc81930146029404c8a32984b301c02e8c24985f4084617916f172e01748b6915aa2df4084617806300be2ff48b6c1990326097c22680caa2bb29040358aaaa2b730d429e8c1e967317645d94a3b8b7e06642e1819707ca456c02d409b9672026c51d469d891e1a7436b5021a04230bc6168ccb00c614f46295021985e097c8ae4cefa04206a2674c1e305a12e5e1c7838907260e045cb853d1801329e0cc8195011931960008c3098af06640ca808e9863226c1484c2f994e16c40c981950b8611448b88ce918620e9c02e8063181a315c56f8cf302820bec64e8c2f18fe45b48b74c2f85f606640ca902718ca170c1c983810a1a17bc12c865b0cae33ac3b1912b2146188439181d1120630bc67751718332064c0ca85c307260e04286806100ce019460f8bfd186a2b7c81383a7188a30840a0862505f630948b78c230bde096432d86570ec644ac851872303a2240c6178c3ea2df00245f94ca78332064c0ca8009194e097c11380c505f600840478cc700c2) (q (ReplayFast.packedGroup 6 0x6541c485b9072a04941b782d505c60b6c5798b1b15d21eb458c8467039603bc16486b50d962c5c2be8769123a22745a883478d361d82164c1930242066451b831f0b7e0e3c22f8703168e2d4458e85f30cfe1d44486866109c1072e2df85b1071e0e04364870322b62d1a092c1cf0242064c4c08125060206541a3834506860d245728af301de072c3238b1908c22c743288581071e0e041644581a03e1dbc68486270c6240ec6198cf288c30e242dc875d0ec214443894347839e04841ca8199032628dc1808189032a0e242dc834704d609d45728b190a2619243238b0d162603bc89284650b021d743b58b5111290d1e0e78121072a06640c98a37063e297418085bf031217041ba891108c20ecc586834715d2181458d878d0cfe1a6c5a8860b8ea22c72302c1cf0242064c1a38ae914ba066451b8189072a0c7c1ba846106f20ecc5868513163205cc2e0888b122225fc092901f071216e430287610cfe1a9458a855702ad0d1e0c481cf02420e5418f837508c229741a3811282af044c0ab84a7004e2b5a302c1cf063e04841808193032a2d4458e843f0ea21a0c319867f15d21df453c45138b860e4c30890a2876700cc089439583261e1c3c28b190f5a2c6a1a3c193039e04840cc8a37130229741c485c30b720e4c0198b0d068e1e1c3c18b190c062c721a3c1cf032604844bf901f14ba066451b8125004e002c42c8033161a009414a8981063e0c042df8189032a170c2dc837902e6055c5628305162a0ecc1dd8cc307de182c30285d7153a19ec2634305832a065c8aa41cf832a0e242dc8197060a2b4c3b081cf0d361a6407d431d806209c430e41cf8b720e240ca830515a61d743b0867303262a341a3896714ba170c1c98ad10a26428c567870d072a0c7418d82fd153e2a9c35185d7039e2a6c2fb8ca2839f0e3c1c981af0426073c1134395832a0664515827509ee0b8c3c2867f03262a340c485c10da223dc1ca86ef0bee2a6c3a2809d013e2a8c3288ac88e8b064c0ca8a8d12ce04041238aad15461c4e1c783930c9a072c43882128e1b06541828ad30b720e24891875c8dd719cc39e4513832a16e41c4875d0ec219cc4b3873d0a2316c41c081d122b50c160c98195151a0d1c0cc8a2b14ba1cfc190830515a20b8c27b85110e72144c2f986eb04d609d45518647159d1bae39f873905c61e0c0ca81991456064c54681890b821b444688395192240bc56786450c8e2b24551809f048d144e17184f70a221e0c0ca8199145606242e1839321462b3c13a84670b8240bc488873f0602144c3a786e51a0a155633b873a8a2706541c985c321462b3c2fa8ac1033228ac23384f70f06064c54681890c622b1428981710b4d144e2df81950b86155456583bb07c914463c18195033228ac0c98a8d060216c40c485c307260e0468485110ebe03bc2c285130be6428c567827516ed144e0c98195151a16143c18199145606242898acf04ea119c2e0870911ee1d2c37745138326065454685850f06066451581890ed6246448e891f21261704377826b0e962a8c44e864908b62b22288c783032a066451583010326062435a85110be61bb447588f7210e1704135827515462b3c323876701dd144635a83011a121e0c0ca8199145606242e18393214633f456782750bee18cc2e08a9b153e23dc37582dd0cfe1df4553430586421e0c39f8193032a2a341a381991456297418085bf071e06242e18393060a1ce4077851121461c0c3828acf0d6a19fc13a8767122e247c86c85c10ea20b6c2aa8aa70d3e2b2a288c301032a06645158193151a14445fd803300622b043098a9a8a2306640cb85110a26184c02945138332065c02a4511803a05b4622437780b600c45fd43058e7e16fc2d8838f07020c143af87010ce61cea182c193032a2a3452e86c902022ab2180c5b1032a0e0438383770ebe0c0436486c7060a144452e851302422b340838aac8a27064c5798105162d14460c98b03173a041c5b343058e0e16e41c4875d0326065c18283710a22048c636451183260654540837382022aa2182c193032a0dca180c3770b720e24383875d03260654180830506e704bc094871315250c1638385b107021d7c35a8199032a1d0c182851106e6048c514846708b62ae43228ab28a230dc427b82e30b720e24383875d0e161e0c2898511033206240ca85c307261c3444e85f311ea428c37587450e12198c0918a2904ea2ae2331c199032628b413a8b04860b16e41c487070eba1c2c1b885b107021d7c35a866306091d0e0c98195160e048c55d470b832606546694663833206541b9812306a228a455084670c8e2ae21b9c199032628b4233845b160a191457e4371832606540cb8a5302462962182c37106de0dcc2898511032606240ca85c3072613dc386889d0be623d446790a30dd61d043318b0502462ae2180c7070b620e041bb875f0d6a16e41c4875d0332064c0c485c30726065c38590a314ae0c045818a47174629ac5d08b9f0f060cb417184f704ea119c3a1816f0b810c060cc819303120c041828a5d02422c6c58e8a3711e62c6252bc199031206540cb8ab715a62b445158a57159e0c0418288f38f060b8c27b827508ce17043a1c8f711a21bac3a086628e171c1c2d8838106ee1d7c35a85b907121d740c981950be61c2c18083050e86) (ReplayFast.packedGroup 6 0x29e206bc18d032605344b98125032a072c06b81270ae615dc58082c901dd06360c9814d12e606541c485c30b720e4c3c387810f062c140778b09214614443b040d7832605340ca8a8112e604941b885bf071e13c427584f515fe2c0457c82c901de055c33180f101ae1c0c38290f90d961a645738aeb0e160c9c16d834f0319035e0ab866303262c140e58199145a17cc3098ad90062035c1f988cf094903c60c98199145a065454085c30b7201a403a80f115f5055e2e1839302ad072e0c98199145a170c1c9846708ca2c1457c81578c1a428a093c125032606540a68a810aa6066451683710312170c1c9889d0ff6169c487881d206242348678127160a428c3d6860d15b22be416f83b2824f04940c98195029a2a040938553033228b41b883010b7e0e3c1c485c30b72197413a81570cfe1d8438287010e1617cc2f4843f0c6218cc57d8a7903962bfc0f88ae705b6210c1d9806901e22be20f8c193032a2a0419681f100d229820f8c3890b8616e41c98241087217740d783bb0c31072e0c98199145a0654540838907261a1c4258ae700d209040d081af15b200c416f81f082af064c0cc8a2d032a2a044b8901f071216e48ac8b090ec21a6434d8aff15ce0b6c19283b302ad05360cc8195024a048c51481cb1572119c13a8193029a03bc3c0816f0af20dc418085bf071e06241c485b90ed6246c48e8661094a17cc147875d0e16154444e84f70e860924382428f871216e489242498cfe245c86c891d031206542a88751113a0c9c2788aa50d3e2ad20e5c193032a0534077878102de066409281231452257c2bc83710602170c1c98197214617cc150876b0e161ce448c891d123e1544684909303961d0c3d6860d06ee2a5a0e5c199032a28a40c482e309ee1bbc44e874d08b61704559826b0c922a820a6c16f0332065409281231452257c2bc83010b7e0e3c0c981890b860e4c0a68ab92146191c320864505422a8455980cb051e1c2c135809d08b630ec62287830ede3f846218701187e1d0c37386e918a905360b78195024a048c4af8371029a072c0cc8195024628a4550809d08ce09d43c3895d025a15e41b8901f031213dc194889d0b4e20a446782b70492129406a85f70202071c01387a0865306544af85bf0332064c1c485c30b7215442a7850f157a2ad43b082a1051e192c0658c37186a17d425983e5156105360928199032a048c514895f0af20dc432686511566027c147814d03971d0c0e58372829b13dc0a6428f832a257c1c485b90aa2153c55e8ab5039f15fc3b0414d83320654514846704ea1e1c2df81890b8622742d388cf056e129406a85f30bea00941f68ab0824b064c0ca8125160605345cf81cf06aa0d440778647169d073e0ca8125156e064c58189d30b860e4c0a68b9f21460a84655832d0aba065c53581cf174213dc171828f0332291c1808189065203bc2c2876b123a247c44e85c108b609ac5cc8649169d0ca60cc8a4703262c0c0c486470c8a2d3c5cc826b0b06116c38442d591ca1bba150c3890b721d747f08760829b065c0928a6b039e2e8427b82e3051e274c0ca8ab70332291c0c98b03071e06241c485b9072609d423382d519561d743b0867306860a841928329029a2d745a287d10d4600940188b2f035e1e6c830821a8687064c0b78b02854305c423382750e120de40a783f302da0a8216ac171065a1574233827509ee0b8c0b78708839f0a3c09289d3032e29ac0ca8ab70332291c0c98b03060216fc1c78189071216e41a381cf05be0b5416d8b2f16ce2d743d681cb173e03bc233858506861d84380878d19561ad45c9855d09ea2e521a1c19714d6065455b81931606062433f869f0d362e6c655855709e23042147c12513a6064c5818301032a0e242e185b907261e1c3c0878317b62e7c0778cab214619047e241cf824a0d341a381cf032e29ac0ca8ab70332291c0c98b03060216fc1c78189071216e41c98379213e0dd41f987e9068643643888b9306de2cbc018861f17360a3c3b08705195617cc306855d087e07c45cf81a108ce18cc06b8b4500d209021b7c125069a0d1c0e78199148e0c043d6836f08ce2e7a1a6c9d303262c0c0ca8355069a03bc0e58b66868f06540928ab703262c0c1c485b9064a0cb45ae834719550dbe0cb8a6b032a2adc0cc8a4703262c0c2df818906f2427c86c834317261e341478b9b0aae13c40b8870886871fa427a83b2851f19fc34c8cab0aba1d420e7c199148e09c413a8b2f0f5a2e7a092c3010332064c0c4819514ba073c090831f130228dc092859d0b4a168427884eb09ea13dc58a8b17161a2c6c14782c901de0d0c1b785c104e209d456e851316310dbe2df819305be0b6c56e8ae90d3e1e321a1c5bf071e064c48f89110ed21ad4380867f0d32182a164c5bf0b620e3c1c086c70e06456c380428f832626040ca834306922bcc0e580ee824b064c0e78121033228dc4c0831f14ba06240ca812515ba00c413882df059203bc1b78b190f0e119c18e834315e6072c58d85f70fa20b7c1388031032606541c4839300d201cc53c811304821f9c0d0881b051d0c7616f831c86df06640c98a37031219143238b1301962b9422d8665068a2f5c3d242c994ba0b7c0cc8193024228dc18f81890f020d2418e41258326073c0908199146e260452e83010312))))) (q (q (q (ReplayFast.packedGroup 6 0x236446a88db10ae20c447e880b189618ec31a81ac8c3f19043b785a70a5214341d485851c0e383c30c861f1bfa179417d83130c4e127c61f83990dee0ae48ae83708c4f169c294861f05f6143431346419c1e37f4320849f1c51198e11286619a0e0c62320c6410a1a10342088c4b1c5238b4713885505361d0441c8b8e8c8338a471690211c4d189e3138bdf053630fa313c6190b9a172c2f285a70a1a14a4241861f11060bec189883505260e6415986f70db1169e2e685a70819187e2e68a450449187683a82eb058d186611d90988c2f10ec121865a8c2b0c1c28c83828c1710a42e246078a8e00c2302c29b0c070c1c28c8bde8b8314ec68685a788522d2a2d2c8832281168604c85130b3f1434208840c8b0b08d412782228b03158c455457fa182120a2bbc015225915560cf8c8c8aa70e748a34551833e225a2a6c3a114290c761ce8ad68323064418e454b833e430a136c19b1fad03c60788b48831f063c1364521833e3ffa289c01b0ffd14461d18c5e8a1f0e8c88944f787464442278c39d158513ae0cd8a6e894b00c448344618022232222fc5db1a1d10fe1259042824b17a409240ef8bd203ba1f9c55d22b10fbe0108792842f177c2629096842b085c1c6821487670f745634395a12243c21bcc5e9174d0dde2ee905886e719dc81c43718cee3faa1b7c4770c0d0db612c90b2869f17bc5c8434d832e21321a3c36918d50d0e1b49148865340cc82443278a0e1e32190c2f71f790c061d1912685c711ec7e642dd86ba44aa16ac56d1f9d0b262f183c6855715c429042a1802a0f3c1db428f867e15a43ae41b78bc20aac0db426b8a9a16a42a542498ac61d6a0f8c5cb08420f1c0e7c46b0815072e1c485b90e521d720c6c75f031319c4820417385361e8c240415790321a320a6c5f10bad04c62f38a4a8253113481d4127841a06e2092c5d90de21852077c5d90de2185a06bd0a1080500c60c98195028a00c462940d38c42457a018c5bf071e06640c98189032a0e242dc819706020494069812f0252293c5128031151e1e1c13a846701ae049c077828f06921d743b58a93122e246c84385510642436433087f90ea2129427b867f0be61c14548412781ae065409280d3025e06640c98129144a00c454784670f0e254c0c483890b72049c0a6813109c2233c0c6889c82630494069812f0252049c06b81950332064c5128031151e119c3c38131060216fc1c78189071216e42f981570d6a1dbc3ae8d091526154419086330ff6203c53c90d921261d4433f8705152217dc16e8a770efa29f20abc5f3029a049c0ca819312a6065c52785bf0b620e3c1c485b907021d7c3818a9105c617d4541815702e606362a8854f1526073c5444173824e06540cc8193144a119c3c38197149e06245e8880e82af06540cc8193144a119c3c38197149e254480f85bf03120e242e185b9004a009c1f7901d023e1d845498551064217243fd862721b21d4a0a6c1950332064c512864d0c9629ec0658a87014230b2093c1950326254c0cb8a4f09d613dc54582c91521035e0ca812501a604a409781930aea2a1c2bb80ef12a60e242dc864b01ae0c8418d8a9314fa1d84078c6a30d25035e0698125025e04a40c981950aee03bc2ba8a870ca229ec1a28197149e254c2b98a8b05922a44171859d033228940188a8f08ce09d43c385bf0312170c81783790be617d43f48a8307da00940894031824a034c094812f0326065401885770aea03bc3228a8680630494069812f025203c406b8193032a254c2e1839321460a8454983210aa21e0c0cc8a25032e293c18085bf071e062444e85a7121e433c3a8867f00622a0c019812715221eb4380805b0aaa2fea093c193032e065452782e3022500c60788193032a06645128197149e055c2898a9114ee0b8c018811281e3064c0cb8195149e13d427b8a8302ae2a4206bc0d3032604940978129032a254c2e1839321460a8454983210f0606645128197149e0c040c4859f08b611945438a830c8a19240ab80ef14f62a441a4826b05c62dda069c125060206640c98189032a0e242e185b907260dc40a68973150228b40c680d70e860b8c069859f08ce116c2328b0515fa2be432286490c0603bc571870b06a609ac1968b7681a704941b880d70e8613dc171818d032606540a68a810aa60664516818901a603bc2bb85a7219e03c41d981cb15f200c42898ad881e304941b880d70e8613dc0c48193032a05345408553031a034c0778577113a233c487891d033228b418083890b722c14270828f0ed61d943ae836d0dca1d4438540d3831a04941b880d70e8613dc0c98195029a2a042a9818902e6169c86782b7113a23d41718199145a25cc2e1839303e22bf409390a30c8e17cc1508ae30dde1c2c13580a10d020ecc0698aff01e22be2093c193029a0634092837101ae1d0c27b81951502154c0c481730b4e433c1718199145a16fc2e1812683e30634092837101ae1d0c27b8193032a05345408553031205cc2d390cf05c6066451685bf0b861914093c12707662be40e5802507d9072e867811282e704940c9814d0aea2bf43288226824f17cc0a68193160a04941b880d70e8613dc17181951502154c0cc8a2d12e60c042f382a109c21c2c46788c7065a05cc86c82d5087e1a0434186310c662bfc5738afb03e2) (ReplayFast.packedGroup 6 0x2a4661c8c4a951f0b0c0ed4a8d82aa0c5c8bc4a8ba0462a262e5825703920fbc84482e0950f202c541c83518490fe624f829b07f12a0624f851294fb0bec8b44173893e05ca53dc3cf03da0b4253cc5c9114e1acc42b88311fb2326c31e85f917d929de3b1836c921f243c31e4a6fa10604ac0874a6b8faa296448e4a61838e3f8c3744a5d8976295a136c3070c4209b252cc8351205295e1ef83c48bff22bc2ff8c9a94a7127c2bfc51700ce15fa39dc7890e75293e2e5876f222e026a523c25f0445291630c8398946f404c1504a33a076102c2868411201d28b612f8fc08bff18d42ff4a2b8e521b62514c5a90b66136250ac58f2075274e1cc90a50b7e13624b9c15901f125c631190ca92bf16d42b38cfe92bb40ec20585870ac2151a47dc08d11f6024a4a9c2b1067203e24a8c2ef21ad245e0a5813691e70ce419b88f3070e0ce419b80eb01191bbe20585890a8d189e28a8a328b430cdc1978224860b0c142d08627092a1bbc6fe8e291c42389c00d819b0b9a12442868623082a245c5e385af1be5245e61682951c5a1d044888229122d247e23a842e923b1d0439049179a0e1614112832f07320bbc07c8159063124460d6863f121f20c440246ef8b9a1254248850d052a0e7429d8dfd003638a4716819b1c4e1a0c3a086b31fba3f643f181ad07221c82313c3050b4237f471486ef185a0a5438986830c4d235615c87ac8b4323dc2d047ad9f4e227c41682290e9f3ec459f82228d3f3f24374462f849e0e62316c5cd0b961fe22d0c3050b4237f43a7869f052a0fe471345a1860a37f42d08e2287f3006c1fc862f0c5916860cd82950b4238a4713801b0f5a18b2231cff509010d466158c4a860b0d441828462912b059c0494305860a12542e68c7d11ee123c24880fd112a13fc2c385c50752179446a84de921b059411d808c920f188c20a870091ef38a424f8e2291eb10bc67f48f3812611d404648eb86ae0e62305c4230c15235e0ed88f903ad1f46372855088c71f441a8846311ae1bbe3778dfc91af173424784ab0926215444a852f0ea21712231c855112a235c255848711ca23ac0ac8147028603dc1ad846291d70ea42f286ef006e0e742e58e011bde37fc03386230f5600543c98d2691cb40ec7f88fec91af0ea42f28855112a173463e80fd092213fc2c384df0b8a23562e587510cd215243b78fac91a3172c13181db06c6196a464c39905862322467c76f0e6923260ff81d8918f16340c0489d803e2ea244bc365030d2256258816701fd21560cb819501ed213613d80ea90970a4c421c1dd05660752414c4d30b8920960d58c8b100d20763348471083d206e2b18754901f096486447ff8ec61b623e8ce231bfa38a43778e270fa2383a2cfc59f09051fee46b868c8ff31dbc36c47e98a2e100a3d2c7a503551f662e685cb0dba1b6427c87d88fcf17342e586dd0db213fc3ecc59109b11f4600d829b0f5a312c42c880b106a06b41c887d48f5b1044206850d0906333c43c8637191105ce14d801b090205cc43c8fd91f7606b431b8c4a8f4b07745dd8fa68f47170426347a185ea1c123cdc76f0b4d1e4e12c90b48f1b0e740cd877f00361d4a3c3c19b0efe202c0f188ad0e8a199a34dc19d0d351e1612181548f0714a4206474382b21704263850501ed17062af856708190d462e0874306a11da60f283d48e8712542e68e29093e1d0c71143519bfa0d44377475380ce002a3a7ce2f0d9238ea1eac2c1038e2e0441b43518b820d4424a85cd1c52127c1ea8e228aa714bc26f43519bfa17041a88e2b0ea613242e685530e9e124a3a9c4cf1c450d4e14d8b8c86a3381c1a88e2b1c520d4c61685530e9e103481d8bc90d051d3e61687510a4614bc3a745538b9a0f56248848f0a5e1d4a1a9c7510036066c1ce8fdd0b921dfc28987f710ae10441db840d08ba148c2978c2d0b8a138c3d3819b0582221c2a981c7106e0d4c0f181df07a90d4671583511c451d9e0f18fb117690d46714801b0582120443d887921063ec446f8fbb14e2043444381c7106e312c1db835109ea078c0ef845d07ab091c1ea884110491d96286840c8ea7137c27f80fc8ea3110c211840a8e871d0c247474f895617123a6c1e3115a07143a2c22919011d0e07e849109fe161c26f47138a7634345e4903a8e233f6441587d48e1b411c240470b86e6186489d83708d3f38cc3648e448c8319047d345c18b8237f40cd801b0dde1c2c71484951c0e17347078e230d3e123a385c495073a127c7198e450c4610543808c7d1bf51c0628b80671f8d1bbe71086c91c4d0fde1fb84828dd30a6c65746cb8ec61c8a364c623082a144a352c29b0572155234fc0fd09920ae414d81110fb118b61dc885910aa202c41c862d03590fe600d819b073a3f743bf85131072202c346863703590fd61fa83f90afd18be00d862f0c5606b45c78839100d199633286250c4238c2332ce370c46391a30fc5150c4a02622e0c61f0b9a19942e08e228ccb187c7148dfd0d06383c14d86650c4d1a0e71686211c4d19962e684950cca1a7c81d840b19f2108c711852f0d051a7e2218e23091e124407f84d319e9189e00d8e2d1c4e1d04313469b8efe0ae434cc7a70f9e1a4e5fa8fa88d071714269848e8ccb065c0ca80fa8c830acc36e463b89920acc37186dc8b831dbc2e046278d1a)) (q (ReplayFast.packedGroup 6 0x31ec8818db8a05f40bc6b550a19df617ac7bd4c8d9d8e21fe66d91031ba906760ce8c8c822721fc089509f89f21b72130c2c504c2076a4f5c51513d51c263f087a70e11402e441871a93d7402c5ad471b899e121438d871513d60a4a84cc2af170635ba5d0c85911062e82848c0670a2e152a846c11d006e20d47ff8e2d1e4e410c17085f105f62eac7c44b05873a006458248bd84be113445e872296f317ac5bc50898ce21bc435450879d92338483fd1031bad2476310891c916b3f243f18291116a1c82830c70d1c550536338814ca087095c8649042a0b307241f7907511f141267df8ec8a08f0af48b7504385c2072481cc357063140c63d387f6a05f080c1f750218a323daa80fc6252037331c1ca8e20a02f3a4c2bf8f68a02745a47034ff99d26018c7154ff58a8e10327f6cfb11fb21fda1eac4cf07a93f8e00c8fe2825b04b480e4feb899e1da27f1c05f15f30e7457c4fdb861608927ebc28501d53f5680d84809f9b08a43d8c7b104492ba61ce8ae8903f0a540ee881e8d271a4c7ef412d899e1f7c801812c9f8f0c1c5aa4463899e127c2318a749f8b133c15e819f1146152c3ee8fc9021e04bc5d54fbf857a133c30a4fbd94e21f7c5814bcd91da2f3259ec39d16793c1e20b8dbc9dab019c0318e2e8fdb0ae43f64915873a245274bc16d0271328e24f819f194537ee28b8abf0fd1340676a8d01220637a25aac19f16a936b60cf839d09e2228c2a58bdb8fde3f245ed4da79b4e18946d64bd99d2e01946fd4a8385362a0c58d4605893e18125ebc49f0131181e1c085b907120c643034abd8a2e3c1a556cbd90351243e48781a8923708a41218b088fef07945564719906a1ba2096c12d14e1028e031816d1dda228a036c4cf0576066c7f7877f0b923f742aa87ab0fc21e9c80187f7053229c444384850d8a15e4051871900d91dae28c83070e1b018c0b68bd7114509a614a8abc82e3221c267870c82df133c5388887058228d4362816f02da05c40e3876b04d2246c413824695d30064574470994e2221c051800a8937126c24b87089ddb1f740874e37860e3eaa719c49f107938062678463175530f68198c3c9bff19c46f7c6f10d5d34a60ee82430385349e11c86ac8f170abc35681bb045218fc39f86b104de19c4309878a960f00645834d0f8de21b5a34cc19d0d31342620a87e89a0b146c2014cfd8de206f467cc6af051f0a3c3554cf3873230bc188821e987b43a45e981f7187a07640dd827706be45441cc4b7996f207e40dd8d29037133be8a8804499af067c7fc8cd699c7440c11c8ca6959f2b3c1494cd7857215545c281c699a71ac435482f11fc92b060ce8ac0916b1cfc45a4ccf852a090c67181ba916b0a5435845fd916a17f2657c2b90f9532ae226825f1faa03225cecb9d0bc217747bc4ca3873a15fa53cc39d083a08bc53c4c9185f60a4a583c39d160d323680e8b0292170ae44854c8b84721ec468a4c898992043a5aac2b916a931b600a83cf063931ae1598b54984b006c6124c5f90661ba2477cf230bb23c7a445c22900e6088c12180a88ffb23bc3fe888a98ab3ddc2ec8f7e98870ab41374ad995b20a4a1fbc00110ae400c1fb83b8984b066c6124c3f8a821032464c24b119130ee14a814b08fe03ec088810a97470ae477b4abb97462aea61cc05f1b2d232612a88c8986f20540e34c35873a107402e901498570cfc39b4c25873a1eaa610c0d9011d30460318e0e97f70e7480a45af8a2e16ba5edc139020e0a4a5ebc7f102712f4611c8d1505721ec611182fb0f6120f626782bd107a20da5e4c16d175d2eee37284cf0aa11e6e28685190f363bf25d7d07f09052e9e42b90030b3f167c1dc4afb873a018c57d454d899e15325d1c85720062e862cf8c4a9093212421e412d825a12125cfcf670bb23d8a5cecec30bb23b1a5cdc2fb17552e6677c8b958bb23bd25c9c39105252e4611788a8971f41d489486e0910b188c4424b67a0de060a5b2c0670a2e188c7df47e980ce1fa2442c41511092d762e6888896a30d0c463873c969b07945a64b4f85062eba5a3c313044d2d162e68b4a8d2f1a5c316466d8136293c336866e967f0bec7fe4b2f8b56061a58eca971fc60a4a444c8c720960d0c39e43d787ae2222442c0670a2e221458dc49f19492c660318da8962f165c0c14b158f82020a589c76f0e792c362128b4a961307946778c40960f107480b4b0580be002a39dc5e10b9a150465d8317081a08dc39d4b0385722c0640a883318412bfe14190a295fb09645e94afb833e2be680a800b0822220c5b2840c95e73f6c1484aeb8ede09644584ae980be40720ebc259101e088c0eb8ae784fe0902572c6e91fc62a5a571cfe31f4d2b763e480aa95b304e456bc7f310652b4e419829095a314ec81d4acf856643c2566c21903692b2e08881088d331a643bf4abb85362aea3d6c29b0f59235614d88d49593150481d4ac785722b160f18ac397b206aa560c0630f552af639f8910957720244198c24957318843d547b38c421eca546c54115192ade3b78318956b172c559c44d22d2097c81d87310cb52ac60f28809102a2ab60d4874518812aa61218886954f44a418c4aa599e23bb254bc1e5152d2a0e43c88831fb22a0a551cb5714e12a8606c808c953f08244904a9b8ede195254bc2b9038d2a4e37b9075058d) (q (ReplayFast.packedGroup 6 0x19dc138851703b2080c37885d900ce17a40cf839d122a42442bf88330992125436e8bc11bdd080e0778d6883b3067c1ce890681df1bc42f4847d0406007c40881d901de0de415982c504fa21fc1b8875713a51dc630182710ee2006c00a87fe946b2fac5bc8d3e8fff1ffc4428ec7065235aa3ffcec5065235a23b8c271033e0e74483819f073a294c7bf4603800609c43b8801b002a1ffc51a82b91d66180c6a14a358bb219dc51a84150c4634246fd8869092a3f2456a8dee946b17647628a6f1ad121fe2ec90892196125414a8be28fff1dc400d827110fe1ffc77c890b910a3bda43fc5f30bba2e744428ec48fff0ae400a801b003209c443f8885163621ec4418fb1106a3e9c149829505f6089c12181c303ba06ec7624771800609c41ce87ff0de2176433b85e9033e42442bf84c9092a425436e8def0ee20b9416348bd845224423ffc2710f97067c1ce8a530c83019c1ce8ef90c770ae45aa82fb072e067c1ce80670f9518160fc83ee8c070abc10682d687f341342d98168800709c431d860307f2005486c85170c4a000a1fcc6030a2e019c2f485f3073a328c5ce87ff0ce20fe424a8def0c0a0abc76546058c4a1902301c5170c0a005445e85d911b6189430184950c81236e2ec90991d9522f62f988d5173a22f246ac8851636220c41a8ba305260c1c7c148bd802a006443fcec7105f37546b5820d0fc91816033819f073a181452983b08c83176418390f88c7717a413880670a2e006c31d8a830ffe1bc433885d9033e0e7441784951bde0a54848901d099220cc320482f8bb2180c241908d11051ffe0cf839d1f0e0c1c6d68d6b0406007c63581d88c77006c033839d15060ec4302c5d90ce2145c03383f9092a37bc14a849b1dfa0c1c31290f88937067c48543f9833e15fa1d8cf871f8e3be2138c3b104e217cc24d85dd173e3d941fc8ebe89370ec41388cc70bd2126c75f859f1de241ac0068b788b3f0ae40cf90c322562ba417d88151066089c6678fa68937006c1d88271198e19dc2f4819f073a41ac006849b06f2098471080630a421e44451888310b2236c7ec8fc90b3e3d9c30284951bde0a543d246058de217a4663906b001a0de41308e21003619dc0cf83b709023d941e684c9186a049430d86dd1b9a0a1c1628a448b3f127c14d868b090218ec7d3426187de095c13090648937006c1d88271033e0e7477882b90936388403180a3114613247e486e91ece13c6378837089370ec4138801b198e11f41ca8f670de217a433b876f06e2097c8b4865b0db228a40ba82230626421430d439591aa3bc214bc88310b2167a138c3a50bd22a7430285dd052e09c424f882e84e30a5c302876f0bd217cc5ce801b19b617741ca82590ffe203c111865504e219ac28685a704810a5e30285dd0ede19dc14b849f033e1c7c55a8dfd00c605b47f18db30c32169c2868529175e1d8460d42978be6067c1ce8b9d1df2006c15c8ab51c52028c264837115260dca138c39d093e38a4031801b033e1e6481e901d10121484441816d19ba33641d2848509e2133417d830305fa089c1128243045202a40578fb717da116c1388297093520be1d2871f18c62a246fe8afb002a003c00f8d3e8fff336c5448afb1c511c7e00d8aba8c0b0e9489b43b18c0a0ec42ee85d91f3617642ee8f871d96127c00d829b15f62a1c7168883089a321424143b18c0a0ec47b5461d841a42aa1d8c3a503a217a47c3849f0762433c77e43b1833e0ec417d8fe322d208946ec8e2d04722bec00d8eca87630ae467285e922560a4c6ec88330ea2215c80184830a1a103481d8411085211241d883b9189617141e680151d961bd430d820d1add181638f85dd0bb218142ec85dd0bd217cc2e683070a3222f48939117228228d415c849f09920a4c62a882f0c4223f439187630dc2187436b471f90fe2b3c82e46038de219c418385190bd24504301887d11060a5447e883521960a4c39f82b30ffe1c7a567c671023a11f413583070a3217a466390e9159e125487c85d7072a41dc80f912382da2602567c30722822f244418e21106a2b3a874c6f10ce20c1c2f48ef10572185414984c910661b7436b90030ef24504163849505ca37ba82ec3071ece181424f91410c06220c14a8835052642ac15c81f91de121fe1d28189060e14642f4847d10fe22f419481f920ba448c24f88f721d235aa891c603052a42aa45ec3a5224521fe1838519117a449c8a0849f1df221fc895c39d0032017c5aa512790fa220c47e883505260ae45d1891d1df122f6183851908fa0e7488b82b9052620cc417900311fa450424f8ec700362d540318f7f11ee188445e4f9b9f3a3b441fc8f9a8c0b3afc3028f66a2470c1c28c811d033e410c278849f0c0a2f246fe51179d66181477c511380c644460b682b915b12f26183851900c62f2287cc6711bde422414a873f14b30a4452c8720a1e30e9453644f19c52018c0b681390fde13c44f78d6aa1d300540318daca1b33b2c1948d6ea19f0e94867801521af003c00f8d6ea19f04748218afb1c59432e3389164a187338c6e64b7d8f4e2df2860c475100142d6811825705c20fbc11183130402417a803c01b200d42ce15786b09507006c5414b83873a17241fb87aa8007000c0008099075e30ca537c2af1705273e537887a8d87273c36150a59d66) (ReplayFast.packedGroup 6 0x14844368b650f2a3ec47bb8a971ded0e560ce8ef084fb09f4099839d072a1a5c17d82e1033e16bc713439584c2388213ec13304fa0e542cf839d0d2e0bec033819f044e090c2d78ef70c83067c657459f9d7e3bc42f0859e872b04cc1ca8641073a1a5c17d8067033e089411485af169a3bda34bc51700ce067c848879917b6228a320cef10c770ae452243958266000c1ce8f631dea019c31d427d8266067c1ce827d072a127c320857f1c4119061ce80030266127c320819f0afe3afc77882b90b3e173c7da8d63166e1f5c1504641833e15fc7b143959ece3be4714806714fa2d5213ec13304fa1f2c1ca427d826619047b34133873a1a5c099827c8d2f09f42f7869704fa0e7451a8a53074a41644438dfd10e238b2529c69704fa000c82c8e2b1c4a38cc7144a358d2e09f41d28003023a076451a90591c56389c0078259003e089c1118d2b05f608a41e781ed167a32f431482d0946b33447128f791512419c82148f7879e07b48794265804209942268b6701991a5e13e82610d2e23dc031805f1bfa36544e7c239217923de1ce827d0d2e23dc099cafb04b2089c17d813291ef09841d2819f08fa37f457c88f70bc2053234bc27d04c217c4001811d0d2e018c02f8d9504b2203c3a88585044e428c32a9129156d1a5e13e85f1033e0e743c888a31fb23f2412c822704460bec114829310862fb2130c5f10042095c8118a8f04c109f634b827d033e0e7477d84cf057a028c7038907a2d2113417d903b0a1a411a34bc27d00060e74349869691ab07945564697873a0ae40ce87b100c6017c7158dd7120e08e4764427d8d2e09f446a8eb30bc23be424f800315f628d246ac2b904fa17342e58697073a06743d8806300be1cd455a8dfd047236523abcec30472374239ac7b1023a1a8c18386150f2e1324121822721922e3c18c46a39d9608e46ec427d8d2e09f41d290a500be1a8c6858efc8d470e7428c830708c636b47038fb51a8509f61d28d0b05721a5c1d2839d033a017c3518307052620cc80191410312127c13e46a39d9633948818dd88267067c03188a31f921f7424a816d02651a5e5298c7b00063bd44e788d50b9a067c1ce81d91df22ad4703806315f61e4424a8fd90ede1a5c17d8225044e1cdc114825d049e1a8c3ab88af073215646a146978ede067c03188a31f92173438682930a1a0acc34b873494a7000c1ce82b9120e06740318e25148b2a5c0f28813155a3f245c949cf91aa000c1ce89cf1dfa118c51ace0713a7172c12f844d0446195c20582831711273e001839d0572067434c8063120e1a0a46ac8d50cee0e94820490785720e94483829305f60894113822904862ab458481e311bd241e15c882d0ee23ec454b88df9f6a359a46ac8d511b70e940c448d58006076477c8f871ef20ae41838b1c910f067c28c8307208e41821d8c0631c8909f613e83b08f271dbc1b6476b8bd61e4a302c02115150ca611482fb043d09c614a80ef822203f2001c271002a006c00c80ef00060ca430284cf057a185486c85d90bd6419c00687931469181626782bd0be618140b6810f210621ec240849f173a3232194cec9065235b2099c70d026630ec1484463833e1daa1d6c3a521a109c6077811d033e0e7413884cf057a028c30a8463075a42447b58e210e3f00842f590b4875b17ac1d28a9d0759118e26782bd073a067c05185eb0e3e42447b38e2108c60fbc0fc8ebe8c0b181424f84631c020bec1708d2b065237f238fc39d033e133c15e80a3074a3f1438f849f1c02273c240471f94da38a2302c5eb205e38a21d6d0431c5909c607785eb0006067c1ce82711f0a17641d6811d033e0e948338f8920861464183906084e3000c08e819f073a127c80b849f01de17ac001871f15f63b243028e2a81df000c07782710032006c00a847d09ba0b3443a84cf057a271c30a8fe111b521fe5d5882d1066420c7d888df200605ba43acdd71a4e3b22417d08310f612123ffcfb911591dc60f1882d10563ec47ec81c30e8a22b2138c00301de0e7413884cf057a185434982bd059a11f426e84cf138e3f8477e4693857a067c096881510661a4a138c0ef00063bec1388603833e0e741d6cf690ea621b45b28f8084e30e947f082b9073a3e243d98f80825f127c3748835174103be138849f00060b34077801b003211f426e811d0752180c26782bd1c0212045bd82fb10f6420c087812f02422dfc555855f098e14045b58225075a1c5c5b946039d92375c095c5dd19c503be138849f000604740cf839d01de180c26782bd1c02120405182fb10f6420c809812b14e1180e0cf901681df03bc00182710c0611f426e849f059a04741ce8771099e0af4700887505f61044206853517962bc4095c12b1f891dc6001819f19c23b242ee8fe320fd180e24f87cb08c61c7c7b44379910e2fd45d5427180060b342f9847d073a13747c28ef9099e0af44e38271173a3b1c1bc8019002a20ba1bccfc504fb017c6464271857a133c0cf839d003604b405188151c52071c7da81e31ad503be2f38003040603bc0ec82710bba11f433e817681df000c10188d501dd09c68248eca84073e147df8f8683b3127c38f40efa0ba3daa001c2710006180c3b881d90036005437885d90a2e080c20a86231a1203bc6fd88651a7e125445c878b06ed07663b886030006)))) (q (q (ReplayFast.packedGroup 6 0xfbc02e8dd50bc20abc0dd804701f90fbe24b8e290e6a37ca16bca8d1591067e15782d680db0e740ce806d0572000c1ce87b116021a641148ba711aa125424f8e4f1d8e080c1f7819f110e3b121f7c7b11bfa01746d985850f9631f411d8ec506220c5c153862118e501b615c8b0100da127c5d3406d85722c0480187df00da1ec411c83a9174e12541f784cf021a1214088850d01f2103447ccff10d3715bc21c43ef80da06845ce83a507de179c48343ef80da068400183a9074a2e742eb89070d360fbc8b6825f089a441432b903b081611cc295880087df0e9403681a1173a241c47c83ee920f3de40c48f7a91f306841ce81bf074a241c33888f91919241e0d0839d037e0e9484388f980ba126c14a90ab001e083401148c982b223ea443c6211d950fbe1f78e2480db06fc036419b83362e42442c5f111911d4e1cf87528a970e842a5487f8cf643da43ac3a5189921c61d2906a903f007c61e45118a2222323ecc5d921951e6e2ec90888eaf0e9c62647438bde43b2347c01d197d070e33a8b0a80af036400e8056831f188c5df406d831e01b401281c288bb0bec0a441c38006393c76182030046113412f91690bce40ec20586572192088c09f828304820224065419f8a822b2418b80bf0291063e03682b903c61dc414982fb044e089412182291622070a036c20300da3acc6a1801d1c0e000c72f8ef5074a067c1ce81d91df22e640e88efb099e0af40c784950bce05dc3478db900ba228c4f68fc908b901b603682b9074a000c0cf847d073a393c7618c631a7e3ed46fe85e70e861d5c24f84cf15f23b2402e8db30b0a1f2c0ac82fb06160c44149839910661bdc107811510ae03e407b83b705ca0f343ec861a8eaf37f40018e4f0572067c1ce8743093e2be4240805d110636cc41a8c910f951d0e76185e705720e940cf8b9d1d8e419c0c48ecb1d921c248058698825f05ac0a0406d825e080c0018757004601b426787431d1a33447bc8e250f3601746e8858502b21f2c185831107320a9c08a80f68f97056411386df0282097429b81868f370e740ce4743804604bc15c83a500060fbc2f3869b0f3601743a185d903a205dc6eb87510f962e8424a868e8f97338441a8a8705260a5417d86df18fa14dc29584bd0b891d0e1d48dd50e862e8424a87ca8e8711f454382950e861f2a3cdc003074a04bc34d819f073a2be424d8b55092a0a5417d822704ba093c40f81d119c21e6a40fccdb0f3703fc2ac815b07311a6e74881d11d250fbe71481d11c5501b61ce8003057204bc3ab818f092a0fbc0368e8d1c4a01746e8815918fa03e414a8041204a227a036c3ef0eae0e942f3879b00ba01b434d87cb0bb205dc347c5d902b231f407c868f008e012430d47cb82b231f407c85a10e370bbc158469b8572375434d81d11fc2220c6eb871b1bb101b61d28e9103a23f847498e951d1e1884036479b857238a434d81d11fc2220c7158e2d0e371c6c0364757874a00746b38d6b03a2241c6b64735959219cc54646a38a1a052234dc2b90fc220d434bc10d08bb09c47d343ef8572067c24d827113d9063e5d0900715221f8441a845d021a3e9c16d818e84fb04444974203874a003a0e4c021001e174c0e44113837a207c0dc400384fa000c08980150032080c1f785d30b9e003461e8ce31a310fbe1f7800f003e358c6b48d27110a35aa1f7cd19003e07dc170c25920b507260e483ef05c209841ab88f884fb080c00181130036006413e82391a2a088c17d824310ce3bc477b88850d2d09f600181130032067c6e685af1ba5080e00181130036067c75f85af1d89074e224903a80070e94089801500360064001811d08fa003c34d827d003a1cd40e984dd059a080c351879b05721ec43ab85cb0ba2421c267887f19e20bec5a8479b9df638cc34b47578226006c00c87571c663b2411c8dd68eaf1e6c43887568f3711f426e811d1d923b1c267906716ba33c2101c1d30226006400d80150d360e94007827d003a1cd43018519060e2f24823849f10ea080a0e9c1130032006c00a869b0bda074a34dc3a5001e43c400f8d3f1a322fac11c8d070446092c0e688fb036a059487a41d3874a044c0078015003600640008003075209f400e869b20d61cd40b681d30cfe127c2f287cb1b72345417d879b175d1f2e33b82b90f6208dc3b787cb043a1cf439b85290ec11f2e32d8793a26a19520e9c3a520d60ea434b82b90f621dbc3c988711b6608d43a890a3149e195421d824303a51e4e2f287578472375239acd951bfa2f4470346a39dea1d5c2cf469b874a044c00780190036005413e801d073a125c34d849f1792180a34dc69705721cd434c86030b9a19c43108d008d2f429475985e11df1180e77e86a30b3f0ae43d844979c0e1a0c34d427d9a8634fc5e88d188267090c3204113873a09f40898b3f0d2d044e13e81130266067c1ce8f69099e0af4051901a84fb044c099839d04fa019c7e2860284fb3bc43498f688227000c1ce827d0a42118c4368113092e2d941ca8f82892f04cc1ce827d08c63dac0018113072b17c412c87930ede195423682dfa18e428a089c19f073a09f403187951f62420c290886d110605b40998003072a1a5c2bf8b1b16ca0bf424b859f1eee3bdc15c849b02122cdc5ea82df0225167e13e839d033e000c0998063072a) (q (ReplayFast.packedGroup 6 0x17c6638c09074a09cc3b88a39147900b663d838f0726086c659838b0432334401681eb13122cc248acbeb122a204c7e481990326403463d8c9705720e3c0ca8fa7052a414a48ac545000e06640c9900d18f6325c15c838f07020b1c2df85b1166e33443b884df19c20de40e3883300522cc41d08915219a332a3b8c2b9227232bc3b88c628a8b0e941d38a3b0a8932be89c81d118c61ba466d4ca38332064c8b54c9184be05522a2c5b10b720e941d38544834f07940d34c8d8f6a1e42642c0631679320e604801718c531b61d08c6c98e7006c0d54c6d984e1212635c85520f603e251ec5bf071e170c1c983ed043228f2484cb311211319e0ca8197096a03e2525c5eb1495317600981e305a206aa5a8c7d500262d42626d06b0c0d312e85b8482988f0e8c8334c3d80be2cf2613c00b11052f262df85b9098e40025a8cb311065181e2d8860695b7106c55c4a5fa0321e6251ccbc9196500b60cc8197005228e40138a5e805306640cb802d0052288245bc6e5116d2a660c98195028528ee2d88193032a16e40a18141062e150a48ac39f198d0b46598880882472b6c1d283a90b8616e44008193032a048c48a803102860ea41c78389001e28ec1688a98922b048c1148411000e245400d839d0332065c18e8791079a3f64613805a806f00dc5a84b53806e2d4a59ec03716790f2601b83c8910f00dc4434b83806e2e0a384c0370e112c1601b8b04825b00dc0964ae9806e2ba230fc0370c3d30ee01b8c6c8b5f00dc2d74b07806e2c1a2a6c0370a992f5e01b8bd68f5f00dc3d740a3806e028a61ac037186929e601b8a78986f00dc7ff4c33806e3eda60dc037202928de01b8a368e0300dc380457f806e15fa3a9c0370ea5034e01b80d287eb00dc1fa4b1f806e2c7a3d5c0370f55026601b809897cf00dc7d94be5806e30ca3cac0370f291e4601b87908f3300dc3cc48a3806e228a3bfc0370efd2f8601b8fdc8d6700dc35948a7806e229a2e4c0370b91229601b88a4966300dc80e400b806e002a057c037015d2ae601b8fd0922b0ea42e185b91002318a3ffc3a513dd086e01b891482472b6c09184070752170c2dc88011572001c114821b18c600dc00a839d0ffd086e003839d04522f9c00d803704352ae65f58b310a8200dc00a8007073a335455c8ce496632cc463d470d806e1c32598c2590712170c1c98381044e2a3c398831895b70ea4467c5c30b7210ba091c037032606540188143043a0ea42e185b910020e74114812902462f9c5f08be50036018c10dcfb703970a5442a41238822064c0ca8143074a00c41c785c307260e0456d82d12146086c09185ef0caa07540e58b31119e0b2a598c38907020c6256dc38f07122a661588854919f19dc46742d187120e047f0831882470e4c1c782110b860ea42df83e7032606545e48c3718360b4456d8a991662048c6234c3798ce33a46414c1b83da07ac62e48a9806e22a25fdc2af10a90c7601b831c97c70e947da4bdb806e2fea5e5c5bf032a16e40cb885501f20abc2634bc9a2a633425e0c4bb098217125dfc11901f92ebe17a8ba784fe08625d1c5db0c352e86180870291e3140c4784b998bba42ac82f81bc97271c0c7f28503091d22ce41c88b29723076c00f821a895f1d6449484af0eb92e3e27f8505091d2dfe0fc90aa81db0a14076475b835e06c4358466f86fe1836306866e824f177409342d386761d6a14fcb590ebd0a2e169828b053d2dee5bd8e8920423d825bdcb791eea146c7454b798a2e145474a4b73803e0b1a5b5c33d010a2dac2da816896d702142ad4b67846608140dc4b5d8622089a5a8cb53186d12be2578a86969b0ba48264895994e1714305889491d70b944754b3d8742407258ec7bb10ae00fc13e83b69637176425b8a870cea123c6ff858714a6137a58bc0f701fa15ac0b44b118abe162c2e248e38572238a585c25103fa075257dc0631d2d18be12e862e95f32be428b85191ea92be67ae851b1ea12bc65788e591ca614547284af19da6146c28c8ecc95ab133c7644acf8be2137255ecf031dce10746dd4abb95763c3c731851b1dfd2aee55d85190a2a398255dcabd1cd52a0e2e08a82956f17b432b4a91952209aa549c21d151d0b8e205825f019a032c32c8223003a0224171482f899e20bc0874a918a8e15842054a8f8cb61964546c5e721452a2e2d984de8da3031458b80c885b30c6c16c45718ae205a216cc2d90da12a2633a848f0bbe241a543c67509211bfe28386fe816b023c23780b519fd0bae1b88d0b06e60bac2ed8704950713e44724a6f8abe13e42c385c4920f241c84b4a5391e21aba51ac061082e100a4f6c85d208a1fa24b8d0af084a05d481d4907879642bc24848cba12e0f1c27c90ea910f25c44654735828216340a34603884e0f1a24bc16d015101b615c8497191601b400a80191a3201b400d80190572000c1ce81bf074a3ed46e98da50d3218843018317044e1504564825d029211240c3449780da005400d80190572000c23e83a9074a36cc7278c631a7e16147da87cb02b20bec185831105260e644198115200603dc07c82a7092a170424184c70a1a16ac0c3814280db0e74036819c87df127c14b406d80da0ae400183a9073a06fc3d88b0104722e9c24a849f07de097c8b4844d2076102c7f485612182032a1f7c2030046) (ReplayFast.packedGroup 6 0x65a602c33118070c4c0cb4c018cea316a5fec3dd0f1d2fee19f90e297e30bdc88445998b32060a5f7c049209d2fae2b38be988e206625eec47503250246048833d011d035623380d4979b19e426a849297970cbc1ac8196979314545f24bc19f923fec3f1829109062e663438720925f06ac1db8295125d2e5e56481550a82443a592c43f032e0c443034b2388d60fb2589c40b07121032588c42707312bb62548509171e173484b48eb896623aa555c0150032344254ccc1517c10c6e283846b03310a2e18d828a951311b40cc4a859312425a541c39f0f5529be00d8b5a84eb0cc40a340d584ea0352532c4b5000d296e15c8a559f5229465ab810e83ff08d4125821e83f707ec0ff8196948319dc5894a3188d20f641e34a2f870a0bb458b4a2789f2135a512c51517cd001e003848e944711ac23b809a920f1d4429481988aef07ac2bb4007800e241a510c00719dd18be003862e9197001c4654989800e2f024b8c0071505239600388e491d7001c54448cf800e2c4244ac00714dd221600388ea90cf001c4b84855800e2e6241fc007179920a60038cf28e27001c442470b800e1c4a305c0070c151a46003870a897f001c25f423d800e08f2303c00722851716003914e8b87001c61745bf800e304a2dcc007215d144600385108b63001c89e455b800e4192287c00720bd13de003850e89d3001c88244db800e13da245c00722410e66003911a808b001c0224393800e2c8a187c007061d0e3e00384e882eb001c0ba4389800e33da1c0c007107d066600385c4832f001c1cc4195800e19e481d8ff1092611244144193811240a2091c39d014b0ee403ccfbb0d6500a6074855b1fcd009e1d185df0299001e00389890051001e003802700f2002c44180a5032a065c6338c4b199500c62f181b8800f00a40038a98805f20cc5d540298b620e242dc8381005200bc2a48319006100be017807980f20292017cc53014a06540cc82731812017c0138b310052339443f8cd48053314c01480a5005e01e61d08c67199500be0528c2d005e009c61b888318ce332c2678691090100be0178ce080e319ec245406f8a2a100a017c0a518ce029401785df074616fc2d8860709b20baa017c0a5074628bc63380a4804f009c052838f032a0e240cb8c6a80570e8c81a4027832a06648138c83004e302405285bf0b620e3c0cc8193032a0e040cb8c6700560b2c26d806e8057029463385e3074616fc2d8838f0332064c0ca8381032e00ac62685f1058e01c2015c011005e00aa038c4d900df01c403c810314a201bc510402f832e065407c849501ee0a540528c67071e0e0415982c720662fc45f48fa71066400c4c484828057065c0ca80f701f2125414a8bfb014a319c00885bf0b62064c54c81410a1a0bec01784d900e2219c03c802b02060e4c532407983320654555806f148101c60cc8193032a065c0838a5500de288a017cbf117be2fa2013cc8300e2009c5f5802b832e066402d903300f22152013c193032e00bc013802b14b501c660480a500e20eec8004079835e02942f18c7b144e325a038c1990326065403c8a2500e22a1203cc199032601e40378a30814b233c0528cb3024616fc2d885c30b72225421c4a5f8ede137a513c2b90225233e46780a490ff18842e440a5996602941c78193070221fc00d8019002a297c62b8c0d18062f746039033180a0b1c15c8029182e2ff420a8aed02da289c6004a5f814a343443f80190036315c5e58c0290ff029443f8c3f081a102c014850d087630b41ce8c5314771c345fa80ae944f064c0ca8a2690ff02940c9819510fe289e56f8a3a90ff314c52f805f10fe105c513487f94be017c43f8a27873a1a4460d49158efa016a43fc41d19d5151628a8c628397146c3864135899e31b2099c16d026a1e62052c193032a04cc0528cb3073a04cc5138a99000e2c9443f8c9d039631fc5aa8019122a30320e5c545000e27bc5f7821b03952c960998cb31532001c2868b97192e0e7462b8bc917f62c9400c801b18052c960ca819700162cc4441883309062c941484b97826628ec6598a99023a315c64f8007073a2e5c00c8b31039720cc0e58290944f04cc0c98195144e001c0a14a27944e297e62b8c08944f04cc659839d0032105c0ca8197144e2cc44198291052a03da513ca5f195a18944c4840290cf06640ca807900e2289a099c5b10332064c1c485b907020c64018850d0a92102c113843b048604cc6498c4f19860c1c7d58c29201a219c63b4133992e0e041c483190b6216e40188549081604cc6118c571839308e1138243081610ec018850d22da315c6008e3717f904ce00c839d07020e2418c85b10b7200c42a48227000e308c09982591891308e00c839d048610ec0cc8193015e308c1838c45201a19046474c2396aa45b412c8c2298c7297c2014c19845242f248ac91518ad28f63118dfa9473202c3bf4a2f9a16181a50fc017186526262868a98922b048c653487f8a7a2a623b8c3cd14fd0e4e2df85b920e500be0cc8193032e28bc0178a1e805300a400e8ca2825b0a6c412402d873e0184598402997d606640c9900d0b620e3c1c08c7b058e325c15c891500620bec18b8c53005a33845d5882d10663ec40e3887f0052332c1d0812c805b31ec15c8677072600b460c439398f60ae40cc819500ce))) (q (ReplayFast.packedGroup 6 0xd6c062508b81b22432844c4111bf5421e2f180f30546413c84b5085871a0e14120866292a3254407f50818a460662092c41516b60ed424a83cd024941fe14d905c958b004c562507b8a02233a219c433086a428c2b38a72a0ef163c228507389ce0f4a832c2270c32170a830c061082e30ea82fc2a70ab141760f68013035509262b1824886c70dfc1b1418d874a06327f2c5630ec104ce031813285d70e8c1754887873e221a529c4bd14a52eee1d08bba9ca314fc7f24cbf80ce32fa131c5ef04c52b760088adc99c308dc6704bc98c4a2f220e5c39f03951a4e1d08692946f0e7c84844638742118a348c39d146d0cb62c2869082a70cb40a94a31946239427eec57b1fb934160338d04920f14d4483505b85462efa171c44d05c52fde5fb8ce49bff14f44334c278ce2309a617c67b185d2aae00d8aaa9463176c5184b0b8bd62c2a606c5d91bfd11ee1738c0c866b0cd423d4ce58ac233925f5c50117d541660e4907686df0a0c1b7435180360d423c5c5e10f15222e02e888a87eb0e7c1fa4a37802a28da380c39f0e0115fe1cf857e907f10fc41f50498de219c42ec86a9067637fa821c6dd0b221b6223cc479009e3f5a240c3a1090140e67ea8894a0671b8436c8a291faa164c27e81988a8b0e84310841b00c21512817c58f0b22196a812c58f0b22194a811c46d0cb540863b790dc989313e46244465818e113c23245c5a1aa171263fc471042e10ca1f9cc7f20a5054e1f9855d02a52eb677d84cf1de5119e28080fc88cb111c0cc445b88ca119c22d8bac9c0b14d481d4a0f86b201124a0c13d0e2d10c650784311281380e2b085870331224e6f88e03000638123d7c3a10f5d04963cd88930249226e14d822f0faa005c44d50178a66066227bc3e114e61874106901689b70e64210842509ee136c81d501f8c5e089a161c2c50586065a4a8c951091d1fee14d87fb0fa9407633c8492a0370f2c1e3846b1311405e079805a840b08140da5015855e03fa5bbc5ad16ed404e00e80d90da140365ee80ed08f20f1a650cca10379402e1c2823b18b5401e2f18cd6a0030564046492f802a1ed47ec8fbb007e04444974739844a1ce42b688aa9fff04a439991689fcf0e9c8b14fe5874e0c5c0aa800f029202f46114c718f7e3eec04183b9029631c27f1c22f08361182611c36521012d2610b83c50ada2d24611878897ef16ac2d98bf69fbb115c21e4b919722084a395c72b01f9244e29c873c8f031e044894b7788924462570c39d1d712a363c08b768e57142c17b870285b31e041a48ae105b111ee3958928851311ec1448a8c9fab16b42dd84d89fa301845f24fc788420662668cc690c0640242358cd09f8b0e843594fbf89662a1a5d7c4950222313a357c2af0d5a067c5d786ae9f73176c5324fb782b203da132c5cb04ca113401088d09f6712b40cc4f9b8a76046a7a8c88d14fe11c421a4eff8cea42ca769c5df14c93b362e585d10d5d197e00c8c348827188c32f84130c713a5e28680989cc311142054e518bb6232a722c67b14c938de2c990709c67425c6f7c5cd091d36b621089889a2331142054a258c4a2892687c4cf1faa29c2684c567033134062b584c68fc30af40b68837021e1f8447448f391e60ac212bc0150036095c69f4cf786421f9a458c35706c205021b1cbcb06ca0502131c26311620d8c0ed4cf38552065a12bc0150032095c68c432b8be207d416181d484af0cac11c843f04aa095c41f88fb0b9e05940078197039a248252ac2c114a933be33d83a7176533ae2dd908a905f0af44174ce98b1a061256ec05d01a22b743ca4885865e2212672c58908d20662670c2332252065a66dc279071a0dfc2ad48cb8b1e232a34bc7dd1f921a5a287c357037a06ec173850e99ab140c84f4c278bd2343a240cc270901334625f83bb0a6a1032667c3a313dd2a6e2f68a9a999718845f087e312392bbe2e5840b20762e242b0865305ba1ddc39885468dfb19cc37e84bd15dd1dc624a8770998f19e4248848f0a46134c0cc4867896a40b42e6840d10ce425a661c597081d219e1dd8867091932fe312851b17c932f647681bb037a09fc0cb4b8ba15a01640798a7e81cb0a1407248b38dca2e2c459860099670bcc10c4cafa0ae2c964768b24995b440448dc62f0445246665d891b02a9211e4238918994f0f1c84b84691311328e07e82e512a5327e0ee8c72943b28747464c9d80b2014c23c83e492a7254c07e4c97845e2442649c3cf116d323e0a19071028d320e0ac8c7d113a254245bc2bb116d316e112822306220c2c62d4c7f870e0e341584c7b83ca31ca63bc541220d31ae760829b1ee1319e1e78d649897173429e8c4b0925318e06e808e98b7092c0cb45278a4e2cd262bc41117c92f1e25a8bc698a714341e44c4f979e03e24a8c95101f13136221840a9897173429e89710921312627f80f8988b056405a4c2f8a761242616c58909e60f141e5846b0b9a1144247852302e930a600683710a060baa587c39f0836034a2ccc05f161e228a1b4c3690b310b4e1979038849309241698c23868203fa389c01f0e25307627d8b2284230bcc10840e984f603a23accbfb0eb1306e1b3875e982f12b41e585cd166930561e185cd0921304e27d8198981b0d5c2874c09866a065a270c3a7074a162c2a1443189c210c406a4c0785ea) (q (ReplayFast.packedGroup 6 0x16d43aa83268fef066447089e70bb60fb2193c9fb21ee0f6460e8479064e27d449f87f70142308c4dc49df873e456400384d509a60e747a184b5073e3d947b5839d1e86262c7b387410cf2077400285c714e61e844ef85cb0bc6124475f850d103627ec50b86850356201447e871d0ec61b6415988251e35277e4708727212d262e2ef84b3165a23845f490968f731ee44ef898b2289245e48b8f6293170e7c7b48f65000e3dac8ac89f909f60f8426f8f630b52161c08d86ff131527e68ac89f90bbe2cea4fcd159165615a24efc39f1ac51ee63dc89de93cf12b484949df804a4564003839f073a3dac7a18f651ed23d8c4ca84fb07da16d42158b2d21ce262e7b38755131526564ca91588ad30e7c7b18f691eca0e747a180071ed6439c7b387410dca285c40d87550ad215b460a4995873e3d8c7b48f65073a3d0c0038f6b096a085c5a490e71ece262e3a089178dca285a3dcd15903ba0e7c1ce8f431ed2176c4708b2b073a0e7c7a183b31c42001c26483cd07b241dc0cc85870b2612d41cf8f651ed6001478d82bd02361a5c3aa8f670f721d0401e89f5013e2612470c4ad11a5237667184348bef17dc50589df0bf226522fbc5f7131617d44c945f78bf617dc4ee47f78d7e027c340c93d0d0224fa35fc9830d022612343c16d12ee249c050896c8cdb0bc452642df8b0e2392003c00700ea1afa003c6bf0cf60b7c50a80071695144648b80fe800f0e7c35f853b073a3d0c24385111d7e28547b3867b0736001400385db1ec619b4114822505f63c6c14d90d90522358c416882b13de3ec47ec87f71de119b635f853b073e0e747a1867b090e285428880070bb63d8c75f8f6705be00143368f6921ce1b944fc89a911561cdc50b82fb0d0e06b44038fc90faa3c6a336c6bf0a760e7c46e8dcd073a3d0c33d8487000e176c269839321ee05d433648dd8d7e14ec1cf839d1e8619ec2438a150a7e144400385db1ec6172c1cd8ebf1eca161c16f800500d208bc6278b8f0642137c36c82b3169a23544f78ef08d7f0e741d08f45073e3d8416f8a150d7e237426e8677161a2d2c81c914122e123761cf83a11ec20e747a284250f05217e1e585b9212d1c9e1ed81988d7f0e7c1d08f61073a3d146348427081a1e0c26bc17520720f1216fca15073e0e741d085c709921d8c2c8876f05be3d847b78f45144e3dc47b984d7229a29fc27e8ec10e4e176c7b686e50d7e277c47088dd10623f641e28411084e373c117885f00d51c9e1d0839d212e3d1216fc67b0ede1d8c50a839f073a0014264870b1e863d947b38f6922b6176c2f18f6321ce3afc37286bf11ba3f6425a902d13f21c9c50b8687035a06ac319863703ca282c4f38ef108e60b7a8adc39f0e160e747228f42a2a7383c0b68e6e97f70e846358f1c8ec32fec3b04b35873a0e847a24a15942a19cc7698b349f3745dc1134b35a28a3e6c50ac673073a0e848ac91531e8a373c08f8b350bda135c2c38a14a2b30e7c8aac3a11ec1454e1ce83a11e8a3f1e2ef8cd0966b0e741d08f450bbe3dbc00285c709f613f427c83c30d523b3453f84110e7e0a5464b8ec092c710e42054957884a3f1a03bc16d12d901d633d8525166901ce03b807300ea267a03bc96300ee255a8a8c5870b1e10228a7c39d060e3c428a4cdb10819073e0e783c2a28f0e7c1ce84b51e85450e838822686ef0e74002861b06ee07740968eb8a28313fc627513d8bc6391289dc5e314c92a0e3118a82a1f321b487c5139868640ca89ac67914c90b4600982d0a24314ac81d511d883a4482367c6cf223944b624a8696a257162c5bb5127829601fa3ebc0150fae43f2840d03b1b6314bc8404d3d9c0640ea5c0d11918361d7c32b837f17111b161608bb517021b1268bcd17002e004469e4d179b62004c68b4c7383c631ca890caab07691e6e2f6834683e707cc0fa8196812303640484269981a09a43cd45838b0610f2603c27f180d446e17682f301f5434e2e690d29b1f17042808198849b093412d8045179608926c6c0631b1d1b4603380651b1916562e586550cae16543af40df832e170c06f42058466081206fc01d01be1b4288bc6250efd443e867865496c7093c5b15109873e0194598457185721a5a1a0c341055630fc2b848538c4629bc20a8852a20f0e9c0e851058b9e3ed2881c809102a1d32579caf30fe90b4616888aca203173400d87990016406487cc859031d43de21583c4a1eb13fc7014c0986b230225b1c2ed179503ae02682f301d616ec826408981122d8a879c33f22ed43b61778044a1d72adc16e50e989f61362871c12921de11348b4825f1fd22f761118bdd01954366388907e83f707ec4084c45988a003a86ac3cf21e5434676285dd1eed179625a84b70bc9433e11190c905062bfc3a88240a197089c81d82fb0a1a2bea527c5df0bb6293c2dd82ea961b30fc2a08b0ca18f0aec5804d0f82da343a861c5c10a024306225819894b3188c18387410a36296285bc42721dd42d62248198991b323401f50b389fe1a3a857d0af1e76146c79450af8a2e146479946c38dca133c15e86c314e9424e21683c4943f017c50f46eda1261bb2852c73d0b021cda530c2bb14c1427e26782bd021d42663118f489c3f188c70f505da0ba13ac4045031901640c284ac39f0c461dfa50fc22f143d424612588faa11b) (ReplayFast.packedGroup 6 0x6361dd80e5000e0e741d083d10b22063432e8f4522521d7c36386cd09a6340c0ca82870b7220742fb8f46831b12842c880070da611ac0db83bb01ca10442b687550eba17ec1bd818c8943001c1dd839d1e9e1b4c23581b701ca12847a587411356265c50689cd08e62bfc32385e7137207540e08ee489430eec00386d308d606dc0728411094217ee1ce85c7000a172c2f085d915c23d1c48781e51dca135e12c81d48943001c2c88459a25206321e8c46b036e0eec003839d07360e844d682d514360f44509847315fe179c7a78f450e823d2c1ebc67515290f4600381b7135a0b5450d846b07760e741d08f4f1e8a1d047a5811b000e06dc4d682d5143611ac1dd839d1e9e1d1c3a083a11e8a03944cc84070b72121c4fb89e313fa11642fc84ed07a20f5c250446b873a0eec7a441b787760e7411481b708d63c420dbc00709ae08a411285b90b0e0eec1ce83a11e8a14f47a480e51c06182c2398dc7045e3ae4330839d070a0cbc0db8faf1e8e1c142fb44d787760e747a4822920763fc42c78f1108d6182c0cc8dc7045e3ae41ce83a11e8a340c2e684e888d7088c1ce83a11e8a134c7a682bd0f62117e12c8ee48777108421281af02ea16e481d4179835e16e40bc842502ea40ea0bcc1af09f60fb41de839f07423d8489a839f077616e41d08f61000e279c7df81790dfd09e62c28b88835f06bc1cf83a104f2109c16fd1471ec109e60d785670782232c44a903b086906be3c781af073e0e847b090970b9a177c248856909a6380a0d7c1af084e109413c903b0a7a43d462742798f1e109c0d78a7f082209e469e42138742084a13cc0e5074213f4109cf6f08be3b020d7ca7f074206bc1098ec10b1e255c27e8279084e104407282df08bf0e8400285c71b9e3db411785f70cba2bfc487899d0bf626a216fc4fd01ca179c22f427987423dba109c39f22aa06be2c781af0d02340a0d7c58f0332134c0d78a31212e177c2b441af8b1e101c34340e581ca06bc16f82130b1e09e426b846b084a101c0ba868789221a062e68ca688d706bc16f82130b1e09e426b80e508d613ec0ba8db1182d135e27c8fb288d70f140d74279842606bc2358469078a084c23480e505be121c2064213800e03940d782df09ae13ec27c903b0d0231a42ed853d14fe0e6c00790850d0e09e40e682128d0f156c11190c906fe0902340c0e5035e135c27c885f2075135e0d780e509ae108469e44d788160392256c631134d0cde0b680d1124d0b7e0d780e509b60e8426e8f6f035e03940ee839b1d820b7c78e83771b9e226c19b8f7103a23db21bbca29084e31a426b840c866f0e6c1d0806b1136200c7b88fb10bbe053454b8ef285bf0e8476084dd1ede001c7ba81af03ba001417d8225044e08a412181a910063ec40e28ef3159e073401382551ee21d64510874117f62702132cdcf1ede0774760806b10063ec40e282430446432457341af84ca06bc1ce83a11e8a134c26a80e508860a1e0cc85c1198d09960d7839d07423d1433c80e507360a1c77285f1081e175c73e82651c2e3fcc85e825908160224343428783ba03941ce80071e9e06bc1d08f4509a6102c2e385ed081e39f481d850d1b62453c23986530cae1d8c1218723038a1e9c48141af873a3d34003839d1e9e03940d784df0b520b7a0d7c1af09ba0a1c003839d073616cc2dd84fb09fa428c2f38609066e175c33a8f4b1e220af41bb4337873a0e6c77282c10bae0e747a486750eaa3d2c171c2cd03f31d044e641af800e06bc2c891290ebd06be1ce80e509ba077426481af0b1e113422184df1c2e16cc0fc8ee50bde3eb20fccbb5058220543ef810f02d605b473e8c6f0a7a050c21c808b0f623c420d7c39d081e194c32c8e7d0bde090c7728a5502d605b41718e1681cb45148ac80e509a613e427d8bfd132903b635f897881cb45640d784ad0b6a16a407288b3000e0e7c7b58f651ac6137c3fb867901da44d42ef85db09223d9c3dc83ed10361d0434041af81ca22cc8ac839f13be0cdc47085e314fe22342158f1b0fee0fb426a8f6903f20af47788113035e03f2470d15913be22cc47080fd05da254a470c5df10be046a19bc39f22b2277c7b288b3000e37347a88ebf045e253c26f88e1073e37347b28f511d7e08bc7b587551ece1d044d5827f04820cdc07e494f873e001426a85871ed2046c78d8b291ecd0396072893787363ed2459d14505e613fc0729159209a12d40289105212d0396072914490930e7c4244681929e00cc4f043278d0224da072c98b064e45640ee8007073e3da44ef80e514e63d8c4f38a151ece15a41e680510dfe22cc1558a62942b177c5969097141707bc59349e7873e3d940038f6b0e7e1d047b385df0cea334a072c9df073e0c9c6e68e211eca001c7b591591ac6039406889e7127e1d044fcc8eb1ecd279e8ac800711d61ee43aa85cd0ada0f2a48bc0d1127d1bfe1cf8f671ed20f8437f891693bf12d48ac498ba2b212d41cf832722b237347b280071ed6134c33c898b14e623847b387a10e8244d42f184911d7e206c1178a1713f626ac342827f04820cdc4e0498b873e0c9c8ac8dcd1c4219e40038d6301ca03443dc88e18bbe44d23dcc39f1eca3dac7b38741127e206c2484327a2b2001c1cf839d0f7213542698f6b1e863d94710898b1ece1d044ef91470fee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac70b8355081e02b473e40e980d603ec1ce8e17010e35541aa840f01d239f20a7c08701f60e746aa806b06aa103c73e8475084603a619b8dc6815b05b44934087810e11c4035835515a2103c07d839d073639f47a780ad07ca16ac2848f11060e03547da8e17030a05b40828944815b021c238806b06aa42041ce80fb00d606341aa8ad11e9e103c73e808708e20f8c81d8f11060e27447a49115066a2804502821d0c66268a043c025031a01ac1aa840f073e0e740a780ad2102138c04389f113b2115c1e9885b110211042c18097030a25ea043c18d00d60d541ce80fb15a23d3c2078e7d010e191c3218f11060e035415982bd22c23d3206ac243073a1e5c22f4087829e02b412f8086815b16ac1f24087831a01ac1aa840f004a03ec1ce8e7d01aa0adc067814f15a23d3c12180090b8e385c0748089010e3d2481d850d087a27cc4bb80ad134225943e6863302421faa21ec39f073a114c0b68974856f02dc0c240d5873e0e74268845b094215ec21e887310ee210415b846b13ba035404b8185094513461cf839d126224d4229c45708a63f72251c39f073a116c250857b013e10f44ba845390e62104839414f873a03ec0c6806b06aa2b447a7840f1cfa32d46588025073e114c2d6847308ea1d446e38f490942053c2ce843d10ee0adc25184e713ba24c406a8097013e06144ba44a3940224e425180d4829f0e7c1ce814f13b20f4c42d88810882128e04b818504c9053e1cf839d0af6212421e8747029e21cc420846b13c20aac4b044a1873a27c44eb89f3126a139c1e98863056e035404b818502da25da235c45720e50f96035908106ab03ec59a433b895236c2143c2d50eba0cec47f4265927227c404f897a84c7331c60d421386761d7207dc18d00d603ec20784250842109c05584b51b622bb4627413d8a12313a07dc42707423dbc6e782870426109c210839b01f614dc4ab8989001e098c09e815b044a089c8bb85e314fe416c65783df0b86008a131c0ff01f2168417781170a12421c10b82b081f71044035842107423dbc2138dcf04c6084c1328f750a6a255c1aa8fc9084a171c4c48bfd1eda0f9431e80fb0cba026c7b943e59312230c4058c4f07422ff47b681170a12359453f88af1d8103ee0358411074200142e3863d0cba45cc77982bb1fbe1ec47d388d505f61c5c14a8ec1044e03ec11b81190c5d0d5600483a1000a171c40987c3117e020431e80cf0cba26245fe8f6d013645cc7b98ef305762ee459b81dd1aca0f7c08b805a84cb0e84745850d1b9e3dbc2088009000a171c3838a91223e16ac1aa863f0e823dc42ef8265100e1f0c041814b098a085c3c58ec1210a06b414a86b104de03ec3388bf107c21c0a132c5df060e0e842e38fc904c90d5618383a10b8e230c45f88350fc624747b885df04cb131445a867117563dca131c3a11e39084e81d806b889201aa055c4b5091901ae1ce806b1e920e847a2840708d20634866901d092612347a78f4d0cea159c7a5875503321d042818a05142e1aec35b89cd0d9e286a035c40708d2063420883a1084e255c1f28f6f1b9e01ac2358f6d01563b042518d65126e255c1d0818d08d2101c21383e508223dbc6e7846b1eda01ac1aa80ab1d82128c6b283df045e098c77981e504ca084c4c3850b0112016a131c01f04c6061a055c3e509c6178c18085f7074202ac7b74355831a11a4203842712ae0f941d0846b1eda01ac6e78f6f09c610442508d6509463b0418080ab82520e846b28dcf0876388c07380d1015624ec49c8943127a15e41aa86b70eda211c26844a3874208bc45788090f8a11842268e2289430634203842712ae0f941d0846b1eda0e6c1ef89ef1de612842f18ca689430e846e78f6f000a3b04132822f0a3a2ab44b48107131d11ae2518956815700241d0800501a202ac3e387bf01020a1e114822f09163b02035c957094606342348407084e255c1f283a10942373c7b78411001200147b68645050e15cc2358ec1045e01ac40487c5089a020471180d10bee3592235c18d080e255c1f283a11eda0a1c23585f787be329a235c39b001e101c2358129004511ae1d0818d08d2101c213895707ca3db414384a121e211ac6578e8a8ae70e6c1d081dd0a3a3b0418085f707be35940f58ef321e211ac32586511d16175c0ea81490e5e1b3a28ec39b07421472143c18d080e109c4ab83e509420e846e78f6f08220e6c2f183c10bbe3b047b882870a3b07940f68ef313de3592143c22f0742002400285c700d6202440287c510621134041863f1c46052c3a58741191e0a1c74544a38bb60f7465344a1868602fc0c5446b874235946e780e7066e388a1f2c4a909190eee50c8a030d7a272a143c39f073a0e840b6897f12f625e42b984e50a3a09e62518845112106de0b68984832b11c41f2418d87760e741d08f45031a1d8c0728195036e179c7a382870b6616ec27d84fd087209e42fb428787760e741d08f4508d6137a0dbc3bb073a0e847a281b7050e11ae2d4852f11c906de1dd839d01ca16cc2dd84f909f613f421c8585036e0f462fb841f1e8d06de1dd839d07423d140038f4f08d606dc07284110b8e19745c4863d0c3622fc2e68c4b0bb21f8c2488e7d1e9614348a7891c850f0eec1ce818d0ec60e847a284df032b135433c84d31a0606541438407225d) (ReplayFast.packedGroup 6 0xe847b8822705f600cc44683a11d8235941e585db1eda436478e4193898a090c01983a1032603ec6b28f711e3a0e6420682271d820bec39990d902623db20c9c3a1032612d47b84193896a125412183a11ede3c747ba874100660e841cc82271d820bec3fd40fb80663432027c19301d200cc02780fb036e0f6c6d88409182e42d20dbc033096a0f12027c033009e10340db8033051a44ac6268071806626241e2404f836e00cc87783a11c460a341ef83db03f2177c1df8f6f1ee202b489581990ac614ac2948f750e82265c02787a1030201c20fcc3db036e00cc8778243079607e42048449203507e683d83890cb506de01990ef0b9606be58983c6832700cc14680e9074206bc2e583c7079614041ed91491eda17bc0c98ef2835f03a412181dd102200cc14683a102f23bcc7b6819383ca0e64760417981f603b2081c523182d03ee2548a5681db102c20684431b6103a6121839f07423d8407484b5073e0e847b08033165a3d9c1468f63111a0f141e58ebf07be0f6c2e585cd1eca1244247839301ca3dac40d88110e823bc40f2899681d30e7c1d08f610066358c07482c91d7e03b47b181ed13be30541e185cd0bbe123c7b28f67000e03947b5881b0e82265a076c39f07422cac7b040e9806603a44ef87a881d30e7c6b180e900660fb47b185b508ee03b400380e51eca03ec4468ebf03da264c4c686310c6a265c7e7898681db0e7c6b18f63079a03b407dc39f07420b7a076c39f00660e847b081c31ece00144468ebf1e3607b483f829b1006209441182b30c021b8c07640e9873e0e847b08033000a12a44468ebf01d20f3427d83dd0a0e070c7b18f671e3607b483f829b1006209441182b30c0203b63728f690cf22d62074c39f07423d842548033078617342ef85db091e134c2b440ad8066103204ecb71059101c6193809d01d900ce019839f074201c47b040a18bc6338a04fc5e30fc901c6019839f1e3600cc1cf80ad01ca02840388fbf1ece027c0508033073e0a5414d90ad1d7d027e019839f015a001c7b580a1013e01c47df8f671eca1d0407d811d073a0e8425a902d0cf21d647b48a07138227d44fd854f0cda15d450b851f0dce09e2056c0a1015601c6019839f1e3600cc1cf80a113f200cc1cf809f0a7e3dac0508411000a171c03885b9090e3d940d78a7f0e8210ac75f8dcd0536325a038c07100660e7c074848f0cf2029e15e8f6880e3028405380710cf22d82053c0a100660e7c00285b9090e3d940d78a7f08563afc6e6822f1142085c7b3407180660e7c7b4809f0a7e0284053834701ce027c1cf80330142070c7b3853300e20e3c1d985071ec61b9446683ba814f0e7c01980a1013e070c7b3853300e213cc7108103071e0ecc28383df0a123d8c05386e50159027e050807100660e7c7108e89013e05e41de8f1b0156391489a850d1ed63da4183818d801205b415e8ad882f3027c081c0a101cf12d4719409f80660e7c0388e210142001c07d8f651ed6039c0d785b50b5a11d42a48fbf0eaa3d9c3a0893f13ea027c7f9898481cf00cc1cf80071ed63d9474480711c42028423884fb0b7205e41f08d631f7e3d9c3a08103085a15b46e680e7122d040e1cf80071ed63d947b3874103321d542c981b681f701c4019846920ed02b60568a02814f01c44a48945066e029c4918263128d02b6081898280e300cc1cf83a11ec2028425a80ad014238cc019839f015a11c405080fb07ba01c47b58f1b1eca02ac0c5802111d6123c7788f67103619e415c82e280e30e4c03840fb80660e7c05680fb030b30047b340fb80660e7c7b183cd1e3602b407d839f003a00842478d631de219e445b8f68829f17440838703070a0bc489f41078ba23b3410986a881ab15842b3848c815b02b4019839f1e3502b6050800700660e7c7b28f6b01d202b40d780fb01aa008447585a909aa3bc41668f670eaa3da415d81f8815b00cc2158c7f015903ee0c580a0815b00cc1cf85b508e211d40568c791ac503a6019914681ab16e427d84910cf2137a056c39f000e3dac0728f651ece1d543a0893f13c200d44cb40a180664512043c19909fa140c427406b873a0f42019c03300d606341aa8ad1081e02b411390c906320d5c04389b312da041c4d74087831a01ac01980ad06aa103c568822721920c641ab808713e225dc08389c4810f03ec0198087015a0e7411180891c2e029c0508926810f00cc03580d5010e032a06ac03300d60d54568840f01f60e7423a80ad019a00740108e7d1e9e355478881931dca0c1c15c8293105a3ec40e38b3703ba078c7a38eb90bba06e2056c03300d6021e04382268067097c01940879fd240ea019c0fb00d60d541ce840f1cfa021c70b8263207633a4056818d00d6021c13180fb073a385c1aa840f006640ec67482651cfa2b447a78f11060e11c41f38509066e041406a403380d60d54019852f207500ce043826300d60d5420781850066182c0744033829e01ac1aa840f030a021c13180fb073a385c6aa850b056e0cdc01989d7013e25d219bc945013e2522131c4751099053e0358355081e061407d839d1c2e021c0a7884d031a01ac1aa80fb073a385c2078185029e42040438d5515a23d3c73e800904ca0adc0b68975130600cc4a2850520763c44286830715b20acc35d82630db63d3215bc39d01f6)) (q (ReplayFast.packedGroup 6 0x1024032818e888b001421688a51f620b042de8e8c888307941df443d873e3a2c744842d000a393c00d8e890b92442400288a51f6210f41d38408887b078c5dc8e6e885b18943118eaa88473aa43748e74873f0b341cf44099be63ed469a43eb87d63aa21fdc49f00360f921f5c49f07c90e7e1cf8e9287cb2e0c1fa8bdb07f6403a1eec5d90ead0e7e72f8e8907ba0e7c7448e4f1cfa0f941cece8f073a3a421f2ca9d000a3a3c7378623082a1b2415d85551fde270c24a829505f603fc38b8224873f3a241cf83dd9c9e3a3474783bb1cdd04b615d812c87b73a347488e6f053631ea1cfc0051d120e7c7268e7f074e3a0c3118e6d05761dfc41a8a9d14923a121cfce8907ba0f9454e801b07b6188c73a839f1d510f6e00288a51f6239bc00282bb07b50f961d38e8a87c70a6c15d855487bb001472a86231c960aec4528fb107b73ea41218cdf1fdd0f4e31182ce87a339cc73a81e50787188c1dfc2c1059d0eee15d862307430794167439f85761eb21cec623082a2a021cdc1e306970aec167434183c60b3a028c2af042e014419a42ff8e820a441a0868905fe099c1a54355892a1b8c4714341800a034c3a0841114ce1a3219dc3e1042d0cde1d181d0866b131407e4327892a2f0a171cb5717690b7e14d81fc859f00143cf40a5800a107405242b785763f345564279800a1552132c5650a91092633c838a842b12d453940958bb219d404a4213800a335a0fec013158d07e6002862317c107361ef8726838711a46844105832e07f416740fb879e371a074c6250a2a3f42072c5871825031e0be80c681772bfc32a40ad800a199a053c2b91a9901ce14a8c7080d719e42488971203900d60028bc117c100ce208849508064114885400985362962002c39f073a00d40028f42800f034403e400580d612d401a839f000e3da478d8033111a3afc0398f67053600240028ef08013002415d8ae31f51001601a839f1e3600cc4468ebf00e600d41cf8f67053600140538c19113d029e01a839f000e029a039c8eb00d5001e035803500120e7c33c80730992001c0728f6b015a3bc478d8a5b057205ac7d4879710260bec1838fc91d123e9c0a08149052a0aac24390ad1d7e0a6c08240ad80d619e47698035073e01cc0038f6b1eca01ac33c80091ece1d0425a902d049209644dc407380d600cc027406b806a4562025c7a70e9900d607d83a10066102c1ce8f45081a162401a85df203500d601a806b04ee012c01980fb073a0e847a2839904820cf42d0840b0c923dbc07f8bfb0b8203a2038c33f1252103201ac0fb0742012c6e7803300e200d41a080fb074201ac0198f6f00e619242054035806600d2038c06b009600cc05d840a80d7088c07d839d07423d14019806b051a00240258071125a00cc07d839d07423d14025806b1b9e0a346b280d121de388a038d02908de102a035c0fb07423dbc07d83a10096373c1ce8f45001200cc03589b7013a3b04117899b15fe11b4205406b806600244d8863100d626e2025c75101f60e741d08f450066012c61f8f75015a14dc29581991ede01dc7b8875500e21d040e185010a060f1c4f08a170bb631a47b686490bea28320e1c0fb07420e747a2804b015a14dc7b78033187e3dd4295819900ee3dc43a080710eaa0f14634900917fa0c6c27d86510b9617347b68a170dae1b947b940778bbe12e4804407181f60e847b78f7500123dc43aa87411371012e019840d01f60e741d08f45006643bc5888c691d823dbc2c480710712177c2ed82031eda147403b8649009626344c986310c6a265c2c089868097012c0e6821480ef03ec1d08e231d1600240c0807680e303ec1ce83a11e8a31a42c48070831b19e4663852f092105d622190b481f706340198c6f073a102c206852302ea39f407d8f4f0a1a10ec0048f11060e3eac8778e1682eb177c25981c302ea0f0a0edc46d0c92088c59c8afe831b00cc206840b03b611b46d8864904462bfc0c685db07ba0cec1e141db81f61d64019840d0a46102c0ed8193042501ce019807303f218cc31b89e483f300cc0fc421380660e747a78f491e961d0403981f993d218d450641db80661034291840b032606320dbc3070521064e02784b502ea0f120c6c0fb0eb200cc6378009073a3d3c73e8f491e961d044dc821d229e2752074c03301d104167b385df0d6103a64dd89bf0c621d844e0407b888a4302039c033135612b44cf406b881a0cd4113404f896a37bc1e5403580e624cc492807b125500261cf839d009e3d0c02780330eca0e741d08f45006631bc1218cdf1e2200d473e90ef1c2e064c00485ef003e076c159816d15b100d60358035073a090c66f80e91dca17bc1ce83a11e2200cc7a28c6f21de10341ce8e171cfa05b41d08f450012143424488c7031a2b644bd8f4d0566041436e8bf1128903a61ce83a11e8a00cc637824319be3c4473e90ef1c2e103428680e880d70e7401982431e22337c205840d0b12110c286806a83273b94074c009222101ae1d0839d00663d146378e7d21de385c663818d1e9900d6019839d07423d1463790ef22a203b4072839d1aaa39f470b84fb09fa01ac0c083eb02da25d4493803512d1013e01980e9009e064c3e9803301d2013c0c98243036e040c1e283cb0b961734248848f0a5e13ec0ba819908ee195a0dbc1930486) (q (ReplayFast.packedGroup 6 0x20ca1ebc3d7025a3a2433c8e4f00360e9c74786a500ca29b46f943d787ae3a2a216c06508891016281850b1f92202c3d243d79cfa3a24202842d07ae04b472784e310ae3a342298021803e008450e8477082a326a229c50b1016138c435885700363a3c5ba8e6f08a619d4748829b193e4272202c67b025a3a243ab86051c9e39f400d840488ef37e41eec06518490f5e74583dd1c9e3a4c74483d71d29117e33a86a487af001441a8e6f074e29d41eb8e9087bb3a2c7498e4f07ba3a2422f8e831d0a188c2818fc914ea39b222fc67b025a3a2400d871f0809108e3118e8e880b3a3c6f980650d490f761ee8e8a87b70af431b42ff8b0a065a096c12d1cbd09261d182318bbe06220a8c0170bf504b6096824905fd04b611883a3025a177c0a8433b85f61b2a17fce4f05fe3a32132c679096a40b4247895109aa0992191d07f1016142a17fce6f15ca3a42133c01d031500ce5398033051909261248231025a3a241338e4f066e39bc19186251f8a0cec28188191ff6302c74885031f92292414d85db0be6314469a8e8f05fe199a1ddc4052032147a191ce6f1d5e0a6c2168488851712e45694249846204b474482670516092474f8e710c4a0cdc34f428b8bb644d472942678bb60e8c83542318776108c23b823104ce39347408e6d15ca3a12133ce8908be3a5431283da84630eec23b8e89046239347438e811cda189422d4231825a108c1dd84771d12393c35986250a2a3f142818fd91ff63a340f28c7b0d0e2fb460584c90646079431284e310d628d42688fb10ce219fc62082cf04ce0acc11886e110421d8c836828b0c791ace73d8ea703ca3a2415c842d059d117e23e8e891cb22bc422f8e5688ef11dc73e4489857209e223bc3bb084604b423b801b1d1210b435984890a2a2f5c74846b3885a006c7e28fbb1172049474744899d5601e4757447788fa3a2472c8af10c4a39541e484e709c6000441888570911108e73e8e8b08463a240968e4f1d1e19e41d38e8d08ee4102211c4231d151a7e34f8e9c88470eec0968e4f1d1210b42118e6f0036138c279850310ae22e47e481250dd23a42211ce89085a140c7e4910708450d261a487808d533eec27946a5801643e234fc69f0a051a660058858877739f47278e8907763a3474786878c46134422b8e6e8d0313447f684f287d716741c882d0877704b41dd8e4f1d121a0400d8e8907d601e474846818de2006c33b83e5092a303482482a70ede18bc36c8a9b044e19ac4424005800a445a168c00505a119b60028c8c8ccf0014521464b800a287a324c00520b9191e00287d084db00141364645800a401a321c0051995166600285988c83001456e463d800a2a6231bc005121118d60028a3a8c67001443f4133800a04ca318c00516a100de00280368bf700145a945f7800a1c320cec0050339172600286408b8f001434c45bd800a2fca2dcc0050e1116760028b54814700140514583800a2b020cdc005033516060028c368af300143d94575800a30ca290c0050a41034e00280d28ae7001458f4569800a2f522a8c0050aa115560028bfe89d70014275454f800a1e522a4c0050f21147e00287988a3b0014451450b800a1dfa281c00517c113ce00286b289cf001445344e3800a1722268c005114912e60028b308017001400544b3800a22a2057c005015d12b600286d4895300143e744a1800a3fba24dc20f00a512263118079024a395a03cc0050c46127c03c8b5a87773a2c1dd8e7c888b00143d543bb9d1204b41dd8e4f0eae11147478477800a006c1d3910100ca2ac4204885716e911163b78ea107c601940308df71b56097c2c2865b1536111c85143db800a28e41ed43bb9d1600141dd812d1d12393c7478623088a3a143528e6c888b3a2431186771d2239bc14d800500362ffc2e4877f2032215c4058c7308a50f8e002910087a3001424d43bb825a19dc74486f1077639fc729801b1d3609a4114822304860f447d88fa905661fe21e8c62310a222ec0924269882a188c00d8269092a214c1a8873f052a1f621ddc12d073f17641d39136825b04b472f439b898a1ea2096ce930776393c744812d08890d2e5e48a690c3d0cee23b8a72842b10443d4404b9016012a096c39f025a393c1dd8e89085a085474a861f092a29cc69a4215800a1d9c452412d9c9e0eec1cf812d042a3a242168005114a3ec416085bd000a1dfc41a8e7314923a8a10ac39f0776393c0968e89042a3a7c74c8e710c4a07941a5421591d60e7a096c0051d120cec0968e9f1d3a39c431283e2825b0014744812d042a445c41a8b2b07c234cc53a8d38842b085469d412d800a078c0098b2b096a0f3409691170f7a202c01f8271035504b600981e31cf604b4757433b9d120f4474f8e710c4a0e6c19d8d3687a319d47dc43bb873e393c24483bb1d4a047c7568ae51cf10eee2448e4f073e3a2408f84a103ca0eec53083d089473f240fc44a19d4600147508e730c460f8a1ddcea31d520eec73b448989123a4a246c00518b912261cf8e4f1d1212247488e8f03f23f241a98e6e8913176c6234487800a1e1a237c5db1c8910f60f18bb4873f39f4749839f08de10f223bc4950c3d11be0028e891d2a18945f08ffb08d7133c605445f8c4a2f5a21ec43d1d25116e00288a508af3ec454b443d887a397a229c3a71d1e) (ReplayFast.packedGroup 6 0xc5c0aa8cbb0186022c0a2431b987e31dc0458cba80ef0c6c03b8e4e863701dc2258761216e109c20685350daa047c634878307123a3474881e50ea2241c4c483c509f60c6c1b88e9314c239ba3b0c0771cde01b473e475d8cee0e2a225c3d100ee112c727475584f20694167444b88962f8c871844a8e3f0aec522444b80ee112c1e885108d2b2c5428f45119b4a37cc00b805d074a1bfc35d86871d263a440e88e8c8897112c1e8c15507a232ea225c0771cdd0f468798b9686ef0174005407782de14443a3847d0e3e0f4422585ab0b7616cc288816f084e31a434a818b00ee262420680c120360f1428683770b9a142418d80fd19461b7414a822705f60a44419900315aa12123a5c2bb0b8d0f4638f816f07a236cc0088d3f003a32aa1e8c51102de0f446d9474780063ae2399c117189d048617d8227044a090c11480a9024201f238fc5110e6605bc6fe82b902da3ef438f85df04062c043ef8ff7021e04442648ec906e630a4651473382de3ae400185108e3f0e9438f472783d6435238fcd0b1d9114460b78eb48897112c205903b0a6a182a225c44b00f6182c3c1447f892a11fc288470597c6438a381c2bb0c6d1bf653984951a1d1aee25c883305361aec3ea453b8a762eda22bc4b9101101ce0398574856f078c15b43d180be06720b7c45702de0f4400d801700261bf43818d551a9a047c2138c691ad6103429a901b0bb62b946b3470388ae05bc1e8801b002e004c37e870308ae05bc1e8801b002e004c37e87050e23109c20687830a6a07341e2875113111c1670b8f11057205b458087df213e043c7a684c9065a41d41b946fd9b8e34646e0811f1baa2b943748dd11066176c539900310e212545e18dd687a305bc55983d102de115c38286fd0e3e018c7128ae51c1d1c1608f87050e221b240018e0e8e3f1a1c59e8c5f1e3d1c460018f1e8dfb38a43648f788bcb1c440d643d182de115c2f28ab30dfa0e2438f8e171e22018c1e8471f83b2304437346fd874a2a747918e2900c61c7c33b838b0df90e262138c69081a176c1c483c68dcf002c1f745e5874a05bc54e84570dce19dc1c58ab30e4e17940ec829b1e92192c6e345e59e22179479047279e461bf60018f4a8dcf05bc1d28a9d08ae2acc37e86e70e3e1c9c14d864b0dfe375a393c6fd023a153c84186028bcb17940ec849f186a383a38fcf850dfe3c8a2f2cdd503b237020b7c4570bca05bc00d80170026371c68c85e71ba207942f68dd704ce3654386cbb502da2a8a384c2b90b8d05be2f284570bce05bc2f6916904be1134094830d05ba088c12082830cb105be37e85ed0d0e1bf46e88e251ef617ec2a7851d102a239c8418ffb02dd1c1670b86c91e8d1b9e7c08f210dce389a37ec05f00c636522f2c5e508ad1b5634a86d48bcb179c37e85e500361c1438446958b961a548048c6903e2430a384c6d51c2e3c4454b816d102a1f7c53885ed1e9917962f385e50e0b1d442c2844d025245a412f90a321d61962381c44d145917962f386fd0d9217b42f246fd9e3e1bf400d80131e8e359c13386d48dfb17b43498f7a8dab172c36a46e780c61bfa36ac695084e2c4a301cf2522a629c22f2ce0f0d2638aa06fc0df0b862d1a22bc70b1e3a1c2c2f284571ee2179c5728f6c88af1c2c2f286030bca1c2c37e86e70a52172c2f38f6d03ca33447a2801b08161b540d4845710051bf637e86039b9e005c02f87030c063db2381c05f002e17a47b986ff8972431a37ec6e70a6a17442e58cd10c163d1400d85e71eda07942f68f730576209414a8a528dcf1bf46e780170dcd1bf62e58cd11e8a006c373c5e71eda1b240948e228dab33447a2801b0452186436482231c46170c37e807a8d9f018c5ed46cb9e8e3c445728f4a8d8f31d4279460383ca15a22f2c5e50e160e9436583a5153a3dc403186c710e23dcc78e82bb05362b1431b8d650036005c7a28dcf07c2180a363c5db1e8a3c7400d83d185360f422f2c5e50e161b1a366cf7115ca3c72363c3a51e3a1b1c36486cb9c462ad47ff85d68d93018c34346c780363d1408f8ae51ee117967b688750bca30ba35fc5ed1d251af600b868789722ac2211c0210a4a00842f68e890d0e393c73786bd08460e8235ec2bb1d251a1e1918e8c8a4b17bc72f43238bce0082130c1e3177104b60308da280430984010812d1d12333c0e48e4f1d2a34d46f9862500ca1a7a130c021025a1a1c74482610cee0e2c7378e4f023e1af400f84231d12149414d832300ca3a343248d34864737dc1918d248d7b19dc1c58aea8d0f393c0108e89084639bc08f8e9105361a1c74946bb872215d2343c2bd04f114965ec8686872719dc25a848f205a135426985250726073487b46b7857a12a2359c48909091a7e00984448d0f138c2758d388ccf0a6c13c4021804239f2302cffd101e0c62010ce4f004204b474482611be601947478623184912267fd8502880b019454143d7861a07ea010c3d7025a3a247278e7d00423a547478415039237cc0328bc8873b133c4ff4021803604b474484891d1a39bc747839d0c461b2433984e3092a215c5ba8021001e34d420285cf20be0a54508448980363a2438f8df300ca3a3c311841504b242e469a84eb0016230443690c5217a10ec114886f22e511de28a87ae80f3006403c43d79d160f5c73e44538972)))) (q (q (ReplayFast.packedGroup 6 0x5c6e04539862e055436f853920a118d600d8f108a7314e444b440588da383c2028f208c5b19dc3b78c2b0cb912367288bb088db01dc78d439f834a09e21aacd4d1e223c741468a730822125451e8f2082df132442e409ba26e3da2043c08700ee026c7108067002611143118e268137021c0b78d2b010e026c1aa8017003619ec7128e171b2a12d45328393091e177c71584c90ed238a21aac01b0cf63ee470b416f810e01dc3b3809b010e01dc33d8fb91c42385c03386a51c4d04961d38fe0810f021c0098355013619ec092816f14ca177c6b38d6b15ca35320b7c0130036356c6a5816d05722a5c57288151abe1f7c6448c00824b006c009867b1f723552043c12500c60d5404d807702de0e7c36480630a9e3ec40f18bb900ea0e9c08e869d18822cdc22282430566188c7c085ed0ede342c54d83730c5a196c26a846d010d0e7e031854f1f622a5c6b3416f824a018c1aa809b0cf601dc7dc816f073e17cc33d83a70bce1d5c54e848d05361e821cfc0630a9e3ec403b816f03c62ee425c88090cf63ee47b48f43073e31cc14d8f6682df19ec7dc80630a3a3f240b7867b1aaa1a946b4416f82de1ba42648c011aed0f4e3b785ed20462a6a1aac09b07a618d43d28355003601d4031867b0d9612d4816848f0a1a14c426481cd078a10440b682b9021e1f6c3ee90191026100c54b86231eed1b2e0b682b90d963d1c6008a97099229423c0c7a7106a0de21aac01b0f0219ec7dc87ad1e9a20b40b682b9073e17a48418f4b021e1dbc14d84c90dae0d5424747818cf63ee43c047a581360f4c31a87a500c6153c7d885210f56018c2a78fb1152e1a7634e8f7a8f572ee484a81e51eed1e963d2867b00c614747e487ab0d4a1eb633d8fb91e9a1ba41cf8f4a8f57018c2f385f30a3a3f243ab86e918a91e962f980630a3a3f2429082bb212a292462a8cee8d3b018c28e8fc90cf60e9c0b786e90ede17b468584c90d3a3de23d0cf4b0d4a315231ac3d3013619ec03b863500361e847a18a650bbe3d8c5728f668f4319ec7dc8f428c6b0f4c03186350d93153c7d880770d9118d61e9809b00ee18d2364ca971ec518d62f980630a3a3f243748b9f19dd128e286863487a7026c092801b002e19ec7888dc1096a29941c98fb9091e177c7928f1f09921da47914125824a1b2478f4125813619ec7dc807701363c6c031867b1e221a94790409b80ee049400d80130136128c7178e1b1a5a384c3d08e3903ca38ec15c83d28f430e8c1f085db042e38ec71e8623053609e415d91371c7d128e04d81250026128c69546f19c3e3862251c4a30136049400d800100ee385c71085170f161bc47128ae51c511bc62ef84c51c4e1bc41e5478b8eba1e2a3cac58f2161128e707809b824a004c00d81bf0136128c0158d588dfb0aec16786231af9128e251809b024a1bf403b87951ec23db454b879f8f4e1e6684a8f6e8f2b0e8c03b85db07c244dc7b082171ee63dbc63582bb0c4609e237ec01b1e89128e04d8f1c86a70f8410b8f7085d70e8c685824905d633ac52742e388da114204dc6fd0a2e049403b809b09460b8c2f6876f04920d4c3ca85ed04921dbc30c85850cba0c4c1968fd52146446481284508f2b005c301cdd115ca37521a9cf1f1e420794311835285c7128c28b811d05c61e543018f7b15ca3e123cac013002e185c6eb8d6d0c321614262905f0f2318bc3c1cb47032d185e28b86038f0e133c24242e39e3e3c940f282e30c05128e28b801b1e8e3c440f287811e9a17b43b7909906a700045f386170159026e28b80130002179c04d8131023e19dc3c1878b1ad635b41a984a31ad11e2e28b828d14e6104424a8dfb0906188c7c08787910620d443d8fb1177206945c647839a9a0a3479086f188222ae204dc517002e006c0008dc71e2218643c08f4d1e92026c32e82fb06260cb426487ec8cbb1dbc33b8a4107073f9439b409b8c461dbc33b85e70a2e1bc461386d909920acc24290a7070621f421d82fb1062026c11287370cba08a4557478180360aec3bfcf490edb188c3aa46fd824a004c00d80771e861bf400d8f431ec63c6c0b68a9715ca20547b387df0492427c7b446fd826219dc6b186fd1ed11d362f49156889708d40cb41258896388c03b844b024a1b247b641259daa3d847b78f1d0c46148435d910910b2230c7b88815106619cc1bc8f73024a0e2c7a2444b80ee112c3a687679c42019c3438e248e9b112c03b8e2100ce389c707874d0d7638a23a6c6730b5e04c470b444b80ee112c031800b10da2cf441988150e9a1b2478f8f770d760de45b28f791ef609247a3474d95623d8a225c077089513c60a581328897018c59e88151012112c1d185db09e215fc24a8a730796104438086230e9a35a2278c833102a3c6c89b83791ed1112e031800b10da2cf441988150896145c3b383790a96132427886bb1efe2d947a544f18eda2d942788f4c8edb13c47c047679e221d965b28f208897112c7a1476187463f82288c495211109867918f8504c235aa27dc41b0c461c02039c0730a91112e0018f1a86e3019c0318c3882df0ae405140778e1601da0a2c0190889030e870854880ef01dc760814501861c2c0b780771d15030e2a08c3f1592030c1e841458e1601dc0b7814506363a2a0a2c3d102de14440b78e6e80ef112c18d80768187) (q (ReplayFast.packedGroup 6 0x6c21e80a7008a04dc24682b915ca2a5c40a880d0fbe3f642f2801d220a3ed413385d51b923d6406c90010452069c14a8fb718fa294c08884c308ca05ac08445e59ab2346c6bf851183160e7e0ac84c5042e0ade07f80f9054e2fba09bc055087a011403b8423056e19ec1d38fb50026006c0008ae5152e20543f9839f1abe046c25b8136873f0e9c7da84b5205a04de4a8850d029629f409b42b780aa004c00d80a7056e011202ac511013601dc7b1839f091a0e7c0228511087a029c04d807719760c5c0aa8229048617240308de102b21b7c82890650a5a02f405b90050316023c6bd842f08e2045402a439f887a01dc1cf84228ae7018422245118c7610f2250c4eb2205126e7da8d82887b126c1d38045087a004c237449b814e3c7215bc2b707463d12237cfb51a9911b628b8309813229a45f242d190263f2453e8292814f11b402282d104ce0c242378013014e1d543118d6888df126c237846c8937011416883090136099c6b383a303fa0a5414d8f790bbe419c26281890e563b32236c04505a2099c03b846d0026358a236c07701360c2431d8f6285a30b4400d830900ee3d0c15c877e85a30b44237846d01363d1a236c2d108da11be03b846e88db0b44022809b00ee097c0aa84230b5e3dda168c0771e860c24022807700060b42184c04508da099c18444898c461aca237c6871232019c211446d8c6a10f603b843d0d0e246421180671e3510f604d8f1e880b1c04534857e8613026c03b8f1f1e36353400980771232108c033830887d70c5c211439f80ce06721bcc2b90ea90b46648842281370114648809a84c30184236412582b2308204dc04500ee026c13082d10cf63ee4022826100ee026c16883a71f6a004c00d8d571a9604946af86e91f9207e46ae42d18026005c00d82d10746176c13391371ae235446c082bb1afa188c1cf86fc85a337242028d58856f3ed46b2426184c211bc022826104ce026c03b84230bb60e8c89b82b700ce12e440a883305a20de41f58d8085a3354421e8f38856f3ca47c782b71ae10986244807708460984022849b074e019c12f91691fc2088c17d822905a235342ec8d6a8937122403b842304c2019c04d8d650972440a244c4890136011463c8f4489130114130809b091231e403b842300ce01142028dcf1ede188c24d84150ce608bc1348f7309423f442b982fb0e1d126e35d8f70891331e478e446d801621b420b8a35177a2f6a130c46d04c201dc211851100890986022809b00ee31e47b04247960a142a04dc0770846091c04d82610912004c3c586170689122604d8013002e006c0228d55080a371a130c09b00ee011400d80130911026e12380770846126c04d85e500ce176c1d1857f167a125440a8a730d7644dc13045e58ec2126a04dc49b048e01dc21180770bb60e8c349809a8937126c12380770846019c022916905f616722ecc29b0bc9126e12380770936108a288c5d90bce17cc6b185111b9a097c8b481e30b0a088c17d82310452319445682950536200c4038b9f1ece3ec47e486730df62ee414986ab1ed20acc51545d980be14466b1825f196e0b4224dc0031e8512266b182671e850d5653985110519091e23e807708460114123801b00260d5478982671a9d091e03b84231e36019c28b82471e221d741b14405803a186406c80df022a126a1b1c1351e490c2659e9102848f145c03383c91e4101ce117841d00e508c630c8c0320c9021e02e8dcc808b10141238309008a01dc04384230a72005c6e68363074637446eb8ae5046237521b1c017057605541218fa90f4e42546e943098612091c022801700ee021c211853908de373a193cd0b1ad90c261238045002e01dc043842306120c9a1a2c5db074644dc6b643278a72176c1d191371bad0c2620280450026005c03b808708461e1c1848d19062e05543b48cba86130c9c5394247808a005c00d8077010e108c29c8dc6808b01143648077010e108c48c8e24808b1b2403b8087084601142468e22808b01dc20280450d9238840438423048e1d7471542478e0e091c030878505763ea43cb881510260bec8018fc9171a0a543b38d94848f0aec25c8703102a20cc14c8bb91f523f7c0ef83450612091c413883a808b1b2403b808708461eac1b1804512323872022c077010e108c24483e5092a011465d89190452366c03086ca8913055465d848d048608a45848e3886c71eac3648077010e108c1b1831702aa32ec2468e1b0bb21bc424445d98d92101403b80870846055412185d91b250d8e2028077010e108c1b1853902aa12341218d990bb301842e4436380ee021c21183e5092a1764022c15918fa25cc177815519760d8c02245d9880a021c03b842307ca127c24a831702aa32ec11487ad052a1a740308d9f1f3619cc2ec833f0d611eb63fa85751016018484a8d9c891312243b447ab8d9201dc710453f82b214fa3d2c49507c914fe29f8bb115be38dc36f46c980ee021c21185390d911e8680187698dbe41443b3850d06ca120c876849512e51d9e63e8b690dbd1a8e0b586a28d93101403b808708461b240aa82431b9a442440a91668c9b193439e46c9880a01dc04386c908451b2e20b8072810715243df800b1186188c20d822f0c7e15d4041829b02a51b2602e81550d3b090c2e4440580ee021c21184050a72) (ReplayFast.packedGroup 6 0x2d6c3118415092a100482f843b06da1dd412843039c463d84032829980361aea040c33301ed01f609b808100f9064618b81488077125407f80fd0296044403f83ab007501f600b807d1c2e3d0c02e83a507a2147c4f78e7d207a1fbc6aa816d01a21904054843b0486432a03ec017053201f47118e21000604be1e88df280fb005c02e851f0a9e1f0481e87b700fa0f4435d8191000634d47488617075a3a3203ec05d1ec2358c00180d10846055465d8317048608a4054812f00f90a6600f82031c423d8402e848100063da42118155062e06120c8c05d002e35947b883ad0a9e3db43db8616810710740cd4081826e17bc03083f1002e020c0408f451e9a133c15e8767146e0bec351842281030fc40408e2300060f8a040c41700c20fc400b910907c6005c18e8bdb09da147c3e0800302da33347b982bd07b61d9c12c83290b320a6418181a303220202041c061002e1c1c1eb8f4507fe020c7a443ff802e13ec7a443d787e2005c1eb83e3a136108a1ebc4170cee01840018e2302da1604436876f06da10ec32083ff1aca14341eb873c830b1c4c85d815b0e6a225a09bc3a70cf604dc1a781850a7623ac7dc8e211ece3d8c031829b0c9227bc6b14185826e0d3c1d381bf0e1638847a18063003627bc6b186bb0a921dfc7b38185173e419c0a690a0869f12343858422830b0f6c34e829b0992061209bc13700d201d433d87e1069e2f1c25a902d091e313c2988b8f09bd0d3e09b87e1118617bc1f880170eae0964171801f044e12e41f182fb10662eac7a642e391ae0d3c46890d305c504de09b87e18be20fc403a87570ede09641b6865519d6434c544413787e219ec09b8bc7096a23ac7dc88c10846123c31184c91c4e3e047bf87e11eed04de09b8ba891870194033848d1be523061f8867b178e12d48168423168614340338c56917f22dc2164137803e22ec09b8dc71b2a01941f141379176007c1f8853f0846019c12c822705f60f8c7a681371aa90f8e00d83e30a921aec6b4877f18a901ce00b8072917717bc3ab46a98d5215f222bc4fb01050c3e22b88ae82c714b41878162916b006c45a48b7802e004c68c48b580263562459c6b71ee511b6033846c8613019c18447fd8a2a0c22256c2290959129e3fe84a691531d1c75a48a782fa150a452c561011d228e06c80528fa744844b146a3899e1f4c35181348b4b16042d2412f829604ba426c6ff1d91015602a8ec48e8b103481d8411084e10ec6d9805d09661d1442648958aca150a427c4b5109e3f4a448c50d00d52206059900090ff14f403541fb8e26089c18981fa90ef127c05247398bb606ba375c6eb0e7121d68bb8241044e0dfc18c48738b6616ac2a1486f8c860e4406943d186360f42431c40d016a16240b3854690bf102c81d853712ad216e1838afa90a725c42494851a00202c4828484f92e60bbc479484d80220344654854e80f701ec702484996560ecc1ec8db110cd211e1d28427188a31a2422c6211d89210676886211d9d20ee7da8d3e906f12d44338103185a14bc634840b189e2bb44ab418d9b6212ac0c6482d80221112413c427032631a2412c197104308d4111481d80ca120240dc0671679204635d8f0a8d3f019c34f421f8616087a406c833183e15d2403c06500c23642240c2bd099e147489684809007149401047fb8b86089a3fcc0fd1a0203da3dcc01907c91ece03280611b311b960b682b30b311b0601b8b850c6d12a63d98f5485fb140c7fd84a919da18f20f4c6211f2d029e29088e905761e5c3dc86e5177220dc18182fd0d8207a405347f78c423e323f6c5610aca30823f5c83516f91f9617d85bc8e1f019c15c870e8fb7019c15e870e87af0c4c12c83d68fb3006c00c8dae8faf2e1c78347d39dda1472096c0670259058e0b181468fa31f5c59b47cf83d602b23e6d03100091f1e60f84ac8f8b10742be456983d615a23e1cb0510d9171e31085c68d371a6c64747bd802217ea3dcc3070f2d1ece3108f528f5b3ccc5728f9c8f5712e431944538566114c149479788a63f7a194c809106606a419482928f17018c18387668f0f018c2cec3070b391dfe0f683cf125d1db629e811a8ecf114c5d547619d62005c6db472b8e5635040088db682270aec089475d8cea12dc0f347558eaa358400c8d208eab004400a8dca8e57005400c82571a251c9e15d87548e1f05b4183851b15b11bf63c080048df71cc411346f183762e9c0de46d184722c5a1dbc6a9076d1b2e31186251ebd1b2615190aa8d67105465f46af8c46189476b46ab8c46189479f4251832e09440fd421b8436138a34ec2bd01451a4e2ee8675055e2dbc25b8a5317f110ce239843285b319c416c42d580321c9a052c019014901c616a8070820b0b9c08241078b96041a31dc0692239076e1d281da8c6b0bcc5174617803223da0e7c421039d0a1e2b6828680a301440cf4103884a040a2f2c0610da10a165558d1681d70a14075457d802a43f224dc6251a0901160d0804488cb3cbc3388f30887b00646384379802a2c7216cc5dd19f9079e2f086ae826f13ac01741098b5a23d2053c57d03ce2a3204dc2d90d8101563118308808b01dc022809b014e01540098109026e3e2c63c8d72826f042402a8013087a029c04d8045026e0e9c24d862306f104de15c876d1f3d042602a8013002e))) (q (ReplayFast.packedGroup 6 0x3d3c00d81d91eea1aec0318e95011731bc29e9059217a022c0a14185874a27bc6b780fb967e4362039ce950eda3dd201dc1d701f622dc03983a5007602540e88dcf1bae12040318da504b242f4407822704820c441c682cb161500ee01d80731baa1aec0318da5030a373c424830f8a7a3fc4637843920b215bc0a141859baa07646e385db0536374c3108741035e104460c891081f701cc02e88b70bd6096485e8227045212e417d880910660a4c421889880771ffc03e80731ade376400b805d0d763e1c04a8f750a921efc2a787b700160344194829501f600ec7a740fb873610440cd8f8280e706140398dcf1ba20e944f78d1903da0c3c6e380fb04b242f4113822905f622bc5798809052a0de2187c8b704b242f4475822704523754054c2fb0bb101ce0c281d700ba02a41878f4700e63dda187c05d002e42f4114830f075a3552054c3d705360f8c0548f6d11d63de2054c01700ba153c3e487b709d620cc06881ed061e00e4114822504460bec1218293020202a21f1cd6511d635aa1ebc05d002e0ca625c880c830b061419481d7803e17bc0eb432986520f5c12c90bd044e08a417d8c31052a0f8c6e38dd101f607b4457837910110f8e12c822705f642f41148c31052a0174068800b0a9e152418787b70f7e3d1c01dc03b052d0f5e6aa8d1900ba0eb668c80731ad1061603e83ad0ffe22dc1eb818504b242f4113822905f630c42ec82951baa177c26283e3042d061602e84eb10121aec1ff837303363de4208818487ff42f411488af1eed0f8e0e780fd07b714241f643d7916e346402e844507a318846b443ad9bb23df41d290d706e63e0a1d5c6210729030e02e80c2872b07b41e784e30a1613cc42b880b102e17fa1b9c01300ba08bc18742a18ace10ba097cd550c623d2a077cd6b025e07b407782a0868b0d147bb43639aca43647b843459ad243647bf42a18d320a82061c0d101850ca600d80171b8d03be1e7829501dd0c7e6b486311efd03be24a80ef0cd90b162b384c68217150461f88f9028d01f603e810b058a3c747078eb51e220d3c031870b1e3619ec00d858121f23c82162cf111c1e0c7c78d8eb500360b14032800b10da1d9218fceb51e22383c1d283d11cde018c09b83ad1e3e27bc181cf1100363534171c77f0a9104de0318eb500361b9c791410b80fa3ad41d1810b1e3a04dc00989ef1a9904de33d8a4b026e353400f8aeb0e16007c2f7825905c622ea09bc67b14963c7c707834f00c63ad43248295205a3f4c28684f0821701f40858eb5199e35340098137058b426c73741379c1e3c6c032851718da13241758362821701f470783a313de35341e88e6f00c63ad40099153021604dc792410b8a9e420c0058883099e2f0c09a810b092a143408880f9081a15bc2138bce84a3006c0098d5483f7133c34e413d80ba018c6d2407d80fa04f475c81fb1d7e0b147608251003e17bc12c88bb21722bac17142518cf6095c12842c5827a09640aa816e84d32d9476242519bfa01943528ec483f71c2c1e88ec102df1d1c727413d827a3afc0b78ec10cf6292c7628623072a23020b7c13d1d7e37f412c8155044e393c17d851715f6411c3f78ec910fa05bc175413d874637f438583d11d8227bc7278d3f0e8a14340b6882f1d9204de33b8a4b072904ce02e8b18825f35ac3248f78812b17ac04a410580c6192203ec10500fa04dc667812f0266388c6ca8d2b1c5214e400985df1f8e389c6f98e210c461012099cccf02660f4409e8fc703f6004c6b5413d827a37520fdcfc718d2109c748843b09461032099cccf03f604cc00988b71aca358c6b585390bbe13146b484230796188c28b8c5683f701940318dcd0a72108a099c3a9001607ec12882690a72108c2bf8a370a2e139409985f70aae0c7c25342699baa12040138dd683f71e647b0412f825e388c6ca8d2b0a72004c6f986bb00ce38841c48e250d860e54715412f83f60f4413480630d76004c45b8d650712359c361812e84d33a2c6d283891d1a1b0c1ca8e9283f707ec6e68d630a72004c21180630d7507ee03286bb002622dc6b285390846145c0b6882f068a04be1ca8d6c820b005c034807d026e041466781fb025e1aec1348e211c520f4409e4269802e04bc35d806904a20f4409e82691d2104f608f85df098a085c1d681f1035e0fb4212813c84d335ac7bf816d0336339c32042519ece12040138f68825f017402f812f1c4107ee03e8137020a005c383806103f6115c71341fb87e20f8c28b8b3f0bed041600b8e2300ba333c6b281051ec23dbc11784b30aea104463581858bbe06ba082c05d002e147c3e08fe31edd01f609b807d030a04140fd8e171aaa371c00985391cfa018c35d84811e963d341288f43075a0e52128ca3709920dcc162832c83f7000c1f183d103b23a4469a83ad1d1a1dfc4158259072a089c5cd8e92820b3d147118dcf116a359429c8e8b00c6152435d8f71020a3d841d6877f1ed9041630c81fb18763db42f78259217a2a747b782270452003413483130e86041417041fb882a3dba0c2c01f0406061470b8f451e86371c00786190ba614e4211851702da20bc0fd8f4c830b007c101801b04a2000c211853902aa0c5c0c28dcd1b2a20746eb42519b9e388c30c801f001e174c1018f6100ca006c1818f710a3e152480c8fbb1ede) (q (ReplayFast.packedGroup 6 0x125480580ef92e61c6c63e40b580ca0e9c4f78d4d002615243df8fe31e4102a6041803b010e3c6c1d38e0f00fa27bc6a680131e4e39bc28d862500ca0eec21d8259101e0db404acaa7044d021e04183a70076383c03e89ef1a9a02a404a83a713de35347938e6f00c613ac3198f20810700ec03e8083003e3c6c78e8e0f1e4e35340098072810700ec78e801f00fa00ec1d28e0f1a9a021c73780a91e22020c6e0800f02b2402c688812f0f961044114821d046a0c4453d81971e3e08042f581d5110a0ba47db408381063c82054ce0f03ae3c846e0837303363c7c2088738810f00ec7078d4d002601f41d28f2700c614642d28c6d092a021c788849f026e0c0c477814d099e3c92043ce0f03ae3c846e083730336085478f40738a2a189403291090776240421d825906da0cec113403b80e60e9c4f7803b00e601f471680871c4218946958013015202d433a88eb096e300470b8c8304c2365205ac03b00fa38b403980871c4202a469580130c4a38a414d80b51b2a05641948e2701de385c20a8741117a232205ac0610d7502a62118e2d01523882043c073074e27bc03980871bfe0256045830e810f00ec03e80731a5638b46f98837060e385c04386831c4e1adc71585f10cf205dc182809507563892043cd2b1be6004c6ca805f0d061112039c01f007601cc71180b500fa00ec7168e210a2a18946958013010e365471381671c2e27ac20a849518fa0a540ff886b2006092c2014167807601f471381591c5a062c1cf8e2901de0a6c31388c9092a043663e897305de418a05ac07d007601cc7108e2d037e200c054c6250d3e34aa043c625002615ca039c07d0076388c69580131c5a01cc04381670169021e1d28d2b0026365412c90bd0152089c11487df10ae0bec61885d9052a38a40438e2b049207447138e171c4a0f3c31d4087899e0af4700827d021901ce71180731b2a017c59e80a880e7388c0eb80031c2d00ee14b889d00e600ec009818480770a5c01d8073010e01f40c7818504a20ca413284230fb635b20c7c625117d021e0398065052e00ec03e8d6f00264424005883310da21640438dd91f060b8c0c78f4f06520c7a171c0130cea0b8a18fc8eb04ca3e1c53a8f8885c71aec7c34073852e00ec03e8f6b1ac601cc171842302b20c7c1a283638cea12dc4a8434582b201f47b582cb1ac6004c07784ad11910ca60ac88eb109d0c7e14a829b18fa12dc7b342e38026018c18385f70c62143408d8f66859718847b242ab8a2a01943f9886b2006216c201910b1006104424a8c7d12e60f141778bee852f0a5c00fc01f05c10a5e03e803b052e0aac3128259044e0bec0c2801304a235946b48515208e35b41248a6b1ad50aae03e803b052e06fc7b08d63002601cc2f78259217a089c11482fb1862118c14a880302b23edc63e905320aa0ba40ea41ff906620240df81b7035a0a44401822905f607fc464424b8556088c12588c8855708a463282fb0ed2089a039cd63002601cc05442979ade004c7b58185a21202a641988090bde096485e822704520bec42581a8810f019400985490f7e3f8c7c1407389724424043403b807602a40c2807d00e5041633a8853150d01ce1d289ef03ae094414b809500e6041414a84b701fe03f41558bf104dd0a5e33a84b70236022c4a8850d09e239f2039c25108fa3d3c6b780731efa018c1714105812a022c0828621052e0ca40318344852f34d40318328820b35a474781051eed06163ff807d007602a40eb8185063e0e9414b81671d163dbc80581590c4204bc11482350f960bec1888af3032e0a547db88b3029a0b0c37987e682cf075c18f829704a20e941658259217a203c113822905f60c64618837d22520a541b6905308921c5c0b38ff4868b0e54746429784a20e9473e8f451e920564310812f052e0a547db8c7d20a60bdc1748495068a15347a643458fce0532170c259217a1d0c170847b044d0c7e0eb83a51eea3d3c74a801b0ffe0b2e0ac812f052e0a547db8c7d0a0a12545198c4503862fdc8994185830a1ffc128830700c60e942a48329052a0b2c18f8d650efe1e2c7b681d11ee50c7e031851f0fde14642d2847f18d90b2e2318f44830b3dd40018f4e81f7050c6618c8e81df0e341f940a980fa00ec0c281d701de1ffc07d81d70ffe09440458e9104b242f41138229015103ee183806304a21eac18f40ef81de01f401d81d7030a03ec3b580b580fa075c12883a505963dc47458c6b1ede18843a0800f02b204bc1148911082202d420542cb80fa075c12882cb0536076473e8159052e04ba165c2511d2205640978297052a3edc63e85050f450a5e1148c31035a0bec40487a1044d04be848822281f71dac183806304a204bc35d8521065214747b88297052a1fc428c847f0a9503be03e803b030a0e9407789ef00fa075c07d834505960a6c1f4875906c6022c7468e8f1a6a28743a081ed16be2ccc2d082ed05610d8e7a38d551cfa436429e905908b90d167b68259044e1ffc17d836283af109c0eb8c6f106d03ee3ff847d03ae0d140ec8f4701f635521a2c47d03ae0b2e7bc8f7f1e960eac6b541d7874a109c63489ef188a075a077c18500c60b2c07787ff060e09b41a242cb823a20dc0eb40ef9ef23d2c00d87ff01dd075e1d2842718d227bc4318202830b3e1c0c28f7d0712) (ReplayFast.packedGroup 6 0x4de09b8ec10746177c0c48ecb1d7e3ad40b78ec8826f04dc14982611d96140c7fd84e711fa20c47618ebf18c23b1c28a874108d6026432184850e3a104c24e8499099a0d22149c055026e45a417d85bd1d6d098675f8ecb1d8e14542ed813700aa190c130861f06120bec6d984950646414436f88d3114d080604b80550bc60c7c10088ed05262d9c87f8197052e0e64894833b17120b86224862f0cb10a5e2f182690c42084c78d85e305c10a4e0df81d705d60fc41cc848b0822109c11482970c420a4c6b742978bc60a5c069850b1e461fac7c242978bc60a5c28587eb1f110bae13486210bc6138c1758ce3068909a61348f6a83af1ab40cf81d704fe32ca100c31f012e015419a8329012e080431083738bc6084c78d43459b9a1ef46b1433b884a10840e68a84866b0ca404b8f6b040317b42f188ed0732122c0ff84210402255c6c78aff0a1203f4151862f19c21952194c2eb04d102762f18b67032e17b4671862f0ef21954219809c863f025c02a81bf024e00aa187c62f195a0c16113823306070c440cb42e399c60b8c6e042eb8c42178c32282e085c700442a242e19e3a14541308ce31b810aae0b885e311da18bc1cc848b03f210841198ce108922a3a14bc5e31e66354c1cc848b19c6139c20882291b8a1f04230429389663762093c28d024e022427b42698c4619147934265898a085c0cf86a7055e184c143826e84c3018456d4163870a058a125c3a90fad030e00880c284931f643b0424582e22152105c01d1145075e157833482e3082c364414f8392001a084c5cb029d015602a8dfc80d7104474b840c80ab01ac02a8ec0813716a40844055800e3acc04d817100ee3afc0328eb500aa3ae40eb8019002a36cc69f86190b0a1e4408a905f054e12547db8e4f194a21f480c826883af01dc75f851f20323b1431184150e96100c1258ec880ab01dc75f86730bbe047c12b805482e33b2c75a81711d7e09941248ec91d8a0aec2e3417180ca14540b88eb90a2a0f2476241718c4a0194353824908223b2420182bb10d62c020b7c781110611aa04dc09b04c201dc75f8eb502e23ae400c8db303ae3b240b78619062e19720b8c26100ee3afc75a81711c9e09140eb8ec8848b01dc75f851705d613242448ec482e30c5c65d81550c5a090c76482bb1f52204c267817081373ad413080771d7e0194763809b1d72127c5ed83f50889026e13080771d7e4424473881500ca3b1c63087070526393c2bf8a3709920bac764879705761c0c2658bb91f521a14122809a85270c5c65d862d109905c6896817080671454019426184c23ad213ec5fb0c6509960368eb884c33b2c422870884af0fc4286851708460c5c326815484a30c2c834424b8a1a145c1f58a40842b16ac224885e840306bc6d6909683ff17b43bb8b7683f3108421281cb93122ff40cc406b80d623ac0038eb303fe01dc75f806b1d8a3ad40fc84b503962d020ffc1ff1d7e001c759806b040219e475a84b5091e132476282b90d2e07e2100cecb1d7e3b1c0038eb300d63b2476280050f4e3ad415d85791f52393c12184b50446432411480ef161e36ca0ffc18f00d5072e264857080d7001c75981cb03fe3b2475a887f1c9e01dc765830700d6143488941ff9d663ad415d8ec500ee171c76541cb800e3acc75f81cb03fe3ad4762848d1c9e19ec0328eb90d4a006400a80751b6634fc2c28619057205b43c8837d022a0cb426484d509a6043c0cc87dd1446038c409805b1a520f4a0ffcebf000e3acc7648eb503af1e0484a8ec483973afc76581cb1d6a3ae40038eb31d8a19e403286a5003236cc3878e4f02b2314c5e68c8e83973afc76580071d663b2437e8eb4833712ac627418f9bfe20da0c6c0170bed061681d840b225610845c04167801a0b820a6d0a322e504de3578840826b109c3a88c69081a33fc2248565108e151a097c907081a40ec224860a816b107406940a99a3a1884691408b9e82188479e40879a621884697408380ba1aea03ec18d00d501ce11482fb15e500ee11482fb1861009e0018e18803f37d402f8d98800f007c01d8d3f010601cc7608007002a004475c83291b65001e01d8eb51bfa34fc0138ebf01060194884854910661efc2f78259217a089c11482fb06220a4c14882b3052a07542ad82f31f6e03dc6d9814b000d01ce01d8eb500fa37f469f80271d7e020c1708ecb0c4a06fc28a8073002a004475c8db3055605641cf89011d8a3b1c48e82fb20b20502041c03b00fa3b2c0138ebf0c4a3ad46fe8e4f060e146c0b681cb15f640ac3f9843b120229dc3914027807634fc6fe8eb5004e3b04041887f18de022c76484111b66017400884b307221d9a041c03b004e3b0469f8dfd00fa3b2c75a8e4f0106005441b8eb881070c1c3c585f711223b22013c3a5007634fc75a807d1bfa11f40418e4f05c2009c75c8257010e36cc0ac8d110f9604bc20882fb046a41640a1850d17ee411c89891731d923b1c0e88b88810f0e9402e8549001612047dd83ef1d923b1c0e88ec30f8a3b12013cdfd1d961d140eb850d0a6e36cc762805d0022188409a851d1d92009c7638bc105f608941139177112e42ea041cd3f0e8e37f476581d71b660044231403b81060e9c01d8e0f010e3c6c03280a913de3534009800b10b202d46e083291e423c443528a6f0cea))))) (q (q (q (ReplayFast.packedGroup 6 0x109c2458229082203d209ac3990842178c4768215061e255c4c4905a82670e64210848b15fe178c47690ff067633841704109855600aa07acdd31c4e12cc6b440839b1237ac2598e46805700ac1d182610056020c353911f084a177c26281cf042e04240d3802b031a020e01583a304c200ac041842718d2103410180f50269020e0a8808304023dd47b68f6f1b9e188400b8680803f04cc00f4151810600ac1b982010712176c0d78411089208542f3903b0a1a162c32d8243038a05440998e3d1c8238ec1368df4838b3cdc79d886f1e6905462e480171bca379c6f1826d1b51020e01583a301060984353911f084a085c2ef84c5039e05440c681a787da16ac2838459020e09bc2d082a7017718bc05d8222831b0dcc353911f0bbe13148048217089208542f3903b210a162c32d8653049e18bc3068c4282a31a9c2128217098a042653983df039a177c22488db02120612041c3a3005609840414087834e3e8a041c02b010e020c2138c69081a080c07ac589015216d4071854702b209ca054c58914ba262467a83c5009203e2041c02b040202a410a837301ea054400b86811e3e005c71280831ef105463018dc081eb00cc3108391002e374a054c201015203d41a980330a32054207ac353006614640c68621060e3c82054c02b210a021c10081bf0262179c53983730cfa125422487772076257432d850d0486097416386db0dc602642418879103221ec7d88883038a02a4005813d0d0502a600b81a50d1637b43108de8810f00ac09a820101ea00ac09a8201072a42140df81310bce0dcc33e8777089240ec4ae90bf0cb61434335825d0736125424188830132012c04380a9002e0dda1cdc78f0c1a193a1cac21506e603d216fcbf5188103d607a88b707220b7c28543918c421a0c7908f7f0106374a16fc04b2062359a07ac0f507220e5470a808705be39221cac01700ba17ec34391031b090e466e28d2305be37b21b9c5db03f206ba0b7c203037e008a0a8c4e30a16139c04c880b0f4e23f40a890311882005c121816f1ba905466e881511c4906363108683031a374a1a9ce8d1be6369409e86bc8693080c0df8271a1c6008a133c24d044506266a786e91aed03a63d98444805708041d1802b01d209c42ef818904ce3e2c7c88f291f1e0aec3fb83a084cf080407482710bbe0e8c0c4802b04ce3dac0f28f1b1ed22a5c26786c5077e205438a8bc4866f0ae4160846484cf177c1d18189098a3e5c7958f950576133c30a8e8903161a5c1cf881304ce071c0f18d7284e30804074827106533d9c5728f1a86473cb45728f9884e300ac0748f6284cf085c3538471098a062c02480f902ba10d20fec3111f6e04540cb41a795ca3e9207ac1a703ca03d20d3c4871b0903d628580ad1016012c1218cb701e903a601582010746069c2ef818901d23dd478e86fd1ee503a607481fd0c4a177c3fe850b0002019481882671c4907f67be8f8903ca0f0c7c140e9842e1a9c238841107da16cc283850904e207f4312848701d234620fec6a7082213144b9810703f909c66b78f271efa3e24009871e83fb32fc01041a7805608040d386cd1ed9069e100802b0066189428187e30a1620d427190031f8a3f6428a83a90c3e302c272803f03ca02b48188243000205bc5e48a2519ba33647bf8455083215ec847416f8446089c11482fb1732069a01fcf790dd23c7a019cf271efa2b947c3402b80663d84019802b098a29cc19b82011aca3dcc78e81e30f3e2ee2019c02b040200cc19b84c514e6085c1e68d631ed23c6c0f180131772205440987bb1f9200fc1388b8c806700ac3538411098a29cc19b82010066145431285e70bb607f412f916904460bec1148373115a35b40b78d4c83fb2f9424380651a5500ce7c48f271ade0aec0f181c70f4e42547c1402b805608040198a7306a612547ba8f1d18d61ba441588190d1a1d047b74033805608046b28f1d18d607f2015c20100563c6c7b38f6b053607f43748d63105629cc40c84950d1a1d047b2402b8402179c015834504020d541918267065229cc24a8033221601944418e0f0e3238a2194c26714e612541f082011e4e3e1c716829b0572019447186370dc6005c5d18dd9041e0ca412882b0805700ac31283488057179c2ed83490a2a00ac12f916904460bec1148373115a35346b58a6b1ad10dce404880510d623f439187630cb610ec22783fd0822406a015c1bf00550d267938f8705be35ba1a2c6250c463e0a165c2cb1ed50cd60328e2a807b19bc36d40398f6a1efc01e8039079a04441e380f70822449a07acd531b1603d46c2431f9646113c653430980c21ff2134c1f9059222341ec898884cb004436041d78bc6075a100cec5026f0e8c100813704d2098413242eb808e2c5a132c1bf00a209a424582290732104471680d31c51075e17590ac80a3014413281d685d718d4378426984d20bac310831e85d73e4431182ea84d30c2419a82690c420dcc1d1861f092a223453f84710e92187c24a888d14fe11c42f185b311b90cd633286451c1d0c26184826885c70b8c6a6420d841a0f8400e8b8a861318841b983450a2a18842f18335061239ba1a2c5e311da05c418743358c421912194c18b008e3eda18fc6451e390bae3228f3a852f084c7934293883632fa09bc055074604dc130cfb521c5) (q (ReplayFast.packedGroup 6 0xaac7b7410b80f600ac7a282b919162c046e78ae902163a2a03dc07b17a200ac0f482151ba60064030819c83d308547a44191887a188c279407b97a201ec1308191005607a433985e10d5a067c15788ed0466294c1398f651b9a0ae420e87d10f2243fc6b141e980da07a47b2426180563d0c15c83a519162c043d88dc7046608dc13087911c2e0a8c2fd8011052635520f4cf671b9a127c32f8b0703d23882149d0ff022a0a4a155c06100322a0a149c73b162d09ce101834d162e042e18b810a84db30143fd4269803210f42a442658c6a0862126ca9f0c5d091611c8a46842b188c3844207953e065a100ca9f123507be3178a9f004507a66488e8883af10ec57741cf91da2d9c87f8196832301b47b1418d893e1ee20c4c6770bda40820c0c35f21b904ee8688b9d10ee374209bcf671eca21dc6e6413587061cf2087c0ff01ee3354263832114521b72073c397015903567c28dd71f0221dc7b9407b82e2177447681090f2100de00c86c0806705c42ee8359048a2d8c50781b8805700ac02280331c8a178c02a867b205a12d41d18fb512a2097c8b4813b044625045a14033806e00ac022803300aa0e8c7618fb51d6a34fc15c82d1166d00de015804500663b0475a802b00ee011475f85db074644dc76482b915aa1e0458088830fbe2174242810f084614340b58190806700cc01580370302039a019c02b006e09a42d4807b006500de0df802b0bc6338c0c48135026e178c476802b006e06fc1d18f1d1a1603540158f1f0bc6338c6e08d4d002206340e5c6231e41063620287cf0f0a39ba09bc0371e3504d62f188ed19c600dc0b881271e3a3c6c6a68dc1002204d427d8f20826b0c3c73741338fd2303c65240c39c6a030c02e8dde82630a8c6794037837e00ac2f18133006e338c09b4037805600dc073c13501cd00de0df802b026604c42f188ed006e035687f830f01a900de2f18ce3031a071415d80370c4635a46e98e2700c2099201bcd631c4237347b181eb002200da0e2cf810c463da20c6c5e30a1606340c7c18f0fd60cd2099c02b0bc605c447681090266065c01983130bce1dd412e8655007a19a422885a90b1244920d3c2bb04c9063e3f5800b1ada00446eb418d8fd63da20c4c133026d06062f18399084a1084245807b04660cec4c48a7f07b603f4151824d180a089a09bcc91026d01ee2d5807a8277097c09d822282a310ac631413b8cee0e2c54d83d315fd04de2f188ed195a08cc3c890ff0546075a099c8ed02e204242e1878282630e8c01585e31a1503d6476830e81cf122c11983990e2e108426d85e311da1e441be82a3215a446c4c4817f0a6a11243b9859a80a30a8c02840d58bc643fc4768b670c5e065c1898775059a0dac0c088890ba241ba061cddf105a35e2028c0510372336c10c4051846633846028ba4807f0774061403d8c5e196a019c5e311da05c41cc842509160dcc1198ce10a6a3014892402b806602840158033007e12d453f8cb90bc644d41d18fb500a2282c01e40ab893621840db409d9b2a389c6f982931c59021e1a282ca80a312d40818dff189e012c827403f805600cc2f184b514fe32e4238913500a200fc01e4051831e00aa027c103104d00f6073804f08e200f2025c385189e05a417780fe807f07bc5458434807b013c66480aa806700ac1d1803300aa3ed401e8385071a0df447584b504be45a4111831901de090201ec8eb096a254c576904c806700fc015803d006623ac04384d11f62012c7928b211e3d012e04380d4807f0e8c015809d1f6a00f447580f5009500ce01588eb007a014433c902d0a1a021c01984d10a063ec47e4803f01aa3c8479182df0c8503562818fc908b600fa043c6230c4a021c3554051805612d433c848f09aa134c816803d11d60e8c04e8fb512a215940cc80d50097014402540d592ae398204ec02b031e23ac01e83291ec5014602883230c421eb2028c1e91f2500f6015803d1f7217442ed913516560f6425a87a90766097c02880d50156072c672858b0cb5014681784de8097140c2858fc90096062201ec02b096a29cc01cc1bf206d00d626f80d4805706fc01580510056178c0d08137007200f404e80f5026623b48b4813105f600d47b241318bc623b46568ce322d2097c1be82a3063242b4179900d01ee03f409d84bb063e032a01ac5e3061e3e0c7bf8f2116f2189401a409d807a00ac01c85e311da068409b90ff01ea178c04e813102673e347d08f350c4a084a098cf651eee3e0c7bf8f211f0218945dd40f58746098201ec02b0072178c47681710212065c2e191690bce04c46568ce106ae196c33e8655089e329c874803c807300ac0d0813700723dba041c5ed205e1b6a01cc0f50056068409b85e319c600e471886651c8e0c246ce4039805604cc2f18ce302a203d447681a1026e063403281a7061e32b41518229215a077417980fd092a0d2c6c48deb01060044068803907ea13ca0d3c0650bc60d2c7d18d891bd63aac0f5801101861dc42bf418d9e5a37746ba8f9300ba00442b4415181ea00ac2f188ed034204dc87f830f0bc63a3c7b28f8300ce0d2a099c02b0bc623b40b88109032e03d409585e702620c3c317867d0ef2195432d866908a207bc2c782c90c2219bc0dd86db05a6089a084c233040e06e207ac02b021204cc0d081370732) (ReplayFast.packedGroup 6 0x134427180d502763ec408580c3155206c2061cd4d0a161e043aa81e901850336028806d1c1e37047908f27003209f204ecd4d1e3e3c84793810b0c6502667c486211f01022e11b8fda806f020c02880e7019a026480881bb03ba00dc10982d2806f0a3c33280370d56022c3868e888133338c07380cd051e0abc028808716f604dc5f28099075e027201bc2b9000600dc6d340cd81ce0334476820319c6043c17581ba821f033407390ff11da020c0288295055e18bc11382fb038a1a0c036808b1cde3c8c24f8d0e81cf07bc066c8ed037e03340739011037606f458b827f0c6a099481f85e719c204f207ac40d20761c5c22481c301fd039e066808300a20a54157816f010e2dec2858bd7106a3e145c68f22819b23b402881bf019a06ec0de81dd021e03d404380e7180e33e42ea903481eb06f40dd827f20220144015807101ea05c417a82f319f209bc07b85d1097a15ac0ba840b0fa62e242d684590ca5043e06681bb2022020c02880f502de0bcc04380fd026e142c271849507ee063c0a240cd91da0a8c18740838106043c7da801d0ba6173c2ea81cf21fe096c111822719c20d5c1ad86d90dc2033427e8794821f020c028802b047e00a6014815b030217742f085cf0b9a172c007810f022106061c281150da22a7a087c181040a2dcc0cb810f046e437a0adc2a90366198a014c5e10b9e003c14b82050362056c10481150ab21fe42dd850100b63edc014415b8bba17842e685cb02b606061b3818082b717742f085cd0b962dcc0cb815b021d06c610285e1086e088c11381a703fa06c408a85590ff216ec280802900b50a5e15182a9052318bc0d3423f810623b40e790ff047e187409a81bc851f0dc42f28e88847f020c0e78051055e08fc12e8295044e0bec0e2808700da091679086211e4d071628588350522071414b85191cdd08fe04181efa1fe03d20e2cbd71e4505261b5814902821dec44a41118bba10dc111822704720c641ab8cf7162d020e041825f010607140df805103de17740888223047208864e981e7810e079c24f87091e4507be0889011037606f447681ef162e18d42e18ce1044e143c7e5904c83df23b40dd901103720bcc07e849521c6021c0f3c13702260f920e2c08305460aa42e181c50366088a0e2c2a301060aa42e18295037e014408890e3044e0bec0438ce30a1620d41488137052e0b8c79041b98b86069e18282228213170c084818996ba065a041c0830b9e06fc81a412d99aa1fe2041c12d010504f601e8ceb209904b6028816f010d020e0df812d037a06ec13f81dd202204f431a8265197a17a405682cf04860acc0b787790caa19a4547860f0106114204ec4e3026e442404e413d837e014409681bd022206ec0ee802b02de04f40b882f30ff202b42dd8ceb04862bfc55b413d8376077465e80e78622039a096c2a3055204b40d9891a825b05bc028808705520a8c096830f00a206fc09e837f026a08640dc413d8c5e0c640cb8233044104d631785ed0ef200f45a78654825b05bc15482a3055e01440df8109032e008c0968b7b17ae3c8c0018e90825b17a4188800f0baa08941138ce106ca0d7c36c86e102921bd48b841138032005468c4111855e067c35685e10ce20b6403d40a7870e0e14154823f159901ee37881e705ea0a3a03cc3f920a5014603c870b00a101d646f8e2480a301e403a867b005601442f0848d00f63c4478d8f211cde188c20a806717ca14342488af7168a12ac2c88a5e80f72f440288079091a177403a83a7005601ec38486231e92374c7bb8e8f042a00640308c3b1ad23ed471386cf05722ebc155407b80a201e424685dd0bc201d41d3802b198a3d8c7b38f431b9a3d947448019083a017c61d8d631f6a388432f85830bf6125440a80a70096313c0e2818902221b92028c07900ea19ec01581bf091a338c4768169032201ec7888f1b1b82105c67780511e3e383c0898d4d05aa436c2be407b80f201d42468ce311da05a40c8867b037e04b409a805100f638846ca8e250bca105c61d81131a5501ee03c8075091a338c476816903221d5c33d83a7027a069c685811303de01ec6e88dd51bae324c68c407b882e01ea0f7ce911d1a1afc6498d3480f7006403c83a70a4201ec42c8f7b0afa0c9a0d3c13d1b9a0ae401b412d80f201d42468ce311da05a40c8867b074e00ac0df8f431b8e04b409a80511c2e342c0898f4d034e35520c8c4b72029044e476811280a301d42468ce311da05a433d83a71f6a0d8c2748051046609940dd413599de01e2089c1cf06261dd409a407b8032044c3818229052a09a203cc07900f63c7203cc0790e0a01e4165807b037e06442f08e0f1e423c8c24f865f1b8208e4111861903de080a0c8c079040613a411988ed037e1e4487f802280f30b2c03d82d10322178412280788323338c78d80790d5a0abc1148dc11e42018420b819080f33c6c6e08f2100f23c8a168c2cb00f63c6c168823919763c842d78e6e85a73c6c168cf21100e188c0a2c1451b810b2e015807b1e210aae0b68598852705ec828427381b24002130ce2f1bb601740ce421b8032005468d4215882a105c6e941e983d20f9424f8d1f0556361a0f4c3e5093e07a46e9906118a907a6311888704360f3c0328e42821707ac1e7837880f700ac03d8f4502163d8415c8c8b1b9e))) (q (ReplayFast.packedGroup 6 0x43fc13b84a4816b17bc778808b8b5e3bda035c5ef00d63b6c0018ee480d717bc2928edb0bde174416b8efd0bce3bd477285cb1dee18842818fc900d63acc04582910d5a0abc05a819e80d7006c53c87c702de01aa03ac07502f206162f78ef282f317bc03a8ee51df2127c2f785ed1df6179c77a883d1db501d62f685e7003e01d47a28eb91e8e3d347f58f4a80eb01d42f3801f1ef217b476380451f0e07947c283bf0c423dfa03ac07502f206140f285ed07f6063c53081d91ed1063e2f683d51e49061624f801f0bda0154764857722ea34fa0bcc0750bda007c76080451eea3dcc16083a1025318847b7407580ea179c7b640758bda179c00f8ec3093e006c7bd807503c6298478f40758ba601d45e185b91105042611186590506042200ed0e3089a04a412f8ab3003a1cc432c8289019105d6113910d207505ce72e8e6302e6399a0b8c6ef081905be24a829518fa36e20b5c4b70cea2c6c1378559172505a60018e5e82b736e402e8e06809705a410b898901fe012c158415782ae37c402e8da082af017c6c6414580aa005441d40fb82b214f407d413d82b231e41b1413b8162037480b8142820f404c7e0812518fa111c15040c7884e05e203dc26b0fda031c2a1403d891608dc1cc8425084201ec5b78ce1007901ee1cc8287091608dc21284210bc201ec2e88185089205d425f8459060209bc15280ba80f7122c1cc842115fe04ec11b8425074a17842eb807b054a2e8467082e1097e041a01ec5e7007a11240ba84bf17f904ee2458237073210842f080cd19c20b8425f808080df189403740c781b2007422780c6827308dc13640cd84122db2028cce30bba08e411280cd070a168402840cd819a080a093c4110731048e61f8ac90a820c5c0aa86510dd5043e29781d281eb173467140d58a2e04e203dc5e111fe01ec85640b585ea33e2052c20d024d01ae0358122813b1d04310815709e502061e5909707be255a028c38706622b3200fc01f0056035478840398c423d2200fc09d01ea00e400f80511e4e3c840528239153e02040878f1b0d6639ba052c09d00a203d400f8f271e42188428188390bc23c8c2ee8f1f0aaa23f4418863310ae1d0464c8c950b9a06846e08019014a10741da849501a618e4248822b0bea17e42868689123a0a74167409d81ea007c028809d016903d601c801f074e014407a8239001e2a7c08780cd0cc5043e04582908103312c040866281eb014407a80870e1103d607a8051021e021c109410f803e23b401c90ff16ce073c187810b021d03d6028801f0072312c08580810cc606cc07a81810a4633842e581750079020610182a9046e06d41128047010104de0d98180821f23b400f91291fce18bc08480ed089200d40ba410b822e042a04ec8ed095e0272085c5b3033503a68288fb702d62b2a04ec4b71dfd00e6087802b1e2200e4087805102161774074809c821706fc00f810b021e014405acf231e4e3c842748ce3045202d46e0410f8072014438490e3010d042e349875c8213102c54784730cb100e601c801e81cf12dc356819f0236064433a875b067a24a200fc02b003e3c4400f80d580a200ac3848f490c423d3a053cf191e2a190c78b40378d9612a2014cf190c423c5200fc0510052007c11c80a7006e173c331800f019b3f0c020890c814f007c11c802900a206fc053803799c6007e014803700a2035407385cf1f6a007c09b810900320332073c029006e014407380830212006402f80cc8213379c3108de281cf00dc01482131b86091c73840d58052014407380d501d2097c8b490c906320df403c40d581ce014401b821b0212438c06a8de31f1a01840854109806e084c78e40cd833a033206ac6230c423e42066cf3b0c423cd2041ce9f0c423a6a014c0cd005244144768108805306fc04580cd00a200ac06a85e100520b3414882a30412045404182f881ab07bc066c02b019a08e469380d502b2223c08780e901fe03dc28282c4819b01440668087006e04de3848f1c81d306cc1518266819b033407385dd13a503360288349010e00dc07380cd0692086c0df84e310ae03a40dd86f105e603f424a83b70772319c7c584151f3d03a647682a30371039e1a48037043601440738f750c4a03a2085c19d1e6903a601b80e901cf098479440a78bba029a06ac239111e4004061c2630445020e17b88f10ff100de02881bf006e039c04185cf0bba3ed40858239014f029c331408399c623b407380370106014408885c30186073c7da801d17c6089c1ad80c501aa067c157804d162d035626e826b010e2dec1ce80d48187039c08888ed010601440618079055e021c5bd87af01a901e603c8b1682230a8c31a81ba81cf00dc07382392002043c2e782230166003a087c23902b22bd447690fb1051039e01b805101ce042e2f085dd220a0882073c03711da039c084d0ff0371039e01b8051037e030c0668087022613447d881e70cfe1ab40cf82af03ba1bc40e382f505e633e407e87a5066d033647681710211030e871803780a206fc01b85cf0bba030c0668239001e198c15480a71f86011c0da40cd818600dc2f08051019a0a3c0438b7b026e08545f240cd80da39bc6e08f211e4e2ba431940c38116030c11c9001111e088c683827b040e098a061c0370bba17840418051034200ac14b80cd010e) (q (ReplayFast.packedGroup 6 0x12bc07d816b1d5104a60b986210251060668c85fb1a5505e61e8817282eb0ecc4ab828c82e7007c0848055003a38b40158f4f003605cc7ba8f27033a01740318dd901f63a520b9c01d1e4e0074015806d1e9d00e63108dd30c4205cc084813700723c840ce806d00ba38ea0b9c10f0c4200ac09b8109003a05bc74786830f0e3c820b7c40f0a7a31bc221869a807300ac01c8172826f04dc310810900aa006c00e814f002e05bc0b9c01d00563d3a0b7ceef1b7e05bc6a441378212015400b801b029e04dc6a38dbd1dd605be3a88203084e31a409cc0a9081904de0848055003604a60158f48821300743828086803b00740a7801d010b0644025406b809607d411c8920809710fc0d8401d809601ac1d28123003a08941139169046e18bc151800f0302008a00ec06b00961c2c002801d06260c340918077010a04240e78d42821317741018023015e087412640af8f260422042c70b000a0074097873102ee40ec32882030446008c09b8ce0809701ac0258055003a45a2025c08500d6012c205840d0ca21bea025c70b024601dc002812f02ee0da43b78705175a13740948773015e012a097c72f0e5a1c940ba40af824601dc21285290ada10a409781750492055c72d8e6905f61d9a025c369015e143481d8ff10ca243240258e5f025f05bc76d404b884e0ef40254129859a3b7c7318e0b19e23c32057ce5f074a02bc00d800f004604a40b78ed88253109c1e0873312ad02be242888318da16040ab84271125021604280ae81e33bdc1178db8815f291c02a80f1015e01ac03b822505f63b9403b8d431db63bdc44d87111b7103c6057806b0e16001403b8ee500ee047c77c40af948e01ac38580f100360ea465d8077015e397c001c0031db502be65d8225148e412c111824f000a090c03b83a51dbe3c247318e0b1e1605cc0578fe103ad03c600d8cbb00d601dc385867f0252006c1d483ef03b2224c2c08e5a810b01ac03b8edb00d601dc77b806b0e16001438280850316008c07881af067604e40e940f1823e17342ed910f043a4292042c70b00ee048c3828055000a08a407882fb061a412c10e8173021219542e690cf03b60a0c1b786090482080c09785a70046045c286805b010a03e407b8495052a2f7c5798ee881e31c2c3828055024600141d2822704ba05fc0b985cd0e6e1cf42b1833f01e222ac7cd862f0d422efc097417380ee0e944389067175a13740b98ef302df0b344498003154904e62108535080e07e488c412982f2398c0318e0a80ef007c03b406b830a066c09c816f003e04a40e28d15007a007c0358dbb00ba06f400f8dbb01322af41518a9f038f08a413441c5862e0a8c0c041bd8bc643fa094c19b02de007c094418582de0614872901e837339943118e88830b05bc18681850466246a0cdc16f087e066c0d8c1850c0d066e0b78191870a07d42f790bd04b2426c0ea823905ca063e1748b16830b0c346014139839205bc00f8a4704be08e4119813902aa04a47da85cf022105be014816e82f3204476f403b853600ea0b7c14f028b05143118ef0828b053c77b41299a8a188c6a340999dd6188c77340818c5a0892014c04500523afa035ce0d0c46382201ec6231ded00de014801f008a01543f2916880530d1400f80450c463b12002c005005600dc2f7800500d61b546dc80171dee17b477d80290ba200f43108efd0e0a0b5c76d8e0703f6397a01ec0370bde3bdc002806b0daa36e411780170052179c77a84e30a16202c4578d43007a30f472f403d8b9607c401e8989010101ae2f785e7005217b42e885cb1dea3bdc778862300d500ee8b4803b148d00de01b85ef1d65022e7338e6501a639aa01ec4490a6e40ea018c21d00622d8c47f40378bde001401b8ef10bda022c77e848b073200f411484111dee034c77c408b8bde3b6c2f785d1000a00dc778808b1cbe17b477d870509b62eb4166888919e2381a045c0290bde17b401b8ef10bce3bd42e885cb1dee022c16b8efc81171884035c06b1db500de2f785e71dea00dc2f785ed005217442e58ef70c4601ae27190031df62eb415e855117762f0c13c86e3118a3be201bc5ef1db500a62f78ef300560016014800500d6022c2f6801f1d7a01147ae8f5b1eae18842204029800a17b47a6800500d600a400f8eb9008a3d3a014c707011600140358029006e189423b40298e0e022c002806b003e1c1402a81e5013200a41df4099857600e41d04037803e3aec78981e5057600dc167408b800a179c7a340058bce00147b6806b000a022c04c80451eea40c4094850a81330014035801f1d81022e00f801b1d810016002806b003e17b42f385d3016a3b247bd804520620264285400580d6007c2e980b5000a011403b80551d7e097c0aa8eb50846019c37f400580d6007c2e985e70116051476180551d963afc8b48fb50a2a001431282fb1a7e1e9c268863d03d60f3c59b88230d7218020a2c145010e1d2a0a2c5e71e363c7c00f85d3016a1f3479340b580360512045c06b0e0a007c02a801b0bce01b478f9031048a142a03ac70500a901ae0c285ed0bde3b9477d806b1c0e097c8b4870505f63bc404585251db6055477e86250a2a0bf2035c1850bde3b942f38ef500ea17442e5806b1de2019405a85251dee188c20a83c917921aa42868efd1a860c5c0aa8cbb04ae) (ReplayFast.packedGroup 6 0x14c1d28abb04d6174c0108069004a02b411d90c921160894604805506660cbc504808d12ce26f40d7855d08f201344ed894d09ea0b6c0a640ad801a18bc05689810b6e05ac0b68e06814709442c2862f031101ee0cb80e1046a4002029c61900a6161408a879080a7186403d8791001a038466d805280f7009c1d3816b00f6381c02a85d5074a174c1be80c901b200840b680df09921374062876f0db20acc17382e5014625ac0d2896e81bf0e9c1968bad12f9036603d8538819317540bf8343030e0c5c489407b804e0e9c0b580c906fa06140c8807b09ba2eb44e3811504161a3c4a5820f0202452c4be8fb7030503260758821046102b6864822706b6065a04cc01d059d02461768fb680af00740564027804e015c03d8099001a024417282e905ce0164233807b01220ba400682e700a6038c02c82e5018a01542ea85d301b21b5c006805301c60e9c1d285591f6e03dc46780c881b301541d383a5145203947db80f701932dec5b581ae81230244062c00d07460bd417b86f90dee3272048c3a7001a17542e986dd208628a426c84ff09f2171203dc3a70baa174c03d81910dba410c26c90e9216501ee17a82f70415015e1d3816b09ba0b34064801d004e3c9476482b907423dec062820f022a082a013c3a702d6009c1668057012203647b983a7074a3c947c48f690572145403d89c881b30e9c013816b059a1374064c01d074e0b044e384cf0e963c72048c3a7004e05ac16684dd00aa02444e380c91e4a133c78e40c9818a007439383a7074a133c7b0842d1c45031600e83a3074a3d3471583dd1ed1024615c82c11e49015e04c8057012203ac809409180ae02641bd80de80af026402b83150525015e04c80d9001a015c07580c880af026402b84690249015e04c805707460e941c3809102c610ba02bc09904e6047406c80970e0e05ac01382cd07460e942e98025032e094c13f82830416015c32a8159024a041c08b817305620654394867f0be610c40a9895912aa07044ad4027801a009c0bc814900aa0364062817b02aa05ac16380d902bd05260bc802702d60034022814901b203140bd82c702bf05840dc82fe829305e40b58149058e05644584149808a05e401383a70baa174c89c814902be20920b0c1b102c222920d8c3a70baa0e942e981b082bf0e9c2ea83a50ba6057c0a081430662024c2b081b18a8613842c386e082930e9c2ea85d3227201140bc8027074a0c440a44179804e05e404c81b082f30e9c00685d50ba6036480980c502f20da481941b1804e06f41d283a704d606c45bd82b9139106f61d283a704d6174c01085d5215e26d40d882272192088c4e48319046a07041ae89910db22e443078654804f03ac04c802704a218ba075d08b0b85009e013823b0c5d009e1d285d30042009c112866306660cbc049808d082203aa013c3a707460e9403180671daa009c70840eb80aa0e941d3826b0ba600841d383a3074a03dc07f80eb092a06bc57c801b17b506e60af8275154106c611390c904460d5c22541af937a26440d189a4833b0074612419b882a3bda0c8c2e905ce082a0c7c0d9001a0cbc0c28bcb211a065a0c2c2ef05da082a0bcc00d06be0d84062417387460e940a38c210ac211a4217416b8b9e174c40f814e829b0c942d14145803a134209bc005023d04be00e84f2825700742714121803a121a084c01d0e11034600e86c6815f078415a8ac28133007c0228054812b07dc0dd4085803a1112035ce0f0bf6370201ecef322623be2014c2ef05e606ea00ec029007a048c042801d029e01ac01e40878b7616b44ab8398810b00740a780850b9600f402581f5070a096401790bc810b00740a7803d00ff415c0254031891608dc2f18177025e047c1cc87890842446405785bf0062443200ec029040600a400e802504e100f601e80290106042201fc259101e025401c403d8052007401283488053021c09b8085005100be0ea81b3031d00a600e802f010e04dc01e80291e063b7401f8dbb0472338c68a8d27025632ec2f182fb1e0a3c040dc8099079e018c00a8691063a0a2c25c86850c5217f201fc029007a021c09b8f03003a00bc034801100ba01fc0dc8cbb091a08a400284b9096623642088abd0c5600fc446811f052a12543468f0480ff0074017801100ba00a401e8edd0a9e1f242a487bf01a201fc14a8121051501fe00e802f00220174014803d026e153c3e485490f7e034401f84b300fe05b4445403f80d2104455e82c9215a0f3401f402f807a00a47788087026e00f400e909b039209644e7828f1c22089c6cb803905f600443b784b9005e38d201ec087026e00f421f8623003a426c0e485ef04b2273c2f2880f044e1e4417d81f50396374c0ea801108a500f6014803c826f053c0a28029810e007c01441298ef200e2074c063092d00e60a790bd04b2089c2d885ef0f260db200ec01d010e03a401c801d021102ee11b8ce10175042677e86211ded03a600e8083829e10fc85e82590106089c2d684490b620532041c14f0bde42f412c82270b6202bc8948ce106561d7a01cc1730c423c84094801f021205cc310813700aa01b415c819d1606167c52287df0452228444f8c55052a00e411d81790b0a04240b98621003a03a40418fe7095e06140b583b08107020c0318e3a81d307f407441859fce)))) (q (q (ReplayFast.packedGroup 6 0x2ac72f40259de20184042400d801a27ba010c02102b2001c03d808f004a1304020905102860c5c18885430b5a027c03d8025098a00840209051062e05640a1850d05f61254047802b000e053c02a8ef11c0e3be40328093082203644328869203220643f1809b0536321c3468f090e823c3a04dcee1123a3b8a049c1590082050c003807b004a13040109051062e150c2c585890b5a026c0494041811e01ec0c580070042056429c8041062241c42d680a7013f409c2f1809f039e3f5a053c08f000e008403d818b0a72010483885970b2616b41858343004a13140a781830136029c15881931f6d029e012807b111e0f0404784c50042001c0c5804106160e8c0ac838d11f607f417886db0cfa00145d991188137023c03d8021000e062c29c8041046a2a4a012c07b031625cc63e82ef004a2fbc0c9851114fe0432012c97318fa0bbc047905106160c440cb8187046a400401280c2811f01ec003802102b2009c04780a70286026c43984c119f5029e003802100f6062c0478041061614440ac815102fa02c44c4902701dd026e04d807b0042023c003815902a2050c2a185890b16032c06d8a8e8137001c010807b0316023c020821d1101023e03d818b02aa0c5c05e905080f7001c0108159014e25cc7db807b0a72055430c83170b861b7c82882a70a5a02dc263808f0b7610ba03dc0a71f6e25cc003815900f6026c054830b062202fc2d985670abe130c047888f030e050c3be821d032e02e417880f3016606c205fc007032a001c0538973013602a4188830b0392060c7db802102b208d410e819705e20a9c26385bb0b563124439842f0286023c05880b9001e174c2ea829f0cb5026e03d80a712e6001c010815912be026c0c4407b814e3edc4b98007004205640068027001e09440208311017e063c26382a700f502fe2d4855f191d029e0038021014e0034013800f004a045429c8251027a0102053c0070042056405385390136323c2a1887312be33ea059caff1712318a054c0210dbe41442af88a6814f32440598235000e00840ac80a710e6038c67d40a7817e029c0598235042208ec5f881590dbe050c188821d02fa065c177811918fa02a407d808f01ba02e457f81b081f7070c5c481b0815303cc04780a90f3a0664239841e81e7037405883e7001e174c2e7861a81c7157c2a185ad0b1a16242c58a9320a102ce0038159111e046c05940bf800e056411c888f02360094059c42f015316cc2b38cfa814f05640a781c9087e08e401288fa800f056405980070dbe050c81d835b20f9001e0598537000e04fc44b8226800f02cc10180bf044608e4003802320a20c4485d80bf044608d40cb80b30472015418d822905f614dc286820302b207f408a829507020a9c4b980f30816023c07180a901a2029a079c08917d6016a05fd05106220bec85d85370a1a02cc18d821d2002223c13d8411084e182c1318197022e07f41538a9f12e60a5402a849501d6029e0268cc1014d02ce18d8203004205645f18d11017e2fdc079905117ba02cc85440f3817a3fa4113402182b22ea4010853d01f602fe0a180bf207500860d786df02b22ea401084b1095603cc09d808f026a05f40cc8473017a02fc18b81b18cb21e6c32b41af81e604d47f49168826b05645d48021096212ac079813b011e0234828814319ca087406540f3804212ac25881590a7e04d40d780f3011e061c07181990a662f3436f8143068e165c54940f3804204d425884b5035e0224079842f0b5a06c48a140f3896e12ac0ac905102860cc4299838f046a07f40798914836306c410e90508363225c2d6842e835f008425884b5032b223c08d842e826b04d481b413d846a0c0a09ac3a713de001c01084ab096212d40ac809b033208e408dd00108ea223a010cba9032a04f4010815912e630041b1811b0cea2e3c1a68c7d05de2fbc2c384df0e9a009411a8251026a065a0cac1590472409c07a888f0142149c48f419382b2400401280b111f641341bf8b2e83230d447758eef0e8204720c7c5b30b5606262a18c8e830f05640478281111d01060ac86df20a216342a185b30abe15844b9808f008233ea09ecc7d12e60bbc1d3800f027a03bc831832f10a100968008041004906161118225061618ba021c165070a0dec11e82a9036a02340218ca0804303bc0ac8c7d06f60cbc010418382b222c416382e905ca3eda0bfc0170109007600e874a82f700742364133803a04ca0bcc01d074105ce00e878c82d700741aa4163803a0d020b0c01d0c8d057e00e8a3481af007406b4153803a27b20a6c01d1bf5052600e87e8824b00745dd411d803a2442083c01d0e01040600e8a3e81d7007428940e5803a09e2070c01d0a05037e00e84e681b3007420140c9803a18fa062c01d0e4102b600e87228147145455f806e8123197c70340738326102a02cc01d0ccd014e0398226809b00742854027801a3ed2012c00d001d00860a39079028100362e78ce3004a04540138021004a00340268059074e0e8c7db8973054e14042af84c6809b00840488024804f009c0108025074e0e8c08a8fb712e605641538c8f0b5216ac2634027804a0e341be83a3074a45a412f818f020d0086012838506fa014c01383a702d60e942e9802104d62aec18c91691c0e05fc89140258b0a0e9c0b580270146) (q (ReplayFast.packedGroup 6 0x4dc033814d02a6052477e886900820c1c3f8829508fd00160018ef1000a36e4003841b1ded001e0018ef100023bcc77c80051b72063477280070022005c6a18eb30bc643fc476829102f6397a003c0031de200047798007020e397a003c0031de200146dc8009092a01840058cbb062e0554003814101f203fc1b290ec8017000c77880011de600146dc806100163bf2004c0031de200146dc806100023bcc00480a31df900260008ef300063bc40a68e5f000a36e40308cbb062e001c0a3850d0906411406c40078452052c34a40059df200047798003000a3b9401e890b1de1001676d80011de63be40508eb31dee0e8c0018ef10042397c03380090d763bf40098d4302d63ed477a8e07024a05b477d808105f6035456b87d48003000c778800711d600140008db8800b001c0018ef1000a004400b8d431d66178c89e8cb911da43fc77e8411197e0a4472f40079dca003c6dc801900063bc4003806f1c0d003e0018ef10042397c000800f1a4e3aca007cee500363bdc0018ef1000e381c0328ee51db60004290867521f1001e77280031de2001c0308067007a36e2003ca4722d20cc477b800f095e3bf40018ef1082a0e9c00380b51d6608a40128ef90cea43e440587f5052a31e425b8d430d6229ec5ca4025882a1d0408e829b1db5003e1d38007016a3acc523822900063bc433d834f00ce3b6c87c880b00762fb477c8fe118f23bd40f68d42800f291c11483a700063bc47da82390226092c77b8db900c2001c77e867b0d49001e0018ef100c2034c22f8ef8800b0094001c007000a00a4039800321c6381c007853d0e56013476d85211cbd003e2068005005201cc7f88439021e16cc01f4003800e00a40028c79001e055c0188e0700e61c2c77e810f01da104401f84431fe211cc286802f1fce17b485f80030cae1d8c1248055210a18bc2d08033044a08a438b80ff092a12dc77c8191053636d4770865f1db100ce17d80ad09722402017c005005200c408780ed007e3fc4286841118f2003c03980070e163bf40178ef90086088c1128663049e1684199803301fe015424a886f01d63baa021c007000a00a40398031005e3be4385810f01da00fc7f8850d0822003c77e8229025621bc0458eeb15d236f201fc07d006a0662007cc7900e6003c0b7403198f201cc2d5816f021500a601f8007000a1c2c028802918f20154010804f006212ac07c80fd0672198c14a80070452034477240318062001201fc0050052045c018c10f0c1603b2017c1050aa63002014d0e3000a001c81b4005800a001c779400f8b5216b429b8c58800b0014003c14f000e01fc0414007829e32bc01740059db6003c00285dd19c6010c6dc80071dca122c11480a51a8612cc01f4007800e003a002c043001e11f4023848b04520e6421285e319c6021c6dc8705000a02ec0188e07011205dc01484b31a860334104867d00b607fc0e64047801e3b94003cef7000e05a2021c00f08220e6477280470086338a023cdb9083a3bda021c049001f01d40218705001e00840ad400f80ea010c00780470109003e3828e07001e01740bf40438e0a02440348157008605fc00740438e0a02440348e070492010c72e40918e0a381c72f807b80c60672034c069001e3b92024c07f00a1003e0d0814f001e06840a7847d0e0a381c72f8063000a062c77b80491df20a6c35d864b002636e46a18c690ea2109c09c40498316397c23e811f0bbe1a9c10b84c51dfa01ec2128c4f08c6012445b40738206219c25a8dff0a5e313c576895700e50146010805080bf017c0d3408f8c0e053a03fc73b000501ee80484270b8205c2038c01b020d01be884812a80bf08dc10f402f805e053a023c021049100fe3828e06805f00fc03f8003805e00fc001402f8006012c0fa83850b9642f44e78259005d010e03180848007007c02380431cbe3bcc00f800280871c2c00f8042808f178c00f8ee480873bdc72f8efd00a2010c6dc822900be3b6c03780470bc63b9420e826880df0c1c02f8ef7052a0abc0db828b1df220ac00c874111723b9409380c8808f06ec0288efd008608dc1018b170222011c03c40438e0e397c77b80431de2088c1278663006708941118033070a168419981b50432080c02380f680a3014411c8662808701bc38380711df2039c779807b12021ab4157819f0086019c28d80c50e7e40446dc841b029a035c24a875b0ce22eb203dc86b20062d940998ee480e3019c28d806f123a2404435900301b2104420a8ee5197204cc779406f860e3b6a021c0670a36178c1e48ee48017002c436806e80033be476d80431d6601c400080650076381a038cedb004201c414c8ee480e3397c25a86bb1dee004c6a18a731dea002477e8b41072613240b08efa808703d4038804322763b92021cef7047203d435280151a86010c100407180ce00f60108e5e801f00846dc4007804236e420e8019074a11f40918efd001e001c038807b081a143401e900f055e067c24a80fd04de011c5f8407b8752048c77e8007046e023c7f8807b100208740ae85c1034e0a8c07f408f875200841d2800f1b72107400c847d0a1a14ac01e900f08720abc0cf84950b760d3407e407b9fe2051c0ae8800800f0e94112822305f63bdc27485e11df2127c3a081010a1a40ec003800f1b72030404840419db6) (ReplayFast.packedGroup 5 0x7400040138026000400e80108027000400783a71e4a0ae402c81791f0a2ce47bd4011800e0044032800f00020e9c7928e0f0582058c2374011810a002e007801b0002002c78882b901ca069404c400f8002007c00383f1074e3ad401b8ecb001e002c75c80b50042108c033859c801f000400f8db300aa0e9c0158fb5050a04ac0168006801700ac0004007800e3c6c000804d00161e047b4400b800e3c6c000801f1d7e013441a81451f622a5c3748f63220e3d9a003c10f000e103c2218dff001500360108dc080170084637887f087216cc01a40078016001c0048225000201dc33083330446090c00f870500aa383c7378063001a031c0468f11019e006c2a787c901d1003600084a11a99001e11182430002007c3828055001e3c846e08017045e2c24003800c801f167c000400b8002007c3828055001e089c121800b001a015c0f28109000f043c00381751e3d0036000801f00aa22dc095805703c60602005c00d0e0a00040df800a801f000400f870500ee06fc1988875001a002e011818b00150036063800b800e00260848000800f000400f870500aa383c737807b1e210016010842280070484000c003000210fc002800d047200840e488fb02ca001c151804b0cc5001e0018239000206d468381f2800b00040018009000a17844828b24800b00040018009195e001c0028009001e000c0008b7f001608dc12c82910072426c1be875f0b2a16b457f400f800600442f1800e802300046578002801f00042f8800316fe10fc2e6800b046e0b0c67b812d01f9002e0018001036a07d462d40098002000c0028009070a07d482b8b170b96003a004c0050006000400485cb11da025403c40098006000457e8001000a414c03c8333011d00160038001000610fc15182a9032e09542f7812902ce2f4c00480050bad002600182af05460004025867c800f0004001843f000e04c40018001000e20fc2e580090016012c1c281f5162e003e17484d68017002400080070c0900260018001000e20fc2e685cb087e1234407803904b2065c0f982270656075416e86d30925001e00082550446000c000837d19c200e2002c05f044606cc03c4003829e00060018ef1000e3b940cd80031de2002472f80011de6001c7728005001636e469380711d65002e77987c30291002600480071dca00846dc80031de2105c030800b1d6604bc078843c801700240038ee500063bc40108db9082e018400281c70d5900260038ee5000a0a5415382af055a3b6c75981850c5e014a003c0050006085c35384c508e2001c010818b086a15bc15b400780023bcc0028edb0d4e10440018ef11cbe))) (q (ReplayFast.packedGroup 4 0x2e095801f00aa3afc0138d3f002a008440d8e4e80130044005809700420034000801f001204844544009874a0024237400d874a000400f8e4f00061022005c12b001e000400f83a5016a004400b8c850016000400f8055009a003c1d280b50022005c0958c8500ee0764006819c802f01b4707400d8002007c02a9031004239bc7468781001900460078009002e370400c800900220e9400e8003025635347da806a80230024000801f1d6a0024000804501be406478d80111e4d0076000801f1d69005e003801380123c72008c51502bd003e00081091e210036010800d03a23fe2006c0211f0e3a442318e288017008473740078002005c0078179003e001c1f8800b009a1d4c2118011001a01640428061004237548838dd0801b003c0098001002e02640d18179003e001c1f8800b009a1d4c2118011008a003479340178002007c00383f1001601343a98423025e3f64008800f008a0ae4793801703520794006cf1f220e3c847918b0f0019005e0008013001e08a40d18c8100ad004e000800b025e3f64070883900221ad40078045015e06ac0d681e503be004c15c82bf1e4e326464a8f1f220e3c84791822d0e8202741ba868909de1bb2009c00b025e3f6400781ad045200043a781448023004c33a800f0002004415c80591f0a) (q (ReplayFast.packedGroup 1 0x400f80090256002c00d8003000a321459e80671c41000e00480110002007c0028001001e0044004800b0006003c00080110012002c01381731ac5) (ReplayFast.packedGroup 0 0x10056001c0098011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39050 : (runProg 6 (evenMask 217) (s39050,get4 s39050 0) p39050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h35 h50 h51 h57 h66 h69 h73 h74 h75 h85 h89 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s39050 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1024,Z4679,Z1024,Z1024⟩,⟨Z1894,Z6042,Z1894,Z1894⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7090 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z270,Z3704,Z270,Z270⟩,⟨(R u96 Z1241 96),Z5062,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6424,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2958,Z7447,Z2958,Z2958⟩⟩,⟨⟨(R u11 Z518 11),Z3871,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1476,Z5262,Z1476,Z1476⟩,⟨(R u112 Z2279 112),(R Z6678 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3101,Z7606,Z3101,Z3101⟩⟩,⟨⟨(R Z772 u75 75),Z4236,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1646 96),Z5694,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),Z6867,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7789 u35 35) u99 99) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3530,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4739,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1951,Z6114,Z1951,Z1951⟩,⟨(R u49 Z2686 49),(R (R Z7137 u35 35) u99 99),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z310,Z3764,Z310,Z310⟩,⟨(R Z1333 u10 10),Z5104,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2157,(R Z6508 u89 89),Z2157,Z2157⟩,⟨Z2989,(R Z7474 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z621,Z3973,Z621,Z621⟩,⟨(R u32 Z1523 32),Z5309,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,Z6729,Z2319,Z2319⟩,⟨(R Z3130 u57 57),(R (R (R (R Z7700 u35 35) u89 89) u99 99) u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z883,Z4339,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5744,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2461 48),Z6933,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3325,(R Z7826 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z172,Z3614,Z172,Z172⟩,⟨(R Z1147 u118 118),Z4843,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2000 u35 35) u55 55),Z6160,(R (R Z2000 u35 35) u55 55),(R (R Z2000 u35 35) u55 55)⟩,⟨(R u119 Z2818 119),Z7157,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z345,Z3816,Z345,Z345⟩,⟨(R u11 Z1380 11),Z5152,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u74 Z2180 74),Z6560,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7532 u35 35) u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4044,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z5448,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,Z6808,Z2341,Z2341⟩,⟨Z3163,(R Z7732 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z941,Z4463,Z941,Z941⟩,⟨Z1755,Z5837,Z1755,Z1755⟩,⟨(R u112 Z2484 112),(R (R (R Z6983 u35 35) u89 89) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3658,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1191,Z4951,Z1191,Z1191⟩,⟨(R u48 Z2045 48),(R (R Z6365 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2861 u55 55),Z7415,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z391,Z3853,Z391,Z391⟩,⟨(R u32 Z1431 32),Z5217,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z6594 u35 35) u99 99),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3051,(R (R Z7583 u89 89) u118 118),Z3051,Z3051⟩⟩,⟨⟨Z706,Z4151,Z706,Z706⟩,⟨(R u96 Z1604 96),Z5624,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z6846,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3210 u118 118),(R (R Z7769 u35 35) u99 99),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z991,Z4583,Z991,Z991⟩,⟨Z1860,Z5958,Z1860,Z1860⟩,⟨(R u113 Z2557 113),Z7016,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1029,Z4704,Z1029,Z1029⟩,⟨(R Z1919 u69 69),(R (R Z6066 u35 35) u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2667,Z7099,Z2667,Z2667⟩⟩,⟨⟨Z289,Z3712,Z289,Z289⟩,⟨(R u96 Z1247 96),Z5066,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2115,(R Z6432 u118 118),Z2115,Z2115⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7453 u35 35) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z3875,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R Z1490 u21 21),Z5266,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2286 112),(R Z6686 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3107,(R Z7613 u118 118),Z3107,Z3107⟩⟩,⟨⟨Z777,Z4267,Z777,Z777⟩,⟨(R u96 Z1650 96),Z5702,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),(R Z6877 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7796 u35 35) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z153,Z3542,Z153,Z153⟩,⟨Z1095,Z4757,Z1095,Z1095⟩,⟨Z1959,Z6130,Z1959,Z1959⟩,⟨Z2737,(R (R Z7142 u35 35) u99 99),Z2737,Z2737⟩⟩,⟨⟨(R Z321 u3 3),Z3771,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u74 Z1350 74),Z5127,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2164,(R Z6524 u89 89),Z2164,Z2164⟩,⟨Z2993,(R Z7480 u118 118),Z2993,Z2993⟩⟩,⟨⟨Z628,Z3985,Z628,Z628⟩,⟨(R u32 Z1533 32),Z5359,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2329,(R Z6737 u89 89),Z2329,Z2329⟩,⟨Z3135,(R Z7705 u89 89),Z3135,Z3135⟩⟩,⟨⟨(R Z906 u50 50),Z4359,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨(R u112 Z2472 112),Z6939,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3331⟩⟩,⟨⟨⟨Z176,Z3618,Z176,Z176⟩,⟨(R Z1173 u55 55),Z4875,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2017 119),Z6298,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2823 119),Z7171,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z349 u69 69),Z3828,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1408 u89 89),Z5167,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2189,(R (R Z6572 u35 35) u99 99),Z2189,Z2189⟩,⟨Z3032,(R (R Z7537 u35 35) u99 99),Z3032,Z3032⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4091,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5505,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,Z6817,Z2345,Z2345⟩,⟨Z3167,(R (R (R Z7736 u35 35) u99 99) u118 118),Z3167,Z3167⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4496,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1762 u66 66),Z5862,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6994,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3384⟩⟩,⟨⟨⟨Z247,Z3666,Z247,Z247⟩,⟨(R u32 Z1206 32),Z5001,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z6380,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2872 119),Z7421,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z403,Z3857,Z403,Z403⟩,⟨(R u96 Z1445 96),Z5242,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z6602,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3056,Z7590,Z3056,Z3056⟩⟩,⟨⟨Z721,Z4191,Z721,Z721⟩,⟨(R u96 Z1608 96),Z5661,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z6851 u35 35) u99 99) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3234,(R (R Z7774 u35 35) u99 99),Z3234,Z3234⟩⟩,⟨⟨Z998,Z4615,Z998,Z998⟩,⟨(R Z1867 u99 99),(R Z5986 u89 89),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2603 113),(R Z7028 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,Z4717,Z1036,Z1036⟩,⟨Z1924,Z6076,Z1924,Z1924⟩,⟨Z2673,(R Z7120 u89 89),Z2673,Z2673⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3737,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5070,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2134 u73 73),Z6448,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2978,(R (R Z7458 u35 35) u99 99),Z2978,Z2978⟩⟩,⟨⟨Z565,Z3879,Z565,Z565⟩,⟨(R u85 Z1506 85),Z5284,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2305,Z6717,Z2305,Z2305⟩,⟨Z3114,(R (R (R Z7688 u35 35) u89 89) u99 99),Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4296,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5707,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),(R Z6890 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3317,Z7802,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3559,Z158,Z158⟩,⟨(R Z1119 u21 21),Z4775,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1972,Z6138,Z1972,Z1972⟩,⟨Z2748,(R Z7147 u118 118),Z2748,Z2748⟩⟩,⟨⟨Z331,Z3794,Z331,Z331⟩,⟨(R Z1355 u89 89),Z5138,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2169 74),(R (R Z6533 u35 35) u99 99),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2997,Z7491,Z2997,Z2997⟩⟩,⟨⟨Z638,Z4011,Z638,Z638⟩,⟨(R u96 Z1547 96),Z5377,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,Z6747,Z2333,Z2333⟩,⟨Z3147,(R Z7710 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z922,Z4387,Z922,Z922⟩,⟨(R Z1733 u50 50),Z5787,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2476 112),Z6949,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3339⟩⟩,⟨⟨⟨Z187,Z3633,Z187,Z187⟩,⟨(R u119 Z1181 119),Z4909,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2025 u99 99),(R (R Z6313 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u119 Z2833 119),Z7403,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z354,Z3832,Z354,Z354⟩,⟨(R (R Z1412 u75 75) u89 89),Z5184,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2210 u35 35),(R (R Z6578 u35 35) u99 99),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3041,Z7545,Z3041,Z3041⟩⟩,⟨⟨(R Z692 u10 10),Z4123,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1580 32),Z5540,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z6832 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3181,Z7741,Z3181,Z3181⟩⟩,⟨⟨Z972,Z4531,Z972,Z972⟩,⟨(R Z1839 u35 35),Z5870,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2512 113),(R (R Z7003 u35 35) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3394⟩⟩,⟨⟨⟨Z260,Z3680,Z260,Z260⟩,⟨(R u32 Z1218 32),Z5053,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),Z6398,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),(R Z7437 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3861,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1452 96),Z5252,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z6620,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3080,(R (R Z7597 u35 35) u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u11 Z737 11),Z4211,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u32 Z1629 32),Z5671,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),Z6856,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3250,(R (R Z7779 u35 35) u99 99),Z3250,Z3250⟩⟩,⟨⟨Z1015,Z4627,Z1015,Z1015⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z7069,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1040,Z4727,Z1040,Z1040⟩,⟨Z1932,(R Z6084 u118 118),Z1932,Z1932⟩,⟨Z2677,Z7129,Z2677,Z2677⟩⟩,⟨⟨Z303,Z3760,Z303,Z303⟩,⟨Z1312,Z5078,Z1312,Z1312⟩,⟨Z2139,(R (R (R Z6499 u35 35) u89 89) u99 99),Z2139,Z2139⟩,⟨Z2984,Z7468,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z607 74),Z3883,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1515 u89 89),Z5303,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2314,(R (R Z6722 u35 35) u99 99),Z2314,Z2314⟩,⟨Z3121,(R Z7696 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4311,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5727,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),Z6894,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3321,(R Z7809 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3566,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u85 Z1127 85),Z4787,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1976 u118 118),Z6148,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2755 u50 50),Z7152,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z335,Z3810,Z335,Z335⟩,⟨(R u11 Z1374 11),Z5144,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨Z2176,Z6546,Z2176,Z2176⟩,⟨Z3006,(R (R Z7522 u35 35) u99 99),Z3006,Z3006⟩⟩,⟨⟨(R Z644 u9 9),Z4027,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1557 96),Z5395,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2337,Z6790,Z2337,Z2337⟩,⟨(R Z3155 u117 117),(R Z7716 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4415,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1737 u50 50),Z5813,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z6962 u35 35) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3355⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3641,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4926,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2038 48),Z6328,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7410,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z380,Z3848,Z380,Z380⟩,⟨(R u32 Z1424 32),Z5197,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R Z6589 u35 35) u99 99),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3047,(R Z7578 u89 89),Z3047,Z3047⟩⟩,⟨⟨(R u74 Z702 74),Z4136,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1600 96),Z5586,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z6841,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3205 u118 118),Z7751,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z986 u81 81),Z4567,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1856,Z5930,Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R (R Z7008 u35 35) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3424⟩⟩,⟨⟨⟨Z265,Z3697,Z265,Z265⟩,⟨(R u96 Z1232 96),Z5058,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),Z6412,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2933 113),(R Z7442 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3866,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1463,Z5258,Z1463,Z1463⟩,⟨(R u112 Z2269 112),Z6664,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3088,(R (R Z7602 u35 35) u99 99),Z3088,Z3088⟩⟩,⟨⟨Z748,Z4227,Z748,Z748⟩,⟨(R u32 Z1642 32),Z5684,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z6861,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u119 Z3255 119),(R (R Z7784 u35 35) u99 99),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z1019,Z4663,Z1019,Z1019⟩,⟨Z1881,Z6020,Z1881,Z1881⟩,⟨Z2647,(R Z7077 u118 118),Z2647,Z2647⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,Z4683,Z1025,Z1025⟩,⟨Z1896,Z6046,Z1896,Z1896⟩,⟨Z2660,(R Z7096 u89 89),Z2660,Z2660⟩⟩,⟨⟨Z272,Z3706,Z272,Z272⟩,⟨(R u96 Z1242 96),Z5063,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6426,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2959,(R Z7448 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R u11 Z519 11),Z3872,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨Z1478,Z5263,Z1478,Z1478⟩,⟨(R u112 Z2280 112),(R Z6680 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3103,(R Z7607 u118 118),Z3103,Z3103⟩⟩,⟨⟨(R Z773 u75 75),Z4243,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1647 96),Z5695,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),(R Z6869 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7790 u35 35) u99 99) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3536,(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4745,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1954,Z6118,Z1954,Z1954⟩,⟨(R u49 Z2687 49),(R (R Z7138 u35 35) u99 99),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z314,Z3765,Z314,Z314⟩,⟨(R u74 Z1347 74),Z5110,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2158 u10 10),(R Z6510 u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2990,Z7476,Z2990,Z2990⟩⟩,⟨⟨Z622,Z3975,Z622,Z622⟩,⟨(R u32 Z1530 32),Z5312,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2326,Z6730,Z2326,Z2326⟩,⟨(R Z3131 u57 57),(R (R (R Z7702 u35 35) u89 89) u99 99),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z894,Z4347,Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2462 48),Z6936,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3326,(R Z7836 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z173,Z3615,Z173,Z173⟩,⟨Z1148,Z4846,Z1148,Z1148⟩,⟨(R u119 Z2006 119),Z6162,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2820 119),Z7160,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z346,Z3817,Z346,Z346⟩,⟨Z1395,Z5156,Z1395,Z1395⟩,⟨(R u74 Z2181 74),Z6566,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7533 u35 35) u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4047,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5453,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R (R Z6809 u35 35) u99 99),Z2342,Z2342⟩,⟨Z3164,(R (R Z7733 u35 35) u99 99),Z3164,Z3164⟩⟩,⟨⟨(R Z958 u51 51),Z4480,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1759,Z5849,Z1759,Z1759⟩,⟨(R u112 Z2485 112),(R Z6985 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3660,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u119 Z1192 119),Z4992,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2047 48),(R (R Z6366 u35 35) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2864 u55 55),Z7416,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨(R u32 Z1432 32),Z5224,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R (R Z6596 u35 35) u99 99),Z2242,Z2242⟩,⟨Z3052,(R Z7587 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z707,Z4155,Z707,Z707⟩,⟨(R u96 Z1605 96),Z5649,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R (R Z6848 u35 35) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3211,(R (R Z7770 u35 35) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z992,Z4587,Z992,Z992⟩,⟨Z1864,Z5960,Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z7017 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3496,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1030,Z4711,Z1030,Z1030⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6068 u35 35) u99 99),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2670,Z7100,Z2670,Z2670⟩⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,⟨Z1255,Z5067,Z1255,Z1255⟩,⟨Z2130,Z6440,Z2130,Z2130⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7454 u35 35) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z3876,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u85 Z1500 85),Z5267,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2287 112),(R Z6688 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3108,Z7615,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4275,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5704,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z6882,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7797,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z154,Z3553,Z154,Z154⟩,⟨Z1111,Z4763,Z1111,Z1111⟩,⟨Z1963,Z6132,Z1963,Z1963⟩,⟨Z2742,(R (R Z7143 u35 35) u99 99),Z2742,Z2742⟩⟩,⟨⟨(R Z322 u3 3),Z3773,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1351,Z5132,Z1351,Z1351⟩,⟨(R u74 Z2166 74),(R Z6528 u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2994,(R Z7482 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z632,Z3991,Z632,Z632⟩,⟨(R u32 Z1534 32),Z5360,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,(R (R Z6739 u35 35) u99 99),Z2330,Z2330⟩,⟨Z3141,(R Z7706 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z907 u50 50),Z4363,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1723,Z5760,Z1723,Z1723⟩,⟨(R u112 Z2473 112),Z6940,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3333⟩⟩,⟨⟨⟨Z177,Z3619,Z177,Z177⟩,⟨(R u85 Z1175 85),Z4900,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2018,Z6300,Z2018,Z2018⟩,⟨(R u119 Z2830 119),(R Z7400 u89 89),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z350 u69 69),Z3829,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5173,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2201,(R (R Z6574 u35 35) u99 99),Z2201,Z2201⟩,⟨Z3035,(R (R Z7538 u35 35) u99 99),Z3035,Z3035⟩⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,⟨(R u32 Z1577 32),Z5508,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2346,(R Z6829 u89 89),Z2346,Z2346⟩,⟨Z3175,(R (R Z7738 u35 35) u99 99),Z3175,Z3175⟩⟩,⟨⟨Z967,Z4503,Z967,Z967⟩,⟨(R Z1763 u66 66),Z5864,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2506 113),Z6999,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3385⟩⟩,⟨⟨⟨Z249,Z3668,Z249,Z249⟩,⟨(R u32 Z1209 32),Z5007,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),(R Z6382 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2873 119),Z7422,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z404,Z3858,Z404,Z404⟩,⟨(R u96 Z1446 96),Z5247,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R Z6610 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3075,(R Z7592 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z724,Z4192,Z724,Z724⟩,⟨Z1624,Z5666,Z1624,Z1624⟩,⟨(R u112 Z2387 112),(R (R Z6853 u35 35) u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3235 u55 55),(R (R Z7775 u35 35) u99 99),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z999,Z4617,Z999,Z999⟩,⟨(R Z1868 u99 99),(R (R Z5994 u35 35) u99 99),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2605 113),(R Z7030 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3503,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1037,Z4719,Z1037,Z1037⟩,⟨Z1927,Z6078,Z1927,Z1927⟩,⟨Z2674,(R Z7121 u89 89),Z2674,Z2674⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3756,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5071,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2135 u73 73),(R Z6494 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2979,(R (R Z7459 u35 35) u99 99),Z2979,Z2979⟩⟩,⟨⟨(R Z591 u10 10),Z3880,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u85 Z1507 85),Z5287,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2311,Z6718,Z2311,Z2311⟩,⟨Z3115,(R Z7689 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4299,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5712,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z6891,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3318,(R Z7803 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3560,Z159,Z159⟩,⟨(R u85 Z1122 85),Z4776,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1973 u118 118),Z6140,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2749,Z7149,Z2749,Z2749⟩⟩,⟨⟨Z332,Z3797,Z332,Z332⟩,⟨Z1360,Z5140,Z1360,Z1360⟩,⟨Z2170,(R (R Z6534 u35 35) u99 99),Z2170,Z2170⟩,⟨Z2998,(R (R Z7492 u35 35) u99 99),Z2998,Z2998⟩⟩,⟨⟨(R Z639 u9 9),Z4015,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1548 96),Z5380,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,(R Z6782 u89 89),Z2334,Z2334⟩,⟨Z3150,(R Z7711 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z927,Z4399,Z927,Z927⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,⟨(R u112 Z2477 112),(R (R Z6950 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3341⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3635,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u119 Z1184 119),Z4910,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2030,(R (R Z6314 u35 35) u99 99),Z2030,Z2030⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7404,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z377,Z3842,Z377,Z377⟩,⟨(R u32 Z1414 32),Z5185,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2218,(R (R Z6580 u35 35) u99 99),Z2218,Z2218⟩,⟨Z3044,Z7551,Z3044,Z3044⟩⟩,⟨⟨(R Z694 u10 10),Z4124,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1581 32),Z5541,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R Z6838 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3182,(R Z7743 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z979,Z4536,Z979,Z979⟩,⟨(R Z1840 u35 35),Z5871,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2513 113),(R (R (R Z7004 u35 35) u99 99) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3395⟩⟩,⟨⟨⟨Z261,Z3683,Z261,Z261⟩,⟨(R u32 Z1219 32),Z5055,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),Z6400,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),(R Z7438 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3862,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1456 96),Z5253,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),Z6626,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3082,(R (R Z7598 u35 35) u99 99),Z3082,Z3082⟩⟩,⟨⟨Z739,Z4212,Z739,Z739⟩,⟨(R u32 Z1631 32),Z5674,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2402 48),Z6857,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u119 Z3251 119),(R (R Z7780 u35 35) u99 99),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1016,Z4635,Z1016,Z1016⟩,⟨Z1873,Z6008,Z1873,Z1873⟩,⟨Z2628,(R (R Z7073 u35 35) u99 99),Z2628,Z2628⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1041,Z4731,Z1041,Z1041⟩,⟨Z1934,Z6092,Z1934,Z1934⟩,⟨Z2678,Z7130,Z2678,Z2678⟩⟩,⟨⟨Z304,Z3761,Z304,Z304⟩,⟨Z1316,Z5083,Z1316,Z1316⟩,⟨Z2141,(R (R (R Z6500 u35 35) u89 89) u99 99),Z2141,Z2141⟩,⟨Z2985,(R Z7469 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R Z616 u75 75),Z3884,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1520 32),Z5304,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2315,Z6724,Z2315,Z2315⟩,⟨Z3125,(R (R (R Z7697 u35 35) u89 89) u99 99),Z3125,Z3125⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4315,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5733,Z1659,Z1659⟩,⟨Z2453,Z6895,Z2453,Z2453⟩,⟨Z3322,(R Z7811 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3594,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u85 Z1129 85),Z4797,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1977,(R Z6150 u118 118),Z1977,Z1977⟩,⟨(R Z2756 u50 50),(R Z7153 u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z336,Z3811,Z336,Z336⟩,⟨Z1375,Z5145,Z1375,Z1375⟩,⟨(R u74 Z2177 74),Z6548,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3009,Z7523,Z3009,Z3009⟩⟩,⟨⟨Z647,Z4031,Z647,Z647⟩,⟨(R u96 Z1558 96),Z5414,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,Z6792,Z2338,Z2338⟩,⟨(R Z3156 u117 117),(R Z7717 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4435,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1749,Z5815,Z1749,Z1749⟩,⟨(R u112 Z2481 112),Z6963,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3357⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3652,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 Z1188 85),Z4927,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),Z6340,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7412 u89 89),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z382,Z3849,Z382,Z382⟩,⟨(R u32 Z1425 32),Z5198,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u75 75),(R (R Z6590 u35 35) u99 99),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3048,(R (R (R Z7579 u35 35) u89 89) u99 99),Z3048,Z3048⟩⟩,⟨⟨(R u74 Z703 74),Z4144,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1601 96),Z5597,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z6842,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3206 u118 118),Z7752,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z988 u81 81),Z4572,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1857,Z5951,Z1857,Z1857⟩,⟨(R u113 Z2551 113),Z7009,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3425⟩⟩,⟨⟨⟨Z267,Z3699,Z267,Z267⟩,⟨(R u96 Z1235 96),Z5059,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),(R (R Z6414 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2936 113),(R Z7443 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3868,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1466,Z5259,Z1466,Z1466⟩,⟨(R u112 Z2273 112),Z6668,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3093,(R (R Z7603 u35 35) u99 99),Z3093,Z3093⟩⟩,⟨⟨Z764,Z4231,Z764,Z764⟩,⟨(R u96 Z1643 96),Z5687,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),Z6863,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3256,(R (R Z7785 u35 35) u99 99),Z3256,Z3256⟩⟩,⟨⟨Z1021,Z4667,Z1021,Z1021⟩,⟨Z1891,Z6026,Z1891,Z1891⟩,⟨Z2648,Z7079,Z2648,Z2648⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1027,Z4687,Z1027,Z1027⟩,⟨Z1897,Z6050,Z1897,Z1897⟩,⟨Z2664,Z7097,Z2664,Z2664⟩⟩,⟨⟨Z287,Z3708,Z287,Z287⟩,⟨(R u96 Z1244 96),Z5064,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6428,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2962,Z7450,Z2962,Z2962⟩⟩,⟨⟨(R u11 Z522 11),Z3873,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1482,Z5264,Z1482,Z1482⟩,⟨(R u112 Z2281 112),(R Z6682 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3104,Z7609,Z3104,Z3104⟩⟩,⟨⟨Z774,Z4247,Z774,Z774⟩,⟨(R u96 Z1648 96),Z5696,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z6873,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7794 u35 35) u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3539,Z141,Z141⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4751,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1955,(R Z6126 u89 89),Z1955,Z1955⟩,⟨(R u49 Z2698 49),(R (R Z7139 u35 35) u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z316,Z3767,Z316,Z316⟩,⟨Z1348,Z5116,Z1348,Z1348⟩,⟨(R Z2159 u10 10),(R Z6512 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2991,Z7477,Z2991,Z2991⟩⟩,⟨⟨Z626,Z3979,Z626,Z626⟩,⟨(R u32 Z1531 32),Z5353,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,Z6733,Z2327,Z2327⟩,⟨Z3132,(R (R (R Z7703 u35 35) u89 89) u99 99),Z3132,Z3132⟩⟩,⟨⟨Z897,Z4352,Z897,Z897⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2466 48),(R (R Z6937 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3327,(R Z7847 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z174,Z3616,Z174,Z174⟩,⟨Z1154,Z4848,Z1154,Z1154⟩,⟨Z2007,Z6166,Z2007,Z2007⟩,⟨(R u119 Z2821 119),(R Z7164 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z347 u69 69),Z3823,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1404,Z5160,Z1404,Z1404⟩,⟨(R u74 Z2182 74),(R (R Z6569 u35 35) u99 99),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7534 u35 35) u99 99) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4055,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1574 32),Z5459,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,Z6810,Z2343,Z2343⟩,⟨Z3165,(R (R Z7734 u35 35) u99 99),Z3165,Z3165⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4483,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1760 u66 66),Z5852,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2487 112),(R Z6991 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3661,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u119 Z1193 119),Z4993,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2048 48),Z6370,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2865 u55 55),(R Z7418 u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z400,Z3855,Z400,Z400⟩,⟨(R u96 Z1440 96),Z5230,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R (R Z6598 u35 35) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3054,(R (R Z7588 u35 35) u99 99),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z714 74),Z4159,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1606 96),Z5657,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R (R Z6849 u35 35) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3232 u55 55),(R (R (R Z7771 u35 35) u99 99) u118 118),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z993,Z4607,Z993,Z993⟩,⟨(R Z1865 u99 99),Z5970,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R Z2574 u118 118),Z7019,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,Z4715,Z1031,Z1031⟩,⟨(R (R Z1922 u69 69) u117 117),Z6070,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2671,(R Z7102 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3719,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1275 u9 9),Z5068,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2131 u73 73),Z6444,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7455 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z3877,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u85 Z1501 85),Z5272,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2295,Z6704,Z2295,Z2295⟩,⟨Z3109,Z7616,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4279,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5705,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z6886,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7798 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z155,Z3555,Z155,Z155⟩,⟨Z1113,Z4773,Z1113,Z1113⟩,⟨Z1968,(R (R Z6134 u35 35) u99 99),Z1968,Z1968⟩,⟨Z2743,(R (R Z7144 u35 35) u99 99),Z2743,Z2743⟩⟩,⟨⟨(R Z323 u3 3),Z3774,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u74 Z1352 74),Z5133,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2167,(R Z6530 u89 89),Z2167,Z2167⟩,⟨Z2995,Z7486,Z2995,Z2995⟩⟩,⟨⟨Z633,Z3995,Z633,Z633⟩,⟨(R u32 Z1535 32),Z5362,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2331,Z6741,Z2331,Z2331⟩,⟨Z3143,(R (R Z7707 u89 89) u118 118),Z3143,Z3143⟩⟩,⟨⟨(R Z908 u50 50),Z4367,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1725,Z5764,Z1725,Z1725⟩,⟨(R u112 Z2474 112),Z6945,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3335⟩⟩,⟨⟨⟨Z184,Z3620,Z184,Z184⟩,⟨(R u85 Z1177 85),Z4903,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u119 Z2019 119),(R Z6308 u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2831 119),Z7401,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3830,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5178,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u11 Z2202 11),(R (R Z6575 u35 35) u99 99),(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3037,Z7539,Z3037,Z3037⟩⟩,⟨⟨Z679,Z4104,Z679,Z679⟩,⟨(R u32 Z1578 32),Z5526,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,(R (R (R Z6830 u35 35) u89 89) u99 99),Z2347,Z2347⟩,⟨Z3176,(R (R Z7739 u35 35) u99 99),Z3176,Z3176⟩⟩,⟨⟨Z968,Z4507,Z968,Z968⟩,⟨Z1818,Z5865,Z1818,Z1818⟩,⟨(R u113 Z2508 113),(R (R Z7001 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3386⟩⟩,⟨⟨⟨Z256,Z3670,Z256,Z256⟩,⟨(R u32 Z1215 32),Z5020,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),(R Z6384 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2876 119),(R Z7434 u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z405,Z3859,Z405,Z405⟩,⟨(R u96 Z1450 96),Z5249,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R Z6612 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3077,Z7595,Z3077,Z3077⟩⟩,⟨⟨(R u11 Z735 11),Z4199,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u32 Z1627 32),Z5668,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),(R (R Z6854 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3236 u55 55),(R (R Z7776 u35 35) u99 99),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1005,Z4619,Z1005,Z1005⟩,⟨(R Z1869 u99 99),(R (R Z5996 u35 35) u99 99),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7035,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,Z4720,Z1038,Z1038⟩,⟨Z1930,Z6080,Z1930,Z1930⟩,⟨Z2675,(R Z7127 u89 89),Z2675,Z2675⟩⟩,⟨⟨(R Z299 u66 66),Z3758,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1307,Z5072,Z1307,Z1307⟩,⟨Z2136,(R (R (R Z6497 u35 35) u89 89) u99 99),Z2136,Z2136⟩,⟨Z2982,(R (R Z7460 u35 35) u99 99),Z2982,Z2982⟩⟩,⟨⟨(R u74 Z605 74),Z3881,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1508,Z5293,Z1508,Z1508⟩,⟨Z2312,(R Z6720 u89 89),Z2312,Z2312⟩,⟨Z3119,(R (R Z7692 u89 89) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4303,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5720,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),(R (R Z6892 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3319,Z7806,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3561,Z160,Z160⟩,⟨(R u85 Z1124 85),Z4778,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1974 u118 118),Z6142,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2750,Z7150,Z2750,Z2750⟩⟩,⟨⟨Z333,Z3799,Z333,Z333⟩,⟨(R u11 Z1368 11),Z5141,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u74 Z2171 74),(R (R Z6535 u35 35) u99 99),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2999,(R (R (R Z7513 u35 35) u89 89) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R Z640 u9 9),Z4019,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1549 96),Z5381,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R (R Z6784 u35 35) u99 99),Z2335,Z2335⟩,⟨(R Z3152 u117 117),(R (R Z7713 u89 89) u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4404,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1735 u50 50),Z5801,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2478 112),(R Z6960 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3351⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3637,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1185 85),Z4915,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2032 48),(R (R Z6316 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7406 u118 118),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z378,Z3845,Z378,Z378⟩,⟨(R u32 Z1419 32),Z5186,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,(R (R (R Z6582 u35 35) u99 99) u118 118),Z2227,Z2227⟩,⟨Z3045,(R Z7558 u118 118),Z3045,Z3045⟩⟩,⟨⟨Z695,Z4128,Z695,Z695⟩,⟨(R u32 Z1582 32),Z5558,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R (R Z6839 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3184,Z7747,Z3184,Z3184⟩⟩,⟨⟨(R Z984 u81 81),Z4547,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1843 u35 35),Z5872,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2518 113),(R (R Z7006 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3397⟩⟩,⟨⟨⟨Z262,Z3684,Z262,Z262⟩,⟨(R u32 Z1221 32),Z5056,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),(R Z6408 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),(R (R Z7439 u89 89) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3863,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1457 96),Z5255,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z6632,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3086,(R (R Z7599 u35 35) u99 99),Z3086,Z3086⟩⟩,⟨⟨(R u11 Z741 11),Z4215,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u32 Z1633 32),Z5679,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),(R Z6858 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u119 Z3252 119),(R (R Z7781 u35 35) u99 99),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z1017,Z4643,Z1017,Z1017⟩,⟨Z1879,(R Z6010 u118 118),Z1879,Z1879⟩,⟨Z2645,Z7075,Z2645,Z2645⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3514,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1070 85),Z4732,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1943,Z6098,Z1943,Z1943⟩,⟨Z2679,Z7131,Z2679,Z2679⟩⟩,⟨⟨Z308,Z3762,Z308,Z308⟩,⟨(R Z1328 u10 10),Z5087,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2142,(R Z6502 u89 89),Z2142,Z2142⟩,⟨Z2986,Z7471,Z2986,Z2986⟩⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨(R u32 Z1521 32),Z5305,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2316,(R Z6726 u118 118),Z2316,Z2316⟩,⟨(R Z3126 u57 57),(R (R (R Z7698 u35 35) u89 89) u99 99),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4331,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5738,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2457 48),(R Z6896 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3323,Z7816,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3595,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1133,Z4839,Z1133,Z1133⟩,⟨(R (R Z1998 u35 35) u55 55),(R Z6152 u118 118),(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨(R Z2757 u50 50),Z7155,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z343,Z3813,Z343,Z343⟩,⟨(R u11 Z1376 11),Z5146,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u74 Z2178 74),(R Z6550 u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3018,Z7524,Z3018,Z3018⟩⟩,⟨⟨Z654,Z4039,Z654,Z654⟩,⟨(R u96 Z1559 96),Z5416,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,Z6796,Z2339,Z2339⟩,⟨(R Z3157 u117 117),(R (R Z7725 u89 89) u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4452,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1750,Z5816,Z1750,Z1750⟩,⟨(R u112 Z2482 112),(R Z6966 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3654,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4932,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2041 48),Z6350,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,Z7413,Z2840,Z2840⟩⟩,⟨⟨Z383,Z3850,Z383,Z383⟩,⟨(R u32 Z1426 32),Z5203,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2239 u75 75) u99 99),(R (R Z6591 u35 35) u99 99),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3049,(R Z7580 u89 89),Z3049,Z3049⟩⟩,⟨⟨(R u74 Z704 74),Z4147,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1602 96),Z5603,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),(R Z6843 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3207,Z7753,Z3207,Z3207⟩⟩,⟨⟨Z989,Z4575,Z989,Z989⟩,⟨Z1858,Z5954,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z7011 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3427⟩⟩,⟨⟨⟨Z268,Z3701,Z268,Z268⟩,⟨(R u96 Z1236 96),Z5060,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R (R Z6416 u35 35) u99 99),Z2083,Z2083⟩,⟨(R Z2942 u89 89),(R (R Z7444 u35 35) u99 99),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3869,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1472,Z5260,Z1472,Z1472⟩,⟨(R u112 Z2274 112),Z6670,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3094,(R (R Z7604 u35 35) u99 99),Z3094,Z3094⟩⟩,⟨⟨Z765,Z4232,Z765,Z765⟩,⟨(R u96 Z1644 96),Z5692,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R Z6864 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3260,(R (R Z7786 u35 35) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z1022,Z4671,Z1022,Z1022⟩,⟨Z1892,Z6030,Z1892,Z1892⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7086 u35 35) u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3493,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1028,Z4703,Z1028,Z1028⟩,⟨Z1899,(R Z6058 u89 89),Z1899,Z1899⟩,⟨Z2666,(R (R Z7098 u35 35) u99 99),Z2666,Z2666⟩⟩,⟨⟨Z288,Z3710,Z288,Z288⟩,⟨(R u96 Z1245 96),Z5065,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,(R Z6430 u118 118),Z2110,Z2110⟩,⟨Z2965,Z7452,Z2965,Z2965⟩⟩,⟨⟨(R u11 Z531 11),Z3874,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1485,Z5265,Z1485,Z1485⟩,⟨(R u112 Z2285 112),(R Z6684 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,Z7611,Z3105,Z3105⟩⟩,⟨⟨(R Z775 u75 75),Z4255,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1649 96),Z5700,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),(R Z6875 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7795 u35 35) u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z152,Z3540,Z152,Z152⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4756,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1957,(R Z6128 u89 89),Z1957,Z1957⟩,⟨Z2736,(R (R (R Z7140 u35 35) u99 99) u118 118),Z2736,Z2736⟩⟩,⟨⟨Z320,Z3769,Z320,Z320⟩,⟨(R u74 Z1349 74),Z5122,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2162 u10 10),(R (R Z6516 u89 89) u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2992,Z7478,Z2992,Z2992⟩⟩,⟨⟨Z627,Z3983,Z627,Z627⟩,⟨(R u32 Z1532 32),Z5357,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2328,Z6734,Z2328,Z2328⟩,⟨Z3134,(R (R (R Z7704 u35 35) u89 89) u99 99),Z3134,Z3134⟩⟩,⟨⟨(R Z905 u50 50),Z4355,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5749,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2471 48),Z6938,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3328⟩⟩,⟨⟨⟨Z175,Z3617,Z175,Z175⟩,⟨(R (R Z1172 u21 21) u55 55),Z4854,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u119 Z2013 119),Z6294,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2822 119),(R Z7166 u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3827,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5164,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2183,(R (R Z6570 u35 35) u99 99),Z2183,Z2183⟩,⟨Z3031,(R (R Z7536 u35 35) u99 99),Z3031,Z3031⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4067,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5480,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R Z6813 u118 118),Z2344,Z2344⟩,⟨Z3166,(R (R Z7735 u35 35) u99 99),Z3166,Z3166⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4492,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1761 u66 66),Z5859,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u49 Z2500 49),(R (R Z6992 u35 35) u99 99),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3665,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1203 32),Z4994,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),Z6378,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2866,Z7420,Z2866,Z2866⟩⟩,⟨⟨Z401,Z3856,Z401,Z401⟩,⟨(R u96 Z1444 96),Z5236,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),(R (R Z6600 u35 35) u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3055,Z7589,Z3055,Z3055⟩⟩,⟨⟨(R u74 Z715 74),Z4172,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1607 96),Z5658,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R (R Z6850 u35 35) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3233 u55 55),(R (R Z7773 u35 35) u99 99),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z996,Z4611,Z996,Z996⟩,⟨(R Z1866 u99 99),Z5974,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7021,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3500,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z1035,Z4716,Z1035,Z1035⟩,⟨(R (R Z1923 u69 69) u117 117),Z6074,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2672,(R (R (R Z7119 u35 35) u89 89) u99 99),Z2672,Z2672⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3733,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5069,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2133 u73 73),Z6446,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2976,(R (R (R Z7456 u35 35) u99 99) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z3878,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨Z1502,Z5280,Z1502,Z1502⟩,⟨Z2302,Z6712,Z2302,Z2302⟩,⟨Z3113,Z7617,Z3113,Z3113⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4291,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5706,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z6888,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7801,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z156,Z3557,Z156,Z156⟩,⟨Z1114,Z4774,Z1114,Z1114⟩,⟨(R Z1971 u118 118),(R (R Z6136 u35 35) u99 99),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2744,Z7145,Z2744,Z2744⟩⟩,⟨⟨(R Z326 u3 3),Z3793,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u74 Z1353 74),Z5137,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2168,(R Z6532 u89 89),Z2168,Z2168⟩,⟨Z2996,Z7487,Z2996,Z2996⟩⟩,⟨⟨Z634,Z4009,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5368,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,(R Z6743 u118 118),Z2332,Z2332⟩,⟨Z3144,(R Z7709 u89 89),Z3144,Z3144⟩⟩,⟨⟨Z920,Z4375,Z920,Z920⟩,⟨Z1730,Z5785,Z1730,Z1730⟩,⟨(R u112 Z2475 112),Z6946,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3337⟩⟩,⟨⟨⟨Z186,Z3632,Z186,Z186⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4904,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2023 119),Z6310,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2832 119),(R (R Z7402 u35 35) u99 99),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨(R Z1411 u75 75),Z5183,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u11 Z2205 11),(R (R Z6576 u35 35) u99 99),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3038,(R Z7541 u118 118),Z3038,Z3038⟩⟩,⟨⟨Z680,Z4115,Z680,Z680⟩,⟨(R u32 Z1579 32),Z5537,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R Z6831 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3180,(R (R Z7740 u35 35) u99 99),Z3180,Z3180⟩⟩,⟨⟨Z969,Z4512,Z969,Z969⟩,⟨Z1834,Z5868,Z1834,Z1834⟩,⟨(R u113 Z2509 113),(R (R Z7002 u35 35) u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3393⟩⟩,⟨⟨⟨Z258,Z3672,Z258,Z258⟩,⟨(R u32 Z1216 32),Z5028,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),Z6392,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u118 118),(R (R (R Z7435 u35 35) u89 89) u99 99),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3860,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1451 96),Z5250,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),Z6618,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3078,Z7596,Z3078,Z3078⟩⟩,⟨⟨(R u11 Z736 11),Z4204,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u32 Z1628 32),Z5669,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R (R Z6855 u35 35) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u119 Z3248 119),(R (R (R Z7777 u35 35) u99 99) u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1014,Z4620,Z1014,Z1014⟩,⟨Z1870,Z5998,Z1870,Z1870⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7068,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1039,Z4723,Z1039,Z1039⟩,⟨Z1931,(R Z6082 u118 118),Z1931,Z1931⟩,⟨Z2676,(R (R Z7128 u35 35) u99 99),Z2676,Z2676⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1309,Z5077,Z1309,Z1309⟩,⟨Z2138,(R (R (R Z6498 u35 35) u89 89) u99 99),Z2138,Z2138⟩,⟨Z2983,Z7465,Z2983,Z2983⟩⟩,⟨⟨(R u74 Z606 74),Z3882,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u85 Z1512 85),Z5298,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2313,Z6721,Z2313,Z2313⟩,⟨Z3120,(R Z7694 u89 89),Z3120,Z3120⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4307,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5724,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z6893,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3320,Z7807,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z161,Z3564,Z161,Z161⟩,⟨(R u85 Z1126 85),Z4779,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1975 u118 118),Z6146,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2754,Z7151,Z2754,Z2754⟩⟩,⟨⟨Z334,Z3800,Z334,Z334⟩,⟨Z1371,Z5143,Z1371,Z1371⟩,⟨(R u74 Z2172 74),(R (R Z6536 u35 35) u99 99),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3005,(R Z7515 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R Z643 u9 9),Z4023,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1556 96),Z5389,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,Z6786,Z2336,Z2336⟩,⟨(R Z3153 u117 117),(R Z7715 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z931 u81 81),Z4407,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1736 u50 50),Z5806,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2479 112),Z6961,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3352⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3639,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 Z1186 85),Z4916,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2035 48),Z6318,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7408,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z379,Z3847,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5189,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u99 99),(R (R (R Z6584 u35 35) u99 99) u118 118),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3046,(R Z7560 u118 118),Z3046,Z3046⟩⟩,⟨⟨(R Z697 u10 10),Z4131,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1599 96),Z5583,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6840,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3191,(R Z7749 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R Z985 u81 81),Z4559,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1844,Z5883,Z1844,Z1844⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z7007 u35 35) u99 99),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3399⟩⟩,⟨⟨⟨Z263,Z3688,Z263,Z263⟩,⟨(R u96 Z1229 96),Z5057,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z6410,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2930 113),(R Z7441 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3864,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5257,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R Z6656 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3087,(R (R (R Z7600 u35 35) u99 99) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u11 Z743 11),Z4223,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u32 Z1636 32),Z5681,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),Z6860,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u119 Z3254 119),(R (R (R Z7782 u35 35) u99 99) u118 118),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z1018,Z4647,Z1018,Z1018⟩,⟨Z1880,(R Z6012 u118 118),Z1880,Z1880⟩,⟨Z2646,Z7076,Z2646,Z2646⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3515,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4734,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1950,Z6110,Z1950,Z1950⟩,⟨Z2680,(R Z7132 u118 118),Z2680,Z2680⟩⟩,⟨⟨Z309,Z3763,Z309,Z309⟩,⟨(R Z1330 u10 10),Z5097,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2144,(R Z6506 u89 89),Z2144,Z2144⟩,⟨Z2988,Z7473,Z2988,Z2988⟩⟩,⟨⟨Z620,Z3886,Z620,Z620⟩,⟨(R u32 Z1522 32),Z5306,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2317,Z6728,Z2317,Z2317⟩,⟨(R Z3128 u57 57),(R (R (R Z7699 u35 35) u89 89) u99 99),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4335,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5743,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2458 48),Z6898,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3324,(R Z7818 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3613,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1138,Z4840,Z1138,Z1138⟩,⟨(R Z1999 u35 35),Z6158,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R Z2759 u50 50),Z7156,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z344,Z3814,Z344,Z344⟩,⟨(R u11 Z1377 11),Z5147,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨Z2179,(R Z6552 u118 118),Z2179,Z2179⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7531 u35 35) u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4043,Z660,Z660⟩,⟨(R u96 Z1560 96),Z5417,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,(R (R Z6797 u35 35) u99 99),Z2340,Z2340⟩,⟨Z3158,(R (R Z7726 u89 89) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z936,Z4455,Z936,Z936⟩,⟨Z1752,Z5834,Z1752,Z1752⟩,⟨(R u112 Z2483 112),Z6970,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3656,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4940,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2044 48),Z6362,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2852,(R (R Z7414 u35 35) u99 99),Z2852,Z2852⟩⟩,⟨⟨Z385,Z3852,Z385,Z385⟩,⟨(R u32 Z1430 32),Z5211,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z6592 u35 35) u99 99),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3050,(R Z7581 u89 89),Z3050,Z3050⟩⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,⟨(R u96 Z1603 96),Z5615,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z6845,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3208 u118 118),(R Z7762 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z990,Z4579,Z990,Z990⟩,⟨Z1859,Z5956,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z7014,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3428⟩⟩,⟨⟨⟨Z269,Z3703,Z269,Z269⟩,⟨(R u96 Z1238 96),Z5061,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,Z6418,Z2084,Z2084⟩,⟨Z2946,Z7446,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3870,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1473,Z5261,Z1473,Z1473⟩,⟨(R u112 Z2275 112),Z6672,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3099,Z7605,Z3099,Z3099⟩⟩,⟨⟨(R Z771 u75 75),Z4235,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1645 96),Z5693,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z6866,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3264,(R (R (R Z7788 u35 35) u99 99) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z1023,Z4676,Z1023,Z1023⟩,⟨Z1893,Z6032,Z1893,Z1893⟩,⟨(R (R Z2651 u50 50) u51 51),Z7087,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39050 ok39050)
