import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s20179 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 801732003941990438) (lf 2113542) (lf 2113542)) (node (lf 33538661834789) (lf 891810590002561074) (lf 33538661834789) (lf 33538661834789)) (lf 5973401673) (lf 3244363)) (node (node (lf 113810124972175) (lf 6567788562548890320904) (lf 113810124972175) (lf 113810124972175)) (lf 16980091053) (lf 778333) (lf 900809545872900120)) (node (node (lf 1286173) (lf 7305793436785970806798) (lf 1286173) (lf 1286173)) (lf 40136939708425) (lf 1675407238955171892) (lf 1117004868713644108)) (node (node (lf 11342749833) (lf 7453376403172240179226) (lf 11342749833) (lf 11342749833)) (lf 5436448841) (lf 3326221) (lf 7527055302971760164908))) (node (node (node (lf 4764803079) (lf 97867340283954) (lf 4764803079) (lf 4764803079)) (node (lf 100617327796375) (lf 909835983628353606) (lf 100617327796375) (lf 100617327796375)) (lf 52232909905947) (lf 3391835)) (node (node (lf 14295670937) (lf 9002893888271801679880) (lf 14295670937) (lf 14295670937)) (lf 1056831) (lf 2105553) (lf 837759151492251678)) (node (node (lf 8191210140627843104918) (lf 7231817313704694988822) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 181424653697099) (lf 13872528070710125068344) (lf 6420151563962208682000)) (node (node (lf 103365905588388) (lf 9002758795676143108132) (lf 103365905588388) (lf 103365905588388)) (lf 1522266157846528083) (lf 3473693) (lf 725162012908371982))) (node (node (node (lf 110510650499205) (lf 111061479817290) (lf 110510650499205) (lf 110510650499205)) (lf 12416622761) (lf 14698504347) (lf 3482023)) (node (node (lf 10256632915856673923078) (lf 675618016679084046) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 1614019) (lf 16175112361) (lf 783720904101576748)) (node (node (lf 29140078370853) (lf 747680008763654166) (lf 29140078370853) (lf 29140078370853)) (lf 59928820162629) (lf 114852675792886373586534460) (lf 7527046280379342618640)) (node (node (lf 12819226767) (lf 909817291930681380) (lf 12819226767) (lf 12819226767)) (lf 12544308438262711230532) (lf 3162411) (lf 801729254424723478))) (node (node (node (lf 147339658625040) (lf 6124994647185017716744) (lf 147339658625040) (lf 147339658625040)) (lf 855787295844221082) (lf 14832738461) (lf 3473789)) (node (node (lf 1269787) (lf 7748371179367729233934) (lf 1269787) (lf 1269787)) (lf 47834058006599) (lf 1639371844329504812) (lf 98966986276916)) (node (node (lf 95668787273890) (lf 9002749782979330211866) (lf 95668787273890) (lf 95668787273890)) (lf 14027448519) (lf 3227907) (lf 7600770212876601507868)) (node (node (lf 11879653521) (lf 7453376409769309945894) (lf 11879653521) (lf 11879653521)) (lf 48934106587159) (lf 3350935) (lf 1157536165243994138)))) (node (node (node (node (lf 1335435) (lf 891803994342080550) (lf 1335435) (lf 1335435)) (node (lf 12685058227) (lf 945853785531105330) (lf 12685058227) (lf 12685058227)) (lf 14564384981) (lf 3359055)) (node (node (lf 783713206245908618) (lf 7748380183268449107976) (lf 783713206245908618) (lf 783713206245908618)) (lf 4228341791) (lf 106390194915959185433296928) (lf 734173611149213724)) (node (node (lf 990895282853224602) (lf 9002893891570336563214) (lf 990895282853224602) (lf 990895282853224602)) (lf 14027399367) (lf 139104664461525) (lf 1135020366734786638)) (node (node (lf 3959808045) (lf 7748542322750639390746) (lf 3959808045) (lf 3959808045)) (lf 14027448525) (lf 3457297) (lf 88520216551438))) (node (node (node (lf 2617434119) (lf 945863684692525124) (lf 2617434119) (lf 2617434119)) (node (lf 12819292311) (lf 1098987168515063878) (lf 12819292311) (lf 12819292311)) (lf 12765570287955624935450) (lf 3440993)) (node (node (lf 98966516727940) (lf 9002902895471056437256) (lf 98966516727940) (lf 98966516727940)) (lf 1564861) (lf 1876131) (lf 927831144039825438)) (node (node (lf 270367) (lf 9002704744784033169430) (lf 270367) (lf 270367)) (lf 981897982156300482) (lf 2039993) (lf 6420169578360718196752)) (node (node (lf 12617883812) (lf 7748434241857140441124) (lf 12617883812) (lf 12617883812)) (lf 120410953392339) (lf 3473695) (lf 801718802353233934))) (node (node (node (lf 900803498022609028) (lf 5534662808028219293704) (lf 900803498022609028) (lf 900803498022609028)) (lf 16711622809) (lf 6241820749) (lf 3309941)) (node (node (lf 118208171548823) (lf 6567734522651896659982) (lf 118208171548823) (lf 118208171548823)) (lf 1613893) (lf 16712081577) (lf 918841537910636588)) (node (node (lf 8412490009117514285188) (lf 7453376400973216923670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 121509793849541) (lf 210015311880254) (lf 7527055287578597376016)) (node (node (lf 3288719401) (lf 1098968476817391652) (lf 3288719401) (lf 3288719401)) (lf 134705007206611) (lf 3309867) (lf 1157536164975558678))) (node (node (node (lf 25839664226311) (lf 7231817306008113594376) (lf 25839664226311) (lf 25839664226311)) (lf 4094124061) (lf 6376087631) (lf 3408255)) (node (node (lf 50031738740763) (lf 7231871352502177021966) (lf 50031738740763) (lf 50031738740763)) (lf 4899528711) (lf 1966254) (lf 918836589504331834)) (node (node (lf 22542605918217) (lf 7748380193164053757978) (lf 22542605918217) (lf 22542605918217)) (lf 113813078204559) (lf 3318163) (lf 7527046286976412385308)) (node (node (lf 32439284441139) (lf 7748542329347709157414) (lf 32439284441139) (lf 32439284441139)) (lf 119311441748167) (lf 3522881) (lf 1157540563290570778)))) (node (node (node (node (lf 11074084997) (lf 91270270517286) (lf 11074084997) (lf 11074084997)) (node (lf 12416622757) (lf 891820485607211076) (lf 12416622757) (lf 12416622757)) (lf 14564368585) (lf 3227987)) (node (node (lf 927837191354310794) (lf 7305712368694143107080) (lf 927837191354310794) (lf 927837191354310794)) (lf 8523341855) (lf 2105567) (lf 900809546141335580)) (node (node (lf 52228882915351) (lf 9002902898769591320590) (lf 52228882915351) (lf 52228882915351)) (lf 13490512009) (lf 1135041811574325428) (lf 1135024764781297750)) (node (node (lf 19998916654) (lf 9002956948562189631514) (lf 19998916654) (lf 19998916654)) (lf 14027432137) (lf 3375385) (lf 738678858701897736))) (node (node (node (lf 22541129293831) (lf 909835985037639750) (lf 22541129293831) (lf 22541129293831)) (lf 3825655833) (lf 14832853147) (lf 3359079)) (node (node (lf 116560313417860) (lf 1098953083654602760) (lf 116560313417860) (lf 116560313417860)) (lf 1548465) (lf 1876133) (lf 1080953531370700830)) (node (node (lf 1319071) (lf 7453223278585886048278) (lf 1319071) (lf 1319071)) (lf 1679437) (lf 2064570) (lf 9150287701274697891856)) (node (node (lf 4228243471) (lf 7453367401470543560740) (lf 4228243471) (lf 4228243471)) (lf 119861130453186) (lf 3227941) (lf 891801246435426318))) (node (node (node (lf 13624270987) (lf 6567680476157833232392) (lf 13624270987) (lf 13624270987)) (lf 4228341787) (lf 14832853205) (lf 3449251)) (node (node (lf 117658348617879) (lf 7748326143371455447054) (lf 117658348617879) (lf 117658348617879)) (lf 178126521434181) (lf 136355549839528) (lf 1135001675037114412)) (node (node (lf 25841275035655) (lf 1098960780235997206) (lf 25841275035655) (lf 25841275035655)) (lf 120960038027460) (lf 1056893) (lf 7896125277042280857616)) (node (node (lf 7583703081) (lf 7748434242956652068902) (lf 7583703081) (lf 7583703081)) (lf 16443416787) (lf 3162419) (lf 747682203089248282))) (node (node (node (lf 43433863553039) (lf 6125057697579801018376) (lf 43433863553039) (lf 43433863553039)) (lf 8389107741) (lf 8523604047) (lf 3539327)) (node (node (lf 120407194837147) (lf 747675610717143054) (lf 120407194837147) (lf 120407194837147)) (lf 118211393167559) (lf 1974385) (lf 918844286085726280)) (node (node (lf 92919941079177) (lf 7305712378589747757082) (lf 92919941079177) (lf 92919941079177)) (lf 122609439662223) (lf 3482023) (lf 7600842270470639566876)) (node (node (lf 168229171806259) (lf 9002956955159259398182) (lf 168229171806259) (lf 168229171806259)) (lf 122609976631447) (lf 3260741) (lf 801730904430362660)))) (node (node (node (node (lf 13221798021) (lf 891810593559330866) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759972) (lf 9002920942854914785348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 51133398278219) (lf 3391829)) (node (node (lf 82209907429036952849072136) (lf 9002812823478508863496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819292335) (lf 1810593) (lf 89620667678748)) (node (node (lf 87421577519247) (lf 945833994321805326) (lf 87421577519247) (lf 87421577519247)) (lf 14027399305) (lf 16644751542) (lf 136350381621368)) (node (node (lf 7315234853) (lf 7305658340891777351716) (lf 7315234853) (lf 7315234853)) (lf 14027399313) (lf 3244315) (lf 891801246032773128))) (node (node (node (lf 40134926082057) (lf 945864782056669254) (lf 40134926082057) (lf 40134926082057)) (lf 8120639513) (lf 14967070875) (lf 3342701)) (node (node (lf 47830836387863) (lf 7231799294908138962958) (lf 47830836387863) (lf 47830836387863)) (lf 1515681) (lf 581671) (lf 774711505823563816)) (node (node (lf 1351843) (lf 7231871356900223533078) (lf 1351843) (lf 1351843)) (lf 59928551710789) (lf 2072701) (lf 6420223621556246741008)) (node (node (lf 11879702671) (lf 7748524313849688014884) (lf 11879702671) (lf 11879702671)) (lf 64327135158341) (lf 3211559) (lf 88520216379406))) (node (node (node (lf 5167620113) (lf 7748272096877392019464) (lf 5167620113) (lf 5167620113)) (lf 12685107355) (lf 14832804045) (lf 3375485)) (node (node (lf 10330573028833030774806) (lf 6567779558648170446862) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 8412634141899923931268) (lf 68727060930637) (lf 954858789453594670)) (node (node (lf 3691307015) (lf 7305649328194964455450) (lf 3691307015) (lf 3691307015)) (lf 43435743043599) (lf 2105593) (lf 7527046284777389129752)) (node (node (lf 11879702673) (lf 7453367402570055188518) (lf 11879702673) (lf 11879702673)) (lf 16443482325) (lf 3309875) (lf 891797393312587802))) (node (node (node (lf 9961593105864873598982) (lf 7453223270889304653832) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16980091067) (lf 14967070879) (lf 774708755769425936)) (node (node (lf 981871590655615114) (lf 7453286324582622838798) (lf 981871590655615114) (lf 981871590655615114)) (lf 117661570228418) (lf 2007157) (lf 1135017068199903304)) (node (node (lf 12416524455) (lf 7453367395972985421850) (lf 12416524455) (lf 12416524455)) (lf 1712209) (lf 3211529) (lf 7527046288075924013086)) (node (node (lf 102266662445218) (lf 7748515314347014651954) (lf 102266662445218) (lf 102266662445218)) (lf 14967038151) (lf 3457353) (lf 1157536165915082788))))) (node (node (node (node (node (lf 1138821) (lf 801732001794506790) (lf 1138821) (lf 1138821)) (node (lf 64324987412517) (lf 9002902918560800620594) (lf 64324987412517) (lf 64324987412517)) (lf 5973385289) (lf 3260747)) (node (node (lf 113811198713999) (lf 7231871349203642138632) (lf 113811198713999) (lf 113811198713999)) (lf 16980091037) (lf 778321) (lf 918823944382414872)) (node (node (lf 10478164998020239958042) (lf 7453367389375915655182) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 12101460473106039095304) (lf 139104933028053) (lf 1135019267223158860)) (node (node (lf 11879653513) (lf 7748524308352129875994) (lf 11879653513) (lf 11879653513)) (lf 7583965257) (lf 3211535) (lf 7527109346167288709164))) (node (node (node (lf 1543626759) (lf 891820489163980868) (lf 1543626759) (lf 1543626759)) (node (lf 12282388647) (lf 9002920943954426413126) (lf 12282388647) (lf 12282388647)) (lf 52232909840411) (lf 3318163)) (node (node (lf 12147990661) (lf 7453376393276635529224) (lf 12147990661) (lf 12147990661)) (lf 499769) (lf 1712289) (lf 878304192522305566)) (node (node (lf 8191210140627843104910) (lf 7305604289999667413014) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 181425459003467) (lf 1693423836756377656) (lf 7526956208386795044880)) (node (node (lf 103365905588388) (lf 7231925407792333471780) (lf 103365905588388) (lf 103365905588388)) (lf 185823237144659) (lf 3490077) (lf 725164211931660302))) (node (node (node (lf 110512261177481) (lf 141300801044554) (lf 110512261177481) (lf 110512261177481)) (lf 12416622745) (lf 8191345281055680184474) (lf 3506545)) (node (node (lf 10256777031044749778950) (lf 9002686725987477143566) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1630403) (lf 16711983305) (lf 810742501865848876)) (node (node (lf 160531650773029) (lf 9002758787979561713686) (lf 160531650773029) (lf 160531650773029)) (lf 5436448837) (lf 16980549853) (lf 7600833256674315042832)) (node (node (lf 855780697969049742) (lf 9002920925262728740900) (lf 855780697969049742) (lf 855780697969049742)) (lf 119311307530437) (lf 3195179) (lf 882794047717539862))) (node (node (node (lf 147339658756112) (lf 7305586267904576503816) (lf 147339658756112) (lf 147339658756112)) (lf 1548349) (lf 16980353181) (lf 3506557)) (node (node (lf 32437673631771) (lf 738668411462385678) (lf 32437673631771) (lf 32437673631771)) (lf 5302198343) (lf 1639378441399271468) (lf 1116992774085738550)) (node (node (lf 100066833784994) (lf 7231871359099246788634) (lf 100066833784994) (lf 100066833784994)) (lf 114912858267791) (lf 3252619) (lf 6420241642551826022428)) (node (node (lf 16174686377) (lf 7748524314949199642662) (lf 16174686377) (lf 16174686377)) (lf 52232641470487) (lf 3375425) (lf 945840589646340122)))) (node (node (node (node (lf 1597579) (lf 909818394999078950) (lf 1597579) (lf 1597579)) (node (lf 12148170917) (lf 1098976173398786098) (lf 12148170917) (lf 12148170917)) (lf 14564384969) (lf 3408207)) (node (node (lf 927828394321764490) (lf 747672312182259720) (lf 927828394321764490) (lf 927828394321764490)) (lf 8523341883) (lf 1827037) (lf 756694358065217564)) (node (node (lf 1302559) (lf 7453376396575170412558) (lf 1302559) (lf 1302559)) (lf 114912455614601) (lf 1135043461982748884) (lf 113260637438030)) (node (node (lf 163831125229612) (lf 909811794372542490) (lf 163831125229612) (lf 163831125229612)) (lf 14027448521) (lf 3490065) (lf 107762945105988))) (node (node (node (lf 4764917767) (lf 107762944933956) (lf 4764917767) (lf 4764917767)) (node (lf 12282290327) (lf 945866979670638666) (lf 12282290327) (lf 12282290327)) (lf 121510733439179) (lf 3473761)) (node (node (lf 116558702772356) (lf 7748542312855034740744) (lf 116558702772356) (lf 116558702772356)) (lf 1564857) (lf 15302410402) (lf 954852741804097566)) (node (node (lf 270365) (lf 6125057705276382412822) (lf 270365) (lf 270365)) (lf 927853687049044106) (lf 136905641107641) (lf 7379400270195359711248)) (node (node (lf 1433647) (lf 801730900873592868) (lf 1433647) (lf 1433647)) (lf 981902380739748034) (lf 3490079) (lf 801729253887852558))) (node (node (node (lf 900812294115631236) (lf 5682236760618164142088) (lf 900812294115631236) (lf 900812294115631236)) (lf 9150418326558640242840) (lf 8389369941) (lf 3342709)) (node (node (lf 118209782161559) (lf 7231817309306648477710) (lf 118209782161559) (lf 118209782161559)) (lf 46734412161093) (lf 16174882985) (lf 927836092177694764)) (node (node (lf 8412526037914533249156) (lf 7748524306153106620438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 990906280989769924) (lf 1720445434923302974) (lf 7600842263873569800208)) (node (node (lf 3288719377) (lf 7231925408891845099558) (lf 3288719377) (lf 3288719377)) (lf 14832804051) (lf 3326251) (lf 945844442500841494))) (node (node (node (lf 43431850270727) (lf 7305604282303086018568) (lf 43431850270727) (lf 43431850270727)) (lf 8389107765) (lf 6376087583) (lf 3441023)) (node (node (lf 1270046982769180699) (lf 7305658328797149446158) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 5839118407) (lf 16107815086) (lf 927843788759089210)) (node (node (lf 26940786647049) (lf 747682207786909722) (lf 26940786647049) (lf 26940786647049)) (lf 14966972619) (lf 3326211) (lf 7600833263271384809500)) (node (node (lf 1378133375436881971) (lf 909818391442309158) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 14564384979) (lf 3178821) (lf 84669643366426)))) (node (node (node (node (lf 13221568645) (lf 1098969576328445985) (lf 13221568645) (lf 13221568645)) (node (lf 16443187381) (lf 9002902928456405270596) (lf 16443187381) (lf 16443187381)) (lf 14564270233) (lf 3277139)) (node (node (lf 1187857) (lf 7453286321284087955464) (lf 1187857) (lf 1187857)) (lf 12819325111) (lf 1826977) (lf 918823944650850332)) (node (node (lf 86441664369572614550798358) (lf 7748542316153569624078) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14027399365) (lf 16711868599) (lf 117658683949142)) (node (node (lf 1417261) (lf 1098962979259252762) (lf 1417261) (lf 1417261)) (lf 16174948557) (lf 3408153) (lf 747686057956655112))) (node (node (node (lf 40133315338247) (lf 1157536168196784198) (lf 40133315338247) (lf 40133315338247)) (lf 3825639465) (lf 122610245066955) (lf 3178861)) (node (node (lf 1237015) (lf 5682272792713718054926) (lf 1237015) (lf 1237015)) (lf 1548449) (lf 16443547845) (lf 1116982328389730334)) (node (node (lf 1319069) (lf 7748371183765775745046) (lf 1319069) (lf 1319069)) (lf 44535388921925) (lf 16913219770) (lf 6346391609265000529936)) (node (node (lf 11142112670088899641358) (lf 7748515306650433257508) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1744981) (lf 3260709) (lf 909815644944941070))) (node (node (node (lf 13624369291) (lf 7231763262812585050120) (lf 13624369291) (lf 13624369291)) (lf 3959840795) (lf 14832853197) (lf 3506553)) (node (node (lf 117659959230615) (lf 693632415188598798) (lf 117659959230615) (lf 117659959230615)) (lf 178126521466949) (lf 131956697792680) (lf 94568939765804)) (node (node (lf 3154452519) (lf 6125057707475405668378) (lf 3154452519) (lf 3154452519)) (lf 120960239378628) (lf 1056889) (lf 6346382606463792283672)) (node (node (lf 7583703057) (lf 801732000385220646) (lf 7583703057) (lf 7583703057)) (lf 14564368581) (lf 3195187) (lf 747686059164614682))) (node (node (node (lf 43433863667727) (lf 6567779555349635563528) (lf 43433863667727) (lf 43433863667727)) (lf 12685107381) (lf 8523603999) (lf 734172510832263184)) (node (node (lf 120409073885339) (lf 9002758783581515202574) (lf 120409073885339) (lf 120409073885339)) (lf 963883583378350274) (lf 1657395039200477232) (lf 918844288233209928)) (node (node (lf 11342766245) (lf 7453286331179692605466) (lf 11342766245) (lf 11342766245)) (lf 13893165199) (lf 3514795) (lf 7527172387765978988572)) (node (node (lf 102816619602099) (lf 1098969576329019430) (lf 102816619602099) (lf 102816619602099)) (lf 14430134471) (lf 3293509) (lf 882795697723179044)))) (node (node (node (node (lf 1006706695) (lf 909824986230177825) (lf 1006706695) (lf 1006706695)) (node (lf 1499191) (lf 945863681135755332) (lf 1499191) (lf 1499191)) (lf 51133398278171) (lf 3359063)) (node (node (lf 936836693155233928) (lf 7305793433487435923464) (lf 936836693155233928) (lf 936836693155233928)) (lf 12819292319) (lf 1777873) (lf 756694358199435294)) (node (node (lf 122606218076311) (lf 1098956382189486094) (lf 122606218076311) (lf 122606218076311)) (lf 7969930299079227113608) (lf 16644751542) (lf 138549404876924)) (node (node (lf 499757) (lf 7453232293481722200100) (lf 499757) (lf 499757)) (lf 16174948497) (lf 3277083) (lf 909815644542287880))) (node (node (node (lf 9740205143287027277830) (lf 108858899480609) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12416639157) (lf 14698569931) (lf 3285391)) (node (node (lf 30238650327047) (lf 7305586271203111387150) (lf 30238650327047) (lf 30238650327047)) (lf 1450145) (lf 24025546790) (lf 783718705078321192)) (node (node (lf 1368227) (lf 7305658333195195957270) (lf 1368227) (lf 1368227)) (lf 5167996997) (lf 68727329366077) (lf 6420241635954756255760)) (node (node (lf 105015105872015) (lf 891802893421166628) (lf 105015105872015) (lf 105015105872015)) (lf 64327403610181) (lf 3309863) (lf 725164212468531222))) (node (node (node (lf 5167751185) (lf 639585921125171208) (lf 5167751185) (lf 5167751185)) (lf 12819325107) (lf 16980353237) (lf 3391869)) (node (node (lf 10330573028833030774792) (lf 7231862345302922264590) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 8412670170696942895236) (lf 68727060930605) (lf 1116988376039227438)) (node (node (lf 10846928735012546469894) (lf 7453223280784909303834) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12322848423588720623630) (lf 2105585) (lf 1116976278928293912)) (node (node (lf 16174686383) (lf 7748515307749944885286) (lf 16174686383) (lf 16174686383)) (lf 16443416773) (lf 3326259) (lf 891801247240732698))) (node (node (node (lf 87420906365067) (lf 7748371176069194350600) (lf 87420906365067) (lf 87420906365067)) (lf 12685058221) (lf 14967038159) (lf 734173610880778264)) (node (node (lf 981886983952629915) (lf 7748434229762512535566) (lf 981886983952629915) (lf 981886983952629915)) (lf 1646665) (lf 68727329169461) (lf 109962102554696)) (node (node (lf 11342766217) (lf 7748515301152875118618) (lf 11342766217) (lf 11342766217)) (lf 5436465229) (lf 3178765) (lf 7600833264370896437278)) (node (node (lf 102266796662946) (lf 882803390747803698) (lf 102266796662946) (lf 102266796662946)) (lf 14430036119) (lf 3490121) (lf 945846092506480676))))) (node (node (node (node (node (lf 1335429) (lf 882796797234806822) (lf 1335429) (lf 1335429)) (node (lf 64325524299813) (lf 909824988512075826) (lf 64325524299813) (lf 64325524299813)) (lf 5973385241) (lf 3293515)) (node (node (lf 113810124955787) (lf 7305658325498614562824) (lf 113810124955787) (lf 113810124955787)) (lf 1564735) (lf 778273) (lf 954852741401444376)) (node (node (lf 14832345243) (lf 7748515294555805351950) (lf 14832345243) (lf 14832345243)) (lf 13490512069) (lf 139104933028021) (lf 112161125810252)) (node (node (lf 12416524425) (lf 891797395863027738) (lf 12416524425) (lf 12416524425)) (lf 5436416017) (lf 3244303) (lf 7527172396562072010796))) (node (node (node (lf 2617368583) (lf 909834887673495620) (lf 2617368583) (lf 2617368583)) (node (lf 12282388631) (lf 945864780647383110) (lf 12282388631) (lf 12282388631)) (lf 50033349713947) (lf 3375457)) (node (node (lf 14295474309) (lf 7748524298456525225992) (lf 14295474309) (lf 14295474309)) (lf 401441) (lf 9445732885817342951584) (lf 900809546275553310)) (node (node (lf 8191210140627843072142) (lf 7453178242589612261398) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 181425459019851) (lf 2040053) (lf 8043465042451602014224)) (node (node (lf 11812577444) (lf 7305712384087305895972) (lf 11812577444) (lf 11812577444)) (lf 185823505580115) (lf 3359007) (lf 738678859104550926))) (node (node (node (lf 110512261243017) (lf 1157559258209747018) (lf 110512261243017) (lf 110512261243017)) (lf 16711622837) (lf 1810525) (lf 3178869)) (node (node (lf 10256777044238889312262) (lf 6051225688587089690638) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1663171) (lf 16711983273) (lf 900814494413422636)) (node (node (lf 160532187643941) (lf 7453286328980669349910) (lf 160532187643941) (lf 160532187643941)) (lf 7315497029) (lf 16980549821) (lf 7895981161854204739600)) (node (node (lf 1450033) (lf 945846088949710884) (lf 1450033) (lf 1450033)) (lf 14564368595) (lf 3244331) (lf 891801246972297238))) (node (node (node (lf 147339658756124) (lf 6051225685288554807304) (lf 147339658756124) (lf 147339658756124)) (lf 4094124085) (lf 1826911) (lf 3359103)) (node (node (lf 50029859676187) (lf 9002749776382260445198) (lf 50029859676187) (lf 50029859676187)) (lf 43435608825863) (lf 16174932143) (lf 100066497904694)) (node (node (lf 100067236438178) (lf 7305658335394219212826) (lf 100067236438178) (lf 100067236438178)) (lf 14027448463) (lf 3260675) (lf 6862963500321660567580)) (node (node (lf 16174686353) (lf 891803992932794406) (lf 16174686353) (lf 16174686353)) (lf 47834326425623) (lf 3440961) (lf 945844442769276954)))) (node (node (node (node (lf 106663500660868) (lf 1157536166049300518) (lf 106663500660868) (lf 106663500660868)) (node (lf 134702322573477) (lf 7453376426261984362564) (lf 134702322573477) (lf 134702322573477)) (lf 16711885015) (lf 3457359)) (node (node (lf 927837190414786698) (lf 9002758780282980319240) (lf 927837190414786698) (lf 927837190414786698)) (lf 4228309023) (lf 1827033) (lf 774708756574732316)) (node (node (lf 17044242358287) (lf 7748524301755060109326) (lf 17044242358287) (lf 17044242358287)) (lf 14564270279) (lf 1135043461982748852) (lf 1117009266760155220)) (node (node (lf 19998818348) (lf 9002920919765170602010) (lf 19998818348) (lf 19998818348)) (lf 16174948559) (lf 3211543) (lf 725157614459142152))) (node (node (node (lf 4765048839) (lf 909835981346619425) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 1098989367538319434) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832853203) (lf 3514795)) (node (node (lf 116560313417880) (lf 909801898767892488) (lf 116560313417880) (lf 116560313417880)) (lf 1564833) (lf 2007269) (lf 963859941058854942)) (node (node (lf 270361) (lf 6567779563046216957974) (lf 270361) (lf 270361)) (lf 981896882577490058) (lf 16980336827) (lf 7600761199080276983824)) (node (node (lf 3288719375) (lf 9002812838871671652388) (lf 3288719375) (lf 3288719375)) (lf 117661972979906) (lf 3522847) (lf 801718807654973454))) (node (node (node (lf 900812294652502148) (lf 6051171642093026263048) (lf 900812294652502148) (lf 900812294652502148)) (lf 1531963) (lf 6241755165) (lf 3252619)) (node (node (lf 118209782210711) (lf 7305604285601620901902) (lf 118209782210711) (lf 118209782210711)) (lf 1459212463857270853) (lf 16711753897) (lf 981879287706239020)) (node (node (lf 8412526040113556504708) (lf 891795196839772182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114362968260804) (lf 1720445434923302974) (lf 7527172381168909221904)) (node (node (lf 7583703087) (lf 7305712385186817523750) (lf 7583703087) (lf 7583703087)) (lf 134704470319301) (lf 3359023) (lf 88520753250326))) (node (node (node (lf 25840603766799) (lf 7453178234893030866952) (lf 25840603766799) (lf 25840603766799)) (lf 4094009373) (lf 8523604055) (lf 3473791)) (node (node (lf 1270064576834289691) (lf 7453232281387094294542) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 5839052807) (lf 16107815086) (lf 963872585778118714)) (node (node (lf 31338833158153) (lf 9002758790178584969242) (lf 31338833158153) (lf 31338833158153)) (lf 13893197967) (lf 3350935) (lf 7895981168451274506268)) (node (node (lf 168228903354419) (lf 9002920926362240368678) (lf 168228903354419) (lf 168228903354419)) (lf 14564384967) (lf 3195205) (lf 88521021685786)))) (node (node (node (node (lf 1351813) (lf 1098969577201500198) (lf 1351813) (lf 1351813)) (node (lf 12685058213) (lf 7748542345840383574084) (lf 12685058213) (lf 12685058213)) (lf 16711884953) (lf 3293523)) (node (node (lf 1140973577) (lf 7748434226463977652232) (lf 1140973577) (lf 1140973577)) (lf 12819325103) (lf 1810649) (lf 927831143905607708)) (node (node (lf 86441664369572614550798350) (lf 909805197302775822) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 14564270277) (lf 2031830) (lf 119857707204698)) (node (node (lf 401453) (lf 6567788577942053109796) (lf 401453) (lf 401453)) (lf 14027432081) (lf 3424537) (lf 801729253485199368))) (node (node (node (lf 40134925950983) (lf 945864778902454305) (lf 40134925950983) (lf 40134925950983)) (lf 8120639541) (lf 14967070931) (lf 3244397)) (node (node (lf 17044108140551) (lf 6051207674188580175886) (lf 17044108140551) (lf 17044108140551)) (lf 2105533) (lf 16443547813) (lf 1134996726899245086)) (node (node (lf 1319065) (lf 9002749780780306956310) (lf 1319065) (lf 1319065)) (lf 5436448843) (lf 16913219770) (lf 7526983229984559317008)) (node (node (lf 97318524477583) (lf 882795694166409252) (lf 97318524477583) (lf 97318524477583)) (lf 48933972369477) (lf 3309861) (lf 1157536164438687758))) (node (node (node (lf 111061010333835) (lf 7305550239107557474312) (lf 111061010333835) (lf 111061010333835)) (lf 11584834534455804051482) (lf 16980353243) (lf 3187075)) (node (node (lf 117659959279767) (lf 9002704740385986658318) (lf 117659959279767) (lf 117659959279767)) (lf 117111747322053) (lf 136354744303784) (lf 900815593925050414)) (node (node (lf 2751782919) (lf 6567779565245240213530) (lf 2751782919) (lf 2751782919)) (lf 1695823) (lf 1056881) (lf 7526974227183351070744)) (node (node (lf 11879702701) (lf 9002812839971183280166) (lf 11879702701) (lf 11879702701)) (lf 16443449557) (lf 3227955) (lf 747682209196195866))) (node (node (node (lf 9961448981879765196806) (lf 7231862342004387381256) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 12685107373) (lf 14967070935) (lf 734173610343907344)) (node (node (lf 120409073901723) (lf 7231925395697705566222) (lf 120409073901723) (lf 120409073901723)) (lf 113263121064130) (lf 1974481) (lf 963880282359513160)) (node (node (lf 11879653543) (lf 801725403315453978) (lf 11879653543) (lf 11879653543)) (lf 14966972559) (lf 3547567) (lf 7600977378459460927516)) (node (node (lf 837769598330101922) (lf 7305793456577180106802) (lf 837769598330101922) (lf 837769598330101922)) (lf 118211661586583) (lf 3342661) (lf 891802896977936420)))) (node (node (node (node (lf 1543577607) (lf 909824992068845618) (lf 1543577607) (lf 1543577607)) (node (lf 30239992635415) (lf 1098986069003436100) (lf 30239992635415) (lf 30239992635415)) (lf 51133398212635) (lf 3424599)) (node (node (lf 936845490254913678) (lf 7453367386077380771848) (lf 936845490254913678) (lf 936845490254913678)) (lf 12819226783) (lf 2105561) (lf 774708756708950046)) (node (node (lf 7010483411371519295630) (lf 6051225692985136201750) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1663051) (lf 1753270) (lf 5756068777307456864272)) (node (node (lf 892973) (lf 7748380198661611896868) (lf 892973) (lf 892973)) (lf 1728595) (lf 3326235) (lf 945844441561317384))) (node (node (node (lf 9740205152083120300038) (lf 945866983227408458) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416639145) (lf 120410684874907) (lf 3375473)) (node (node (lf 47832447049751) (lf 7453160223793056235534) (lf 47832447049751) (lf 47832447049751)) (lf 2105521) (lf 16712081637) (lf 918826693899681832)) (node (node (lf 1466531) (lf 7453232285785140805654) (lf 1466531) (lf 1466531)) (lf 6241755211) (lf 14020102025498824769596) (lf 6862963493724590800912)) (node (node (lf 12819226791) (lf 9002902910864219226148) (lf 12819226791) (lf 12819226791)) (lf 64327672045637) (lf 3424553) (lf 738678859641421846))) (node (node (node (lf 5167751197) (lf 9002650693891923230728) (lf 5167751197) (lf 5167751197)) (lf 12819325083) (lf 14832803997) (lf 3416479)) (node (node (lf 10268893321) (lf 7305649321597894688782) (lf 10268893321) (lf 10268893321)) (lf 8412670172895966150788) (lf 68726792233005) (lf 95668451393582)) (node (node (lf 100617059377319) (lf 7748371185964799000602) (lf 100617059377319) (lf 100617059377319)) (lf 12322848423588720590862) (lf 3162371) (lf 6346391615862070296604)) (node (node (lf 11879686313) (lf 882796793678037030) (lf 11879686313) (lf 11879686313)) (lf 9003002018649834406084) (lf 3424565) (lf 891797397272313882))) (node (node (node (lf 96216999387275) (lf 738665112927502344) (lf 96216999387275) (lf 96216999387275)) (lf 12685058205) (lf 14967038111) (lf 774708756306296856)) (node (node (lf 981886983818403978) (lf 801718806245687310) (lf 981886983818403978) (lf 981886983818403978)) (lf 44535120453701) (lf 1675407239156768852) (lf 954875282128011340)) (node (node (lf 11879653541) (lf 882790196608270362) (lf 11879653541) (lf 11879653541)) (lf 5436465225) (lf 3244301) (lf 7600977379558972555294)) (node (node (lf 1482805) (lf 7453376416366379712562) (lf 1482805) (lf 1482805)) (lf 8191327264458147414166) (lf 3162443) (lf 1098968479837356068))))) (node (node (node (node (node (lf 1597573) (lf 891803996489564198) (lf 1597573) (lf 1597573)) (node (lf 11363716799950966136868) (lf 9002920932959310135346) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8120901657) (lf 3342667)) (node (node (lf 113811198828687) (lf 7453232278088559411208) (lf 113811198828687) (lf 113811198828687)) (lf 4228341807) (lf 663585) (lf 89620399243288)) (node (node (lf 14832607389) (lf 882783599538503694) (lf 14832607389) (lf 14832607389)) (lf 110514274869385) (lf 136905641074869) (lf 963883580894396494)) (node (node (lf 6789194545579406164104) (lf 9002902905366661087258) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7583965201) (lf 3293455) (lf 7600977387255553949740))) (node (node (node (lf 4764852231) (lf 1157536168062566468) (lf 4764852231) (lf 4764852231)) (node (lf 12819292327) (lf 9002956972751445442630) (lf 12819292327) (lf 12819292327)) (lf 12765570287955625000986) (lf 3408225)) (node (node (lf 14295670941) (lf 891787500258377736) (lf 14295670941) (lf 14295670941)) (lf 96718788214909369626001440) (lf 1876163) (lf 918823944785068062)) (node (node (lf 1318945) (lf 693636813235109910) (lf 1318945) (lf 1318945)) (lf 120410416455883) (lf 2040025) (lf 5829873768000938803216)) (node (node (lf 12617908397) (lf 7453286336677250744356) (lf 12617908397) (lf 12617908397)) (lf 185823505596499) (lf 3440927) (lf 747686058359308302))) (node (node (node (lf 756688309946753156) (lf 115459526328402) (lf 756688309946753156) (lf 756688309946753156)) (lf 12416524441) (lf 6241869901) (lf 3277173)) (node (node (lf 10256777044239291965446) (lf 6125012664882062114830) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1728707) (lf 16712081609) (lf 918828892922937388)) (node (node (lf 160532187676709) (lf 7305793441184017317910) (lf 160532187676709) (lf 160532187676709)) (lf 114912724082885) (lf 1153060609204125884) (lf 7379481334988652527632)) (node (node (lf 3288719405) (lf 9002956954059747770404) (lf 3288719405) (lf 3288719405)) (lf 121510330785989) (lf 3260715) (lf 909815645481811990))) (node (node (node (lf 1171471) (lf 6125012661583527231496) (lf 1171471) (lf 1171471)) (lf 4094124077) (lf 6376087639) (lf 3383707)) (node (node (lf 50031738724379) (lf 6567788565847425204238) (lf 50031738724379) (lf 50031738724379)) (lf 5839069255) (lf 1966286) (lf 900822190994817082)) (node (node (lf 1384489) (lf 7453232287984164061210) (lf 1384489) (lf 1384489)) (lf 13893198023) (lf 3293443) (lf 7379472334386467536924)) (node (node (lf 1466419) (lf 9002902911963730853926) (lf 1466419) (lf 1466419)) (lf 12617996333166656798742) (lf 3473729) (lf 945840592800858138)))) (node (node (node (node (lf 1122437) (lf 945847192018108454) (lf 1122437) (lf 1122437)) (node (lf 16443154611) (lf 7748524331441874059332) (lf 16443154611) (lf 16443154611)) (lf 14564384921) (lf 3162451)) (node (node (lf 927837191354318991) (lf 7231925392399170682888) (lf 927837191354318991) (lf 927837191354318991)) (lf 4228243487) (lf 1827025) (lf 810737553593761820)) (node (node (lf 34636696870935) (lf 891790798793261070) (lf 34636696870935) (lf 34636696870935)) (lf 119310502125705) (lf 1117027413064843444) (lf 116559172321364)) (node (node (lf 19998916652) (lf 945840591391571994) (lf 19998916652) (lf 19998916652)) (lf 14027448465) (lf 3277079) (lf 725162012505718792))) (node (node (node (lf 1122313) (lf 909835987185123398) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 1098993765584830546) (lf 3825655861) (lf 3825655861)) (lf 14832853195) (lf 3539297)) (node (node (lf 116560313385092) (lf 9002920909869565952008) (lf 116560313385092) (lf 116560313385092)) (lf 2105535) (lf 1876165) (lf 981874339568369694)) (node (node (lf 270353) (lf 7305649325995941199894) (lf 270353) (lf 270353)) (lf 981897982089117834) (lf 2064602) (lf 7895909104260166680592)) (node (node (lf 3154436111) (lf 7305793448880598712356) (lf 3154436111) (lf 3154436111)) (lf 119860996235458) (lf 3178789) (lf 882794047180668942))) (node (node (node (lf 10403045515) (lf 6124958618387998687240) (lf 10403045515) (lf 10403045515)) (lf 4094124059) (lf 8389369885) (lf 3424633)) (node (node (lf 100066162573463) (lf 7453178238191565750286) (lf 100066162573463) (lf 100066162573463)) (lf 178125984563269) (lf 136355549839560) (lf 1080958479508570156)) (node (node (lf 1368103) (lf 9002902903167637831702) (lf 1368103) (lf 1368103)) (lf 120960239378634) (lf 1056895) (lf 7600977371862391160848)) (node (node (lf 3288703017) (lf 7453286337776762372134) (lf 3288703017) (lf 3288703017)) (lf 14295916741) (lf 3457327) (lf 738678859909857306))) (node (node (node (lf 43432789811215) (lf 693629116653715464) (lf 43432789811215) (lf 43432789811215)) (lf 8389107757) (lf 6376054815) (lf 3506559)) (node (node (lf 102815008792731) (lf 7748380186566983991310) (lf 102815008792731) (lf 102815008792731)) (lf 12027664488512367419398) (lf 1687726) (lf 102265521160250)) (node (node (lf 10920724719606218145800) (lf 7231925402294775332890) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14966972615) (lf 3449251) (lf 7527055294175667142684)) (node (node (lf 168229171789875) (lf 945847188461338662) (lf 168229171789875) (lf 168229171789875)) (lf 14967038163) (lf 3227973) (lf 747687708901818404)))) (node (node (node (node (lf 1613957) (lf 882803394304573490) (lf 1613957) (lf 1613957)) (node (lf 16443154597) (lf 909834884116725828) (lf 16443154597) (lf 16443154597)) (lf 1794139) (lf 3342675)) (node (node (lf 3288473609) (lf 801715507710803976) (lf 3288473609) (lf 3288473609)) (lf 12819325087) (lf 1810641) (lf 963859940924637212)) (node (node (lf 86441664369572614550765582) (lf 9002920913168100835342) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 13490495625) (lf 2031798) (lf 131952335110256)) (node (node (lf 368677) (lf 7231871364596804927524) (lf 368677) (lf 368677)) (lf 16174948553) (lf 3490073) (lf 882794046778015752))) (node (node (node (lf 40134926016521) (lf 945864784204152902) (lf 40134926016521) (lf 40134926016521)) (lf 3825541145) (lf 14967070923) (lf 3309933)) (node (node (lf 30238650343447) (lf 6124994650483552600078) (lf 30238650343447) (lf 30238650343447)) (lf 1515697) (lf 15369543845) (lf 89620801896478)) (node (node (lf 1319057) (lf 6567788570245471715350) (lf 1319057) (lf 1319057)) (lf 51132458688581) (lf 1786042) (lf 6346436645261274316816)) (node (node (lf 11879702695) (lf 7453376408669798318116) (lf 11879702695) (lf 11879702695)) (lf 51132995625029) (lf 3326245) (lf 945844441963970574))) (node (node (node (lf 3020136465) (lf 7453124191697502322696) (lf 3020136465) (lf 3020136465)) (lf 12685107379) (lf 14832853149) (lf 3219847)) (node (node (lf 1253401) (lf 6125057700878335901710) (lf 1253401) (lf 1253401)) (lf 7822338331541218279556) (lf 136355549610152) (lf 918829992434565166)) (node (node (lf 3154436103) (lf 7231862351899992031258) (lf 3154436103) (lf 3154436103)) (lf 44535523139599) (lf 2105597) (lf 8043483061248158040088)) (node (node (lf 11879702697) (lf 7305793449980110340134) (lf 11879702697) (lf 11879702697)) (lf 14832804037) (lf 3277107) (lf 882794047985975322))) (node (node (node (lf 9961593105863934074886) (lf 7305649318299359805448) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685107357) (lf 14967070927) (lf 756694357259911184)) (node (node (lf 837756402579759242) (lf 7305712371992677990414) (lf 837756402579759242) (lf 837756402579759242)) (lf 117661167575234) (lf 1974449) (lf 1117002669690388552)) (node (node (lf 101716168335497) (lf 7305793443383040573466) (lf 101716168335497) (lf 101716168335497)) (lf 8191291231262545068174) (lf 3178761) (lf 6420241643651337650206)) (node (node (lf 100067639189666) (lf 7453367409167124955186) (lf 100067639189666) (lf 100067639189666)) (lf 14430134423) (lf 3342663) (lf 909817295487451172)))) (node (node (node (node (lf 2617319431) (lf 945853789087875122) (lf 2617319431) (lf 2617319431)) (node (lf 12416639143) (lf 7748542346939895201862) (lf 12416639143) (lf 12416639143)) (lf 52232909905995) (lf 3359067)) (node (node (lf 936845490254913672) (lf 7748515291257270468616) (lf 936845490254913672) (lf 936845490254913672)) (lf 516129) (lf 1777825) (lf 810737553727979550)) (node (node (lf 8191075032088930599054) (lf 6125012669280108625942) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 50033081294923) (lf 2039929) (lf 6346364587667236257808)) (node (node (lf 7315234853) (lf 747687705345048612) (lf 7315234853) (lf 7315234853)) (lf 50033618231379) (lf 3375389) (lf 88519813726216))) (node (node (node (lf 9740205152083657170950) (lf 1157540566511796298) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416639129) (lf 14698569883) (lf 3457393)) (node (node (lf 47832446984199) (lf 7748308128972945932302) (lf 47832446984199) (lf 47832446984199)) (lf 9445588753034933305504) (lf 16175112393) (lf 92369916510248)) (node (node (lf 1351717) (lf 7748380190965030502422) (lf 1351717) (lf 1351717)) (lf 7315497035) (lf 14020102025498287898684) (lf 7379472327789397770256)) (node (node (lf 11745419407) (lf 7748542328248197529636) (lf 11745419407) (lf 11745419407)) (lf 12544308438262711230546) (lf 3506473) (lf 747686058896179222))) (node (node (node (lf 147337511141392) (lf 6051207670890045292552) (lf 147337511141392) (lf 147337511141392)) (lf 12550824091) (lf 16980353229) (lf 3441021)) (node (node (lf 7969822190145161576584) (lf 7453223274187839537166) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1630279) (lf 1639378441600868396) (lf 918833290969448500)) (node (node (lf 819750800968704162) (lf 738675008532152346) (lf 819750800968704162) (lf 819750800968704162)) (lf 14027448523) (lf 3195139) (lf 7526983236581629083676)) (node (node (lf 16174686381) (lf 9002893904764476096550) (lf 16174686381) (lf 16174686381)) (lf 1761367) (lf 3359035) (lf 909815645750247450))) (node (node (node (lf 96217938927759) (lf 9002749773083725561864) (lf 96217938927759) (lf 96217938927759)) (lf 16980091061) (lf 14966972575) (lf 783715955561054232)) (node (node (lf 981886983952621706) (lf 9002812826777043746830) (lf 981886983952621706) (lf 981886983952621706)) (lf 48933166964805) (lf 1675405039931916340) (lf 981896879892283468)) (node (node (lf 12416524453) (lf 9002893898167406329882) (lf 12416524453) (lf 12416524453)) (lf 7583965263) (lf 3293453) (lf 7527046293573482151976)) (node (node (lf 31339638579237) (lf 7748524321546269409330) (lf 31339638579237) (lf 31339638579237)) (lf 1777753) (lf 3195211) (lf 801731996492808225))))))
set_option maxRecDepth 524288 in
private def p20179 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86c2b1c16502c606ac0b3856295f72bc40a3821b0b62059451881ab03192be6212863104a618445278a31043606440d5816495ef0bec1aa82f48ac7158c0c64af5803602542b0857d00c52bce1018af183da292c0a34aef84a617a2576c5ef0c52138a575c56d15b7050c0c68ad182ce06ac0b04abd85822b4254ec25303de063c0fe81930299194616186508b9f0ee41d142a78366173c1534a91833a0cfc2714a6986aa0c82333c25f03f1197653d86308caf0e8c52d82d28cab13ec0f74651827229a2326c33f0641191e2128253064a07c42ed86068c8b13bc320c41706aa0c9231dc1fd028d18d60fe81f88c6310941d3462d8c0a0c9206cc12d01b1188e0278a908bf7154455e45238aa6148a081c12b020515362a7854c8a93153c2a445218aa6148206dc12d01b514f62a8853c8a7f154429f45e18c5a17ea2d5c62d0b5515ae2f0856a8bb717842ed459d8bc216722c0c5e10b0115fe311857e8c1b190430645cf8c82173a30ec6510c39188632e86208977199c25d461f8cce187a315c63b0c8d166e31d859a8c53193431a457d8c9a15f22bcc6570af1189e32a8644897718c425d44898c561222312c6290911179e31384888abb189424442a78bce0a9a000c55d000115ae2b580008abf157c00041138252044a08ac129022902660978098822f04a408b432788ee0c9a54bc13715b5150609c8540889709ac2254a65802a2992544c2c1153918be1608a88813f04dc04f409b826e026a16cc2c105b1027609b809c86570b14195412582620492090c13102410b5e16082d685bb0b0416e43ad858e0eb21d5c2c707550bde16182f685eb0b0c17a43af858e0eba1d8c2c707610ca61628328865f0b14197416182760582196c2c50659151e2ab854683f704f40fd41638276058a0afc13b02bd052609c8148829704e40a5414d827205320fbc13d03ed07d609e81f483f304f40fc411f8262047a091c131024517961608a968b7b05bc15385e50ca216f22f4c1f10b8e063a2f1c5390a69177e15384890c5e17a212ac2a704aa177c2f14ae98bc60a9a2ebc1f10322171e2e385d695cf0dcc3244765809e1d92572c63d0b9b199c2e64ae3843607c255fc51704562afa2b2c56500012b8604a807695bf105c1268a4e8b0f188c2c34add8aae10ec29747658232024239ec76500b21cf2520c7490e9e01cc39a4585821a008c03cc079000229042c245098a1212aa193c389064d15561c88453094913ce2aa84f295b70e6404e4abd84e214fa54bc013095e2af2247c48b091e0d3a2e5c40b08f60e2c2524541802a2a5a225c551089613ec2a040eb8002172c0754595858e0f441d740d98472101c244859501b12ade55b82d08c37199c30d83e6958f070c5634ad9838613b22c5c6430c5a162a56bc4ad09552b561618013060e0b62569c6630b4718b42d14ad1896612aa567c2c3095516b609e820f03f115d62ba85ac959b0c1c0244acb801e0032564c01700192b1e2ad84e88b2f18b42cb4ac580a20032561c55b037e13a2065c0cb01bd15ce2b9812d0b2e036a2cac5950ca218a22c4c3b3015515c62b885888b4b199c2d24a9d802e2a72526c3a3149a07b2560c139096a052a55fc3fd0a292af618b82d8955f2abc0a24abb8962156c2ac817309a12ae61678ab7955e050a31fc5710c7d17e632085f8956b014c006465b8cba196a559c2d3156317d42db8146955f16d42f9c6230be52ab609e825f03f52aae1d386138002184c31d85649553097c07b4aa7823203e2552c55b09cd2a8e19d8197012a1d022bbc6550aed2a861fa8648953f013c0064a9d895e0b72547c489151e0f022a5c4890a9619943124a9b858e0ff254cc13304ee0a4c15f41098266042254bc4b102952a562488493057d0c9e193837695270c9c1a74a918016014c17b837685b70b0416d4a8b95160a9a3adc1390276061a327c54f0aa61d6a317c5750c5d15be2b7864e951f189c30cc65d0c312a36099845d02112a2e2f186658cce19922c6c6570b19059609d81648b3319342cc4a89895e0b6a2ffc5ff0b19177632885dc950f09040544a8585260982536c2c114d9171e31d85c69507082c0544a81864228f651e818e94ff12bc25540df826a037a08ec131052e04722ffc6570bfd29f61d28a7b864629e62e2861094ef19342c24a75896212aa539c13d0955177e33385de94e30b0c1b3832e85e70b0c17944df89be29be2aa84f3054e18fc32085e694db0f3c1d74a6b8912187c333862494d312d42554a67860a26d217cc00b05f1182631e86670c11192616182f88c2b0e942b4c6150a0215a432446338caa18ca532c4b1042e05322c7c63b0b1d290e521832494c7297c0c845618ac20002530c1af0321172e52085988adb15b42e54a5f8b92159e00085690acd18061928a3d0321160e32b85828b8b193430045638b8a050c2b185b08b6f15b42db4a5d8b5e170252dc5eb0c1d29661dc83a494670004519814694af07bc52aca4d0749294e311861494a318ec3094a4f874e07c4526c6150c461762525c5d10b5f19542d74a49840607ba2bdc6550af5291e31d85d6948b0c8c521c0010c0229063268560947f28e41674a3d8b921816311860494770ce41914a398bfa17ae32a85ea946f051451ac001146716bc32a855c946319342e245b98cae16e20f5c24d03d5) (ReplayFast.packedGroup 6 0x156a0d4c31105e906960d282b10351308e013835916492d4619d8b5098430134023840b07321272312c1d3070e13ca19bc333066e189260fc2390a41047661081fb023a0a5c09183f1183d308614d8bfb0246307e23c83b08823104420482f6983b0e8c52dca5b05a1306e0288369065530661b6832a982f0f941d14c1582e200442588b8502962d24609c163053208ec0ae4c11847e058a041c1d901060272607c3b917e1303617a864917ff11d45ff4c0b86760b3a604c01102e209ea603c1bf02c90d4622c849c84f7052413d814a869b0d4424b834c980b0c041674c0388760ec2600c17b02c12ffe205855494f30c9453c83a697fb08f40ee4bfb8536033423e812497f30d54049808c83bb077413a82be97ef05cc26a4bf58f7a1e3c5f9c137026a00445f94be1826204d45f04bf382e2011a541c015026604d45414bf185a62fbe52d83a497db12e44004beb802e02aa5f4c133026a02aa5f3c021005a221a5f2c47d023d2eae2048b8b88f6127258fc43b06592c0e19c832095c70144196476787ee0eb239fc08f011a11f4066829b009e0482395c72b00b2017439f472b8ece016c3954ac783ca027a561c3fb0c912aee0ce8b8f16060632557c4a909a12a9621d83ae9543114c22c83ae953305e410f816282bb05745d5484382ba2a8221ac15d0869209e0ae8b1e8aab05742aa45cb82ba172a252c15d153112760ae84a4857f0afc0aec49d02b9203659a82d08ff30f7c5e147e18bb607ba3e4caaf05a11ed60ce818c8a9711cc148854a8f070a442a647698772195a331c43f01f1168e3c1876901c61de22c2cbe50ed1156e1d484428ab301bc036883e8aaf14bc07a8530894306740c744918cc6168c08142b583562b8a0aecb8b02b90abe10e81ec82bb156c2748843055e0ad42ad855909a22aec0ae87f9057b06642b142af855e20341b98aa4855f0af41578ac6856b155c2988b8b0ab6139c24e87b5093a2e2c42185570a5e105c126855b09d206ac27383550942124415e82b5055e019c1bb81c30322172425784ad0962209c3fc843f033209843f085850ac608843e447b58f6a0dcc561880c87eb0fd41d84b8b8ab613a40d584e706aa2e2a5f2c0e50ef12f8e0ce883e97c308840674bd9884a0e925eac3b905a12b7652381ec947b28f4191449d97aa127255fc5af028d12762ad84e915ba2f642ac849d09222afa5efc62909c1161e2c385b497bb0d4c1964b4980222d225c5c5570a5e14c420b824d0c012d260b88148908b007c52f4833859e17ac2e0480d906612e4406483f96920c82413c605064a21144138b8b107d2f6e2f582d097b3156c15e82af03860db42734bd7827612aa5eac55b06ce139a5e9c3df0b9d2e2e52985f307720b445c583a08083010404f4bd18c7e1682316c62d0b91295652a81ec979f065c2d78142979b05c40b04bcb8006027404d81e100992f1e084827d015d021e0438bc69793006416c4bc7853a048a5e2c43f075d2f0e52983a69783007c0148862962706ac5894b738292052c0c981fd16e52d6e10d8b5a977f0ce45dec2d316f30c8c1d98b789777086c0b14bb994be063a5dbc17302c52ed60d5821b0bad2ece10581f8976309cc1304baf80462bda5d6c04f01f92eae13d81d5057d2ea600d8af68fd314dc298845516f51f963f487e5057d2e9e52f818c974b0ce45b0c3b9059b0b342f785c506420d545b08648974700042f58b86974324e41dc894294d723d41808850884f29ac2134b9f871a0bd25ceca8b0a992e6e2e28322973308340fb4b9789d607940464b95820201925c9c2170a812a762e485d915390b3616682fb05ee2d861ef8b609723184430b8a310bb62a725c7c19d00c52e361d18b8b85f60f7c17b4b8582e605825a4cb490c0d2b8e571816496870c5c5a14aa187ea2a8417b838b17092e2600e8560970f0ce41694b8585ee0ec4186843495ef15845ae85c515ed2e0e0f88b81948e15925bfc53716fb14bc13c854696f709fc2a344d789ca135a5bcc417075d2dde1b0830905e92dd62d88a31031d2dce0c785c703dd0c1e18382f686af0d5c2f34b71882e0ebc5b7c3b316db2cd41694b6b8b922da62f98605059e2bde57b8320886b10b421a84a496cf084c2874b6582f205825b1c5eb059d2d861d186110c1e17142f5832115ee0b325afca7b074d2d7659a82ce96b707f40f64b59836e2d5e0ba81608147028c07e4b558c260e8a5a9c3b307492d4616780630b0316042fa4b4f8c920bdc5a6c35505f62d2e51f8320969315b40c645df8472177a5a3c30505e90b5e00b82d6968b05a40a14b43802618ba572cae503652d060108860967f04f453f44898c1a122259ec30505ed2cee0cc8b0a9673093407b4a7f858229fa59bc0dd001e013259ac5eb00012cce20b8322966306bc0c64b2f82ce058a596c01b0ad52cae062858f0ac92ca600d8566964f159c2ec81ec964b15ac591c60706412c8631f84f2963f096458f45f9891217e41814b1f84ba0afa58ec24d031d2c6e31385d0963302540314b17841e199a58ac0dd01512c4e10d8164962318c4587c32507be0d543244b0d884a0bd417b835507be0c9453c86308cbb109432e4b0b8ac2000451885af1613063c0a38635849a18d2583c2f50c220d542e28324960b00742b34b038afe1722580c1bf02c12bfe1b982f495fb)) (q (ReplayFast.packedGroup 6 0x23e226bc4d7192d35be11985bc80872b9c1b981bf180e2c0439f804305e902f607680bd03e135b62cd80ec9ad72c3400e831111192d8e6578b0d0bfa0bec5b14d698532070a1b4cc4106d1359e2b58d658c2e17d45c64c6f85a631bc1d24d638ace172469f4d61895a26f263ec4bf09cd0fb6011856a861b0c341f682f69837067c57a430f87da0c3a1b4cc1b06d231f26afc4251475357619c8a7a989b0d646868c4c82430a5c0904d5b895a27b267fc4b119fd35661ac83249aaf18c41758324943b12bc50e45c784a634242e38a489aab13c42734935896212b449a4d438962350a6a9c4b1095a25826a8c253177135362588d4c9a9f12b44f94d4d895a27226a5c4b1138135261dc8b5492a312b44a84d47895a28b253dc42514f62f661dc8bd89a8b15fc2da4d43895a270a6a0c4ad131934fe12984a08b0316040324d3d895a282a69dc197146534e625689929a6f12b45174d35868a067c0324d33832e158a698c22b0ac534be1dc8c169a5b0d145b64d1999be094c68c42ed85da0ba460e4a97808e2a5c0264d2b868a2d72694c4170659292e52581ee99f3080c67c4cad8ace32b2693c02b1255349625c899c9a4711041974d218a72335268fc09300950ad615a81909a3b066468dc5b50b922b6a68cc5c9031d2cc62e48b309a2f009c01688e88bc7178c28047e184a61f8250ec4ad1439345625c89389a27009c2b34d1187ca343e0158aaa98b3094c52485c718b1164e31085929a1b009c2b54d0b83323426129818e9a0f08ac15e4d0582f633ea681c253176b05ec0b18bb502c134060fe8144897b12f428a4ccd8042333267fc4af136913761dc84dc9573012402382fb02ce2ae267ec3e5155533ee115816299f316d40a34ab787722ada67bc02b07ca328a67ac301077215a62b482d08bbf10942ef4bdf97be17ba679c223082133c614e812097e30cbc195841706622fc21d0c61307411256245849507f92a5615f8a95093e0ff2677cb690b69135e0d4817b02c2058c28984d699db17cc5298b8d971a0b42675c5f30c0a2efa674c01f0ad5339e19c8af699cb086413e80aa99c706645194ce18486103c06f4cdf8056159a0bcc17902bd3376139821899b7305c1808a5a99b3090c0554cd7833233560a384e30c5216c2669c3010f91334625c88dc999f094c2ed856b017e07c25c0cb8103dd33361808b5c9997089c0de81649993094c0cc8cc78ac6086c2f44cc584a62972661c5370a5e09e45424cc185260afa208c17b02c50c3e18782f687d30fa420883ac997f094c0f74b8b865e31445c54cbd950a098414a816482ef05dc0b14cbb826a04cc0544c8f8bea17c42ed862b03da323c27f44d785e2135a65cc5f505a52ac60cc8ab1170d32de174856695bb051456e85b2996b109458683a505f6296a659c203177513161158163098a146258dcb1b0a0132c6212825314ad32be2128322995b16d42ec8bbb977605122b4c5f114a2305a26ec203074615a430785af0bd6051c26e82d29777059c5dd81ec995708ac654c163098a145a653c6170bea0e8c17382d086170c2c17a4ca588a211641964ca38ad6185c3184ca1884a0c9201fc0d7007d327e1aa81a8993b10ec58f8aa1065d326e228849c8ba316bc2e88a4899330bec63b4c9786220bda522c42514890abe10182ae992b2e1c19c8b9b973617ba649c2531702292252ec19914ba3162648c4e7097a145a647c21b0a3e1462293c5270a2932361298a489917176420b85f3065a0cc41694c8987be1452643c1ab09dd321620782f2990713dc0e14c8186ce06a2637c41718dd31fe1b3832b18fb30341974b5580560f945aa45df8c260e92202c12d0bbd0f0620283c08a9704a42a54ac1896a2b0206cc55301b12eae09c8baa986b113c61a43c38966005c1ed82da862b0c541e14bf789622fda2fdc44f0bf531060288c40982b2fcc60a4ac787362b1a5e4c4b7179106de0db816498f708ac0b24c79844a07da0e6c1cd09e50f0606d83c10c32164a63bc3fb05ed15a61018569074531d6098813501a131ce1b387da98e30db419745df880e177a3e7c1970f9d299609c8a6498df0cc41964c6d8302011a622c05106da3112635c4ad0a4a133a634c4ad0a4a13425e8cbd102052c860d5813702620d5404780710f4519b62a68b210cd9319e239878298cb04cc09a83b3015930a61f283a684b7088c0fac1f70446145c12281630446145c614825b03ea301c09d84c5099205d425584e7057e2a5416282c309460dda614c22303f507d612b8c2904fe07d2631c311161931860cb814298bf11d41fe4c5d825604bc02f4c5b88ae042262cc199031d315e1158c0698ab0bdc1c5864898a7063c52eca5d028d31461968389065d313e0ce833f14793136303832497fb0ecc0584bab834a1b1a553c003154d2b06149814d17fa2b02550c38915420ec45d583ae87870f0c3174c4b833e050a624c131026a0fec0684c47826204d411580ce988b04dc098808a988712e44074c41826e04c41b4808a987f14942864c3d901e12e441b4c3b8206044c2d2859e9873059c26a4c3788e60a4408a4c3584e214f2619c1f3019d30c6256852509a920361d9880c985f0ecc0fe80ac985b0ae415d8015001e061a615c5790abd30a612b853081070e3c0414c27848208ec0b14c25841615022adc45108ea) (q (ReplayFast.packedGroup 6 0x175466f856b16aa17242fb83b9115e094c18082ef06aa321c0c840c3818604ec1628a75018602ec5ad84ad0baa35240758b6310fd03ae01583e501d52d8e66488b096b70b145eb80c28bab340c061459d84a607bc2ea8a311a11030e05d859d018529561cb840b0635185620b8c708b3b14942568cdf16aa17641d98c2703fa07b410d8516818702ec0618d490c2a00ac1f284b9111a03ae2b5830115562d742fb841706620bbc1aa8328818702ec67b80c31a921672061cb550772003c1f2802b1556105c5aa83b30aca163c524859911e6094c08680eb0186040406b80aa9493014463846159a9233dc25c89ec8bbf0b1409d8ad6897f1e9c63f4363946a2d1205ec2c3159502ee05e8363027602ec21280b30c2a177c25f864785862b5a2efc525095a00745828ca30bbe17641ef83b30a322d6c61344bf897e229a30ac4ad084a0ce46af8bef148a180c1d98a4714a2309c31881fd1b1912fe292839d02f605840b18c691532086c11381db097e14542a28a94817b0d8c05d80bd0c2a00746c5461589ae053c30a8d5d1b8518565b188b0817b0d8c05d80bd0c2a191c6ae89bd182a22a2323c9bb182a229a05ec425017918561b180bb1a06191c45444bf895a373461f83b303fa29521b1c0bb097e12b45248615061a32d41d98dcd0a862d8c00e80291712204444583630351185605d84bf1492007401484ad0c2a26644428b318302004410b814a949314946448ca28c2b12fc25680bb005218541d98c2703fa33144f246159662279225fc0bb097e296c212861519460f7c64b8a49017b094c05e4a498b32223230ac0291ad512fe05d8dc907722f6430785eb06760b4a05dc0bb097e292430a8c8b0962135c6a18879077200746b34c8b85862f5c30aca490c2a12c46a58d4313360ee40148d2c97872ddc6c4461594922f0c2ce86151aca0ecc6138599042e266a5e1c3b91aca176c12985990ad607bc4cd8db903fa0604008814a949329246d18c8b095a2f0a645ca4905862f5a5e1ccc91459292652484ad0b3a1f861dc87e0970b003c68f4a49949235941d983b90b3a309c0fe8599198a27aa524c5db0c2a32342ce461587da176c18682530b3215ac0f7880b11da36e40fe81a9184e0f641b1459d8b3227b225fc0bb097e26dc2cc89e1182a228c00e82530ac228c40c881ab170903b600380ec897f02ec2cc89e11992288205dc61501760d9c27384bf05e902ee30a82c501c212ac5e180bb0766292205dc0091aca16742ed8253199e15ac1988d2901752f0e004813903ce0e741648d7f18fd185616280e101660e7430a852515ae002428a8a490812317c1fe836b065d29262928517043614541ef84ad03ce309c6e681fd04fe07b454285371786176230ac615096229241dc8c8b13760d146674a49949218546be8c9515de086c6544a498c2a12c46e48a4918b216644f24615858a02cc2558139001204ec6e583b90166372c30a8a498b32266230ac2031492093429b8531082e14e430a4ccf85a6195c66785f49917322c62c8c930046243a645c05104a629261018a5719162922637c6170bea31ba6edc2170302150217cc367074a0e8c20b83df05f20cba562c2c515890da602883689bb307f45194dd7804a22ea6eac1991a31374e2b38d1c9ba312e44b341bb844e06ec0b240c1825204b40604bef97de2e1a6e7c02b1b553736292850a9b97253c6e4c59913cd368e1dc8da31ac9371e22185369b8b05cc0a44dad805236b26d5c56705692e26014802311e12e0e0148b828b3300a46d542b58bb2172415a40bd803a2e242b28aab0b32291c05e4dc38c02222a6c9c33b05992c3e2b58aab0c0e2c3a51ec33b032e28f25c6c3b91719191e101864694b7364c1dc8a5b17b12f6e17d8bda9b8307f451b4bc3882e2f0a577c19915dd36d60cc8d0b04a617246da85e89b7f07f46134d6d804604346b685649b6f07f45784d2183fa3482265c373160236dc26582f49b7b04240564dbb8fde31fa338c21b1b6505c65f981708aeb15d43384ce786aa2b0a613c5250a1d30260fe8b26979b149428a4b498b9229820eac02919cd05c66048bcd02e22d240b1814b03aa0a6461382be98270dcc0d440ed970a05cc0a58c13029102ee07680bb03e136e600e8029110d117e22f83529b6f0dcc0df84ec9ac300946964cb1888214da64ac4b11ac12cc62128c9496270fec5734af9804a2cc2323c3b919611806129842515f20f7c32483550c8e2c4c30047e184061f846b24d7f826a126415981330572127c1ee8d7e9b6b05642b342b584a60ad26d9c24d03e136c625689429b5f00942b54dad843a2c9a6d5c253170708745c14b4f87e62d3a6d4cd9d1a39369e0d78da58332063251ccb0314722e1a68dc19706762da468d4da38b6e176c6594da186762da26cfc4ad1235367619c8b689b370f7c1b8c3670c910d8e1b88363093929c620b8a709b330bec57f4d9786722eba6cac0230acd364e17d8b0c9b2300a46b34d8f88aa110a6c6c0bf03d92e6e5cd82d2962310945884d8b884a15ac588c6170c0e2c426c4c49d1b0f0fe41b7864895a7043412980ec8bf72b4c2fd4d8588820cb26c1c101015936061dc8d669aff08640564d7d895a28a26bdc01d10992cc62b38b309af300a45b64d7797be0b4a6bac2810a6135ce19c82cc96c70ce45b14d718086) (ReplayFast.packedGroup 6 0x1de42c983270ef5208e3a18785059204dc09884a3093204d465a881d06960cec411881f009e03443d583f719461fc40cb8aa317db2ae43ca481f903a105c0988133103d208e3a18417103a1e1409881330006207e07b824d189e20823c2c7850e8620646238bec8f0b1d0c411881f1982105c0988135188203443d583df074e185c2b5801b19021e523b9c2b3055a10ec29b8261185a33da3a6c04f19ed1cae09b81330e561dcc3a680570f0930f62588dc4985b0acc156805304c12fae0998135079e2faa3a1c74310470fdc63a47438e86208c6238c4295bf05a451b4a578772334a527c2b9056632ec6b384b704311626099813503fa162452b47438e8635fa3e9caab0ace105c2ec8db30a6d1d0e25687d3188e208c16f8c3d026204d406780d107be086c56f80090e851f4e0988135019e08ac09a813103ce03441ef80cf0436208c15982ad04c214dc20b8d4b0972293c12987d295bf04c409980f715be03e2411cc491045293607c8260904736146588131026604d43fa8823015602b400781fd019e1e6410d822b15ba05a440348239b0a13e46b5849f0262128c09a83b307b6208c5268cbb18ea003c06783df0636144c32b822b068a30b46be84d49b0b35ac6bfc1e7026604d46b38017015632ec526c3b303fa04c409a80cf01a2086c1ef8a4c9ad7312441b4d67893e12641ee8133026a02ac00a8d7e9a9704c409a80cf01a208ac1fd8c3c9a93094c51e4c8d8006124c0988133093214dc07b844297c704e4255800705820b1c6464771826204d43b84761867e06bc5f14743801612aa394c13702621d0c3b0872900ba1ccc039873a8e5304dc09881330e5201cc3934761826204cc02d806f00b21d723a1c72d00b21d82396c13702661d0c02e872c9a87013c07c4d29863e2aaa3b8c225019d1d8609881330ee201b43b045c38b8616e40ad4d23826e04c41b9808a9a3f013c0444cc189260acc24c82ad198133de09881330cc5333e249849904be110a316c62d031933260c384d2998b05ec0234cc184c2371a65fc02500461efa1b1c01f06c532d615982bb034d32c600a8217197532a609b81350091328e1648c8d893e04cc24c8135197602ac10b83dc991704dc09881bf01112ae609b813515710f4e1e983d709391a8e00a84b10d452ad619d8b9a8d4715040ee814c885b151c216845b075d19b60b98540813f078404f46218812116c24e411f8536034c08f448784ae07e2242c2c5156910a62f382a58c4210a214fc487054a0a7c242866c8cbf003c1f145dd827a04ec11642078cbe177410346a18d421a8c0064bd9872a11841a74bc387362f62106c20d1785321e012856697f712c40a640a783e60ec41d780a701f603f40278bfa819708fc0654c85851e045211dc23b198131c616184b1027212aa637c4ad07a2309a546c0a9151a02ba065c40f019531764f5834513b12e266528b88987f0fec612c2250a392ffe1fb822501a92fc6111851c97bb09945ee4bef88c604225eec23315d12f660f2809c97872b040fc4b9f8532076c15f4b8988122e2a570c451081211d424e46158c2a0b6a53bc33b0645202626a861f899e078c3ad461585ba2ffc1d746138952090412284d486a30b6c16c840906a1163e1848b9f099d0f8e09d800c87c329dc570432f832e2be20ffc181184903061dc8c6e817f12e410e80bb00520c740ff80bf077215ac2b28b6d0c2e17d42c78331074a0e8c16880c1082e111c1f183e107020cb421480530c3e1f742ae40bf83fe02fc09f8c9502722d8a0ffc02903fe0d9c05f813f027202ec01482c5065e014c6a984aa88d73144230835285f30db45f841ff8772184c17c40bf8972202405f81ff005211ac0a7861488d7000c23540bf829e12e405f430d861a2f0a2a5c54f0a952d8e16284aa81db12c40764b2b895a30fa566c4ad1b9929c61bf81cc8b27004c56644bf80a636121dac0531a4502fe05f801d076a12fc16280bb08d60024029856b1aca0ee42c9446b86ce0cbe197832b082e0cc423544bf81760ed425f486792b216ee029836d1a45164e56b896081ff093407f441388263212235caab16ba0f7c17d82f2876b02fc0ffc169043a00745828b830b6a16ec5a2818902b502fe05d80bf00a607fc4b28c8110cd07fe05d81ff12b2320443241ff9b5a0c740ff86151b3600a42b2858f0ad6185c10e80bb15562cac1d180c7076e0ed423584290b26036a05fc0bf14e236ec4cc4b5b849a042c07f4a71817e202605d8b5b097f25645c1824d196102fe05f88091b362d6c25f802314e22aaa5adcd9b00522e0c5558a75849a105c29b48098c2a23ac01188088c2b00a440440bf858a00341b48a75017e15ac1b4861507660ee440484a9133226f46df8dac901300042d78561146215f40cb8d3b18c231740c6818f03fe08040e48153050e20242de46158c2e18541d240bf87be00a405f8999032e2bcc5e689e694eb29d4014821d1b5a15ac59581fd0c2e035c1d183b3015d29d61b484a9017602cc4cc8965032e0b2453a83b30772279c1ce8c270a4a07f40a38af10b6a086c5298519074e125420b8c5117b929d632b83311b0921fe0d785d68bab363c298427584ea0982075c36718fe13bc15682bb0385030e0078884817702ec06184ad19be2d542ec83b3184e07f465f40c3818602ec67b802b07ca)))) (q (q (ReplayFast.packedGroup 6 0x1d52393c1ab049a298a391c137026a1d6402b87228b2b04dc09881330b2a1d7c02b87348b2b04dc098813300ba016c39345858e6e32d43a48a650ad6181c09881330f1a0cec53b8417084a16142ca81970ff51e36099813510821fdc6968c2f1a751d2639b856b0c0e1e343a487910fee1df43fe83b90ff60ebc3fb8795882e29da3c8c135026602b40fe8d3a8f1b1cdc1d98d2d16da0cec420477d86762db23bcca8304c11cde3c68cb50ef21cdc126813102660cec2d18589003a00ac0cb819d0f221df43cf47918b1200a4408477d97e6010c3fa4779826e32d42c4801d005204d43cd880b17e61fdc0cb8733016a1de239bccb50b1200a43c8833b0efa1cda3c8c78d191632d40018c3d196a162400e87950f220cec0cb87368f2b000c09b813519891e362c48023003a00a409b81350f4e1e343d98bf30f4a1e5400180470092059c17d833b059e17d465d85b71a011e562c4802300521e9c00e878d00561ec4161865e8f270074011878c8f1f014460c4787801e2b123bcc7810e3d1d7609b81310ad6298c30381ab064a0d540474733826e04c409987790eba01643994775833a20aa39bc589026204d40c787590ef21cdc2e4474f826e04cc3a7878700ae1dd23c2cb7518c11e0609981350ea601643ac477f8b12008c531477d833a20423bdc589004630aa31dc1970c751dde0c98bb88ee3003c055476f95061fda3a8ca830fe51d2e55f85fc8e8f1624014802b100d1cde05a856687c30f842b0472b832e171a390c13d16c519060cb818c8b1300643a387c70e561e8439b81fd026604d432087bd150600543e085890f7633041298beb03de02ac3e185d907660cec2f982d28b13006439b81fd0e561e843a387c70c821ef454187c1002a1c843a1874d082e09342c487ca8c8304dc0988197028e16d42d886051462063c0c6824d035614dc320808e8e8f00643958c450f411cae3a8873703fa00643a387c30ede1cac3a58b6c8e57006400d872a8edf006409b81351a76006c3c7800f008e01240b382fb0f911d1e3a8873703fa00643a38beb0f9615ac2b386170bb20e9420b8537049a07bc3e08a830edd1d461d987508e9700643a5476f9a761ef23b1c1310266014c22080f88ea31cdc0fe80190e921ef45f4800f0f1e006c69d4749826604d400a80aa8e7704c4099873a8e6f1cdc3a480190f861d2e1a287cc8e9300643a487a118ca1cdc3e18cbb05a6003c2fa8b2d0f1d1d26632873700321f0c09b81311976000c045808906aa1d2419d836d0f8d1d2600c82d30bde17143a487c518820c843e34749803212e40df87be8e8704c409987428e8f006409b81350036009c3c785930f891d0e02780f68e7710f439cc05301f11cde00b8cba8e572fd465f472980321f5c3d78d6d0f850bc654187fa8033006429b82b3055a0bc4390877104c11c8609881331a850bc63a580190a6e09343a1874905e21eac3c687a517c2065c3d38845031d0bc615d874b05721d243bd8187055a070c39482f10ede32d400c8537049a04dc09a872b0fde1e4425c81af012a1fd439c872100720c143a3472b826e04c40998197031e17242bf872b0f2606bc39d87770ec601642ac472b832e124c09b8131094604d404a875116321ccc38f873700e60cc4396803906ee0c14395477b8e921ca43a580190a6e09343a18be10fe21e540cb818f0b9215fc6218b188e930d2c178472985e21d2c3b78cb50e8604dc15d82ad103a1ecc3fb8be10386202c0d787510f360d2e009831719510bc63a5876f196a006429b824d026e128c24c82bb055a0d2c3bd8be103860bc43be872906aa1e043a4880b0f361dfc3fb474986761d223c0c137100a1e5c3f9877f835e1d423a4c1370efe1fbc3c881af012a1d223bfc19715011df615d82b9030e1264251834b196a1e343d287a70f661ebc0cb816906761dfa178c2bb055a1dec5f081c30932128c3b7834b0e9632d400c8537049a04dc098813305e21e943d987af032e28f419d8ab90e821e042c28a81000603e459042f1826a04c43b780d10ef60aec1568be103861264251834b196a124c394837705e2003c654477b8932128c3b7834b0e9632d400c85370e8604dc098813305660ab4130881d102e1fc43d580f915460cec0cb800317d91d2e65a80190a6e04c409982b3055a1d2c5f0826101f2000c61e474b826e04d43a5801118d91d2e098813300321d2c07c877a8e9704e465a80190a6e04c409a800300161d2c06781f317f51dee3bd8139196a12c40a6800709551dee15980190a6e0ab41308131026a30ca3a5c76f003214dc3a18493026e0acc25182bb055a098440e880118921e5454f837710321eac0e18359035e02543a5476f8ee2006429b813102660acc1568261185a03e23a8c095032e1cea00cc77100311d16397874500ba1d42394c137026204cc3948a410ef61e0402b876e8ef701b4038877c864f105c191832506aa1ca200cc7430f0a110441188170582207465a84170ef604e400c8a9f0f56310c1918607064e20846548b2d0f292086099813505aa02aa193c1371042067419387408ef71e1422087431046205c40e8cb50e861fc40cb877b18870cfc410477b882e1d0c09b8131064617f4303857b0ada018c0c681ab1a3e0c9e20b83230c0e15b40c685fd0af604dc09881350f562c642ac879500e2) (ReplayFast.packedGroup 6 0x351458c406d89320064251834f01d604c40998b3901d61cec2c4806d005615ac30b85670b9204c409980f9082e30a4250884680db044420b808e807b0b5417a4019834200f403783350f620d2c2c48019093e124c3db83fd07ca15ac303806d016a105c193406d826632d43d9812700da0c8c02d80590ed901be01e81a1069603ac00c849f09260acc15d806f0e7602d41fe8417034e02242c4859500da025419580b90bca0cf2037c0890032127c24984a3196a0ddc2ca82ad00de01b45f583fc80db16242ca810f017204dc0998744807b06841a580eb026204cc16f8111082e03ec126819b007a298c16f8111082e02d465a8595069616242b586070ace17240368073021e02e405b87d3026204cc07582df0222105c07d824d031e065c0b2876f1039059616f8111082e04dc099832100ba19cc0ca403d833602240d08beb0079043e09b81350e46043c2c2403d85be044420b8131026603ac07d824d026a022409b859306960ae4159879d012a1dec3bf81ab035e203c0b2816102ce00f417d80f917920f0c00180a903e608620cdc2df0222105c05a81a1024e0cd43db40b5816a03aa093c34b0ace17642e48789026204cc075841701f6093407081270f6632d420f859514c6063c12f81c7051e32140cd87ab0b4a2ba40f7822f03e10d2e0448589026e04d4015834a834303ac02781310266068407c432b8e46016c3c042ad82661d3c396805b00b21daa0d0c0eb0e9a124c3c7841702220b7c075804f0342322c00c849f05720ab466783fd05e308b428e41a18e8603aa047c08f01d50446088856b05e2068430b8089026604d400b8beb106e2d4c05541a181120f7c59e411181d6022409b81350342164c195811085e303ac3b182f08697008c08885930f610bc60758137026204cc178804f0cc60d2c2b5860701160d54555832510790d2e075804f0112162409b8131026a007404583550696164c645874686971e7453c879a85e302242c48133026a0cd417887b1106e008c00b80ab07660e82178c089026e04d42c98111011204cc09a8017015202ac0fe83b307420d2c69d82f08697022409a8133002e02ac1ed80a905720acc5278be304310cf6555879c866b2fac044432b809e348a193caab0f6d0686044834b03410bce1ac8320849f0d9c5a340eb81d604f453f8088832b022416082b3093212ac29784b30a8d03ae04484af01122fac0ca801905720ab4127822d01120b0400c82b905660aec15684ab0a3a002454a8c4101d50656660824f01120bcc19382dd0662065415982ad04c214dc20b87470ad6181c19584b90646202a195c323105d0c9e15982ad04c214dc00c82b9049e08b42ad851c85e7022416080050955093e04482c117ad06862c4802b003a1e62063c5ff018d065604483f31679064e09e8ad682231e4c2c440b5826204cc39c40898932128c1a98088811f04c409980f88113023c25f80b505660aec1568089082e14dc3bc81a0811302240c988170112044404784bf0fae094c39441938b12022408887af0046023c25f80b503261ca41268a8303f237643f941118f1e023a05ac089011e12fc3eb85890b2a04343c787ae811f162409b8135196a165404780b50e46161402c810f80ba1c7a047c2f3064e156420b8089026e04cc19587af196a16243eb8595021e0444412878b02621d742b58567049a093c07186070b9207ec2c28323064a02e419a833d06aa023c0d5818d032a016c202872f0a261cc22acc2f301120cac3d78cb50b2a209419387d70b1214dc126855901ca161405a85670b92063c0cb87508b0b04dc09981350e461d4c02d871c8ab314dc1268589026e04cc09a875d016a1c8c3ab80590e490cae04483270fae16240868cb50b290c9e1798089104a162409881331552097c0278cb50a6e1ebc01183ed0ace181c2e4832703561dd40c642f3996a022440b8137026204cc15982ad05e60cac3eb826104a61cf42d1432b811220941798595102e162409b882b067e1c8c3a080b7016a02e42ac87d30f5e1d3441442f381121dd2056c2031a7502262c482b305760224056810d034e1652056c089015a12fc1798aa5076616240118d2d0fd90bce05684bf0b12022401182b902660acc15d82ad026a1f9419580030c220bcc20b85370b0a30b2308c58907be0f941b887da8657162401182ad05660ae415d87e506560cb420b82f307ca31ca179c2ad05660ae415d8aab0fc9022605684bf0b120ae415982bb055a02243d1805118822b8c58f87db082e34443f24089815a12fc2c48133026a0224001805105e61edc05d87ab0b0b02ac24f82b3093204d41ee83a7841e2a32179c773154a0ecc12d85890f4e00a469687b8811302b458f80890f1e1eda044c0ad06560d9c056858901120f943c787b0811302b419684170b1204dc0988d0f0f620e9c5558611003a1d1c51880890f322fcc0d586410fe907ae31182f2815b16142c482b3055a32d42ca87350e4602d42b585610c0e28c405687df0646105c29b824d04c2063c54187ce815b162465a85950e6a1c8c05a80ad16de2f12056c589196a165439a8723016a159c2ec80b7026204cc09a873316da0ecc05680ab03fa083c0018c8d01f207ac40f473586760d144204733893e04c40998499026a0f746b380ab00062aa22cac5950e651c8e09981350e46)) (q (ReplayFast.packedGroup 6 0xc92039c3f300e5069e13981a6871311dc1c480b4840f13ec103844a857f12bc0098c9716862b540d4840908b211ec15f80b482971494613845b0a1903b6258813901da12aa098c293029a052c11e813080fb0584160831700261794025839507c601f4245455585520ac40e14543868a0674271452b8a560f545b3451b967a2d1c18282db88f60b6a288c345180913b6101819715e10f4e1b983d3158e13b216dc01705b20b6c1c4828e89b31184055407b81ba0ec4193807b08f2020a262c5b50289128e67280ae893f105c5cd42b785620adc10c449d866212fa24cc9b90406289a08ec43d023a0ec224bc3d1178907ce5e380aa823b10f402981f3075d01ce03983b081eb03d408e8bfe8927078c11e808e86bb0dfc538860906b9122e0ec809c88c70f1c544445d8972261222bc6250b16074a00cc019173111161e883ac886b100c1658a8e880b0b841f343fd832e06744af42498492105406f4387954e2a7a0e9c38703a50fa60cb819d13750f661c48a9287af09cc14a808e87a70dcc39f8ae687970d8405a43c38cde16ac61b43a1895213d4269437789ea139a1b0c38d09a50d3e1cd84e686971a4434b82e10d290c3623d84ee8613016420784f501690b7608985750a990a0623784730e25077e0cc883e8247075c0e1411f86c202d207cc309016903960cb8ba68107047c09140598106002465283b300b2125c245813b027203944cf89c1051e0f2c1a589b5138a12e416689ba81cb020c1eb80d90012020c652845900b204e40ce86c7068a0cfc4d84083810600141bb8083000a02c42548059000a002409e813908c2115c16e832d075e03944d989a3136204144ab8253084a1bfc627834a81cb039407c8457075e0024230832d0952001416e80830a22016409c8105138a27244af834b14f503e6004845708c20cb402c81391381039622b83af0012118419684a90106144402c813901ca270c4df83b9068a1bf2072c457075e12a423080830a22039402c813906721c0c37f86fd09f6271c082842512c103961d080e508ae14ba072c08304da020c22e868f08b20d3a02cc083027203941868083000a03e4072819903be080c04180050952002409c81a517560e8436884d90d9e0a0402c82dd0a220d1450c832d08ae02c202ccbab068a04e40d2845d0d1a002465280590cf22b1c2f283d914310a0614080e48743020c00283a083bf020c00281df0743116c1bbc46301610c360d281990d8503e623080f88503067c19f8baa83bf039404180050952002409e83a10162118422b80d905ba0cb40ef833f068a27da0efc1990d8d03960ef84610012115c196845d075e12a400282dd0106118c2888139050204140d280e504060c345178993032e10943664281810604e40d2837681cb04f40cb80e5175509f600280a883bf020c002827d08b602c20d1c2810272077c0d1427d84fa0e86228852e86ef065c361435b86f60c7c1ad4351862231da1a7c6df00ba0364361427d810609b600280b081f3116405840e593f60cec502408381ca020c2548dcd01ca04f409c80f904fa115c08282190556098429a40f981ca04f409c8083000a02ac121821904e614c2072c083000a04f409c827f08c6150c66c8218808b01143ad405980ae016436340d982720692041c13901b2069404140d9892e122c147408384da117434684590d8e016433c834f08a21b34004813b01b20cec18f89dd0d96020c36081af120e020434e80f901ca25f206cc1390012329422c834f04da1b1c1a584510d9a0ecc0fe8445027604f44f58a05142e0d0c0a385b50b66294c523862b07b228b41e580a1055e28ac33e84ff01b2119c1d1434f84da116c22884590d8e002465281fd092e122c1478139068a0cfc4d88a5d049a14d2136c00908ba1164228845b194a125c2458445051e0f2c0ce826d0d2604e40cb834b936a0cec4e0426d827209b41a5805d0dfe065c4e289c1084a17ec081434b80ba1c0a19ec2971761074e0e980988567005c1e782b2814f10fc55680a70ccd0cd62fa85b70bde28c4195c19715b503d65ff83f7007a03d41d842f784560fec17b8163099a146a193c0dd01a10c36516820313810afe1c4831305b10aee188804a826b005409a42b385660eb215cc38b072e139a106c6f10de612aa00cc01904190ace00c8614855b00641a8428f80320f4a11dc0190c4108be00c8b9e83e700645c441eb80322e2a0eec01915c1069e00c823a83430064351419b80320c32076c01901d9065600c8c9c82cb006463f415d8032303209bc019184104d600c8ac082670064550413180320772093c01902b9044600c8842821f006421a40eb8032209a05cc0190aa902de00c85ca816b006424e408f80320afa044c3b914f901ce00c864908ee31541d683e9193501b61fb84c4807b08940fd401981d61624099813500da000c027834b01560ecc2b58617007a305c01e807301d601b4027834b01122fac2b5860700320cc417987b6807b023c01e80eb00da013c1a585670bb204d40998003015207f40988111082e03ec12681ef04be2062047c07301d601b4027834b0ad6181c00c833114d100f6044801900da04d40998003007a02aa039c0eb00da013c1a5805301122fac2b58617026a04cc00180ab00320b541d985890926128c41e8c17074620bc1ef81ea80df) (q (ReplayFast.packedGroup 6 0x15e0d180050092071402b8a8701c5015e09c86770d16015c0d286b8838b068c2548c3883730c6405a41a7827a04e404c85568347011423e805902810336022847d00b203340a0c40b025f0ae405a40cd808a033409e813b053608b411e80f18a2603c2095c005027a098413b82730151038e254861e808b011407180590a4e02d208dc5450c21045e00481b9172d01160958045027604f423c81170a5e0a5c13c826102360bc2095c5290a29045e23c8536822714a4078c4a909a9038e071838d06ed038e071804481df03c4077853681c712a409d84e909ce0d9414e838b0386075c26940d181e203bc29a40b986b6111c24440a1986a113c248405d84820a3a022c05d0a2a0114294851d00b2028415482b104f2177429b80d108ee10540d380b48143011428a80590a4a151a02ec515008a14a428e805d0a6e09e4277822f09cd017628e805d053213ba02ec0450a5a1454294851d02761774059805d01420a0408b86ef0d320a0c27381a3045e1b4c0c486dc814304f409c8515008a0264294851d000a002435086ad0d6e1a2434f828b08da0a0c2a6808f0cca028434d849309cd02860e2854f05162f74097829f0cea0794358405d8a3a145429485dd01a202cc022852d027a04e404c800500120404095805d0172153c0a0846d01c61a84145854d0cca028405840e38276045a050c0a1099a131c34f869b0d6207445ee40b9808a14b428e85150a521774059805d01a2105435b852d0dde038c14482690a3a145429485dd01661c4c237848f0e0a113461d405d80ba1c4c35b86ef0e161bec237828901c60b84200811307ce18742d3405d840e050402e86e701721a920a0c6ad0dda02e6071826e80bb0014004840100ba1a84354828b05c218842a6405d880209bc3c180e30cd61bac30e8404808b1454294851d00b214c429782930bba02cc068841500ba0e2402282630172081c13681410df21c4435a870908020b84310878284db1a2434b820706961a443c184010c41098e09e80f30d79081e24082068283011402c852f0a2a1474294853105261774068841500ba0e2422780b90282081e241846d08e209b437a41418a2a14c4297851d052614a42ee80d1082a017402c83890172113c09580450a9e02cc09d8141022f0a443c1866f0b56045c033857482831ab435482dd0d4902e602c8389098e139a022c0590a5e145428e85290a620a4c2ee80d1082a01741c480b3027a1c4c35b871b0e1611bc09485510172098413a82b104c609cc13b86d30dc21a6422782dd0df60e44022810f0d7e08cc0a08379040e1c3c16a8bcd07b90de626d84c70e2d0b7620082e106fa0b7205cc55100b20e24385843901e602e405a86990df60de4227840105c20b7630d855c84df0a0414882dc84db1c1c354870b0802152a02ec5150a5214c4297851d052617740688415027a017421f810f04c2083615881a789ea1b3a02ec5150a62147414985290bba02cc06c81a7041a03445e685310a5e036420a826f04da0ac436784c70d8a09dc02e8690851f04f409c8cdc84df016400284a907ba0b64189828f098e11dc273426d8a52001409e8139043209b2106c529095204f409c820d0d4e1b1c381828104de19a427c84cd19ba1412136c26101e602c20d3c00509520bec16c85150a5214c4297851d052617740688415179a1a4c0d386cf09ea043c252841500b20f7413646cf80b204ec27484e7038611dc366c36501691a4e25484f709a6075c2744669827a1c14381829118ce19a4337865b0b5630d4089869301c21af613b82608a0b1a9c38286bd0dbe1b1c0948281052208cc0e785048d831b044774127852a049a365c47308691b0e229847501691b0646388e7116e02ec47446a3833a2c620f7cb1b03dd1a76303856d0bfa16bc0cc8b08873f15ac2fb8607073e329a113c227043e023a346c43b0651195e2f98a5317190916162893d12820b0449c82c7127e0b0c49d8657048a0bb45d14657858224e44a082c5127a0ce434682c7127e129c2928c270766322432b469587721a3a346c2c7127e0b0449c82c312761a34122868f85da15ac653468d8d1a085c495468d83fa0b0449c82c5127a129c292868d0766142c29c89410672335a346c941058224e40fe82c5156224f233ec33b011119e6326833f012a19ce2fe857b171d198e0108566811b022c678808c8cab32ac25546498af617ac03282d302022ff2311c19f067e2c62310c66b0c3a0f9a30ac0030091184612c85308c1311dc277409984fe02622ffc2cb08920f0221ac381089210d2282c54f173909165d0893e813309142828218806700cc0e580690131123e05c8437091d17ee09c84b107e504c60988bb28bc70ca40ee8648879b0f341d74487895e0aca104c209090d172e02881948b870ce42d2ca3f0645168e00b84b70263082c09881f68b2b0e2c1cc808a8a3714e45288a470a5e14c420b824d0caa0e921b7c66704be07f42f14325895e146a177c30100420bbc19283df082e0b441d983aa819f0374067430784062c9a08fc36f023d0b6e18382db05e90e561ca8bca8b27000c0b2458b841e31e22c4c5250a2d161610781f68aeb139c27781db1ad1156e0d785c314c11566436833910dd122e1fd8370889710943028a531aad057e0de815e87e70b1c255407d82f601f21cfc2ef073e) (ReplayFast.packedGroup 6 0x7e469e82531a72003c24240f1825628d409c8d9f025635342af85610b7228c40788d4f02d206bc0a2815b03fa086c53081f703d234f2078c12b01e2353209cc12b1a9a0da46be84b91a9e04c600085af01e104b609c8d9f06d235f409681391b3e014409d8131026d04ee253865e8273176c2db8d4d0952019c2b5801b0046009409b89511a9e04d469e8bbb03fa003c06e8485151a0ac46308167152d04de25688b0826b08840fa4131825615aa096c4b91a9d04ae00d80210253367c1b48d7c824715842b585c5024317d45df411785862a6a08ac24107ad03ce1a2819f00de312a078c0e515a23182077c4b1137503461b580b4819b034401480cc81a3034445b801f10910346012802301a1038e01480251179036e1238c1081b3006c65640d180362182066c023003a213a05cc4c30a2902de10d8b268157361c2ea8536815310ac05a408387f62b0c19380dd08fe020a050c015096204c204fc525095a31a426a83970635027600b83cf0c5d026e22a8546813300942ad409184e20282019c38500650206256814a80bb085c09a4059802205c202bc4ad184d013629284ad0a1609fc613404b85822b22022cac5058a00345e58048807306642da85c90286051c0c7818d046607241018205050e0952004c19f16890016002805d008a0024206840b095213942674005808a0024254848d0816001424d82ad00b2012c01c83530dad00e602280090812012c36c844908161b54165840f0cfe103436d8239009a13e4254852b078200bc01c80e30d75012e02680450012103425484090a161514025840f00ae143c06c848d0816001424d82ad07fe13e402c80810482038c017804903c2023c142835301320244149809b0d8e1a9c38087050dd2071c6338553013d026e04d86fb0e320274387409b8a9e026c35286c50dee1b9c63381c7013f08e41338a8a8137026c35986ab013b08e42ff409b8a9e11cc63384350cd61c342b78c1e8133015c33d86810d0a193c34386cb0d05024604880db0b22165c33286530a92148438c4091846208e43714081808a0024205809a80bb0114004804d091a103425484090a1e142c2a2805d0816001424d8059099e135430981e3011e13bc0e0808080bb102c002840f081a0124068400980ba13d402e800900ce011402c80b5019a0c3409d809e80bb139c02e804500b202dc23d80b509520d82004c05d008a01642548009016e11ec1e540098096011402c813b0012024404e8393016a1b0c06680ab061a07ac14a8bd903b602640e1409d8122017402280590952027405a839109a5024602e804b008a0164254800901520264048809d01de134a048c009009602a404881c100b2026408b8045027a0e6c05a846508ea03340c18261011e038429480b88153011402c813b06ee02d4066809d061a027e14a8c8280bb011402c805d08f602d41c680b718d60132046c25314c501760258059001213bc0eb8377016a03340c180f1052a023c04c8185013d015e094812d0cf50136054808d009a012c02c805d00ae04ac08a408d8552023202ec0590a8e011420784090152013402c852f0a6203cc02e8dbc822b016400480b5022a069c078c13b01e104561b2834f013103c614a81228157011423d818301e20482054c04d026e017400280a9000a01640228115015612a409c84750752077418483dd0572139c1ec82d8827301645be40ab800a02ac0588243051d04de022800500ae045620784090155015e29b80cd00b202d40d182a90419013609c813d009a015c10c827f051e14c202bc04d00ae04f409c82b70096011402c813b00120aac30980b7081603bc05a808b072e2b6202bc05916f6015a05cc0b90d4e1c141e18c66809b016402680570306151a05cc137017204542d485ab0c1a19bc2a6870b06b61c5209bc6a90d5e111c1ad831f054a182a05cc12905420a44146870b0e321c54372837b017208fc2038686809b016402281410099044e1a28aba809b016402682b10742151c02b80b501360112026c045009a103c0898183030d044e022804d081e0164089808f038a02d423d8136838b068c14a81a789d20e3427741a380b2151c298412180960114004813d08ea048209bc0cd01e30a54277404d809a03c409b808f008a060c04d818780b20e8405a418380ae09e4066408d8506023209bc5290495013609b8005009a07145574137855203c402280590a2e103427a80b50257151c02b40f181e20112090ca4d019903be20583990169033602284750a6d032610e887e813b11ec273409b8952069a04cc08b06ea1b32046c52f04c614c202bc04508ea14ba025c08d0096015c5e184e6811b001402c804508fa012c02b838f010302d4207809d0136078409b40578096020403f84ee8097033428b804508fa016402b840f016a0324004804b17ca0d94046404b827a04e402280570192068c207812101320014124804b0a52016425480ef0162140c0c180eb0a6e10fc62f82db07b904862ab804508fa048429840d18952184c404405780ae03bc02b80d105062fba068c05701a214c414b812a80af015c13e81a3000a01240c384a9027a04e40e8809909a9074602b827d0a6204f419e41c5895204ec09c85291991069e20684d4830f0164002813b027a04e412080e3030e0adc28381f280af001402b81a70151))))) (q (q (q (ReplayFast.packedGroup 6 0x2de40f440d382ce2cda042c5f3007100fe0698167007d01ee03d80ed010901ee0028a7f00f5041e0fe810680f7256c04289791316057c4c6807b124a08ac0d1407b82c6260403d83b9010a0f9466d84dd10da33cc4b9416382c6059c0cd415f92f204f44c081b91316021403d852502be05d462585b7194e0ecc02682270a2d06e60b3813d1302057e0428cfb124a01ec6348525095a135417d85690766013402b821309ee089c0af808e8337021403d819b04b625ca0b1c07b010a058c32b82230b6a1764659897283470af4042419b8772080c67684c4820f0f6c02b40998b462eca042c96704960c944b38099049625e40d1898d033625cc002807b0346263405e8085124a00a46d6856b03fa041c6b241a3800a01ec05e8085038624920cdc4f9041e35042928c9700ae2cac2c783f9047502664bc896701322634436801f0496360403d40998132259c328824a830b0ecc0b9c21700ad026603d809910da25e44b3895b02d205cc4c683b90406295c12787c913023264492417392b6259c04c886d02d205cc56e81fd049602040cd41738a4a086c10e8519124a0fec12541078766015a04cc97910da259c4b98173131a0264050895a813301ec0b48107043608944928cf51302262c0c281f9049a066404c8ab71b32233a0c2c169003e3702083c07b077207dc0fe81070b6a16cc529862b09fe147c5e9851882e725e44b98585044a2494436807b02e6336c09e898082e70ecc1078056827b0014323407b80f604f460a8256827b095c03d826304ae01ec09e8255130221b40108c090cd9027e115851c80f7256c09e8989013e0ec40c2816f131a080c12a898100f62494015817312ce02dc208407b800a0eb41e28451058e2b2c19380dd00f611e40dc8614830b21b44c4809f075a0ecc09e898912b6027c12a8981088a121c4c689790406323c062417384aa092a0b7c005030904f64c48973013e0eb41d881c704ad031618082d0813f262412b809f04aa30542588bb70a260acc0b984d114aa2fda04fc95b1312027c2438978813f07d412b822312e626241fb892504aa2604015821f0a260fbc1f581c1029e0f7c04f802f02f630040d1898d04062bcc0f68add039e174c2ec858d0be6031409e823702de15cc2df41a3895a31a426a822f0632068c026409f859207d412b822312e626241fb892504aa260401581c1013e0c1c4c6409f84ae26241f58255013e05d411383d1009907d612b81c103ea25cc130898d04062cbc56e4261931212b413082b312f107060e0825704c7086c5db41c1838225e424389888383256c10d81f512e6095c130898d040609544c0841110da00840e0426184ae10441648255130226241f5809f02ce09840fe8c6e84c310444368021146d07d60fa825784aa37444c0425580e62622127c169043a2b72125c4b9130102161fd8ac30106021419342498492135c4ac424982f61044115891d16022314011822312aa30040d5821b0bae093429b841719fa257421d895b06b20ff4316424789f2354a08fc0b5023e0c2a121c32d18a2117a120c197177108fe0008a3303fa192206ac3fb01a90346194835f01a108f600283f284730f3c1d541d9833a065c4e2408b800a2b5a020ca9f009e1d9404581d9008108d63b383f70766127c1d841458c0e17d419082e3059d0486303812081f30d1407c412f938a05140ce812e82bb0d140974145868a2712097cbdf059d02a621980a88213160416740f990661ed2057c367015e0ca421b842f05ea0dc420580f8815f122c64080af06ce0ed42c98371046a338426c81f2820f05a40a240af8b260d9c0848239015e02c413b8283020e04bc0ae8532825f0d9c2098329086e04bc17a423585ea0b5411a41098b2608e4084423585ea0e4411a423986ce093c5bb85e3046b11641a9410986ce0ed4058810918b611841944231979e1702116c45709c108860cb85b715d508661828afe841b065c19d80370c81081e02b8d21159907ae19c84e283d30b4c55985ef03fa28c458e81f8806f17242e0857f0be616bc03182cf006e050a0f2c147156616d41d9860516660eba0f1c5450a1907864d3895b137e02ec49841dd83fa003c05841db81ba1dc20e8cb59011d071e1d48bf0838b12a43c3414b801e052a0e1c3b91b2105c61dc81708383058c0b38a368023129c00883e283470f2405a4187970e0ce45764185858e2b5a0c1c5370a5e095c21640a38006097c3338441014505c61d2860f17b62c1a0b0c0050955052e25484a7153d04f61dd82ff05a104ee09a8333066e179c2b7865b0276148c15182350a7e140209dc4ff09fa09ac29f41358aa2154c27e412b873e0b2c65340f18256353c0788d471a9a287419d8d1b1afa04d409bc5f30c0a159c16782e5064104d62da85c9065504ae0788d47143a04d40168d7d06762da409541358ace04aa096c795075d04ae2e485b51a9a31840a9864082530cec6778c6081e303c409b84a90252353c09587871b3d04ae1978d4c825303c409b812d1a9a28740cb812b027634e40948951026a34f4129813d1b3e009c6be81111a6e35941d9800f01ba02bc0fe81419496051a09ec0f1026e129c028865e8253008c0158128827703c409b84a70273014c32f412b9a9a065c0788137095200042b08d3b0b5e28c40fe8c6102ce05840d5818b049a) (ReplayFast.packedGroup 6 0x9c40608053058a02bc1f48013065e0d8c42a400d801a028c0b28441017e02bc4a3815184ae2e0a05fc1650146003405f80af076a0d54029844102a222ea0b2c2710522028c0068271017e02bc49140a381460ed41aa8053088203fc05788f702a3065c07940ff84be14da079cc87035e01e42e4810b01fe062a051c271015e05444b8400d84e2003414884bf00a60b140cb80af0662240457a81d51135003600682710146014c060c2c5015e0a4c101807681470b140ea8165032e0d8c16288551b5e030404588a880f300940d7807880ef022c4c3400d84e2083c03b800d00a60a42006c28f001a0a0203bc27100ee014c05780a280ef09c407983b5001a0d540b2889111ee007c0b48095035e31842c3807681e70594051c8cd10d605a40798984801b0b14051800c841f09c41458053041e0a460578976841f014c001829101ba082454681fd041e02bc4c3819707722acc1a28984852723340128d3a852302bc4b8415182a22332147c16512ed0a060b289f484e312e41ce81b904e20a3c1b48051026a26bc43b801f0ad60a04111428f84e20a36028828b858a0752138c4b904e10a262578222850b0d5403b427d815e26ba138c271026a09d413bcc8704a62d22138c4b904ee04d41388369134909c613b8271026a0da413e428181823252138c13506d226e409a836900a20b145398271192909fe05789b884ef12e409a827f026a09dc16280af0116269446e89bd14e60ee46b080ee84ff02bc4d2827d967e26ba13cc025109909de47081af190e17243da89c484eb02bc46e426f887629b2131c45908760f345bf4135897204d20f4c00f057504d60578134838b17440a34151832e009464381af146617241364135858a022c0f481b907d204d40e2826f04c627d209ac3e906c609d409a815084eb2be4488427380a209c61dc82f8838b0b140458721167e0d8c13781c5113509be1b1805104de03042db856b02aa050a137c051058a0754454415195f2240209ac3b902a2185c2fa864b0b9e0e941698bd5026a108420d8343068a100441d85f882a316dc2b6856b028600940a887b5121d09b631a818a84c736d450842079b6a243a0f4c1e9015e081c4868a490f1e114c1b682c50116289c131872113fe31645124263895e09561bb8352840f28940cc8af883d30b1404581b9015e2a941d985cb07d2081c4808911121e0d1462c81e911ed081e1f48af8839f065c58441c7832e0cec0f440d5832e2c2a009c013001901060dc8040810f31ec1158ac301aa11fc04340ab832e051a020c1c7015625dc0e7820712de255c020897d033234c4490802b16aa28cc1d981fd0406015c4bf40ab8082073c0e3820712de255c1ce897d033202ac1268cbd04f217a40c7852f0436172420b87f90a39081e12d8040838f071c12a81cf0082096c1368263040e159c2b58ca707660ee42ec85b504de2eec0fe80571a3a264a137cd1d12e9098e03d8cfb045631ec0bd851703561324273835504c621bc2ac81de84db0b7c1ce81bb180e315c0df8b0109d213bc264849306ea145424a84430a5e09e429b4145867205120e3c255008201ec0e3895e84cf181c53b425584ce010403d825b04aa25c44c28339033234742b1860504360c8c53a85e884af093429b425585ee095c2658255004609ae19d8af684cf25640e7807b12be0ce416182cd077225841238160836b06d45ab426380420c041cf426180362c3a06cc20301b1095e6d4892684ab36a446941cf839e25ec4ae807b131e1f9c3f1821f007226420e7c1cf0082027c490825b12ae25bc163807312ee00ac04580ad12fd081e01580271165073e03d8041039e01ec039809f04b602141638975040e16d42ec808b1966264a124c4c109d1081e4c28cdf124d027e1fb809e839f257c0398959038f0ce41248ccd10c902166758d1c8083010404281b912c502160208953038e1f543e8807b039e25b41dc808512d5071e02089530faa1f4403d81c712d600e44b641cf80f6071e10f896a8193007c56f40418372010205cc19706c501060e7804112fa081c0cc839d017225bc1b18869038e325c18883fb15fe02ac49088cb049a032205cc207038e25f40cc8c3f124200a45854041839e081c03d80b909721f743ec89850332061c4c383b9010900160028040808b0014022404b800a012a127c0050ca9092e0028ace847700141c34237800a121205ec005017908be0028ac4844700145b141d5800a2b2a0b8c005153d04ee0028508801b001400640b980f60014161808b095602e40b883b9027628e419c819906aa35546bb417193260754494413b87721fac493802902e235e4000856b083e10642f586270c2e04ec5ea8401074502160428b86843f06640c3420792ae01ec0e1895f000a0ce41618ad7095602e44b0891d077235e20fac3f71849073e0e781f512f625744c8817500f6081c4c740b987f602e463b4039867200e42f98605170e0b3c581832307760ef41be8469084d081e3f387e31b3a00e20fac1cf00f607d4039845d00f6071c25c87dd0fb2261c675803883eb255c4af81c306722d3a0e7c16f027a05d20c3c339040e0ecc0c38ab30a7207f459541c7897225da0e1c4b912b107060028abc8373001453f41a386720bca0cdc46906b905d625c898282bf066419c815e82c70bec069415f8d3a)) (q (ReplayFast.packedGroup 6 0x31c4043c2bf0022021c086820f035e321c2e487b513810436088808785860584008808709ae27644cd81971ab6195c67c4087802201cc26b89e880230afc008406b95fa13b2008cc7100120044035808700820cec0868c9703520f7c1aa876906422c943018a4714a20e8c1d98111058605640f681fd001e015c0b888e4821b0cec0128c9f1649041612b85d6810f31c40358087002102c619d8b6b0c82054c094408780e604440d4833b06aa0c843038daf18262382035c24b0022044467f8c7103520d543b08c1311b50046008824a80d3313c4ee4055832e063a008c0090022135c02a8069067e021c035814b048e2d844b6406b859a0ee41db806a810f052c4b1406980aa052c4b54055810e015419f806916d60c3c0ce818f049a361c08f84310a6d01ae16f8b690b6a18dc0cc814703d6080429e84bb0cb101a6474806918e2265a034c33f00d624e4561835503be193459280690ce5021e4b589dd06760c3c57b82cd076623c40118d87023e04140ed894080d7008c1f68d950002181c2e4857b00e101660078105016101560208963096a25b45d2896a808701ac031401186220bd41aa8c7100e6135c256810c80130afc0f080090022273c0888c71134d004602181e10012021c4d380590022038402a408783c200240708087128a35c401181e58ace347450241e183ca0824638800901c201cc1a881e0841f304c46f420983ca002410441e58222079410787e1001204f426b89ec841f002426b89d8841331c44d841e580e6002426b89e9022231c44df4009857e0022086c99d13e227bc101819f0e961932004cc1318e20022063cb0d05f6037a004cc6300e6325c0d483df07f60d5426b81e5001226a447089c51266267419c810d004608740638320801301cc0f280e1001227bc49f8d970d8107964ed81111365034e19d83b303ca0ebc0fe841701a607e206fc33b0b49036e06d80de840f23b408888de83d3340c02041dd84221502038c64d067e1ed40388b8e83af12dc11e41c58692118a08ac1d70229070e0118d7a832b065c09a418b801e05c20c1c2530081029621f80a5178900162ca8004814b05c4052823a800b0464002417587722aca0b4c37315fe31f40b04165972a03f20b1c34d034a1b220adcaff05f60cec5ae41558ad6181c19d8b7114ed04d610181c4826707f463c4111822203962b385b501ca054c630411182ae0554118864081af16d42f98a5305a60b441d183a508ce111c200838108510326000857b0ad618e419f819f09c628cc03282030121024e0fe80d71b05020e322853680f335d404140138582004a004c4b9001a002403c809300e6242c00f80c90246243a064c4871201024e03c8009001a024c42a814f10ae06e4088885310b60334091407984ee0024049800d019204cc0b480250abe16e40d7807902b60d5410d8c91047904ce24380c9004a04cc4478123112d04ce01282c70412022c0d78a6301e7093404140c9804a158451880c91b4e2812064c0250ac228c407981690abe16e406481fd03ee086c0d7815a81e7369c45640e98116288a049c00d0012038404940e3867632e203cc025035e01e453180e91485024e163805503a9020e29b809b0a61002625c800880df109462640098372002202dc7e903f10026006800900b6283c50a890514360cfc037889f033e009464380010b6a15ec625806302ce024c0f4405b865e240c483833f033e016c6578363005217f442988b90af616bc0328147020207f40078b1480b70cfc522400980b60384004833b01c60cbc48c819f06c62164007823f0052020c45f40e3867600342128c0f01c6291400f802501c2015405e8d4910a1038e212833b148a009406981f90b5a07f448d8d5f033e1d2a069c24d147903060b38b848013016c070800d0012009400f80e30106215a004c00d0ace00042da857b065e24540cf80091a5a34d45198857076604040ee40bf8ad6099a02dc00d01c2016c012801f0052242c486885511760cec212800f01ba303c4888077040e23da03bc209074d016e006856b0c0e01dc02d8a77143d016e2b5860714ee159c2e485b500b501de006856b0c0e159c2ec85c90b6a01dc4868a1f0676108c20e8b6d16ba0bec20181cf13fe02fc5138499055e2b7c51b894b01a6229205fc835107213e41df8a250c320d5c32640778ace17242da842500b7242c02d89fd017625245108009189634ac0b188a280b7065c69d81af04d9003600685cb00b600340ca805300ee02bc0e1405b8972003421d80bf0182094c03b800d087603cc2b585670abe04cc2fa85c90b0609d40d7818b075e0ecc169833100b60a14346413380ee09f2060c4b9018103ce012802911ba0fd445a40c1801a10ec03b82c5015e26940458182801b003403b80af097226e203bc0c10b7601da060c0770b9601dc09a800d06d205d2037c19f00de002205fc3b1075e0f1c131840901a101de25c800d018212fc22083b5026601dc1da844106aa014c05f40c1826a12e419780af119901de057890c801b12e4006827100ee0da4433407780ee0ed41aa8053088200341b3827507d203ca05fc1af004a298c5ad807880ef09c400680af12b1003614480770b760032051c2c5011501de25c800d04e20b141b4897704e601da022c017062e03742f283470089003625c800d0146) (q (ReplayFast.packedGroup 6 0x3a659a8bd4813f00e405e809f0082212c05680d981462352056c0210159027e05e803901b203a404f8daa81d336ac010885903be215a04fc02b0042027c42440d98bbe02f401c81bb04a6065442e40d78772031205ec039010f009c098407580422122030c417003600042bd855f0b0602540a98075063e042c030810101f5018e0cf834500c5016602980bc8097014c0254039807201644d288d9010e02bc0608873003602264d389a306762bdc4d3408780b200e419289a480b300e402c808713ea035c4fe808913fe0214500408980b200e404389f51402065c06b89fd01120ee40c38a0281af035c4ff8a01154a0ecc04440d78bbe280c1dc8a0101130d1419a82d2810f00e402c807d1122022447b405980720164043832511ea36a447e408780b200e419280870113006c0984087863a030468d888e80b300e405780c111f2224c00d81e48073021c06c803900b202240b789b8811326dc0e089bb01122564064c11b19962a640e84089935e07846af40598072021c02c89b9058e237406c89b71376093c49780230372048c4d740598072021c06c80c912b226f44db88dd137606e44d783b90672022420b852f0a6e14e4126825903de151c0fe845b00b221dc1f48af4819326f44db89bb1aba02460dc89ae8073036404380390122242c4878199043e24040838afa8123021c01c80311221010e0f58120807306e402180d9010e02440d2834d006200e411e816f01e202145094039832e283c01c833b0d92022a048ca1f058e00c40744039907220d45078a2700722892021c0d9010e06e406b84f9032e03bc0708139019202442088c01026206ac011864102ca172419d81770afe010a064c01b15ea032419d8a1082cb08ac4a34091914e024444d4139941a024451040d7832e035c57d81fd0406284c19d8af51152300400781ab0c92170432040d7905a20c45068a2304060ee409a814704a6035a077c04104a6076a06cc08701b223740df8203032e051c2da857f026a093412988cd088212fc029833102c9036604380d90bbe05ec4d7813913720474111895904a603bc1f48345176a2bd443b413982f626bc4de82c5038621dc681813912b1070e1dc82c5003634b4077816082f701f443b81c302f625620e1c01b04a602d44dd417b897e0fa40f940d98bbe070c04380d90822086c0bd843b023a330a0bdc4ed144d03660cb80d9041205ec00d820314650826452811d10d5070e2ef80870386104410d820909da083a104c411043601f42768208841f261c100c053040108261628a130176093c4a74201858a197a0e1c087038507ce1988af48387065c06c806b02f7261c24e820e81b3094c06c81351451036662c8d0b11522ca42e4408781b202bc043817b11be0c9446d88e306720bdc57b81c3116905ee16181b90116082468d80311211036603980af010e0364008817b1156006c6e98a2a81b30c94057808701b20804108801b165200042b581f28423080400d89b1138200042bd83450d45080643a887910fa0ce457b82f70046217a0f9c6070af6172413580711369036619280af027a021c10080d916520b0c68e81f284030804300821d1b46084210ec0311141084668d8091115903f622084bf00a611ac07e420f9152306c514420980e6245c4818da312250806039889d1156368c45741bf8bbe2442096c023003a2152071c0e304420ecc303812c836b0cec324400784b6001a01ccc59007105de110833b1645038e11080e2822f337c68e40cb84b203ac1138176800f06fc6038b0116ca315c27484ef180208042648375000e14540658117081206d4251420184922f5a0f9c0f117ad07b61d980c483d715b468541bb8cc60ad20bdc17b135106d60dd81b51532013404741e18c0a0ad20efc44b0569076e0cb8cc6835306a413c41c5803e00a442f41a98036007c46b417b802226fa0a9c01b07c1054600f801d1255029616380a4829705ec618403f8af20f7c115803f19f5047e1fb83b0821b009c01588b481b7009c010884c816b297c250409d879e071408e801700fa027418a80db03e502a625982b2813b005c04e83150626071405a80a907e208e205cc02d1a4d02c62b586170c0e0c1459e8b4707be0d541d1832107660cc416b40358772364a018c19700d500be0178c76802301cc0188011064a26ca008c073063a079c008803110f600d400f833b164a0d540588ac3126502c60398031006a0c740f3801110f6007c2b5860714ee105c0a84035864a01cc018899d00e600c44d9831d03ce004443d89c506722bdc00d84cb11c100c6192810d016202e403989db0676065c0948af7006a00c45a840b1863a079c0088073111202c444f410d864a0434039811f1b5234742bf86230996241208fc0731a36286a086c31d03ce00440398d1b064a227a060cc710182043400489a7021a00240cb8c1315f223e2048c197044234741a286390afe138c04880648183043400484d7139d002615f8c71001100be5a68ac2801300240868041005e052c060833b192e0b0c007817107f6047a060c1a906aa0cec19085fd0af60c440cb81290182018a0a5c111134500be15f8c7100120104017804f017900be086802f09ae272c40187ff11ce26540cb812906762da42da85c9028e19040c78233035a06c413285bc823f23645d7892c821b) (ReplayFast.packedGroup 6 0x20c19289b8810702540058083013604f44cc409b8106002c04a89990136020c04a800b1332268404f89970772364c4cb409f8106025400583251331026e057899a8107025404d8083001a26dc0d7802514c636bc12686070a6e070420b89af147626ea04dc2c30116020e04a8083137a06bc0128daf14c6185c12681b90a6e26bc20b8a588107003404183251362270c0128d8081070094643856b0b92181c041824d14c1020e00585370a62020c2aa809a80b7097c02d4095810e002c692800b0972027c05681c1012902b604f84b90016028c4cd409f810e002c69284b9001606e404f409586b202544cb409f932e1a544d04087890e01cc0058087133226bc4dd8025001a048c4db4087801600fc25c8997133e266c19c8c22807f0b1c21d8aa5007e04ec2974085824626ea03ec93300e624ba036c1c7032e034a01dc62b06dd00e61628192806307f41268a5c8017096c018800b007200ec021c43b0bbe00fa01cc03911b2269c01385670ac215f42e285c900e226aa01dc00b006200ec4d381b91346236401c809d135100ee018800b135206e44d188d9007200ec16280270ad6185c682808b125a34bc4d6403b935221cc18082c5004e15ac2fa8bd5011626b2005c039006201b4005803b11be010c4718339024608d4086406d8062002c470806d0062002c01d804300721a544728bb50192060a036c031001600ec46f80430072036c2b5814511c5010e018800b0372236a01dc00b0062010c01d80f111c100ee021803b001600c4162806d04022312036c031001602ec12788b4808700ec00580310072036c42683010086238421d880d075d010e01d8039001600c4426830101b60b14074808b11c900ee005803111b601f401880390016036c01d804b118900ee12980b511c5002e01c8031001600ec0b7804300bf0104029c43f007d010e0b7823d004e15ac2b286070b3601b401f84171ab22b4c498403f810e0eba01dc0390062002c11e81b9004e047401d8c03154a10241d9843b004e2db419880d108b614ba01dccff1ac6255a005c00b007200c40dc803b137e26cc013856b0c0e068c4e2400b807e00e401881b90076010c0208053082230045ac81bd1a0a089c065809f0a62105c21c8283024a03dc00581610d2a344449a4053804e027443c83010ad603242fa8bd51385010e01f8039006206e401d8027017615ac30b80530086341404e893080a714945e6851707be08ac31889308087009c04e88790272270a01fc039006206e401d89b106b2009c2b3856b0b92176430380ef0082290c20b809f0a6e093412e819103e206ac10d81b7007d00ee01d804300a6257425f8331199a080443d4053804e344c2b585d90bea094c0f8821b082221ec28889c48087014c2ef80430d2a2582021c0bb058a05841278695126900ee01d805312ad00ee0138d63136900c601880bd00be00ec47a804311f2021447e4043823a10ec6618d32807700c401d8043087e035a021c03b006203c411e806d015a02f401c804101b2010c6e788c081e3047421d8cc30821036648a8dd5117900c6018803b015a02f401c80d91a0a22fc08b891881b310445ac8d050196089c29b811b082e1a5468888c281af10445ac809f044d00c605680bd007600e401888fb01ae1a5447f80d905f6052a06cc8fb119223e421285c311f9035e34a85df11fd00c601c803b017a02b40f480311a062342018c0d70062036206bc2c501761a542ef824f118502b605e805f0072241c0568117117102b66838906813f096429b409d86b20256013856b0256308a02fc07d007501361018ce2807700ec05e803910a20084098403f844e05e4047403b807e02f402f803b0072025424b804d013a241410f8918813b00842b3809d00420c041cf8ccd05d634a204ecd1d120d0136429821f10b500fe02f803f092e00ea01fc0bd00be00e404a80a310ae244c481803f0766015c0268ccb0426074201fc3010042336c1688c1d117a00fc2f640958382017a049c6710a2d021e297845b16fd017e01c805f017a021c018885d004215ac0dc8909028a246a043c857015a245a037c2570481017e01d805f00a7110402982430a5d017e025803b813e00ec01c8087119100ee04f80390076017c428806f11f2070447a8ccd067223f202fc03b02de00e404f805f00df028c01dc09f007200ec4288021029e158451880010b5e23fc3d487ad01e100ee01d809f007206e40378d0d1a26024c04a83590bea181c2fb809d05de27ea04ec5c90c0e06646d2818f0356093404140958126344c2e485b51a1a18e42fa80271036281c4fb8ccd018a041c50240939a1a181c449888f06b22c0c44b406f8076027c01c805f821628140378a088077027c01c814f01f600ec04f803900be02540498d0d0bea27ec0f68aa4812b042c01c4093912e06640138bb9049a10ec29b405f813a00ee04f8039037200ec42888ff11f629ac47a802101d100ee04f81b90072035c4fc88950602009c68685f5018a0ecc000857b0aee02540cb8d3b00be024c01d41078332338c6d28341028608cc10284fb035a06c426f40d79a1a17d4083810b13f6035c5054139860203a2085c0271ba5041e44c8695111d03ee3d687a910a223fc01086630b6a1724078c8fd0332338c0c7818d028608cc102825103920a9a077c3591941)))) (q (q (ReplayFast.packedGroup 6 0x8c03b807b04be028c4cd89e1009216b4002c9cf0146266c02689ed040601244f080cf00f6001449e80b71b7234ea026c0a3133602dc026813d13c1028e2fd89e9014631c44f040b1896206045b940a3827e03e44ec80b103022e4c05140b38bf6266c055c073016500c610180aa800b01cc4f480c1110e0014005801b1b0200c2067c0970772273c67685c91a7e27aa04bc097133600540dc89d9019e07e412680bd13d5033e0dc89d90416266c0fe83b913b2065c62e8ab2816f273c06789e90182278402480eb0ad6329c1d98589016e015a075c19700920bb41d9858900ae086c6db40cf818202ce4f0816f0093012405980cf139d02ce4f682030165033e067893d01bb00ac58540cf826602ce0a385b10c5216d44f689eb01660ecc1dc89e9075a0ebc1f5834513d2138427884e7021e0d94689800a8167051c2d9862b0b6228c44f685010a722c74298404d97ce221c05886950ad627b42fa804d0189008e44382c9004502c64cd80b30162028c4f440b3819e17d405940cf97ce15aa059c8870602061416840b18bf6266a051c69513d901de051893d01c201da051c0a301322782051c0c1187e24f40518013016227aa03bc00f01ba01da058cb3b0181028e16480f70be62bfc17d8c5d059d026601580d4812f06e44ec865701ed01fe0ce8d7705a617bc2be8a31171e2c640c684a1012e18941438ae4809b0ecc02b81fd146601260cc89ea80630c944ec402398ba333200bcc79006200f2009c0230052002e4788017095a004c474804d11da002c47780b1019e012200bc01311d20134476800b11de0ce40b082c311d61a5466680b1109e2cc410f803a8027004c27c80168027004c058404d8372028c47440498d2a23aa00bc1c10161004e192809911ce004c05980eb0099004e00b88b700fe03742f2831700260e54024407f8132239c192884f00fe013647880f9009a00ea07cc2c101dd02661928099007603e445b803d18f209340fe8a5d11e103e605980eb167623c2077c4b702c1033e058800b11de0ee46b988f08147028c05788ea8147028c00588ef0d2a02c2031c19f00c502c606780f111e5002e03980f1016217ec00588eb01de06e468b40ef8bf6002c07880b100e623ac01588b701de036447640ef8bf6002c07880b100e623ac01588b7046a0ce44784075812a01d445d40b18162033e076800a816303c4058848711d102c607880b111da2a941d98d2d11e102c6078812311e101fe01080b0808f003c06e80cf00fe011a006c083001903ae01580bf11d5037e4e5813513bd03360f380008163006c4754089816224ec066831d127624f40448939128201cc49f8d7307660ee40b98942811324e449d8073127e24ac4a080af127a0ce40cc81870112250a058c93b01620336057893c8163086415f80cd00e602c449f40bf804e008c49d40ad8672109432e82e70b8502261018174810b037c17480be80030444000401f9b4203da000c085010600ec0008b13015e304c10c81c50111000604280af010600ec6098001010600ec077801f015a16142d6872707a502b600f82df00e6020c01d8aff05f603ac07c89c3015a2f5207cc08302b600ea077c08300762bfc17d887918162c4c2fa81c50ad503ae04180eb137d0006041803b00ce0b7c57f80f901de007c0dc89b10002299a07ccc13007503be01d821910e903ae04189c50076019c19d80df169611a4097835d01f1018e1a2822d00c50216088808301d612e44d28085137203bc16280fb032626f207dc08301de09cc01d40ef810626dc07d89bd0b160cec041892f005202fc52280ee81f7020c19d867d14f603be20b80ff12b1021604184b9134a03ac00689b7010a0e740fa80ee810b020c04240f78b9216d40e740f18106044401d40eb822206e407540ef810600b4014807c8007159c2b585610b92181c2be800281d7020c25c89ae815b33a42fa4001833a0cfc0008561164a18cc51885c509c202b43da40e98a6e182422140db805a2f02002c04f000902de0fe80b68007000c3da833f0c9a06ac5fc8b8e81b310ec08f400582320b0c57f8373000902f6250819d068a02f206bc1fd0b39034e19d823481a3005411b40cb970207f43bb814c817b19242e04083896208f404140bb882e047a04dc33b1779020e05084b1010602ec25c824b13fd020e638808280b30164060408f858605c2041c0cb017612e405084b1044627f404184b1002a280404780791406026c6ae84e9017a25c2065cc71017606e425c80a113e903260578a14817731c405d808f972605f410b80830962015c29283d50a2a078c04785170452017462f85368177020c25881e7002a01e412680bb013613a427b80eb150a145c2648b72817b13dc07540798fd201e40a6409b810612c400a829501360454093814881770aa410a809a816b00b40148dd6815b066c191409f897226ea04dc08303410256015812c810f001c4ce4009863a0022041c17f03b9001e003800a8077020c00588d7007623840398cd08077002c04188d719a20c9409e808311b6002c46b800d040e23941dc803b018206a45d188e28077020c46d88e50772002c46b800d040e0cec55a8a7b05a6105c462803b0be1020e0438083013626fc04a827e8137021c041809b136602544dc800b133a06bc19d8b6b03b2063204dc087012a) (q (ReplayFast.packedGroup 6 0x674027810900ca15f4070404f868a013c2a186370be632dc167404f833a0d1461a8661199a15c402782cf02ba34ac2f780270afa074c5c7404f986a198431f8571068a33340ce82fd0066044c5c7857f0c6e07342704033833a00cc2e485c11a2618cc0e984e0806706743da80330ace18dc31284e0808715f4073402d9a1a115a015c007005a00a400082c900e6010c027802b004a24dc03180b9019e1724250824d1765013e0218029000234b409183b3154a02ca021c0290002274c4a0802b0ace03dc2fd899e805b0b1c021802d000202340d584e907ee12f40b0404381a6036405940298052001e07680068053010c027805100c201ac01480e480d7020c039803b149210f405f895880c312e4028c04f008601442fd831d00c2018c01d4061805610ec0374051809e0144039826f154a275c1d98d2d13c90146039804f00860b1c012801d00a20754442404f80e6013c030800500d6266403981d700eb01c44eb406b80e6013c030819702de011409a872b049a259421f853680c3010c0148083009e01cc2b585670c0e17d42ec8061055e26dc04d809080c3020c039811102de26f2027c16f008601d42fd84b90056013c4cf856b0242121c4cb404f897201140158c9300bd010e027807d0086018403a4043808601862fd80068087172c03c80730086018403e806b0076020c43083011a562502035c5cb010201aa021c07d008609bc68a4081897201f6039804f007e252203cc16f009e01e4039894f12920e744a6823d0962047403e8c59124501e62fd8007009e12e44958005051a01ae027800500e6009411e811d123e324c6d840638b960012027c5fb00d612e4044806b000e0c74039808102aa018c027800f0082094c03c85c100a90226044806b000e12e415989388113001c04484af1271022625c806b873a02240a785fb00d60202044c0890106044403e406b80e6065c0718947015201ac4a7409180e60242027c02b004200b40278024816b00040748936804b009405a800a81df01cc029402383ce00044ee8023127103ae066899680ef01cc1ce807700da275a05cc02d017200ac074c06d1271039e2f782cf01c30ba42b040dd868a279206dc4e113dd033e19d8136819301cc06440bf8b320002031c2df00c5009601280be818f020c0e240b7884a031a056c9b90106278a040c007125501d625c800480cf022449b404b8152012a030c06700e9011e05780048047008c4ed807313ae00f60cc80dc8047011c01e8c3f004500f64eb8023015a01141ce80e1033212b42928223000a112c2e4818d031e06ac126803d0a2a125407440238046011e05b89388047272c129813f00c206642ce81fd1a1615b42e48aef0436094c05680450f0a059c01189d70042345c2258883008e00143c78081034e0d4a011c0af004502de0cc80cf1396354468c801d13ae02dc44140cf8156220c59d802b0026304c4eb40ad98b2272c59d8017015a24e205bc0af18c60012056c02b13ae00744418c13002502ae00b89390147007459d409d94920db43c7845304a9025e18e81e701820b0c438809701de220a04bc2c9063a079c0608883111635cc1d983b902e6011204ac31d03ce030419f8199012e367404a8882812f16d431b8143028e13840b3820309e231a4022409585be1814582832119ce022203dc07300222742033c067004e025400d886280e30cec4f2807b0646105c0ce80970c6e18e42bf856d00e2019425088eb0202039c1268bad12c9025e19d8323082e2a4429c852e80f7279419d85fd0c0e15ec2f586330ada302c1698403033a12843da8b8f09c206ac14381cb070a13c4279863d0c8613ac2e685e106aa06cc33c830280f3065c2d7863b036901de043807313310126112804880c7036c0158b4080c309044cb405380022732027c04f10c209140ea4049832e07dc0fd81fd049a314a022c04b13e2018c4ea8045134212c400a80530092277c03b89e70012223403c800b16522a744b6801b0196093413080610676062457a4079808a268400a84b100ee279c02589f100c627540298ae7011e0f7c4b68b910c6101de4f9806313aa014c02489df008a268419c8ccd111a0054258818116e6093403c4063808a02844d04053808a268425882230009012e11e804509622682024c04501f22682022c04513ce02bc00289f30332204c02489df0672012c01b818f1b3a014c2da8265028d014e1068199067200dc0c782871b3a04a431b816d02d61384537838306fe2d2a025c04513ce02bc00289f30092277c19c8199102a204c6ce8b6b025216d40c6818f028e072414382651add0126022832513cd011602989d5009227cc0cc8063009625b46a88d190042250c022888c80c727cc02489df00c625b403d807713be0c04695407b804201de11b800f1119018e02989d513e606646848d510b92170401380210afe18cc031405393e6005c59d802b128501264f9800500a625b403b89d5009227c405681b913bd01de029896d000a27cc0cc8d090b9215b422589f1090e04844ef4053800a27cc0cc813f00a606e44f889df06720274666800b111a013c0b181d4809b00ac120404982be121c4ef40239622001601181b913b2001405589e88047028c4cd4005800a06e44ec4005800a008c024809713d9012609e8023800a028c4cd89e10092) (ReplayFast.packedGroup 5 0x93407e4021801e06e401080291396265c0cb8027058a022c02280df0e56093407e8962804f265c0cb8005005627742568027008900ae0028161069a27740d2833f0d9100a601480170d2a011425685250446001406780850bb2105c04985368053008400b800f132a1a5402284ad0446001410f89d2804306e40078017002a00a44e584b10056220c010856b0196181c12682230a6e00144ee8417067e0c8a015c4b1030202c46ed827b01e500a634a8045042e015c1d9868e802f06e44eb801700e2001200bc0171332005400780530372275c068896513ca0096129819d01ae02f200bc00f00a606e44eb8071000a005c126825301fa259200bc1b913ae003c0298197028207f402a819713ca037405e80370185003e0dc800f019a001403a80170b5a09342c2805d0b16003c06681b9000a009406785c901ee12844cf402581d6013449c4017819a003c0dc8017014200940758049013224e2012c023014206e400780cd002e00140128087019e03da012c00f019a06e40228695002f01d4002400f801e03340128885014226644f28017014624ea012c0a1001e03340148025007201141dc82ed005621c44cf834500fd00ae0158d2d111500ae06285f301ed00a60dc809d110602844ee80ab0075009601180cd13c602844f78087007a005c49f400f801e08bc01281ff00750096007822f0092009406a4027806216cc1018197067e146c66a401b85be006c00e800b1626019a011c02b01e2001c01f80050056002c243802d00e6008c4f289dd004e0d64019806d13a5008e003816f008a00fc002802b001600b424380230672048411a802907da02d2011c03f005a04fc27c805f090e00b4015800718b2272c07a8022806700a405d8a42805b00ac2fd803a805700b40dc802b000200a4019808300e6010c4d78345001a08d44db4043897200aa019c02b010601cc04f802d822200ae003802d0066274c05381b9005500ce0038033063a17ec016899f032e00a405280410056171c0254033800e018a016c4870bf6010c019802d009e0c7402880a70081014600380eb002e008a027c007013a0012016c043006617ec003802d00ee018a021c0430052001c03180bb189d010e0148253014a001c0398963005a2592015c00700e627944ee802b12d500ce00389cb000e03bc016c04f005600b41de80430f6a00cc2504043833a0d142e485c10afe18cc5c780650a861384312853b17a100ce1a28043050e013c01683bd097206741a2802b171e01940e582690206167c2d085cd0ae218fc0d986250d4600cc0ae402d897206741a282d31aee01fc2f785f50afa00b45c7404f868a))) (q (ReplayFast.packedGroup 4 0x2222008c001001e001419d8ba9001900260018001001a26540238023010e025c135833b005e0542001c00f000a0004001800d0012007c01d40098002002400780050676000c006801f15ce0f7c32e8953162e016a007c0af0019002600680470046000c0438001003e0032001c00d008e008c000801500320114105800d0cce2ecc12680bd13de296c4b54001801e06e400089630006272c00682c3187e24e4050899701aa004c00e818b110500060078009001606e40068001015e00142128c6304c2220a004c1b9001e003400080af000a109457383df16be0cfc4ee40038372003c00680af000a079c00488830022258c4ee833f033a2bd4005808f0036000a008c1b9001e003405780050002094c2128068801f003404182c3022205a401d40018046276c041800100220322006c00f002e020c25c8021004e269425c8083001a26f464a8223136e14940dc89af0a2a145c4dd83df04360ce45af84170a6e0fa412685e8801b020c25c81b9135e0ee400689b7156a1df420b815902ae0412013c111002d008601180170972044405640178046003c0dc80170042276c01380050676033c01186370b9200a40c681ab09d213c406d4029804606744f74027804627440dc82c50116011401380870962088a013c023032e1cac10189690282) (q (ReplayFast.packedGroup 2 0x2702001c00d015e06e40068001000600240058059000a0cec017800505be019c135801d11020254445400b8012000c000800d015e04fc0028041016e01ea004c023001200540018001001a003c00280130022002c047801713a225a401289ee802f00d432880448027008c0068003001e03040028881012e) (ReplayFast.packedGroup 1 0x3800d0002000c0078111019a0304041803b000a2c4c063400580762bfc17d826b1a56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20179 : (runProg 6 (evenMask 217) (s20179,get4 s20179 0) p20179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h2 h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h116 h118 h119 h123 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u121 := (R u125 (R u123 (R u113 Z2930 113) 123) 125)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u125 (R u123 (R u119 Z3248 119) 123) 125)
  have good : Claims4 f s20179 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z6406,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1312,(R Z7700 u118 118),Z1312,Z1312⟩,(R u48 Z2247 48),Z3665⟩,⟨⟨Z335,Z6807,Z335,Z335⟩,(R u96 Z1560 96),(R u48 Z2456 48),Z4082⟩,⟨⟨Z671,Z7128,Z671,Z671⟩,Z1822,(R (R Z2971 u50 50) u57 57),Z4610⟩,⟨⟨(R u116 Z1031 116),Z7453,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u48 Z2041 48),Z3380,Z5422⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6514 u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1400,(R Z7771 u118 118),Z1400,Z1400⟩,Z2308,Z3735⟩,⟨⟨(R u74 Z501 74),Z6845,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u32 Z1631 32),(R u112 Z2484 112),Z4210⟩,⟨⟨Z773,Z7297,Z773,Z773⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z3075 u59 59),Z4737⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z7498,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R (R Z2105 u9 9) u33 33),Z3455,Z6106⟩⟩,⟨⟨⟨Z180,(R Z6610 u118 118),Z180,Z180⟩,(R u96 Z1450 96),(R u125 Z2341 125),Z3830⟩,⟨⟨(R Z533 u9 9),(R Z7063 u118 118),(R Z533 u9 9),(R Z533 u9 9)⟩,(R u113 (R u65 Z1695 65) 113),(R u116 Z2667 116),Z4314⟩,⟨⟨Z894,(R Z7327 u118 118),Z894,Z894⟩,Z1936,Z3184,Z4804⟩,⟨⟨(R u119 Z1194 119),(R Z7541 u118 118),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R Z2162 u10 10),Z3517,Z6250⟩⟩,⟨⟨⟨(R u6 (R (R Z269 u2 2) u5 5) 6),Z6766,(R u6 (R (R Z269 u2 2) u5 5) 6),(R u6 (R (R Z269 u2 2) u5 5) 6)⟩,(R Z1513 u85 85),(R u112 Z2389 112),Z3877⟩,⟨⟨Z618,Z7088,Z618,Z618⟩,Z1770,(R (R Z2757 u50 50) u53 53),(R Z4466 u127 127)⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7408,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R u119 Z2009 119),Z3321,Z5065⟩,⟨⟨(R u96 Z1244 96),Z7597,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2193,Z3613,Z6320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6415,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u74 Z1339 74),(R Z7713 u118 118),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u112 Z2269 112),Z3680⟩,⟨⟨(R Z347 u67 67),Z6811,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1575 32),(R u48 Z2471 48),Z4122⟩,⟨⟨(R Z721 u70 70),Z7134,(R Z721 u70 70),(R Z721 u70 70)⟩,(R u116 Z1850 116),Z2989,Z4642⟩,⟨⟨(R u21 Z1044 21),Z7461,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u112 Z2058 112),Z3395,Z5883⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6542,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u123 Z1405 123),(R Z7788 u118 118),(R u123 Z1405 123),(R u123 Z1405 123)⟩,(R Z2319 u61 61),Z3760⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z6853,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R u96 Z1643 96),(R u113 Z2510 113),Z4222⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7304,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z1918 u117 117),(R u123 (R u116 Z3087 116) 123),Z4754⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z7515,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,Z2110,Z3464,Z6125⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6732,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1458 96),(R u48 Z2359 48),Z3848⟩,⟨⟨Z545,Z7071,Z545,Z545⟩,Z1712,(R u116 Z2672 116),Z4336⟩,⟨⟨Z932,Z7362,Z932,Z932⟩,Z1955,(R (R (R Z3233 u55 55) u59 59) u61 61),Z4817⟩,⟨⟨(R u32 Z1206 32),(R Z7558 u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2168,Z3524,Z6264⟩⟩,⟨⟨⟨Z306,Z6783,Z306,Z306⟩,(R u32 Z1522 32),(R u48 Z2403 48),Z3882⟩,⟨⟨Z634,Z7097,Z634,Z634⟩,(R u51 Z1775 51),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u127 127),Z4518⟩,⟨⟨Z992,Z7416,Z992,Z992⟩,Z2016,Z3326,Z5093⟩,⟨⟨Z1255,Z7605,Z1255,Z1255⟩,Z2217,Z3619,Z6324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6430 u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u74 Z1347 74),(R Z7736 u118 118),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2279 112),Z3701⟩,⟨⟨(R Z352 u67 67),Z6830,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u32 Z1582 32),(R u112 Z2475 112),Z4150⟩,⟨⟨Z737,Z7142,Z737,Z737⟩,(R u116 Z1854 116),(R Z2997 u121 121),Z4686⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z7471,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R u112 Z2067 112),Z3432,Z5974⟩⟩,⟨⟨⟨Z147,Z6571,Z147,Z147⟩,(R u32 Z1419 32),(R u125 Z2331 125),Z3784⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R Z6875 u118 118),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R u96 Z1649 96),(R u116 (R u113 Z2552 113) 116),Z4238⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7312,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1924,(R (R u125 (R (R Z3153 u117 117) u121 121) 125) u127 127),Z4765⟩,⟨⟨(R u21 Z1162 21),Z7523,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R (R Z2135 u73 73) u121 121),Z3491,Z6134⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6737,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u21 Z1480 21),(R u112 Z2375 112),Z3861⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z7075,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u116 (R Z2676 u115 115) 116),Z4362⟩,⟨⟨Z942,(R Z7389 u118 118),Z942,Z942⟩,(R (R Z1975 u70 70) u118 118),(R u48 (R u32 Z3280 32) 48),Z4870⟩,⟨⟨(R u32 Z1219 32),Z7581,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u74 Z2172 74),Z3553,Z6297⟩⟩,⟨⟨⟨Z310,Z6793,Z310,Z310⟩,(R u32 Z1535 32),(R u48 Z2409 48),Z3886⟩,⟨⟨Z648,(R Z7102 u118 118),Z648,Z648⟩,Z1796,Z2840,Z4554⟩,⟨⟨Z1018,Z7435,Z1018,Z1018⟩,Z2021,Z3335,Z5107⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7615,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2228,Z3637,Z6358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6498,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1355,Z7745,Z1355,Z1355⟩,Z2300,Z3708⟩,⟨⟨Z378,Z6836,Z378,Z378⟩,(R u96 Z1603 96),(R u112 Z2480 112),(R Z4186 u127 127)⟩,⟨⟨Z761,(R Z7153 u118 118),Z761,Z761⟩,(R u116 Z1863 116),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z4726 u127 127)⟩,⟨⟨(R u21 Z1102 21),Z7492,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u112 Z2074 112),Z3445,Z5994⟩⟩,⟨⟨⟨Z161,Z6575,Z161,Z161⟩,(R u32 Z1432 32),(R u125 Z2337 125),Z3817⟩,⟨⟨Z519,Z7058,Z519,Z519⟩,(R u96 Z1653 96),(R u51 (R u49 Z2591 49) 51),Z4254⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1930,Z3158,Z4785⟩,⟨⟨(R u119 Z1184 119),Z7532,(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2144,Z3500,(R Z6150 u118 118)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z6741,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u125 Z1502 125),(R u112 Z2385 112),Z3873⟩,⟨⟨(R Z588 u10 10),Z7084,(R Z588 u10 10),(R Z588 u10 10)⟩,Z1761,Z2748,Z4394⟩,⟨⟨(R u51 Z956 51),Z7402,(R u51 Z956 51),(R u51 Z956 51)⟩,Z1990,(R u112 (R u96 Z3309 96) 112),Z4957⟩,⟨⟨(R u96 Z1235 96),Z7589,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u74 Z2181 74),Z3560,Z6313⟩⟩,⟨⟨⟨(R Z326 u5 5),Z6798,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1549 96),(R u112 Z2431 112),Z3990⟩,⟨⟨(R Z666 u73 73),Z7120,(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R Z1817 u67 67) u115 115),Z2946,Z4582⟩,⟨⟨(R u116 Z1024 116),Z7445,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2030,Z3352,Z5213⟩,⟨⟨(R (R Z1305 u73 73) u121 121),Z7690,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,(R u123 Z2232 123),Z3656,Z6372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6407,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1316,Z7702,Z1316,Z1316⟩,(R u48 Z2253 48),Z3666⟩,⟨⟨Z336,Z6808,Z336,Z336⟩,(R u96 Z1561 96),(R u48 Z2458 48),Z4086⟩,⟨⟨(R Z694 u10 10),Z7129,(R Z694 u10 10),(R Z694 u10 10)⟩,(R Z1843 u52 52),Z2984,Z4614⟩,⟨⟨(R u116 Z1034 116),Z7454,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u48 Z2047 48),Z3384,Z5455⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6534,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u123 Z1401 123),Z7773,(R u123 Z1401 123),(R u123 Z1401 123)⟩,Z2310,Z3756⟩,⟨⟨(R u74 Z502 74),Z6848,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u32 Z1632 32),(R u112 Z2485 112),Z4212⟩,⟨⟨Z774,Z7298,Z774,Z774⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z3077 u52 52) u59 59),Z4742⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z7512,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3456,Z6110⟩⟩,⟨⟨⟨Z186,(R Z6612 u118 118),Z186,Z186⟩,(R u96 Z1451 96),Z2343,Z3831⟩,⟨⟨(R Z534 u9 9),Z7065,(R Z534 u9 9),(R Z534 u9 9)⟩,(R u113 (R u65 Z1701 65) 113),(R u116 Z2668 116),Z4318⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7329,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u6 Z1937 6),(R u125 Z3190 125),Z4805⟩,⟨⟨(R Z1195 u85 85),Z7543,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2164,Z3519,Z6254⟩⟩,⟨⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),Z6770,(R u6 (R (R Z270 u2 2) u5 5) 6),(R u6 (R (R Z270 u2 2) u5 5) 6)⟩,Z1519,(R u112 Z2390 112),Z3878⟩,⟨⟨Z621,(R Z7090 u118 118),Z621,Z621⟩,(R u51 Z1771 51),(R (R Z2759 u50 50) u53 53),Z4502⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7413,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,Z2010,Z3322,Z5088⟩,⟨⟨(R u96 Z1245 96),Z7598,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2202,Z3614,Z6321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6418,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u74 Z1341 74),(R Z7724 u118 118),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u112 Z2273 112),Z3682⟩,⟨⟨(R Z348 u67 67),(R Z6813 u118 118),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u32 Z1576 32),(R u112 Z2472 112),Z4126⟩,⟨⟨Z724,Z7137,Z724,Z724⟩,Z1851,(R Z2993 u121 121),(R Z4646 u127 127)⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z7463 u118 118),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,(R u112 Z2061 112),Z3397,Z5915⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6550 u118 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u123 Z1406 123),(R Z7798 u118 118),(R u123 Z1406 123),(R u123 Z1406 123)⟩,Z2326,Z3761⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z6856,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R u96 Z1644 96),(R (R (R (R u113 Z2521 113) u115 115) u117 117) u121 121),Z4226⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7307,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z1920 u117 117),Z3094,Z4758⟩,⟨⟨Z1148,(R Z7517 u118 118),Z1148,Z1148⟩,(R Z2131 u73 73),Z3465,Z6126⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6733,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1463,(R u48 Z2360 48),Z3849⟩,⟨⟨Z548,Z7072,Z548,Z548⟩,Z1723,(R u116 Z2673 116),Z4338⟩,⟨⟨Z933,Z7363,Z933,Z933⟩,(R Z1972 u70 70),(R (R Z3234 u59 59) u61 61),Z4818⟩,⟨⟨(R u32 Z1209 32),Z7578,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u74 Z2169 74),Z3525,Z6266⟩⟩,⟨⟨⟨Z307,Z6784,Z307,Z307⟩,(R u32 Z1532 32),(R u48 Z2405 48),Z3883⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z7098,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R u51 Z1782 51),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4522⟩,⟨⟨Z1001,(R Z7418 u118 118),Z1001,Z1001⟩,(R u119 Z2017 119),Z3327,Z5094⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7607 u118 118),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u123 Z2218 123),Z3632,(R Z6329 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6437,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u74 Z1349 74),Z7738,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2286 112),Z3703⟩,⟨⟨Z353,Z6831,Z353,Z353⟩,(R u96 Z1599 96),(R u112 Z2476 112),Z4154⟩,⟨⟨Z747,Z7145,Z747,Z747⟩,(R u116 Z1856 116),(R u123 Z3035 123),(R Z4690 u127 127)⟩,⟨⟨Z1095,(R Z7480 u118 118),Z1095,Z1095⟩,(R u112 Z2070 112),Z3433,Z5978⟩⟩,⟨⟨⟨Z148,Z6572,Z148,Z148⟩,(R u32 Z1424 32),Z2332,Z3810⟩,⟨⟨Z512,Z7053,Z512,Z512⟩,(R u96 Z1650 96),(R u113 Z2556 113),Z4242⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7313,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1925,(R (R u125 (R Z3155 u117 117) 125) u127 127),Z4769⟩,⟨⟨(R Z1173 u55 55),Z7524,(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2136,Z3493,Z6138⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6738,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u21 Z1483 21),(R u112 Z2376 112),Z3863⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z7077 u118 118),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u116 (R Z2677 u115 115) 116),(R Z4366 u127 127)⟩,⟨⟨(R u51 Z943 51),Z7398,(R u51 Z943 51),(R u51 Z943 51)⟩,(R (R Z1976 u70 70) u118 118),(R u48 (R u32 Z3283 32) 48),Z4906⟩,⟨⟨(R u32 Z1221 32),(R Z7583 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u74 Z2177 74),Z3555,Z6298⟩⟩,⟨⟨⟨Z320,Z6795,Z320,Z320⟩,(R u96 Z1546 96),(R u48 Z2411 48),Z3978⟩,⟨⟨Z654,Z7104,Z654,Z654⟩,(R Z1812 u115 115),(R (R Z2865 u52 52) u55 55),Z4556⟩,⟨⟨(R u116 Z1019 116),Z7436,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u119 Z2022 119),Z3337,Z5148⟩,⟨⟨Z1281,(R Z7624 u118 118),Z1281,Z1281⟩,(R u123 Z2229 123),Z3639,Z6362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6501,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1360,(R Z7749 u118 118),Z1360,Z1360⟩,Z2302,Z3716⟩,⟨⟨(R Z401 u70 70),Z6839,(R Z401 u70 70),(R Z401 u70 70)⟩,(R u96 Z1604 96),(R u112 Z2481 112),Z4190⟩,⟨⟨Z763,(R Z7164 u118 118),Z763,Z763⟩,Z1866,(R (R u123 (R Z3050 u115 115) 123) u127 127),(R Z4730 u127 127)⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),Z7493,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,(R u112 Z2076 112),Z3446,Z5998⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z6581 u118 118),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u96 Z1440 96),(R u125 Z2338 125),Z3823⟩,⟨⟨Z529,Z7059,Z529,Z529⟩,(R u96 Z1655 96),(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),Z4258⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7323,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u6 Z1931 6),Z3176,Z4799⟩,⟨⟨Z1191,(R Z7534 u118 118),Z1191,Z1191⟩,Z2150,Z3505,Z6234⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z6743 u118 118),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u125 Z1505 125),(R u112 Z2386 112),Z3874⟩,⟨⟨(R Z591 u10 10),Z7085,(R Z591 u10 10),(R Z591 u10 10)⟩,Z1762,Z2749,Z4410⟩,⟨⟨(R Z957 u17 17),Z7403,(R Z957 u17 17),(R Z957 u17 17)⟩,(R Z2001 u55 55),(R u112 (R u96 Z3310 96) 112),(R Z5055 u127 127)⟩,⟨⟨(R u96 Z1236 96),Z7590,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u74 Z2182 74),Z3561,Z6314⟩⟩,⟨⟨⟨Z328,Z6799,Z328,Z328⟩,(R u96 Z1556 96),(R u112 Z2432 112),Z4054⟩,⟨⟨(R Z667 u73 73),Z7121,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1818,Z2965,(R Z4586 u127 127)⟩,⟨⟨(R u116 Z1025 116),Z7446,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2032 48),Z3372,Z5214⟩,⟨⟨(R (R Z1306 u73 73) u121 121),(R Z7692 u118 118),(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,(R u123 Z2235 123),Z3658,Z6374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6410,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1325,(R Z7707 u118 118),Z1325,Z1325⟩,(R u48 Z2255 48),Z3668⟩,⟨⟨Z341,Z6809,Z341,Z341⟩,Z1572,(R u48 Z2460 48),Z4094⟩,⟨⟨(R u74 Z704 74),Z7130,(R u74 Z704 74),(R u74 Z704 74)⟩,(R u116 Z1847 116),Z2985,(R Z4618 u127 127)⟩,⟨⟨(R u116 Z1035 116),(R Z7456 u118 118),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u48 Z2048 48),Z3385,Z5464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6538,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u123 Z1402 123),(R Z7777 u118 118),(R u123 Z1402 123),(R u123 Z1402 123)⟩,Z2313,Z3758⟩,⟨⟨(R u74 Z503 74),Z6849,(R u74 Z503 74),(R u74 Z503 74)⟩,(R u32 Z1639 32),(R u112 Z2487 112),Z4214⟩,⟨⟨Z775,Z7299,Z775,Z775⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u123 (R u116 Z3080 116) 123),Z4746⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z7513,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3460,Z6114⟩⟩,⟨⟨⟨Z187,Z6620,Z187,Z187⟩,(R u96 Z1452 96),Z2348,Z3842⟩,⟨⟨(R Z536 u9 9),Z7068,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u113 (R u65 Z1704 65) 113),(R u116 Z2669 116),Z4330⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7345,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u6 Z1943 6),(R u125 Z3191 125),Z4807⟩,⟨⟨Z1201,(R Z7547 u118 118),Z1201,Z1201⟩,(R u74 Z2166 74),Z3521,Z6258⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z6779,(R u6 (R (R Z272 u2 2) u5 5) 6),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,(R u32 Z1520 32),Z2401,Z3880⟩,⟨⟨Z622,Z7092,Z622,Z622⟩,Z1772,(R u119 Z2823 119),(R Z4510 u127 127)⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7414,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R u119 Z2013 119),Z3323,Z5091⟩,⟨⟨(R u96 Z1247 96),(R Z7600 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2204,Z3616,Z6322⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z6420,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1342,Z7733,Z1342,Z1342⟩,(R u112 Z2274 112),Z3684⟩,⟨⟨(R Z349 u67 67),Z6815,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u32 Z1578 32),(R u112 Z2473 112),Z4130⟩,⟨⟨Z735,Z7138,Z735,Z735⟩,(R u116 Z1852 116),(R Z2994 u121 121),Z4662⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z7465,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R u112 Z2064 112),Z3424,Z5958⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6569,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1407,(R Z7809 u118 118),Z1407,Z1407⟩,(R u125 Z2327 125),Z3763⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6858 u118 118),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u96 Z1646 96),(R u116 (R u113 Z2550 113) 116),Z4230⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7309,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z1922 u117 117),(R u125 Z3141 125),Z4760⟩,⟨⟨(R u21 Z1151 21),Z7519,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R (R Z2133 u73 73) u121 121),Z3467,Z6127⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6734,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1466,(R u48 Z2363 48),Z3854⟩,⟨⟨Z557,Z7073,Z557,Z557⟩,(R (R Z1733 u33 33) u50 50),(R u116 Z2674 116),Z4350⟩,⟨⟨Z934,(R Z7365 u118 118),Z934,Z934⟩,(R (R Z1973 u70 70) u118 118),(R (R Z3235 u55 55) u61 61),Z4859⟩,⟨⟨(R u32 Z1210 32),Z7579,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2170,Z3536,(R Z6274 u118 118)⟩⟩,⟨⟨⟨Z308,Z6785,Z308,Z308⟩,(R u32 Z1533 32),(R u48 Z2407 48),Z3884⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7099,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u51 Z1785 51),(R (R u119 (R Z2838 u115 115) 119) u127 127),Z4530⟩,⟨⟨Z1003,Z7420,Z1003,Z1003⟩,(R u119 Z2019 119),Z3328,Z5096⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7609,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u123 Z2223 123),Z3633,(R Z6330 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6439,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u74 Z1350 74),Z7741,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2287 112),Z3704⟩,⟨⟨(R u6 Z354 6),Z6832,(R u6 Z354 6),(R u6 Z354 6)⟩,(R u96 Z1600 96),(R u112 Z2477 112),Z4158⟩,⟨⟨Z748,(R Z7147 u118 118),Z748,Z748⟩,(R u116 Z1858 116),(R (R u123 (R (R Z3046 u115 115) u121 121) 123) u127 127),(R Z4706 u127 127)⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),Z7490,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,(R u112 Z2071 112),Z3434,Z5986⟩⟩,⟨⟨⟨Z151,Z6573,Z151,Z151⟩,(R u32 Z1426 32),(R u125 Z2333 125),Z3813⟩,⟨⟨Z517,Z7054,Z517,Z517⟩,(R u96 Z1651 96),(R u113 Z2557 113),Z4246⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7317,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u6 Z1928 6),(R u125 (R (R Z3156 u117 117) u121 121) 125),Z4775⟩,⟨⟨Z1180,(R Z7526 u118 118),Z1180,Z1180⟩,Z2138,Z3495,Z6140⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z6739,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,(R Z1489 u61 61),(R u112 Z2377 112),Z3866⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z7079,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1749,(R u116 (R Z2678 u115 115) 116),Z4382⟩,⟨⟨(R u51 Z946 51),Z7400,(R u51 Z946 51),(R u51 Z946 51)⟩,Z1977,(R u48 (R u32 Z3284 32) 48),Z4912⟩,⟨⟨(R u96 Z1229 96),Z7585,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u74 Z2178 74),Z3557,Z6299⟩⟩,⟨⟨⟨(R Z321 u5 5),Z6796,(R Z321 u5 5),(R Z321 u5 5)⟩,(R u96 Z1547 96),(R u112 Z2428 112),Z3982⟩,⟨⟨Z660,Z7118,Z660,Z660⟩,(R (R Z1814 u67 67) u115 115),(R u119 (R u116 Z2872 116) 119),Z4566⟩,⟨⟨(R u116 Z1022 116),(R Z7439 u118 118),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u119 Z2023 119),Z3339,Z5157⟩,⟨⟨(R Z1302 u121 121),Z7688,(R Z1302 u121 121),(R Z1302 u121 121)⟩,Z2230,Z3641,Z6366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z6502,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1374,(R Z7760 u118 118),Z1374,Z1374⟩,Z2304,Z3719⟩,⟨⟨(R Z403 u70 70),Z6840,(R Z403 u70 70),(R Z403 u70 70)⟩,(R u96 Z1606 96),(R u112 Z2482 112),Z4194⟩,⟨⟨Z771,Z7293,Z771,Z771⟩,Z1871,(R (R u123 (R (R Z3051 u115 115) u121 121) 123) u127 127),Z4733⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z7494,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,Z2083,Z3449,Z6002⟩⟩,⟨⟨⟨(R Z164 u2 2),Z6602,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u96 Z1444 96),Z2339,Z3826⟩,⟨⟨Z531,Z7060,Z531,Z531⟩,(R u96 Z1656 96),(R u116 Z2665 116),Z4278⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7324,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u6 Z1933 6),(R Z3181 u61 61),Z4802⟩,⟨⟨(R u119 Z1192 119),Z7536,(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2153,Z3510,Z6238⟩⟩,⟨⟨⟨(R u6 Z267 6),Z6745,(R u6 Z267 6),(R u6 Z267 6)⟩,(R u125 Z1508 125),(R u112 Z2387 112),Z3875⟩,⟨⟨(R u74 Z593 74),Z7086,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1763,Z2754,(R Z4418 u127 127)⟩,⟨⟨Z967,Z7404,Z967,Z967⟩,(R Z2002 u55 55),Z3317,Z5058⟩,⟨⟨(R u96 Z1238 96),(R Z7592 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2183,Z3566,Z6315⟩⟩,⟨⟨⟨Z329,(R Z6801 u118 118),Z329,Z329⟩,(R u96 Z1557 96),(R u112 Z2434 112),Z4062⟩,⟨⟨(R Z669 u73 73),(R Z7123 u118 118),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1819,(R (R Z2967 u50 50) u57 57),Z4594⟩,⟨⟨(R u116 Z1028 116),(R Z7448 u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u48 Z2035 48),Z3375,Z5277⟩,⟨⟨Z1307,Z7697,Z1307,Z1307⟩,Z2237,Z3661,Z6390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6414,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1333 u10 10),Z7709,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2261 48),Z3670⟩,⟨⟨Z346,Z6810,Z346,Z346⟩,(R u32 Z1574 32),(R u48 Z2469 48),(R Z4118 u127 127)⟩,⟨⟨(R u74 Z716 74),(R Z7132 u118 118),(R u74 Z716 74),(R u74 Z716 74)⟩,Z1848,Z2988,Z4626⟩,⟨⟨Z1036,Z7458,Z1036,Z1036⟩,(R u48 Z2050 48),Z3388,Z5473⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u123 Z1404 123),Z7779,(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R Z2318 u61 61),Z3759⟩,⟨⟨(R u74 Z504 74),(R Z6851 u118 118),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u32 Z1642 32),(R u113 Z2509 113),Z4218⟩,⟨⟨Z777,(R Z7302 u118 118),Z777,Z777⟩,Z1899,(R u123 (R u116 Z3086 116) 123),Z4751⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z7514,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3463,Z6118⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6634 u118 118),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1456 96),(R u48 Z2350 48),Z3847⟩,⟨⟨(R Z538 u9 9),Z7069,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u113 (R u65 Z1705 65) 113),(R u116 Z2671 116),Z4334⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7353,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1951,(R Z3210 u118 118),Z4816⟩,⟨⟨(R u32 Z1203 32),Z7549,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2167,Z3522,Z6262⟩⟩,⟨⟨⟨Z300,Z6780,Z300,Z300⟩,(R u32 Z1521 32),(R u48 Z2402 48),Z3881⟩,⟨⟨Z628,Z7096,Z628,Z628⟩,(R u51 Z1773 51),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u127 127),Z4514⟩,⟨⟨Z989,Z7415,Z989,Z989⟩,(R u119 Z2015 119),Z3325,Z5092⟩,⟨⟨Z1254,Z7602,Z1254,Z1254⟩,(R Z2214 u59 59),Z3617,Z6323⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z6422,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u74 Z1343 74),Z7734,(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u112 Z2275 112),Z3697⟩,⟨⟨(R Z351 u67 67),Z6829,(R Z351 u67 67),(R Z351 u67 67)⟩,(R u32 Z1580 32),(R u112 Z2474 112),Z4138⟩,⟨⟨Z736,(R Z7140 u118 118),Z736,Z736⟩,Z1853,(R Z2996 u121 121),(R Z4670 u127 127)⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7469 u118 118),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R u112 Z2065 112),Z3427,Z5966⟩⟩,⟨⟨⟨Z141,Z6570,Z141,Z141⟩,⟨(R u32 Z1414 32),(R Z7824 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u125 Z2329 125),Z3764⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z6860,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,(R u96 Z1647 96),(R u116 (R u113 Z2551 113) 116),Z4234⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7311,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z1923 u117 117),(R (R u125 (R (R Z3152 u117 117) u121 121) 125) u127 127),Z4762⟩,⟨⟨(R u21 Z1160 21),Z7522,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R (R Z2134 u73 73) u121 121),Z3488,Z6130⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6735,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u21 Z1474 21),(R u48 Z2364 48),Z3860⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z7074,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u116 (R Z2675 u115 115) 116),Z4354⟩,⟨⟨Z936,Z7367,Z936,Z936⟩,(R (R Z1974 u70 70) u118 118),(R u48 (R u32 Z3274 32) 48),Z4868⟩,⟨⟨(R u32 Z1212 32),Z7580,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u74 Z2171 74),Z3540,Z6294⟩⟩,⟨⟨⟨Z309,(R Z6788 u118 118),Z309,Z309⟩,(R u32 Z1534 32),(R u48 Z2408 48),Z3885⟩,⟨⟨Z647,Z7100,Z647,Z647⟩,(R Z1787 u33 33),(R (R u119 (R (R Z2839 u115 115) u117 117) 119) u127 127),(R Z4550 u127 127)⟩,⟨⟨(R Z1014 u52 52),Z7434,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u119 Z2020 119),Z3333,Z5106⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7613 u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u123 Z2227 123),Z3635,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6494,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z1353 74),(R Z7743 u118 118),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2295,Z3706⟩,⟨⟨(R u6 Z365 6),(R Z6834 u118 118),(R u6 Z365 6),(R u6 Z365 6)⟩,(R u96 Z1601 96),(R u112 Z2478 112),Z4166⟩,⟨⟨Z749,Z7149,Z749,Z749⟩,(R u116 Z1860 116),(R (R u123 (R (R Z3047 u115 115) u121 121) 123) u127 127),(R Z4718 u127 127)⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z7491,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,(R u112 Z2073 112),Z3437,Z5990⟩⟩,⟨⟨⟨Z160,Z6574,Z160,Z160⟩,(R u32 Z1430 32),(R u125 Z2335 125),Z3816⟩,⟨⟨Z518,Z7055,Z518,Z518⟩,(R u96 Z1652 96),(R u113 Z2558 113),(R Z4250 u127 127)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7321,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1929,(R (R u125 (R (R Z3157 u117 117) u121 121) 125) u127 127),Z4784⟩,⟨⟨(R u119 Z1181 119),Z7531,(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2141,Z3496,Z6142⟩⟩,⟨⟨⟨(R u6 Z261 6),Z6740,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u125 Z1499 125),(R u112 Z2378 112),Z3868⟩,⟨⟨Z565,Z7082,Z565,Z565⟩,Z1760,(R u116 (R Z2679 u115 115) 116),Z4386⟩,⟨⟨(R u51 Z955 51),Z7401,(R u51 Z955 51),(R u51 Z955 51)⟩,Z1981,(R u112 (R u96 Z3306 96) 112),Z4916⟩,⟨⟨(R u96 Z1232 96),Z7588,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u74 Z2180 74),Z3559,Z6310⟩⟩,⟨⟨⟨(R Z323 u5 5),Z6797,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1548 96),(R u112 Z2429 112),Z3986⟩,⟨⟨(R Z665 u73 73),Z7119,(R Z665 u73 73),(R Z665 u73 73)⟩,(R (R Z1815 u67 67) u115 115),(R u119 (R u116 Z2873 116) 119),Z4578⟩,⟨⟨Z1023,Z7444,Z1023,Z1023⟩,Z2025,Z3351,Z5208⟩,⟨⟨(R (R Z1304 u73 73) u121 121),Z7689,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,(R u123 Z2231 123),Z3651,Z6370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z6506,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u123 Z1395 123),Z7769,(R u123 Z1395 123),(R u123 Z1395 123)⟩,Z2306,Z3733⟩,⟨⟨(R Z405 u70 70),Z6841,(R Z405 u70 70),(R Z405 u70 70)⟩,(R u32 Z1630 32),(R u112 Z2483 112),Z4202⟩,⟨⟨Z772,Z7294,Z772,Z772⟩,Z1873,Z3052,Z4736⟩,⟨⟨(R u6 Z1114 6),(R Z7496 u118 118),(R u6 Z1114 6),(R u6 Z1114 6)⟩,Z2084,Z3451,(R Z6010 u118 118)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z6604,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u96 Z1445 96),(R u125 Z2340 125),Z3829⟩,⟨⟨Z532,Z7061,Z532,Z532⟩,(R u96 Z1658 96),(R u116 Z2666 116),(R Z4310 u127 127)⟩,⟨⟨Z883,Z7325,Z883,Z883⟩,(R u6 Z1934 6),(R Z3182 u61 61),Z4803⟩,⟨⟨(R u119 Z1193 119),Z7539,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R Z2159 u10 10),Z3514,Z6242⟩⟩,⟨⟨⟨(R u6 (R (R Z268 u2 2) u5 5) 6),Z6765,(R u6 (R (R Z268 u2 2) u5 5) 6),(R u6 (R (R Z268 u2 2) u5 5) 6)⟩,(R u125 Z1511 125),(R u112 Z2388 112),Z3876⟩,⟨⟨Z616,Z7087,Z616,Z616⟩,Z1765,(R (R Z2756 u50 50) u53 53),Z4434⟩,⟨⟨(R Z984 u115 115),(R Z7406 u118 118),(R Z984 u115 115),(R Z984 u115 115)⟩,(R u119 Z2006 119),Z3319,Z5064⟩,⟨⟨(R u96 Z1242 96),Z7594,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2189,Z3589,Z6318⟩⟩,⟨⟨⟨Z334,Z6803,Z334,Z334⟩,(R u96 Z1558 96),(R u112 Z2436 112),Z4066⟩,⟨⟨(R Z670 u73 73),Z7125,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1820,(R (R Z2970 u50 50) u57 57),Z4602⟩,⟨⟨(R u116 Z1030 116),Z7450,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u48 Z2038 48),Z3378,Z5318⟩,⟨⟨Z1309,Z7698,Z1309,Z1309⟩,Z2242,Z3663,Z6405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20179 ok20179)
