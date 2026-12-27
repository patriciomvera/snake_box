import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s41382 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3318163) (lf 16778215460) (lf 548875)) (node (lf 10920724719606218129416) (lf 954849988058832926) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912455598217) (lf 8043735266125826129950) (lf 114912455598217) (lf 114912455598217)) (node (lf 23757406274) (lf 17247862820) (lf 23757406274) (lf 23757406274))) (node (node (lf 95118293082253) (lf 3326245) (lf 127557442535506) (lf 95118293082253)) (node (lf 11879653521) (lf 1117009263874179139) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 9371864818334892130348) (lf 1728595) (lf 1728595)) (node (lf 69826438094895) (lf 1157562557281550418) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 151738242203676) (lf 3490139) (lf 151738242203676) (lf 151738242203676)) (node (lf 1126004373065261210) (lf 7526974227183351070744) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441649815) (lf 9372062984415078187066) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618382004) (lf 9395535884) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 6862900449933387776138) (lf 3539325) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105521) (lf 7600842270470639566876) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 1157559253780561928) (lf 8389369947) (lf 8389369947)) (node (lf 140204578791611) (lf 108861718052886) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 40134926016521) (lf 3195149) (lf 15972810802) (lf 40134926016521)) (node (lf 1342130966965370924) (lf 878300894926897196) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912724033677) (lf 8855274917277769089064) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500509225) (lf 130852689133618) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3227955) (lf 135255903092846) (lf 43433863553039)) (node (lf 16376070325) (lf 6346364587667236257808) (lf 16376070325) (lf 16376070325)) (node (lf 8929206034056162730178) (lf 8043618181331607306286) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1144046262788374702) (lf 1126034058066739316) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 100615985488019) (lf 3178857) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107357) (lf 7822194189957278826520) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061472918) (lf 9298239989218691383372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672183) (lf 134149814779916) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 990879889489084556) (lf 954842291477438480) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747322053) (lf 8043618171436002656284) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353181) (lf 1157560353560641548) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672121417788) (lf 10335174682) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 756688309946753156) (lf 3326229) (lf 891820485607211076) (lf 756688309946753156)) (node (lf 11812577420) (lf 963869282075697204) (lf 11812577420) (lf 11812577420)) (node (lf 131405666967695) (lf 9298239969427482083368) (lf 131405666967695) (lf 131405666967695)) (node (lf 1117024664621449384) (lf 13288874054) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 927837190414786698) (lf 3195205) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825639465) (lf 9371648630159615164432) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632900) (lf 9150548929844295155764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731607728) (lf 1125974681820889096) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5973155865) (lf 3506545) (lf 5973155865) (lf 5973155865)) (node (lf 8523341871) (lf 9372080980121890029592) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 9372081014206750490710) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445950943320) (lf 1071934784022134798) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 87421577519247) (lf 918817891968114712) (lf 87421577519247) (lf 87421577519247)) (node (lf 12027664488512367419458) (lf 9372080982320913285148) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967070879) (lf 1044923634303172630) (lf 14967070879) (lf 14967070879)) (node (lf 69826975227999) (lf 115459056353306) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1155085) (lf 3391773) (lf 1098986069003436100) (lf 1155085)) (node (lf 1071961176731410574) (lf 1135009369000796218) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448841) (lf 7822230229749414133804) (lf 5436448841) (lf 5436448841)) (node (lf 68726792478765) (lf 15570575464) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 6493974569610265067656) (lf 3539277) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 9371720687753653223440) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 9372080996614564446262) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675405039931916340) (lf 9127690248) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 9371657643955939688476) (lf 466993) (lf 466993)) (node (lf 104576584825608357357961242) (lf 725156514947497992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827377979499) (lf 1125977980356362254) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319065) (lf 900805692213452828) (lf 1319065) (lf 1319065)) (node (lf 57729259986953) (lf 8043600158137004769310) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827037) (lf 10805788698) (lf 1827037) (lf 1827037)) (node (lf 1056893) (lf 1098986069003108388) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 134148204101668) (lf 1597573)) (node (lf 15637815465) (lf 1116979577060089886) (lf 15637815465) (lf 15637815465)) (node (lf 128107132035209) (lf 9298140884738121613342) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990891) (lf 141303753916452) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093893) (lf 3522857) (lf 135254024044626) (lf 112710479093893)) (node (lf 1378133375436881971) (lf 1135026961187029059) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1522266157712302146) (lf 9150539918246993887276) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 13503584176538449985582) (lf 1157559260223012968) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 47832447000599) (lf 3408225) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124085) (lf 6641539518842936737816) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 8855419050058031251528) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 76973062111244) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 3441023) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 8855247889082935050268) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 1157503178955145228) (lf 8389369933) (lf 8389369933)) (node (lf 9372081034554964132026) (lf 130851950936086) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1188989886728896521) (lf 3244303) (lf 1044950569250865202) (lf 1188989886728896521)) (node (lf 1417261) (lf 1080958476085649452) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 7600959370658021179432) (lf 114362968211596) (lf 114362968211596)) (node (lf 1621361843598065704) (lf 141304022384690) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 9961593105863934074890) (lf 3359031) (lf 137455463252086) (lf 9961593105863934074890)) (node (lf 65424633258007) (lf 5829873768000938803216) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206034056095482002) (lf 9298077843139431333934) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974385) (lf 630578717978099720) (lf 1974385) (lf 1974385))) (node (node (lf 819742003801809042) (lf 3309929) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 6715425574329711493144) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 9150666037728258162766) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 9003056020057410568204) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 1116971880478695440) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 9371783744745506291740) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087631) (lf 9530515470) (lf 6376087631) (lf 6376087631)) (node (lf 139105067049149) (lf 1107970178647736346) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 900812294652559497) (lf 3277079) (lf 127556503011396) (lf 900812294652559497)) (node (lf 1433647) (lf 1144013269854871604) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 9372080988917983051816) (lf 131406606491791) (lf 131406606491791)) (node (lf 1925227) (lf 1157552660871446598) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 3342661) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 7895918111459421437968) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206611) (lf 9372062981116543303732) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846332147) (lf 74774038855688) (lf 16846332147) (lf 16846332147))) (node (node (lf 972865490711134344) (lf 3277173) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325087) (lf 6641539521041959993372) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 9298276025712291807322) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554793) (lf 882783599538503694) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7010483411371519295630) (lf 981868287690825752) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1468220762757849154) (lf 6641602572536254922782) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587343) (lf 1071945232067444758) (lf 17114587343) (lf 17114587343)) (node (lf 115457138711704186634616894) (lf 134150754304026) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 24740957921293) (lf 3522845) (lf 127556637229126) (lf 24740957921293)) (node (lf 3288703017) (lf 1117002666804314179) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 9150395803058917769260) (lf 5436416017) (lf 5436416017)) (node (lf 62129722466349) (lf 15973228654) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252833928) (lf 3195219) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341787) (lf 7896044212248988041232) (lf 4228341787) (lf 4228341787)) (node (lf 47834326425623) (lf 8043735281518988918842) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576181) (lf 137448081276936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10404369013426366930954) (lf 3187075) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564857) (lf 8855193845887406506012) (lf 1564857) (lf 1564857)) (node (lf 138003542139035) (lf 88519813251080) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243499579) (lf 82466727821334) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 160531650773029) (lf 981870486714081308) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135754527527676485877768) (lf 7600896314765679738910) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 1157552657918656538) (lf 1826977) (lf 1826977)) (node (lf 2105597) (lf 1044943972181000228) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 106662426919044) (lf 3383707) (lf 13153894450) (lf 106662426919044)) (node (lf 128104984289417) (lf 810740296400142376) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443753096) (lf 9372080983420424912926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 409633) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 3260715) (lf 134155988795496) (lf 7527046280383705464964)) (node (lf 1482805) (lf 1144046255204073539) (lf 1482805) (lf 1482805)) (node (lf 118211795902611) (lf 9298140892434703007788) (lf 118211795902611) (lf 118211795902611)) (node (lf 140203907735759) (lf 134151224066156) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252047979033067543) (lf 3514795) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074925) (lf 7822131139562495524888) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 9372026963314640552008) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 9002893890470824935436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 4093878299) (lf 684626312694005776) (lf 4093878299) (lf 4093878299)) (node (lf 1630403) (lf 6863008536317934354460) (lf 1630403) (lf 1630403)) (node (lf 14832853197) (lf 141296639705100) (lf 14832853197) (lf 14832853197)) (node (lf 68727732084845) (lf 945838392368316438) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 110510650499205) (lf 3440913) (lf 127550597431346) (lf 110510650499205)) (node (lf 3020201997) (lf 963877534318641198) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 8855364989270316662824) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 13154394180) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938927759) (lf 3375425) (lf 1099005860212736104) (lf 96217938927759)) (node (lf 16577405111) (lf 6641530507245635469328) (lf 16577405111) (lf 16577405111)) (node (lf 6241820755) (lf 9298239972726016966702) (lf 6241820755) (lf 6241820755)) (node (lf 111225898279995991998988336) (lf 82472499068936) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 963870386419851410) (lf 3211631) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9298010295745849426076) (lf 9150395792063801491480) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901717) (lf 9298239993616737894484) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371592886) (lf 882783596853886990) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52228882915343) (lf 711652308504789016) (lf 52228882915343) (lf 52228882915343)) (node (lf 125907840311429) (lf 8043708243428550230044) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523604055) (lf 141296774512654) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345000124) (lf 882790196608270362) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 106507) (lf 3473689) (lf 135253084520516) (lf 106507)) (node (lf 11142328850567662002190) (lf 1144014369366499382) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1071978771065200782) (lf 8855220876281263800364) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 8255299691) (lf 1098987171535028294) (lf 8255299691) (lf 8255299691))) (node (node (lf 82209907429036952849072140) (lf 3293511) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 6420241635954756255760) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 9371846809433940754486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315731) (lf 882780301003620360) (lf 16846315731) (lf 16846315731))) (node (node (lf 1269787) (lf 3211639) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 7526983236581629083676) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 9372063014101892137072) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 115458251046926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140627843072142) (lf 1143997876692082712) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661167575234) (lf 6862972508620426952734) (lf 117661167575234) (lf 117661167575234)) (node (lf 778329) (lf 1125988427595989014) (lf 778329) (lf 778329)) (node (lf 140204578889951) (lf 1098962979259252762) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 9887797112474236461066) (lf 3473695) (lf 135253218738246) (lf 9887797112474236461066)) (node (lf 7583703081) (lf 1117004865827602499) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 9371765739143089799212) (lf 16174948559) (lf 16174948559)) (node (lf 13429734148749316948012) (lf 17248977012) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 115459056910483) (lf 3342675) (lf 115459056910483) (lf 115459056910483)) (node (lf 67623924949019) (lf 9150503874056812068880) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215151174) (lf 8855419042361449857082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641205973) (lf 82472767504396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120407194837147) (lf 3277179) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548473) (lf 7600833263271384809500) (lf 1548473) (lf 1548473)) (node (lf 1126021967399051474) (lf 17248092168) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 13946306040904549089338) (lf 82470620135446) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 12215238824) (lf 1134992876326379548) (lf 12215238824) (lf 12215238824)) (node (lf 128106595147973) (lf 8855274911780210950174) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810593) (lf 1157562553523453978) (lf 1810593) (lf 1810593)) (node (lf 3187075) (lf 1107994367903711268) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 107761535877253) (lf 3260681) (lf 1126008766681628722) (lf 107761535877253)) (node (lf 7181131821) (lf 1080956277062393896) (lf 7181131821) (lf 7181131821)) (node (lf 59928551661581) (lf 8855247895680004816936) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 127554154201138) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3506479) (lf 16375513196) (lf 1171471)) (node (lf 7852171301) (lf 1144052852273938499) (lf 7852171301) (lf 7852171301)) (node (lf 133605361377491) (lf 9298276000423524368428) (lf 133605361377491) (lf 133605361377491)) (node (lf 140203773485231) (lf 141304022384748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118207768879251) (lf 3228003) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107757) (lf 6641584554839210524696) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 9298086866831360507980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1684415537855774774) (lf 115458116829196) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 85837127663781805736280076) (lf 810727102260609040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953868503918762827842) (lf 7527109337371195686940) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16980353237) (lf 17248124940) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366109) (lf 84669643391002) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 92919001391241) (lf 3178773) (lf 137447141638194) (lf 92919001391241)) (node (lf 59927477723173) (lf 900818886352986164) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322848423588720590862) (lf 9150566937645734903848) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905372803241) (lf 1157559257807093828) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198697611) (lf 3506497) (lf 113811198697611) (lf 113811198697611)) (node (lf 1107989974287310998) (lf 7600761199080276983824) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327403610181) (lf 8043618184630142189620) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507191877809) (lf 74770146426888) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893719) (lf 3408241) (lf 5972893719) (lf 5972893719)) (node (lf 8523341883) (lf 8043618169236979400728) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 8855419057754612645974) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393817) (lf 882783596854001678) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52231030431767) (lf 810731500307120152) (lf 52231030431767) (lf 52231030431767)) (node (lf 8412670170696942895236) (lf 9298140883638609985564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523603999) (lf 1125988427059118094) (lf 8523603999) (lf 8523603999)) (node (lf 69827243729007) (lf 108861986488346) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9597722763) (lf 3244315) (lf 9002956971651933814852) (lf 9597722763)) (node (lf 12819226767) (lf 981886979388497978) (lf 12819226767) (lf 12819226767)) (node (lf 5436465229) (lf 6862999537914772619308) (lf 5436465229) (lf 5436465229)) (node (lf 16779165931) (lf 14093533217) (lf 16779165931) (lf 16779165931))) (node (node (lf 97316511015053) (lf 3490121) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622837) (lf 7600833256674315042832) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269653364932) (lf 9371909859828724056118) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528305913909) (lf 8781541966586139164680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50029725442059) (lf 3342711) (lf 50029725442059) (lf 50029725442059)) (node (lf 516157) (lf 8043492070646436053020) (lf 516157) (lf 516157)) (node (lf 67626341195803) (lf 2105377) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445854497302812229816) (lf 134149948997646) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270361) (lf 783712101566103580) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 7896017198347805163550) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056861) (lf 882790198017556506) (lf 1056861) (lf 1056861)) (node (lf 9445881521099197104318) (lf 13153894436) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 95118293049483) (lf 3195173) (lf 1098987168515063878) (lf 95118293049483)) (node (lf 11879702673) (lf 1080977167783411779) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 8855337969871575646252) (lf 14027432081) (lf 14027432081)) (node (lf 69826572574827) (lf 17249026170) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5704687645) (lf 3539287) (lf 5704687645) (lf 5704687645)) (node (lf 138001528610971) (lf 5829873772398985314328) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748167) (lf 9150666026733141884986) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664330421) (lf 84671790792716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073885339) (lf 3391869) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515697) (lf 9297933718055750565916) (lf 1515697) (lf 1515697)) (node (lf 1126021967331868826) (lf 88519813726216) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067229403) (lf 82470620250134) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1384489) (lf 837756396606275614) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 8043681222930297585694) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105553) (lf 2105380) (lf 2105553) (lf 2105553)) (node (lf 3252619) (lf 884772) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 17314627594) (lf 3326211) (lf 115455969345572) (lf 17314627594)) (node (lf 10920940896786848227336) (lf 963857187447791646) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 128107668906181) (lf 8043744273325080887326) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925349) (lf 130852689133604) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3424553) (lf 14093746258) (lf 112710479126669)) (node (lf 16174686377) (lf 1135023662652096579) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 8855364991469339918380) (lf 50033618231379) (lf 50033618231379)) (node (lf 13503584177088541573198) (lf 127554154233960) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1237015) (lf 3539291) (lf 1237015) (lf 1237015)) (node (lf 137451571470490) (lf 8043483061248158040088) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804250415255) (lf 9372080998813587701818) (lf 135804250415255) (lf 135804250415255)) (node (lf 9150688575524852891828) (lf 945832893064970252) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8043492070650799079562) (lf 3359103) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105505) (lf 8043564128240474112028) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 1157560353292206088) (lf 6241869853) (lf 6241869853)) (node (lf 9372081034555501134042) (lf 115458787917846) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 16375513138) (lf 40134926082057)) (node (lf 1342130966160048138) (lf 918828887084392492) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 121509793800333) (lf 9150422822457658785832) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621361844068098120) (lf 134151224066098) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 43432789794827) (lf 3277107) (lf 137454926381166) (lf 43432789794827)) (node (lf 16376103093) (lf 7526956208386795044880) (lf 16376103093) (lf 16376103093)) (node (lf 8043744303020015894674) (lf 9297996778346138517550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1080995317913600174) (lf 1157562559563251828) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118208171532435) (lf 3211625) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091067) (lf 8043555118842196099096) (lf 16980091067) (lf 16980091067)) (node (lf 9076798001593970114710) (lf 9372026965513663807564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775308983) (lf 135249326424076) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 990895282853224602) (lf 963849490866397200) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 125907840344261) (lf 8855274910680699322396) (lf 125907840344261) (lf 125907840344261)) (node (lf 9298154428528259072156) (lf 141296773922830) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792886373586534460) (lf 1044919782925025306) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 900803498022609028) (lf 3162391) (lf 9002902928456405270596) (lf 900803498022609028)) (node (lf 103365905588364) (lf 1080962874132160564) (lf 103365905588364) (lf 103365905588364)) (node (lf 131406606491847) (lf 9372026945722454507560) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080992018976014504) (lf 13288611910) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 927837191354318991) (lf 3227973) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 6346391609265000529936) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 8855419039062914973748) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818464106941382832) (lf 9127215112) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210760) (lf 3539313) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 6198817663272125448220) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 9150666044325327929434) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950812216) (lf 1098956382189010958) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014032031887) (lf 927825091357073432) (lf 105014032031887) (lf 105014032031887)) (node (lf 12027664488512367419458) (lf 6641584558137745408030) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967038159) (lf 1157552657650221078) (lf 14967038159) (lf 14967038159)) (node (lf 69826975227967) (lf 127553684439066) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 15944059559947) (lf 3440925) (lf 1107993268392394820) (lf 15944059559947)) (node (lf 3288719401) (lf 1144016568389754938) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 7896017206044386557996) (lf 7583965261) (lf 7583965261)) (node (lf 59930564993069) (lf 17248878696) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7674566190327676371080) (lf 3359055) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124059) (lf 7527055287578597376016) (lf 4094124059) (lf 4094124059)) (node (lf 52232641470535) (lf 8043681238323460374586) (lf 52232641470535) (lf 52232641470535)) (node (lf 1675407238955171892) (lf 130851011411976) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50031738707979) (lf 3473785) (lf 50031738707979) (lf 50031738707979)) (node (lf 1056817) (lf 6641584557038233780252) (lf 1056817) (lf 1056817)) (node (lf 12765696389844770185242) (lf 725157614459142152) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69827377979483) (lf 7231817313704694988822) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319057) (lf 918820090991370268) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 9371765731446508404766) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 10335821850) (lf 1827033) (lf 1827033)) (node (lf 1056889) (lf 1107993268392067108) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1099009158747635748) (lf 1204363)) (node (lf 12416524425) (lf 1134993975838007326) (lf 12416524425) (lf 12416524425)) (node (lf 8560262142083443769540) (lf 9371927861033094037534) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925315) (lf 137449758998564) (lf 1925315) (lf 1925315))) (node (node (lf 112711552966797) (lf 3162411) (lf 137453047332946) (lf 112711552966797)) (node (lf 168228903354419) (lf 1117024657037197379) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157846519874) (lf 9298113870836938735660) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140203907735787) (lf 1157560359734657128) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 3440993) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 6862900447727854010392) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164807) (lf 9298140907827865796680) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511255) (lf 107761535320076) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8043618172539877081226) (lf 3473791) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 581699) (lf 9150395794262824747036) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 725162012774154252) (lf 6241755165) (lf 6241755165)) (node (lf 9298289549712696230074) (lf 134150485868566) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1188989886728962057) (lf 3293455) (lf 115455969345586) (lf 1188989886728962057)) (node (lf 3288703013) (lf 1116987273641484332) (lf 3288703013) (lf 3288703013)) (node (lf 120960239378572) (lf 8043681228427855724584) (lf 120960239378572) (lf 120960239378572)) (node (lf 136905372803301) (lf 1157533969039278148) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961593105864873598986) (lf 3522871) (lf 1071972167417954386) (lf 9961593105864873598986)) (node (lf 93696104730989123407855638) (lf 6198808649475800924176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 8855364992568851546158) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 76974940848136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963857191877664914) (lf 3342697) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 7822230218754297856024) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 9298239990318203011150) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371822294) (lf 82472901722126) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 17044242358287) (lf 1134986279256612880) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907571875973) (lf 8043681221830785957916) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523604059) (lf 17248141326) (lf 8523604059) (lf 8523604059)) (node (lf 139104664395965) (lf 7305793443383040573466) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1138699) (lf 3293463) (lf 13154222148) (lf 1138699)) (node (lf 3288719375) (lf 837769590745808950) (lf 3288719375) (lf 3288719375)) (node (lf 1071978771065200838) (lf 6641611587432091074604) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 7449976939) (lf 108862456561734) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 3162439) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639513) (lf 8043492064049366286352) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 9372080995515052818484) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 1098953083654127624) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878685320454294) (lf 3309941) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325179) (lf 6715326497336932417564) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 9372063002007264231514) (lf 14564270233) (lf 14564270233)) (node (lf 136905775554777) (lf 108861181181966) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8191075032088930599054) (lf 1080947480969371672) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118211393167559) (lf 6862963501421172195358) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 1098966829831716886) (lf 14966972575) (lf 14966972575)) (node (lf 115457138711704186097745982) (lf 135250265948186) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42333143965709) (lf 3359007) (lf 13288439878) (lf 42333143965709)) (node (lf 3288702993) (lf 1135017065582231619) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 9297969755648862617644) (lf 7583965201) (lf 7583965201)) (node (lf 68726792233005) (lf 17248927854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403111059) (lf 3227987) (lf 10403111059) (lf 10403111059)) (node (lf 67624193450011) (lf 8043618164838932889616) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003799) (lf 8855392020763685584954) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028069) (lf 639588115316588556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10404369013426501148682) (lf 3195259) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564849) (lf 6641602571436743295004) (lf 1564849) (lf 1564849)) (node (lf 138003676356819) (lf 1157532865501102088) (lf 138003676356819) (lf 138003676356819)) (node (lf 13946306041455445885018) (lf 882787994900398102) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 160532187643941) (lf 981891931620196380) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135754527527676485861384) (lf 7822257243650597011486) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810649) (lf 88521021685786) (lf 1810649) (lf 1810649)) (node (lf 2105593) (lf 108858899480612) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 9463472261) (lf 3178761) (lf 1126007667169984562) (lf 9463472261)) (node (lf 1044936280432255112) (lf 900812289283219496) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1679437) (lf 6641602578033813061672) (lf 1679437) (lf 1679437)) (node (lf 15638241477) (lf 1318962) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980976582794) (lf 3309867) (lf 135255500439656) (lf 7527046286980976582794)) (node (lf 3557187621) (lf 1144046259834699888) (lf 3557187621) (lf 3557187621)) (node (lf 133605361361107) (lf 9150666019036560490540) (lf 133605361361107) (lf 133605361361107)) (node (lf 140203907735727) (lf 141303619682412) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252047979033116695) (lf 3539297) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074909) (lf 7895918115857467949080) (lf 4094074909) (lf 4094074909)) (node (lf 122609976533143) (lf 9372062992111659581512) (lf 122609976533143) (lf 122609976533143)) (node (lf 1684415537923154006) (lf 108861046964236) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 6241361947) (lf 702640711203520528) (lf 6241361947) (lf 6241361947)) (node (lf 1728707) (lf 8043600157037493141532) (lf 1728707) (lf 1728707)) (node (lf 16980353243) (lf 88520081686540) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084797) (lf 882790193923653658) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 92919001325701) (lf 3457297) (lf 1099005860212703282) (lf 92919001325701)) (node (lf 7315234853) (lf 1135002771931029550) (lf 7315234853) (lf 7315234853)) (node (lf 61029271330887) (lf 9150512894450206359592) (lf 61029271330887) (lf 61029271330887)) (node (lf 136904835899561) (lf 17248583748) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124972175) (lf 3408193) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292311) (lf 6715317483540607893520) (lf 12819292311) (lf 12819292311)) (node (lf 64327135158341) (lf 9372062977818008420398) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279995991730552880) (lf 693629112761401352) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1253401) (lf 3244399) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 9297969744653746339864) (lf 4228341815) (lf 4228341815)) (node (lf 5973385241) (lf 9372026969911710318676) (lf 5973385241) (lf 5973385241)) (node (lf 1144050111280234678) (lf 9529753614) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 52231030431771) (lf 756688304778575896) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412670172896167502018) (lf 8043735265026314502172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376054815) (lf 1098966829294845966) (lf 6376054815) (lf 6376054815)) (node (lf 1153060609606779068) (lf 9002893898167406329882) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1812062219) (lf 3490073) (lf 137452107808836) (lf 1812062219)) (node (lf 11879702671) (lf 1144021519950659638) (lf 11879702671) (lf 11879702671)) (node (lf 8781650092566125265038) (lf 9297942734051098345516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 909419) (lf 1157559257941311558) (lf 909419) (lf 909419))) (node (node (lf 82209907429036952849072136) (lf 3342663) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 6641602564839673528336) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 9371864823832450269238) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2007157) (lf 9002893888271801679880) (lf 2007157) (lf 2007157))) (node (node (lf 17044376608779) (lf 3252619) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819226783) (lf 7600770212876601507868) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978075) (lf 9372081028500401651824) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905641238713) (lf 127552879132686) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1318945) (lf 711654507528044572) (lf 1318945) (lf 1318945)) (node (lf 117661570228418) (lf 8043564129339985739806) (lf 117661570228418) (lf 117661570228418)) (node (lf 778321) (lf 88521021095962) (lf 778321) (lf 778321)) (node (lf 140204578889919) (lf 108856349179940) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9887797121270329483274) (lf 3490079) (lf 137452242026566) (lf 9887797121270329483274)) (node (lf 7583703057) (lf 1135019264605519939) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 7600896322462261133356) (lf 14027448465) (lf 14027448465)) (node (lf 110016824881924623630434348) (lf 16510099574) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3557007385) (lf 3424597) (lf 3557007385) (lf 3557007385)) (node (lf 8254873627) (lf 9371864802941729341456) (lf 8254873627) (lf 8254873627)) (node (lf 103366625961301253300994070) (lf 9150566947541339553850) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641074869) (lf 693631310845132812) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558611) (lf 3309947) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548465) (lf 7822194192156302082076) (lf 1548465) (lf 1548465)) (node (lf 999920078253867162) (lf 1157540562082611208) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204713140467) (lf 1098960780235407382) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1425576) (lf 1144000075715338268) (lf 1425576) (lf 1425576)) (node (lf 110514274869385) (lf 9150422816960100646942) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777873) (lf 10804936740) (lf 1777873) (lf 1777873)) (node (lf 3195139) (lf 1126008766681628708) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1122313) (lf 3293449) (lf 14093533234) (lf 1122313)) (node (lf 7181017099) (lf 1116985074618228776) (lf 7181017099) (lf 7181017099)) (node (lf 12249052440094493409292) (lf 9371765736944066543656) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66528037642313) (lf 141302814277682) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 17043571204107) (lf 3522863) (lf 16509747308) (lf 17043571204107)) (node (lf 12617973941) (lf 1144052856904466556) (lf 12617973941) (lf 12617973941)) (node (lf 120410953375891) (lf 9372062976718496792620) (lf 120410953375891) (lf 120410953375891)) (node (lf 131407411798191) (lf 1099009161767583854) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 100615985504407) (lf 3260771) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 8855193843688383250456) (lf 8389107741) (lf 8389107741)) (node (lf 8191327264458147414166) (lf 8855401037858544992332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672243) (lf 127552744914956) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 103914386186381) (lf 900799095143686160) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459208065542299714) (lf 7600896313666168111132) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14832803997) (lf 1044923633632083980) (lf 14832803997) (lf 14832803997)) (node (lf 68727329366077) (lf 1098962979258662938) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 110511187435657) (lf 3195157) (lf 1126030756914511922) (lf 110511187435657)) (node (lf 59926403915789) (lf 918833285130903604) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 9298140890235679752232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789159081) (lf 1157560357318737988) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198828687) (lf 3522881) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 7895909104260166680592) (lf 3825655861) (lf 3825655861)) (node (lf 5973385285) (lf 9371864822732938641460) (lf 5973385285) (lf 5973385285)) (node (lf 132506789224625) (lf 882780298319003656) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31337759301641) (lf 3441009) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309023) (lf 7896134288639582126104) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 9150666042126304673878) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393785) (lf 9529868302) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86441664369572614550798358) (lf 819738699561877528) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412670172895966150788) (lf 9371927859933582409756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967070935) (lf 141297310793750) (lf 14967070935) (lf 14967070935)) (node (lf 69827243728991) (lf 891797395863027738) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 10403029131) (lf 3277083) (lf 9076743947946906239044) (lf 10403029131)) (node (lf 16040583343) (lf 981891933633462330) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 7379508371979579588652) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930667) (lf 14094180434) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 97316511015049) (lf 3539273) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524441) (lf 7895981161854204739600) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716100) (lf 9298239977124063477814) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727329169461) (lf 9224263824355973709832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 3375481) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 8855148809891132719132) (lf 516153) (lf 516153)) (node (lf 67626072694811) (lf 141302814277665) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302006923448) (lf 135249460641806) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270353) (lf 810733699330375708) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 8043591150937750011934) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056857) (lf 891801247240732698) (lf 1056857) (lf 1056857)) (node (lf 9445881518900173848766) (lf 945863679390810148) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 112710479093899) (lf 3227941) (lf 1107994367904022598) (lf 112710479093899)) (node (lf 16174686383) (lf 1117005965339246659) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 7600977387255553949740) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574799) (lf 141301337915474) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 151736094523416) (lf 3359067) (lf 151736094523416) (lf 151736094523416)) (node (lf 104466222637210) (lf 6346382606463792283672) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415315) (lf 9298239979323086733370) (lf 135804250415315) (lf 135804250415315)) (node (lf 134705544077493) (lf 693631315676971020) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 120407194820747) (lf 3416479) (lf 120407194820747) (lf 120407194820747)) (node (lf 1515681) (lf 9371720694350722990108) (lf 1515681) (lf 1515681)) (node (lf 1810525) (lf 141296371859464) (lf 1810525) (lf 1810525)) (node (lf 139105067163867) (lf 107762206408726) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 26940786647049) (lf 878304192522305566) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125705) (lf 7600977379558972555294) (lf 119310502125705) (lf 119310502125705)) (node (lf 1712289) (lf 127554154201124) (lf 1712289) (lf 1712289)) (node (lf 3260675) (lf 15972810788) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 1138821) (lf 3350935) (lf 1071972167417741348) (lf 1138821)) (node (lf 89464347826477860678565896) (lf 981891931754414110) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502109321) (lf 8855419026968287068190) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990885) (lf 134151224066084) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3457321) (lf 130855977467986) (lf 112711552868493)) (node (lf 16174686353) (lf 1117010363385823299) (lf 16174686353) (lf 16174686353)) (node (lf 12470404365078758056002) (lf 9298086849239174463532) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 13503584177088541573166) (lf 141302814310504) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451705688218) (lf 6346391613663047041048) (lf 137451705688218) (lf 137451705688218)) (node (lf 122609976631495) (lf 8855365006862502707272) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298262528114529304756) (lf 891789696731332620) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8043618172539944263826) (lf 3383707) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 9445588753034933305504) (lf 6862999529118679597084) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369941) (lf 1125988426656464904) (lf 8389369941) (lf 8389369941)) (node (lf 9372081034555501134010) (lf 127553416003606) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1188972293469110281) (lf 3293453) (lf 16509747250) (lf 1188972293469110281)) (node (lf 1342130966965354506) (lf 954857684640227372) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 120960239378628) (lf 9297996775047603634216) (lf 120960239378628) (lf 120960239378628)) (node (lf 1621361844068098088) (lf 141303619682354) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43433863667727) (lf 3309875) (lf 135256305746036) (lf 43433863667727)) (node (lf 134153036562613) (lf 7895891089861657165840) (lf 134153036562613) (lf 134153036562613)) (node (lf 8929188018558074372242) (lf 9371783754641110941742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788145326) (lf 1126035157578367094) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 118209782145171) (lf 3228009) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 8855211858086892765208) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 9298276018015710412876) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 137448349712396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8117414157133615939724) (lf 981863889644314640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112713432342661) (lf 9150422815860589019164) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826911) (lf 9529729038) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 84669643505690) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 900812294115631236) (lf 3211543) (lf 9224263857341322543172) (lf 900812294115631236)) (node (lf 12617883788) (lf 1116991671687995444) (lf 12617883788) (lf 12617883788)) (node (lf 122609439662223) (lf 9298275998224501112872) (lf 122609439662223) (lf 122609439662223)) (node (lf 1117020815994978472) (lf 17248600134) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 927837191354310794) (lf 3260741) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639541) (lf 6862900443329807499280) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771155) (lf 9298239976024551850036) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153054011328954544) (lf 945830694041829384) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 119307280507017) (lf 3178869) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325111) (lf 6346391615862070296604) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 9298239996915272777818) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445145505848) (lf 1107963581577969678) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122606218076303) (lf 954846689523949592) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468216364308684866) (lf 6862945487022662680606) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 17114587351) (lf 88520753250326) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711704186634747998) (lf 10335649818) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 24740957888523) (lf 3473693) (lf 9076897070334237114436) (lf 24740957888523)) (node (lf 3288719377) (lf 954873077803057219) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 8043591158634331406380) (lf 5436448785) (lf 5436448785)) (node (lf 68727060930637) (lf 1319020) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252850316) (lf 3457359) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 7527091316375616405520) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232641470487) (lf 8043699252721969889338) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104933028083) (lf 134149546344456) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10404224882845128286218) (lf 3506553) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 96718788214909369626001440) (lf 6862945485923151052828) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139091) (lf 725164211529007112) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827377979451) (lf 84672461881366) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 29140078370853) (lf 927827290380328988) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877828) (lf 7379535385880762466334) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827025) (lf 17248239642) (lf 1827025) (lf 1827025)) (node (lf 1056881) (lf 13288128548) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1108019656671526948) (lf 1597579)) (node (lf 15637881001) (lf 1144001175226966046) (lf 15637881001) (lf 15637881001)) (node (lf 7969930299079227113608) (lf 9298239963929923944478) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990851) (lf 141304022384676) (lf 1990851) (lf 1990851))) (node (node (lf 6346382602072256233604) (lf 3195179) (lf 15570141288) (lf 6346382602072256233604)) (node (lf 168229171789875) (lf 1135039055815114819) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410953392339) (lf 8855419034664868462636) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192090831) (lf 1126027460996972648) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1252030385236410391) (lf 3473761) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124061) (lf 7526983234382605828120) (lf 4094124061) (lf 4094124061)) (node (lf 118211661586583) (lf 9371927884122838220872) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511223) (lf 8560172032700990390284) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1286173) (lf 3506559) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 9297969746852769595420) (lf 680003) (lf 680003)) (node (lf 8389369885) (lf 725164211797442572) (lf 8389369885) (lf 8389369885)) (node (lf 9372076526007534436538) (lf 135249997512726) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 84122371432581) (lf 3375377) (lf 1071972167417741362) (lf 84122371432581)) (node (lf 3288702989) (lf 1135001672419401772) (lf 3288702989) (lf 3288702989)) (node (lf 120960037978252) (lf 9371846801737359360040) (lf 120960037978252) (lf 120960037978252)) (node (lf 132506789388489) (lf 13153894433) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96216999387275) (lf 3522875) (lf 1098993765584830546) (lf 96216999387275)) (node (lf 11437512784544570728470) (lf 6346382602065745772560) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 48933972369477) (lf 9150512897748741242926) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722695729) (lf 639585917232857096) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870386017198226) (lf 3178861) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 7896017195049270280216) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 9372062995410194464846) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371822262) (lf 693632411296284686) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 34636696870935) (lf 1143993478645571600) (lf 34636696870935) (lf 34636696870935)) (node (lf 125908377247941) (lf 7600977378459460927516) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087583) (lf 1157552657113350158) (lf 6376087583) (lf 6376087583)) (node (lf 1153060609606975708) (lf 107762474844186) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1006739467) (lf 3326231) (lf 130855037943876) (lf 1006739467)) (node (lf 4228243471) (lf 954863182198366262) (lf 4228243471) (lf 4228243471)) (node (lf 999913480378695822) (lf 7527055302971760164908) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8255283307) (lf 141300532609094) (lf 8255283307) (lf 8255283307))) (node (node (lf 44533509398537) (lf 3211591) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 7527028265980833103888) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 8043618185729653817398) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846348531) (lf 7305793433487435923464) (lf 16846348531) (lf 16846348531))) (node (node (lf 7969822190145161576584) (lf 3342709) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292335) (lf 6862900449926877265948) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 9372081016405773746266) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456473) (lf 891790798793261070) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8191210140627843104918) (lf 1116976278525206552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 963883583378350274) (lf 7527046288075924013086) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587295) (lf 1157559254720086038) (lf 17114587295) (lf 17114587295)) (node (lf 115457138711701987074490430) (lf 137449289236506) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 42334217707533) (lf 3408159) (lf 130855172161606) (lf 42334217707533)) (node (lf 7583703085) (lf 1144024264971190339) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 9371756731943835041836) (lf 14027448525) (lf 14027448525)) (node (lf 13429788193594314408012) (lf 16375881844) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14161207443) (lf 3277139) (lf 14161207443) (lf 14161207443)) (node (lf 3959840795) (lf 7600977371862391160848) (lf 3959840795) (lf 3959840795)) (node (lf 52232641372183) (lf 8043744288718243676218) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104933028053) (lf 639588116256112652) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564833) (lf 6862963500321660567580) (lf 1564833) (lf 1564833)) (node (lf 122610245066907) (lf 1157533965012746248) (lf 122610245066907) (lf 122610245066907)) (node (lf 13946306041455445884986) (lf 891795194289356822) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 160532187676709) (lf 1080949679992627228) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614661) (lf 7896044219945569435678) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 1071945232335880218) (lf 1810641) (lf 1810641)) (node (lf 2105585) (lf 1071965570347876388) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 13221568645) (lf 3211529) (lf 13288128562) (lf 13221568645)) (node (lf 3959808045) (lf 918826688061136936) (lf 3959808045) (lf 3959808045)) (node (lf 59928820162629) (lf 8855211866882985787432) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547845) (lf 1056818) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3326251) (lf 137454523727976) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 1135043453861691459) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410819158163) (lf 9298239971626505338924) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507191861423) (lf 141303753916524) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 87421443301523) (lf 3162467) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 8043492068447412797464) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068439) (lf 9372081006510169096264) (lf 135804653068439) (lf 135804653068439)) (node (lf 1684415537923153974) (lf 891789699281633292) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 6241361933) (lf 756683906732064784) (lf 6241361933) (lf 6241361933)) (node (lf 1613893) (lf 9371765730346996776988) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 882782501436162060) (lf 14832853149) (lf 14832853149)) (node (lf 68727732019293) (lf 891797393312612378) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 110511187370117) (lf 3490065) (lf 130849266565170) (lf 110511187370117)) (node (lf 4094009357) (lf 819754092724666420) (lf 4094009357) (lf 4094009357)) (node (lf 61028197523471) (lf 8855392010868080934952) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108474212521) (lf 1157552660737228868) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198713999) (lf 3440961) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577454263) (lf 6862891436130552741904) (lf 16577454263) (lf 16577454263)) (node (lf 5704933445) (lf 7896026217641687826484) (lf 5704933445) (lf 5704933445)) (node (lf 111225898279994892218925104) (lf 7231817306008113594376) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1677910025) (lf 3285391) (lf 1677910025) (lf 1677910025)) (node (lf 4228341807) (lf 7896026202248525037592) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 9298276022413756923988) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 1071934784022020110) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 774702703288090648) (lf 34636696838159) (lf 34636696838159)) (node (lf 7822338331541218279556) (lf 8855419025868775440412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523604047) (lf 1157559254183215118) (lf 8523604047) (lf 8523604047)) (node (lf 1153060609204125884) (lf 9076680874462378754074) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 122891) (lf 3522841) (lf 945863681135755332) (lf 122891)) (node (lf 16040468655) (lf 954865381221621818) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998018190) (lf 9371729710346070769708) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1007723) (lf 1126008769299300422) (lf 1007723) (lf 1007723))) (node (node (lf 82209907429036952849055752) (lf 3424585) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 6715389541134645952528) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716114) (lf 9371873831031705026614) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727597867093) (lf 108860778528776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 3277175) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 7822131141761518780444) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195859) (lf 9372081032898448162936) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302812360920) (lf 9530343438) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270367) (lf 878288799225069596) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 6715425577628246376478) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 88521021210650) (lf 761945) (lf 761945)) (node (lf 9445881521099734106334) (lf 409636) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9887797121271134789642) (lf 3522847) (lf 945864780647383110) (lf 9887797121271134789642)) (node (lf 11879702701) (lf 954876376337989699) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 8043618180232095678508) (lf 14027432137) (lf 14027432137)) (node (lf 13429788191944845393964) (lf 17248993398) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5704491033) (lf 3359063) (lf 5704491033) (lf 5704491033)) (node (lf 94905178124558541550665754) (lf 9298239956233342550032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 9298140900131284402234) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 7231817308207136849932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407060603027) (lf 3342715) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548449) (lf 8043555121041219354652) (lf 1548449) (lf 1548449)) (node (lf 1126021967399051418) (lf 1044923633363648520) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 140204713140459) (lf 10066739222) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1491112) (lf 810734798842003486) (lf 1491112) (lf 1491112)) (node (lf 128107132035271) (lf 9297996769550045495326) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105561) (lf 108862456250404) (lf 2105561) (lf 2105561)) (node (lf 3219847) (lf 14093533220) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 22541666230281) (lf 3326217) (lf 15570108466) (lf 22541666230281)) (node (lf 3959808011) (lf 1134999473396146216) (lf 3959808011) (lf 3959808011)) (node (lf 12249124504285802504204) (lf 7379535391378320605224) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 66528037642281) (lf 10805411890) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 3162419) (lf 16778215532) (lf 25840603766799)) (node (lf 134153036562613) (lf 5756068777307456864272) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605092909203) (lf 9372080991117006307372) (lf 133605092909203) (lf 133605092909203)) (node (lf 140203773255855) (lf 1126030759531855982) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118208171548823) (lf 3309923) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 6641602569237720039448) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 8855419052257054507084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775538391) (lf 9396125708) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 121506572230797) (lf 918813493921603600) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463588810818) (lf 7822257242551085383708) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16980353229) (lf 1157552656979132428) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658419772) (lf 882790193923768346) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 110512261177481) (lf 3277077) (lf 108864805060676) (lf 110512261177481)) (node (lf 103365905588364) (lf 927840484519862324) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967751) (lf 9371927866530652176424) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835670185) (lf 1157562556342026308) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 783713206245908618) (lf 3547567) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655833) (lf 8043483056850111528976) (lf 3825655833) (lf 3825655833)) (node (lf 7852499029) (lf 8855392017465150701620) (lf 7852499029) (lf 7852499029)) (node (lf 1153054011731804368) (lf 891787497707962376) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 48929945346057) (lf 3457393) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523341879) (lf 9298239960631389061144) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 9298239994716249522262) (lf 14564384969) (lf 14564384969)) (node (lf 66528440295481) (lf 945833992576712718) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86441664369572614550798350) (lf 837753098071392280) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 9372026939125384740892) (lf 1630279) (lf 1630279)) (node (lf 14967070927) (lf 10805755926) (lf 14967070927) (lf 14967070927)) (node (lf 69827243728959) (lf 9002902905366661087258) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 10403045515) (lf 3293467) (lf 1044942872938086468) (lf 10403045515)) (node (lf 16040452239) (lf 1080966172667043898) (lf 16040452239) (lf 16040452239)) (node (lf 7583965263) (lf 7527082324569524437036) (lf 7583965263) (lf 7583965263)) (node (lf 62129722712109) (lf 14093918290) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 114908697059465) (lf 3391821) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622825) (lf 8855211853688846254096) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 9372026953419035902006) (lf 1761367) (lf 1761367)) (node (lf 1675407239156768852) (lf 115457848393736) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 32437673615371) (lf 3408249) (lf 32437673615371) (lf 32437673615371)) (node (lf 516145) (lf 9150296715071022415900) (lf 516145) (lf 516145)) (node (lf 12765696389844770185298) (lf 17247862817) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445854496202495295672) (lf 137448483930126) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319071) (lf 837755297094647836) (lf 1319071) (lf 1319071)) (node (lf 57729796874311) (lf 8855247890182446678046) (lf 57729796874311) (lf 57729796874311)) (node (lf 729121) (lf 891797397272313882) (lf 729121) (lf 729121)) (node (lf 2105473) (lf 107759387836452) (lf 2105473) (lf 2105473)))) (node (node (node (lf 86321394720901) (lf 3260709) (lf 1126008766681940038) (lf 86321394720901)) (node (lf 11879686313) (lf 1135020364117164099) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 8855355984270085161004) (lf 14027399313) (lf 14027399313)) (node (lf 69826572574767) (lf 1108000967859552338) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 151738242007064) (lf 3391835) (lf 151738242007064) (lf 151738242007064)) (node (lf 137451705696443) (lf 6641530511643681980440) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748119) (lf 9372026955618059157562) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618513108) (lf 882782497342259212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120409073901723) (lf 3473789) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105529) (lf 6862972507520915324956) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 1071945231127920648) (lf 6241869909) (lf 6241869909)) (node (lf 139105067032763) (lf 7748515298953851863062) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 57727649128485) (lf 900806791725080606) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 8043699237328807100446) (lf 128106595147913) (lf 128106595147913)) (node (lf 9445732885817342951584) (lf 141302814277668) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3285391) (lf 16375513124) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1098993765584617508) (lf 1204357)) (node (lf 11879653513) (lf 1080950779504255006) (lf 11879653513) (lf 11879653513)) (node (lf 128106595131529) (lf 9150566932148176764958) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876163) (lf 141303619682340) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3506473) (lf 134154512400466) (lf 95118293049477)) (node (lf 32439284441139) (lf 1135024762163740739) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522263958689046594) (lf 9371873825534146887724) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 13503521126143666798638) (lf 1099005863232700520) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 47830836387863) (lf 3375457) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 6420178589958019465240) (lf 1548349) (lf 1548349)) (node (lf 135804653068499) (lf 9150512912042392404040) (lf 135804653068499) (lf 135804653068499)) (node (lf 9298276040562678857908) (lf 9395650572) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043618172539944263818) (lf 3408255) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 8043591149838238384156) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 725157614727577612) (lf 6241820701) (lf 6241820701)) (node (lf 9372081034555501002938) (lf 10067214358) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 1188989885655154697) (lf 3211535) (lf 16778215474) (lf 1188989885655154697)) (node (lf 1342130966965370890) (lf 954870334929666092) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 990906280989720716) (lf 9371783751342576058408) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1621357445551554600) (lf 141303753916466) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 9961593097067841052682) (lf 3326259) (lf 137455329034356) (lf 9961593097067841052682)) (node (lf 1499191) (lf 8043465042451602014224) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 8855355985369596788782) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144045712696787118) (lf 1157562559697469558) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 118209782210711) (lf 3260777) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 7600842268271616311320) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 9372081008709192351820) (lf 5973401685) (lf 5973401685)) (node (lf 135805995245751) (lf 945832894810177548) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282853224588) (lf 1080943082922860560) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125908377215173) (lf 9297996768450533867548) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087639) (lf 10805690382) (lf 6376087639) (lf 6376087639)) (node (lf 139105067245757) (lf 1098962979258777626) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 900812294652502148) (lf 3227927) (lf 115461874925636) (lf 900812294652502148)) (node (lf 103365905588364) (lf 1135006070465912884) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532684431) (lf 9372062974519473537064) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117024664621220008) (lf 1044943976006484038) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1187857) (lf 3293509) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 7526983229984559317008) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 9372026952319524274228) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577896691) (lf 1044909887320375304) (lf 16577896691) (lf 16577896691))) (node (node (lf 828750302635278472) (lf 3228021) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325103) (lf 6420178592157042720796) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 9372026973210245202010) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955257345633878072) (lf 107761669537806) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 122606218043535) (lf 963853888912908312) (lf 122606218043535) (lf 122606218043535)) (node (lf 1468220762355195970) (lf 8043537107742221467678) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967038111) (lf 141297311383574) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186634747966) (lf 130852219371546) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 42334217674763) (lf 3490077) (lf 115462009143366) (lf 42334217674763)) (node (lf 7583703087) (lf 1080973869248479299) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 8855247897879028072492) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930605) (lf 2105452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252850312) (lf 3162451) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341811) (lf 9371765723749927010320) (lf 4228341811) (lf 4228341811)) (node (lf 65426781003847) (lf 8043708259921224646714) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 135249057988616) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10404368998033204142090) (lf 3539321) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564861) (lf 8043537106642709839900) (lf 1564861) (lf 1564861)) (node (lf 121510733439131) (lf 88519813136392) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727731871803) (lf 693636813235109910) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1315079681447624741) (lf 963856087936163868) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135164195684672269221896) (lf 7527109338470707314718) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105567) (lf 1044923634571608090) (lf 2105567) (lf 2105567)) (node (lf 2105599) (lf 945864778902454308) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1126035154961088548) (lf 1597587)) (node (lf 15637749897) (lf 774711499381112872) (lf 15637749897) (lf 15637749897)) (node (lf 8560262142083443769480) (lf 9372026940224896368670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 133056612303042) (lf 108862456250418) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 7526974222789667537028) (lf 3244331) (lf 130857453863016) (lf 7526974222789667537028)) (node (lf 168229171806259) (lf 1135039060579942512) (lf 168229171806259) (lf 168229171806259)) (node (lf 133605092925651) (lf 9150566939844758159404) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192090799) (lf 1157562558757945448) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1252047977422454807) (lf 3490145) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107771) (lf 7600770210677578252312) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164759) (lf 9298239987019668127816) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440148023) (lf 882782500026875916) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1946378253) (lf 3539327) (lf 1946378253) (lf 1946378253)) (node (lf 1614019) (lf 9371756723147742019612) (lf 1614019) (lf 1614019)) (node (lf 14832853205) (lf 88520081571852) (lf 14832853205) (lf 14832853205)) (node (lf 2072701) (lf 137449020801046) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92918464454789) (lf 3408145) (lf 1098993765584617522) (lf 92918464454789)) (node (lf 7315267629) (lf 954870335063883822) (lf 7315267629) (lf 7315267629)) (node (lf 990906280989720716) (lf 8855355982071061905448) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132506789388457) (lf 13154656324) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113809185431691) (lf 3350935) (lf 9224444009022999085138) (lf 113809185431691)) (node (lf 12416639127) (lf 6420169578360718196752) (lf 12416639127) (lf 12416639127)) (node (lf 51132995625029) (lf 9150666020136072118318) (lf 51132995625029) (lf 51132995625029)) (node (lf 111225898279995991999184944) (lf 78074452492296) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 963870386419859607) (lf 3244397) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091037) (lf 8855247886883911794712) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 9372081009808703979598) (lf 5973385289) (lf 5973385289)) (node (lf 1117028513516011702) (lf 84671925010446) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 34636696870927) (lf 702645109250031640) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747289221) (lf 8043699236229295472668) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054863) (lf 88520216379406) (lf 6376054863) (lf 6376054863)) (node (lf 1153060609606975676) (lf 7748515301152875118618) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1812045835) (lf 3424537) (lf 134153572876356) (lf 1812045835)) (node (lf 7449468943) (lf 1135007169977540662) (lf 7449468943) (lf 7449468943)) (node (lf 1071971074416623758) (lf 7600842279266732589100) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 893035) (lf 1071965573770756166) (lf 893035) (lf 893035))) (node (node (lf 82209907356971112272592904) (lf 3260743) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 8855193839290336739344) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206597) (lf 9371783759039157452854) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878685320454280) (lf 3162487) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292319) (lf 7379409283991684235292) (lf 12819292319) (lf 12819292319)) (node (lf 9150562459341049888920) (lf 9298276037806919712880) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775456441) (lf 9224263827654508593166) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843104910) (lf 1134990677303123992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113263121064130) (lf 8043555122140730982430) (lf 113263121064130) (lf 113263121064130)) (node (lf 778333) (lf 1157560354231730198) (lf 778333) (lf 778333)) (node (lf 140204578889967) (lf 945840591391571994) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 42334217805837) (lf 3440927) (lf 134153707094086) (lf 42334217805837)) (node (lf 3288670225) (lf 1080976068271767619) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 8855256905078282829868) (lf 14027448521) (lf 14027448521)) (node (lf 13429788193594314407980) (lf 16375619700) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161240211) (lf 3293523) (lf 14161240211) (lf 14161240211)) (node (lf 8254873651) (lf 7896125277042280857616) (lf 8254873651) (lf 8254873651)) (node (lf 65426780905495) (lf 8855401027962940342330) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028021) (lf 78074720927756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102815008792731) (lf 3244411) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105535) (lf 7527046286976412385308) (lf 2105535) (lf 2105535)) (node (lf 138003407855771) (lf 10805641224) (lf 138003407855771) (lf 138003407855771)) (node (lf 13946297033705294348346) (lf 10066624534) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12282355881) (lf 1116978477548462108) (lf 12282355881) (lf 12282355881)) (node (lf 119310502125765) (lf 8043618172535514284062) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 1157560354500165658) (lf 2105565) (lf 2105565)) (node (lf 3162371) (lf 1098987168514752548) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 13221601413) (lf 3227913) (lf 1098987168514752562) (lf 13221601413)) (node (lf 3959791627) (lf 954855485616971816) (lf 3959791627) (lf 3959791627)) (node (lf 59929625468997) (lf 7822230227550390878248) (lf 59929625468997) (lf 59929625468997)) (node (lf 134155989721284) (lf 2105394) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 7527046286980976582788) (lf 3359023) (lf 15972810860) (lf 7527046286980976582788)) (node (lf 7852171315) (lf 1144050653250650179) (lf 7852171315) (lf 7852171315)) (node (lf 133604958691475) (lf 9372026947921477763116) (lf 133604958691475) (lf 133604958691475)) (node (lf 140203773485263) (lf 137449758998636) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 100615582834835) (lf 3195235) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 8855148807692109463576) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 8855365009061525962828) (lf 135804116066455) (lf 135804116066455)) (node (lf 1684412239320891446) (lf 9224263826554996965388) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 6241624093) (lf 774698305241579536) (lf 6241624093) (lf 6241624093)) (node (lf 46734412161093) (lf 7379535384781250838556) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 10805673996) (lf 14832804045) (lf 14832804045)) (node (lf 68727732019261) (lf 10335059994) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 110512261111941) (lf 3522833) (lf 134148204101682) (lf 110512261111941)) (node (lf 7315234829) (lf 837768491234181172) (lf 7315234829) (lf 7315234829)) (node (lf 12322920488879407095878) (lf 8855419032465845207080) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 136905372803273) (lf 141300398391364) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124955787) (lf 3473729) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577388695) (lf 7526974222785304559632) (lf 16577388695) (lf 16577388695)) (node (lf 7852433491) (lf 9371765743541136310324) (lf 7852433491) (lf 7852433491)) (node (lf 132507192074449) (lf 84671522357256) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410071) (lf 3342703) (lf 3825410071) (lf 3825410071)) (node (lf 4228341791) (lf 9371765728147973521432) (lf 4228341791) (lf 4228341791)) (node (lf 5973286937) (lf 9372081013107238862932) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393833) (lf 1125977980355772430) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882882575) (lf 783709902542848024) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412634141899923931268) (lf 9150566931048665137180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6375989279) (lf 1107974028549603342) (lf 6375989279) (lf 6375989279)) (node (lf 2089087) (lf 9224254827052323602458) (lf 2089087) (lf 2089087)))) (node (node (node (lf 221195) (lf 3195163) (lf 8781596042767016542276) (lf 221195)) (node (lf 131403519221903) (lf 963872580610580538) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 6715425585324827770924) (lf 1712209) (lf 1712209)) (node (lf 16846282987) (lf 1157562556476244038) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 3457353) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622745) (lf 7527046280379342618640) (lf 12416622745) (lf 12416622745)) (node (lf 1098997070630109380) (lf 9371900852629469298742) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727597867061) (lf 891787500258377736) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 3309943) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 7895918118056491204636) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 88520216551438) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854497302812360888) (lf 130851414065166) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270365) (lf 774704902311346204) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 6862999530218191224862) (lf 48933166964805) (lf 48933166964805)) (node (lf 761937) (lf 141297579343898) (lf 761937) (lf 761937)) (node (lf 9445881521099733975230) (lf 891820483057057828) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112709673787531) (lf 3178789) (lf 1044943972449714246) (lf 112709673787531)) (node (lf 11879702697) (lf 981897974504865859) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 8855274919476792344620) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 16778535034) (lf 1957999) (lf 1957999))) (node (node (lf 5704687641) (lf 3424599) (lf 5704687641) (lf 5704687641)) (node (lf 138001394393243) (lf 9372080975723843518480) (lf 138001394393243) (lf 138001394393243)) (node (lf 103367511432038939215052822) (lf 9371927876426256826426) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 7305604284502109274124) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 102814874558603) (lf 3375485) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105533) (lf 8855211860285916020764) (lf 2105533) (lf 2105533)) (node (lf 1126020867820241050) (lf 1157552656710696968) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140204713140443) (lf 1044917583901769750) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1491118) (lf 819741998096760862) (lf 1491118) (lf 1491118)) (node (lf 114912455614601) (lf 9371783745845017919518) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777825) (lf 1318948) (lf 1777825) (lf 1777825)) (node (lf 3227907) (lf 15570108452) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 40133852274697) (lf 3178765) (lf 884786) (lf 40133852274697)) (node (lf 7181131787) (lf 810742495423397932) (lf 7181131787) (lf 7181131787)) (node (lf 100344827939109294114897932) (lf 8043618178033072422952) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 17247862834) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 3195187) (lf 134156391448686) (lf 43432789811215)) (node (lf 134153036562613) (lf 5829855753602429288464) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361344659) (lf 7896044228741662457902) (lf 133605361344659) (lf 133605361344659)) (node (lf 1144046262788374734) (lf 1157560360539963508) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 118209782161559) (lf 3342691) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 7527046284777389129752) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 9150666036628746534988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204444672215) (lf 130851279847436) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121508719730843) (lf 927820693310562320) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459212463857246274) (lf 7896044218846057807900) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14832738461) (lf 141296640294924) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672658288700) (lf 891797393312727066) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110512261243017) (lf 3293461) (lf 7748524331441874059332) (lf 110512261243017)) (node (lf 12617908397) (lf 954862082686738484) (lf 12617908397) (lf 12617908397)) (node (lf 114912858267791) (lf 9150666016837537234984) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117024664621449416) (lf 13288128545) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 927828394321764490) (lf 3178821) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639543) (lf 9150287701274697891856) (lf 8120639543) (lf 8120639543)) (node (lf 7852433477) (lf 9298113875234985246772) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011731804336) (lf 9127100424) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 5972893705) (lf 3482023) (lf 5972893705) (lf 5972893705)) (node (lf 4228243487) (lf 9372026936926361485336) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 9372026971011221946454) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077753) (lf 1044913185855258638) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86441664369572614550765582) (lf 900803493190197272) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 9372062967922403770396) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587355) (lf 17248206870) (lf 17114587355) (lf 17114587355)) (node (lf 69827243663423) (lf 9224263834251578359834) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 84671925944459) (lf 3375389) (lf 1071964470836559940) (lf 84671925944459)) (node (lf 131404458745999) (lf 1116994970222878778) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465169) (lf 7600869300864496861228) (lf 5436465169) (lf 5436465169)) (node (lf 68726792478797) (lf 17248698450) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114908697043081) (lf 3440973) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 9150359758868735950864) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254355) (lf 9372062982216054931510) (lf 65426915254355) (lf 65426915254355)) (node (lf 1675407239156768820) (lf 127552476479496) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 50029859659787) (lf 3424633) (lf 50029859659787) (lf 50029859659787)) (node (lf 1056831) (lf 9297870667660967264284) (lf 1056831) (lf 1056831)) (node (lf 12765570287955625000986) (lf 137449759055994) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2056315) (lf 1071934784022609934) (lf 2056315) (lf 2056315))) (node (node (lf 1319069) (lf 878304192388087836) (lf 1319069) (lf 1319069)) (node (lf 57730333745223) (lf 6863008537417445982238) (lf 57730333745223) (lf 57730333745223)) (node (lf 106390194915959185433296928) (lf 10335035418) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056895) (lf 1071964470836232228) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112709673787525) (lf 3309861) (lf 9224471024023693590598) (lf 112709673787525)) (node (lf 16174686381) (lf 1080980466318344259) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 9150503889449974857772) (lf 16174948497) (lf 16174948497)) (node (lf 62129856700463) (lf 1157560358258262098) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 151738242203672) (lf 3440987) (lf 151738242203672) (lf 151738242203672)) (node (lf 1126004373065261210) (lf 6862891440528599253016) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415303) (lf 9298276008120105762874) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513076) (lf 891789696731217932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120409073868947) (lf 3506557) (lf 120409073868947) (lf 120409073868947)) (node (lf 1450145) (lf 7527055294175667142684) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 1098966828892192776) (lf 6241869901) (lf 6241869901)) (node (lf 140204578791643) (lf 882787997585014806) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 57727112224777) (lf 927828389891956766) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 8043708244528061857822) (lf 128107132035269) (lf 128107132035269)) (node (lf 876611) (lf 10805411876) (lf 876611) (lf 876611)) (node (lf 3293443) (lf 16509747236) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p41382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f742f7838306ee018406a882f106220cc4038809101621844bc884f116e24340a181b9172a022c03d81a318e2004407781730cce0c644478e1f199e0bbc3ce41b982061fa43f38ce10fba179c1c1836f0b1a0c6c2ef819906ca06e40a881cd17c502163f387ed19ba1fa467085f90bde1abc3328cd31af602148f184249af71f9c3f58cdf0bea0e0c1be82cb23d2474a042c7e70fd6337c66b85310fd2338436a87ed19ba1abc3328cd30cce31c43ee838106ee1d1c4af8809106235ec8e88ae704e602126bdc7e70fd6337c66b85310fd2338436a87dd0e8e257c40488310fda3374357866519a6199c638838106ee4794042c24700c2021457381db23bd1abe3f387eb19be1fb466e87e919c21f746bd8e8507fa101c8f286af127620244af91e923ce335c36a85310e8d479e3f387eb19be35ec8f48e8507fa101c71b8e4d07aa294425591e70a560f1c1ce91eba1ce232a8f4c2c90596306c01f8b36a3cf35ec74283fd080e1f9c3f68cdd23ca1abc49d880912be1fac66f87dd0bea17bc3a38cd58da6136a357c7e70fda33743ee85f90bde179c35a86af08c61174235867719a63354573842f01ae114a8f2c27104e6306c01e8ae6a3c71f9c3f68cdd0fd233841d08cd30cca35ec2038e84a3c309cc8efc46b01a947761d084d2a3b72e5404581a6911f1f9c3f58cdf0fd233842fa85ef0da61b5444751d992ba475e4bd8978a3ab4744573801d23a7053c59b51d18bf20e0c1c0808501d1473e464888103d9473643f88c7920a231a65bc2a5196d472e71282931c0d47263588099238f19dc13051c5901e21528e1c0370021470666a85b717c546fe89c895ca37b0e6c8ddc601117e46e64b48914a36f367c1188e00a36b17bc1c18377034d46ce1779108a36301740c548ed89161fee00188ed126a1fea8d7c1c1030546b62fc85f5002e004c208481392d2204a8d5c50d07a546a607791a780ba00428d2c29903d9468e3f385c90bf92de68d1830f06162de28d1cb6d06322e9a8d0c7e30a56169c2ef519f86ca1d148b588b487a70e441e9518388ea460a8cec5e70899466e1b785e7039d46660bb81730021465e0ef81a2a32b1f7c2be87692323177c8c887c8a327177c89d91919306241a8c0c1df2301463e1c9851aa30316548c0518da2c21f328c5c1df06420d141c25189a2f215ca583c0a1013e2c1a8c3c6c90c1d461613a8242a3070e8420651818b7a17f20c3c54309a906160c3800b030945fe1c785bd164e45da362c7ed08f61b128bec7ed0d892c9e2c7859107752c3e587809d164d22ce4598364a177180485d8222a2f71aac343517788de45dc2fe517989461294368857487730e3c1dc5161a2c20d928bbc3ef089945d61c88010a2e71964307517180b602328b7c6cd0e5545b62959168a20b203c4894845a20a21128b5c80912bd45a62ef886112f62422487c80d121e177a8b3c5e30899459615d871122c70d9489d91619162260e4c2898290af215c8afc96d108945762a4875a90b3254c42c515b8c260ee28acc48101e1455e31e875c9b1f36446c783849c1b09f4192823c9c17382c7068384a2ab18f437e51538d9a183a8a8c3250539453e192827d0709051e0f08146839307740e4514d8b3a1ed28a5c34505f5449e8938844a29324d4448414d83c2152c0a6514783c205328a2c64f1ff1450e0ee8349039145064a98828a27f1f3c399513d8cae183a1e6c39107991f363ef85b50f9944ee3ef87cca27325ec43051378fca1acc1b2893d127e22da89ac8eb1953254c4b748f58bbe23ec4c2890691df261447a48e3930a238a400c8ef0dc620044a5492d92d224b248bc9170c01212649a884898a71fa46298ca89847004c2174c2187020ddc00b8246983b1fb43f58c23183a186c61048d1920a2342899c0d7017d44c63fb8858a207016488148959bf208cc7334805900a2252466c7ff11251fd63fa838b119a0f22413c96d104d44be2868130a25b1b2437e47fd91461ff4895c7fb000544a6466912792da23a2892c39f224722fc3f887ef8fde000a890c8bf12d22272447c4d519ad1fe644781e90ff221ea440c8051101447e32990c4a23b42f41104489871a122288dc1ed223343ec4455117a1ce239a88ac37d06ee0a7a86ac00321aa07b241cc969107105a6027818f02d1444e1c686d70daa0a348838488a2232414477491b92361802887c6010912246e48d910d926a23b2885c3f10c7d44261c6848b051e441e4778905114944164b6889ea1db1804876828ea207005c0085101831e040287fc91b0c0143f644e90fb92d221da87cd0f321ef43b430050f586fa0ddc14d86fea1e70a54146481f92d2207a878c29721df180414690ed923643ae49a88a28fef254c3fb4cb1a17a0892629c7ed0fd232c462950e98fee000a873c969117d43963f587e70a161caa871c2ed051d438602c80d70181437e1d0842499631fb43f486690cd632c2629cc530cca314286ec64921b7180448e87ff90021ffc00150d983d6435e00190d590ee25a43f750d38026182c868c0590021433e02b8226a19b0f24865c8cd0fea1fce3f98002a193245c863c96d1199431630090bb044d430e4a9888ea1831fe448cc9190c0142fe28684a8a17b180485dc88f2173254c48c50b787163912242c38d090942d623382710c3e1aca859c3cb0815) (ReplayFast.packedGroup 6 0xe0c1b782ad0e1e34fc091851d01de0732403c38300b2348a156c7e70fda203459f85f50bce0ab407580ef1b9e14748ce42ad8bce0e0c1b782ad039905b62f7838306ee05b40d1441d9c4e1fb43f3837d06ee0a6c7048293198d0ab608187e70fd61fb46a8880d167e0b2c29c87e91aa61f742f7838306ee0dbc20e81a30da62ef43a1858d0636256c4ae8811100e22a44bc82ad0f3e0ccc8ef441d8fce1fb42fa85ef07060df41bb80ed01d60a7c26a81a3083a34ca8cec1091a7d466e26d82a5222734cc07b8cc69bdf184c31f4b958fda1f9c2fc919d0d4922ae4278961106120368b4880d02061fb43f387e91aa61fac6a887dd022a470408c811701da03ac6078bbd1a7e0214398852b0e1e0afc19d8def1cfe389c0ab815522261d0c4b382ad101e22aa406d1c922d2040c03087ed0fce2a4c1c1837706de004402c805b172a466c5de8c0f23a2476c042811f1a7e16cc8ea87e90fce1fb46a9831b0b1a075c3ee837706de066442f886710222034435897f03761e7c19b91df8ebe0c0467e51db8fd21f9c3f68d53063616340eb87dd0bde179c19d91db0332217c4338811101a21ac4bf81bb0f3e16b43af85751a8d476e3f387ed06ee0dbc8eac15505f633f28e9c985115147463f387ed0fd2354c3f58d5106fa0ddc36986d7053e331a8e4c5f507060df4009814ea38317bc1c1837722d203ac0d14b958bde0e0c1bb8b94a2d30e0c1be85f5029539ee8b481989c9b17e42f784269c6b36041ed8e389c571fb43f3825d0d41337e08f914698870b143a3488f99be223c71583e11c6930b63f687e7185a186c6214c2d8fda1f9c6168d109c3f3804483480b901620ca700c98510d5371e38c8d7b913e25464b689509adb441c1454d2380b6466a66fc88f07c6337a66bc7ed0fd21f9c66b8d231aa535ae30486fc988718846214cd99892186c66c4c2d8c3a30b26aec7eb0fd21f9c6aa870f1a81348e3348c9c99af1fb43f38cd699bf0f6c7244cdd8fda1fac32387e71aa22cfc6218d110c4233660118d7699af19943358c9699771fb43f585f90bea103431f4c818fce1fb469187e91a4e32ec3338939190132ee70f8e010fce33541498cba99ab0df41bb829a99a7101c1db4cd1a39a07aa667c80f106d32de1c087e70fd2349c3f68d2306ee091c6408667236d0f061e08c71a192180260dc7eb0fd217d42f786ff0e021b2c2694be38bf20e0c1c08097012a01640734b9580b6068a5c7c5f907060e0401e80e8966f46ec1cf4ae7922a1802529c80b12792946009824692730e041bb823e917f1fb43f58641007e18fa447cd6d1ad60f646bb486181de0042404c74707d61fc64b18707927e235a380c7070c0a1c0220ec0f701ea2e3a0dcc013002105ce00a8212810b021473880850fce1fac66f87e919c20df41bb841c810b1fb43f5808502e61f9c3f68cdd0fd6337c0428cd10c36398a0b9c6110c7d02163f387eb19be1fb466e87e919c217e42fa8085003605cc66986650372335c36a8e93083e104471b86110dfa1b2c25a8e7a883f1fac3f4837d06ee185414d8706883b1b5c65b41b9883a0e543f387ed19ba1fa4670817319a619946ae84630b12021400d87dd07020dbc0fb81b900c2107c40488dd100e20bc48489390bbe1fc45738273239203423f8c7e70bf20e0c1c080e7016a02c48e041b98fce05cc6698085003617e41c1838101d206e4573441d810a006c2fa85f9081a1f9c3f68cdd0fd233840b98cd30cca17bc1c1837d029e134c59b81351b8e03b4286812c82e7021400d87ed0fd617e42fa85ef02e610741d084110c82184426d441d8fce1fb466e81731836021400d87e919c217d41c1837d083a199c8ea8c70883b1fa43f38ce10fd6337c66b86d50fda33740b98c1b0c3a104c7428e930c221fc20b9c08500361f9c52985f90bea17bc1c1837d06ee05cc20e861908220e841d28cd7029e2cdc07a8135172a371c0d3807b03461abe0758010883b05cc20e8e9308263a1431a86af0fe30f543f38a510fd61fa42fa85e70e0e1bf414886c70d963a5473d8e1f051622743f888bf073638dc1f88e4d0a32139c66c46af8bf217bc86f441d8fce1fac66f87e919c217d42f786d30daa335c1d084da82e7021400d87e70fda33743f48ce10bf217d42f786671af631c48e88ae702e610bc2088061011618645ca86af19ae202466a841c9013021400d87e70fd6337c2fa838306fa14e48e9441d8fd21f9c670831b0b1a1fb466e846b04e6076c3f58cdf0fba0e0c20e46af8fd21f9c670831b0b1a1fb466e846b04e6076c3f58cdf0fba0e0c36a8531083b1d1c4ae895f100e202443088311216066406885df02a206c404c919b17c505ce3f387ed19ba1fa4670866718e2021400d85f50bde0e0c1be83770742335c0a78b3701ea476a042c7e70fd6337c3f68cdd07020df404286190c3a306c10987e70fda33743f58cdf010a187460d87e919c2479401f803d166e2b9c0ec846b02e6334c2c486650372018406a882f100e237420e41b98fce1fb466e87e919c219946cf806b0d5d05ce3f387ed19ba1fac66f80850c3a306c01e8ae7007e2cdc01b91e923ca05cc0dc823d18e201a4357d1b5172908f61c08377048d06e63f487e719c21fb466e838106ee367c333823d18e105ce3f387ed19ba11ac3f58cdf0a7207643f48ce114a6)) (q (ReplayFast.packedGroup 6 0x1fac6aa81210fba076416585390e8e257c4b088311836478457b4c1b8fd6107c0428be3047a1fb401e864091bb14846a046af8fd61aba447c0d500d2091c64e441f847a0df41bb888f0fd21f9c3f58d5507060df42fa814f168214e416586d3010a18643ee874712ca244442981d91836040c0a18be312ba25ec46e85f90bde0e041bb8395083e32dc1d08d2719aa069c0748bc115ee03cc00e806b19963124706880c99ab048423187e90fce2a6c1c185ef06ee01844bc81a31782162c20d4cb78fd21f9c54d8be3083e0e0c1be85f5029e2d0460d823d0bde0ddc69b83bb01ea2f040d181a700f603ac65b441f8752107a60dcbe3010a33641f8823d19aa306a66ccbe30fd21f9c1c1837d0bea053c5a085f9081a303c66c4d018fd61f9c3954cd98bea179c28d87eb0fce2ea464bc6c70e552ea63f487e706fa0dbc5d44be38fd6021411e86af8fda18fa042c7e90fce1fac6aa8a9b02420e0c2fa85ef06fa0ddc5f181a3034e016c64b814f1682021468a861b1aee007c09a8af71b8601f435740858fd21f9c3f58d5507060df42fa8c97029e2d0429c82cb06ee17bc5f181a700c2068c02d823d0da62a6c09087dd0bf210448d68395181e00440b6817501d630446a680850e121b1c3a186fd12ba0e844bd8d2711ba118c2bf841a992f0ddc2f7838317c6069c0d1805b02a208f436987e90fce1fac6aa8a9b02421f742fa85e706fa006c0098011233203bc0b6817501d6340c6088d4d0296021419b81d50b5a2d0438486c7059614e43a186fd12b6134c4c2839510d620240dd8d15020e0fcc64b4be38fce1fa45f18cd51995325e28d8d4097c71fa43f38bc1047a1b4c3f58d5502421f741c185f506fa0a441628c1b072a03cc5a0814f003620245f18d149013119c30d853510112f8e11e8c1b07060df42fa814f002a1fa43f587010fce2f041d0803b1a4e2bdc0358939012e203211ec7e90fce08f449c8c9c97530ae45d4423d8fce1fa4308823d19b2325c54d83830bde0ddc5f18cfd8346218602d886097c708f43088cd90c2a17e42f7842504521fa43f387eb1aaa04846938be3012e19a4742861b0c3a345401e8c48847b18543f487e7070617bc1bb823d1c9a069c64e8d27101a01bc5e04cd98fd21f9c3f58d5502420e041be91ad2392004c68a8b4104263362670cdfd04663a1264bc6150fd21fac2fa85ef06fa0ddc2698c9697532ea46704cdd8d8e335e308860e810b1fa43f387eb1aaa17d42f3837d06de147415c8d41010a1c3c0858dce998f1434095480d901a320265bc7eb0fd20df41bb8011075e325e14d8700984f0e4400a83f3076d303e30a8cdc97531fa43f38d5d17523502433c91110cd302e1c491bc97ef1b1c3074bbb87e6011a5d4c1091b9d2d8630a860e95272a4c5dd8ba902c22d82549ca9317ee055c67b4bbd874210ba5bdc39101da1b2c85f4b3f96f60bcc1768e2890eb090c59f480f901e21d25bdcdf105de375a59fc5f90bde10ac6408cd71ccd22d66408cd711692b861f98044958304843f587e71a0218746134a9382b60554605497785e6089245ac7e707020ddc6cf8243055b0ab4560806f15c10ab6035806d16f504863f687e70bde0e0c1bb8121055a069c5de481187e6010a406ccd71b3d0ab609085f90bde0ab42158cb68e4f027c6d8441d863616343cf91d90e850ab6090838106ee0ab420e8d9e855b04843f687e707020ddc03782ac883b090c66b42ad8486325a091c05d0d5d04662fa838306fa04640a541218fce1fb44068b3f19aa331c156841d02461f9c3f68121181e203459f81d9152617bc1c183770346054402d91990e4e004467e897702ea0cdc4088d4710d616b40dd47278fd21f9c3f68d530fd6354466a8cc70dae0c540918a930fba016c8cc801119fa05d46a385810ece1e7a20ec7e90fce1fb43f58cd5198e048c0908c0f101a2cfc549837d06de040c08381051a7e021415c872701e62ef4688805b002203bc20e88b50c2a1bfa688c5ef07060ddc0d14885927e221266ec7eb0fd2132c65dc6cb0df925e607588a980b60042427c961109d201e2fc8383070202d407341238fce1fb44068b3f07020df41bb8013002e201c09182130c22223e14d8c1a900f1f9c3f685f50bde0df41bb919a8247004c40687ed0fd633748d686110c810486403880d0fda1f9c3f48d5315261fac6a8838106fa0ddc1b78123111e0ae409080110026005c14d8cc70dae472c60d8611235a084c66e488f8246201c3f387ed101a2cfc3f48d5315261fac6a885f90bea179c1c1837d06ee0dbc15b81d11152004488180130536331c36b88b50d9e43942068d11111e32ec3088e351ca522d63f587e90bea17bc20e84d30e0122a63f387ed06de179c1c18123056e07340a887090fd635444068b3f059614e40ec80610fd2354c3ee816d01de2ef420e858d06361b4c0cc91bf0e85048e3f387ed101a2cfc3f581230e5a1b1c367841d8fce1fb42fa85ef06fa0ddc14f84d52225048e04287e70fda203459f85ef07060df41bb829b198e048c0d182ad81e62ef2143c8b506c9048e3f687e70fd635444038a930246004420e870f1a7e0ddc1be829b198e005c4068b3f0fd2354c2fa85ef01e603dc5de8d33010e02240b7817109a6123c6408cfd1a8e1e1c66b8767050e40e2091c7e70fd61fb46a885f50bce) (q (ReplayFast.packedGroup 6 0x1fa43f38a9b002201e43f487e7070617d42f7837d06ee114c203814f1682125c69b80f5178202040d34497810a17d42f784d5092e12440768d011751114e03c86130d5d01e604287e90fce1fac6aa81210bf217d41be83770e4e01e469b84530c36187468a8c49081e00fc5a080f71111114e3f387e900f234dc3f58d55010a114c7444079901201e43938037013202143f487e70fd6355454d81210bf217d42f7861b0c3a3454624840f07420ea401e801b10a6349c0088af708c6076c0698837117a244c26a8491092a35046a6857f234101e639380370fd21f9c3f58d55024217e42fa805900f2186c30e8d1518922154207483388560ed2393c1210fd21f9c3f58d550e4e345430d88088e4f00dc3f487e715360e041bb83f30e4e440c43a4727810a1fa43f383830bea17bc1be8377106603ac077814b053e13543934833810a1fa43f383830bea17bc1be8377029e068c14f8205840a2d0203cce1b006e1fa43f3837706de017417d8de905da340a01bc7e90fce1fac6aa812107020df401b80791066221c6d6861b0c3a345462483f30425221e3f687eb10a30fc46f74833810a01e446b8db480f300dc03c883307fa0fc441ac0850fd21f9c1c185f50bde0df41bb82a5029e136c393c727199520ce03c8037010a1fa43f387eb1aaa04842fa85ef07020df41bb82a51012332c30e8c4904260fcc01f84db0e4f2d0407b8d3680f31fa43f387eb1aaa048468a861b00f21c9c404c0851d1237f43f487e706fa0ddc46e472782421fa43f38d1508ce1fac6aa8535006e0ef430d83e911b224444b280850fda1f741be83770c7e184c15288d71886332a03cc7e90fce34541c185f90702006c0738af7019201e2229c37d06ee065e36c888880f71b3c87240798fce1fa41c1837d0bea053c5a080850fd63554090801f00f6257c6c040378fd21f9c1c185f506fa00dc03c814f101101e63f487e700f20e0c01b85f506fa053c2298b4080f714e4235827303b6186c00f80d507d620dc45e88da80f31fa43f38a9b00f61c9c6088079032e0042393c7e90fce2a6c1c185e706de07440e78979032f005c0448087111e327203dc7e90fce065c68a85f907020e0c01b80e715ee001c04287e90fce2a6c1c185f50bde179c1be8377029e068c5a0897901de05d400f84d50a3635346b98d370906350203cc7e70fd217e41c08383006e039c57b81210bce01e403d844d193a349c69786690e4d065e01b85f50bf2103400b8081810a1fa43f38a9b070617d42f7837d06ee053c0d18b4100b600440778187053e34dc07b8cca806f1fa43f387eb1aaa2a6c09083830bea17bc2f3837706de006c040861b0c3a34546248853007e00f401b8b4115ee0764165853908d6221c06a8835106e20cc48888bd127e22e448988510286040c0e88c11020e350428d819719fa114e04287e90fce0df41bb845291130a9466541978fd21f9c2f3836f0706040c0e88c110fba17bc1bb8d89034e06d40db8bc106ca065c2ef488780c204843f387e90fd63554040861b1a2a18746248855807e20265a080850fd21f9c1c185ef06fa0ddc0d38453854a08165e080f3199502064048853040a101c42a87e70fd2020457b81db0036114c488883501aa01843f487e70bf217bc1c08377085e091c693806d1939114e3f387e910120814429801b0fd63554443820f18920b2410140819012081420387e90fce0e0c2fc838101ca00ec5a08453111234dc4478c9d010203d45e0488f8fce1fa46938085024219a4749895f1c6d222604285f50bde136a229c7e90fce02142fa85ef0106114a42ac0850fd21f9c09083830bf217d42f7838108d6118c57b8d2701ca00ec0418b4108a72f0407a888e840b202442981210fd21f9c3ee85f90bce36b47248453040a1acc22e88be840b20240428e8910a6006c3f487e70fd635541be8377127a250c49f88bd111221545a0803f18920b2410288dd854a0a64665485590a2258c6ad8e490fd21f9c3f58d550fba17d42f382cb0a721d140a1870909de040c46e485382421fa43f3827104e6312401e8af69013006c04287e90fce1fac6aa81210fba3454233853510122d044298e891b5a39244af83eb11b224444a084530d6642d41398c4900722bda229c7e90fce17e42f38677086a114c69748538fd61fb410786469013202408187e90fce1fac6aa8d150a6a0484233801b0fba0764165814310a6215448888bd12ca236c3a383eb12bf0e5446bc0850fd21f9c3f58d550bea17bc1be8377054a136c66586d91a6d22fe2268d2e90131f9c3f491691682345400d88bf0fd21f9c3f58d550596021409087dd0bea17bc1be8377054a332c14c8809072a03dc44748bf8fce1fa48b48b410bce0dbc1c181d11822345400d80851c0e36ec6d181b703aa1fa43f387eb1aaa14d4090861b08ce02143ee85f50bde179c16581071a821484384874512be258c4b0893f1216235c2ef83eb097a0e54447c4db1a6d107e4888834847b09cc23580d0810b021430c823d0da61fa43f387eb1aaa1fb43ee83830bde0ddc20f8be31836069c5e088bf16820b2c29c874712be2584418888f171e1902447c1d7003604843f487e707020ddc57b827308d6223a45fc085083e08f445f4c1b810a107c11e87e90fce306c45f8b409837018420f801b010a186436987e90fce) (ReplayFast.packedGroup 6 0x26163f9897ba18e0f1a4b6c487222e0e7a4b4c28b108a04424b0c39112f1254e1c690da92930cf48b24945871a2d0249fc339232920ce1c78832883b1f8420e4935872645e2497c6771855248e5838b0e922300545dd4905802a2b820d2c7e10349236616a914e917b1fac8ab439f87120e7a3a3c7e30e8d1d163f187448e831f8c3a0419983ae06623e4c7df0f911f2e3ef87ca8f8b1f7c3e247c78fbe1f1a067c1db019d0e661c48398873b0e241ce439b87120e6a3a1c7e30e851e763f0879c87870e2c1e143c787160f1a06ac1db01a903460ed80d08d6b1f9435a414383b2050a3cfc7e10f3d1e8e3f087a28f431f843d046b18fca1ac2456c8bd1159226e45e889a90d322f443448af92222362439c91110e5000e4578002914f22bc453484d915e2132420c8af10812076457881c90bb241442e484b920a212a41fc905107d209648288249037241440d48e5927e239247bc96111ed23ce4b088f291ab258446a48fd92f623f247dc98511f5248649a894890b724d442d483d926a20f248ec953125d208e4a98822922725b4491481592da2052486c9691289242e4b489208c03247430045df9226177a484c90d0bbd241e48585de917324242ef48b7920e177a1b2c8b906c9200e45b83648007200c0014d238fda1f9c34f49018fc216ac3b185811201121e1c6848689170e34245480d871e440a0ddc1d5037506f60ea81bc81a7076c06943c987160f220dfc1d5037d114e2e38452810f021c40646b38b7a1aca68bc7eb22b91c9e3f487268707078c1c1407983c201e268ac31f230908f60ed823c964f0e3c5934d138a86460a688c38f22b5343e3f4914c9a130b548a840e983c603a2071c1e301c503860f180e081cf078c07343b7871e0eda072c1e301c906860ef81a083a307740e841cd83ba0732361c7ed0d851b063f686c08d7f1fb435f46bd8fda1af21dac38f07690eee1c783ba894b0e4c25244a38726128a250c3930941341e3f290b487670e3c1d943d187220f421e7c391079d129e1c984a689530e4c254414f83c2053a0a4c1e10291052e0f0814a8f6b1fa43da475d8fd61d723edc7e70fb51d6e3f5875a8eb31fac3ac47578fd61d5a3aac7eb0ea9072e0ee81ca839f07740e747d98fce1f623ebc7e70fad1f563f387d48f671fa43d947b18fd21ec23d7c7e90f5d1eb63f487ac9013078c40441a3871e068a0cbc1e1032d220e4b0888298370a3c451822491770d942ef9105117524563008c1b122922c645883649a0b0d9445e88ba9a070a3c11388a3a292228a680c1c1017d33f622383d299b3016406b8090926703ac0e091b091b7017446d44558c0242e4499444f88aa17942274cd58c96399a46ec65111b9225e4c2889699a7431c43c4ccb854e0a3a65bce7509ce397a656c0ed0571327600a840e985730ac6d5496f8ca21ee44b74c91802625e21e2d0cb0789312614a81e69057241441547f780a61fda61cc7370e2d24c63f689311872188430e8d0498731fb43f58d290c3e341a4aac93512a925c649a897092631fb43f5893097c71fac5f14c2b989239aa5f1cbe31872186c6154c4f87160f24863888c989310d47224c4787160f12621c1ed10ef18048dc8876987b397c2ad8de4986f1fac3f381211a96187461e4c358bde179c2ba80ef0ae130ce3f687e9024235143b28cf09863192c87f4c2d8daa30d2480c55d0f922404488898c9853254c4994c1b92d221dc0f44c118cca32024b7c771218225ba5f1c7ed0fd634246a18621186d2f066968cad0cfa34a25d4c4d30df92e3e274893c911f1fb43f587e9111d247e3f587e7024230b448f861f1a252d063b8913509152bde07581c102612b8e277893c95370a9c876495f89ba24f61c590cc926330c4619861b1851247e3f587e7185a311a46ec7b90d11236e0e080c491af25b449848bf9d3e39fc6078e3a916b247c300488f9a9e31043108d0e91131da43b3803690eb314433d8c4e90d731d43b28c9090ab1a0433f812090a72b8c57680a5158d20de04f80a117a520d630090c9078920a664087ed0fd2345c33d8c7b0cce34623fbc1ab0156000c3fb8828905b1b9c37a860e901b0cac0d347158d0a187438a480988fe0a140734727865e1eca359c46d08991abe23a85910bf9125e3f286b288a7078408e81d0870711f407242058fd20b643778758834f077c0d341a586361e820d1c0150c26334a0cbc11f05a201e20bac5e10bca10aa0b6c53d0b8611bc2fe40858bbe387c0df4081800644c40b240798a82052a01bc081040a00dc02c80990fd21f9c54d8121070617bc1bb80790036035c0088af7034a076c139846b01a62f0441681a3233205b40ba898502a2340c6088d4d10d60cdc2d681bc80f302141be83770fce1fa42fa80790bde136c69b87eb1aaa065c3f387e907060df42fa814f1682021403c85ef09b634dc1028a9b06ee360407a8135178237344bc81a2840b01e40098834810317bc2fc8079084e02020d2c079010a1fa43f385f50bde0df41bb84db1a6e03e444440818fd21f9c1c083771a4e090c64e880d00de46d45e04079806e1fa43f38a9b070617e42f7838106ee01e4102808100b201740d2845301d217e42f7838106ee090c21588b488a7184c203842b076d081604287e90fce0e0c2fa85ef06fa0ddc00a8017034e0a940a782048103)))) (q (q (ReplayFast.packedGroup 6 0x1d7c1ea86190fd61f9c3ee85f90bde179c44a86670f2a1e5c3c88665191e4a94738891f1936320460790ff1d1e10ac72f8571221a12ac030808b1a962efc2ad85550332121c89c852911712256733864d0c360f5430c87eb0fd22a546228ae7125a05cc1db8413112a19d20b9c38106fa05ca747d2711d1d323e733864d0ebe1fac2f785e70ec6199c3c892a51ce2303c72f8571191e43fc610910d233a0ee2622c3d50fd61fa4447861f0c363112466c8cd25114ab614c81eaa557443424452a98bde179c953c48d0ae14a46948828ca54b0e3472f8c3b981e39c261bc38d1cbe39d46078c258e6e39c2560cc251582222461b4c258fda1fac3f48c3b11121d8c67d8cff0c3a309261dc7e918664a9430e8c3b0eca307a952c7eb0fd235243b28cf29a1b0ddc1b782fc9a171fa43f38ce31a1a1d946854cb7996e3912951c3d910691c4e39b8712a54306ac05551cfa39e0e6a94fc2b903e94a7602987fea53712cc2425299a3760e723fcc7f904494a5e01880e8a52b475c45c4caf80ba060403e80bc978332bc3f687eb0fce2f0287bc28b148643da747c5f90bde0e041be8173106537be0268dee9a9b01346a64e8b9d1e1ee474546798cf21802949c2ef00a2306a948d10709114a3e1be836f05714a3648b89130c5121d63f687e710e94a2e86190ce9caf294c4c54cb38aa20b843c34caf90aa1fb43f587e7195e19ec6594e3d9cc639141ec8e3298ab395c71e83d91d1d21d6945887518a94a2e42a87ed0fce320c33e8c86a513014411147bf846224523d1c3d923791ad6139846b063616340eb897f12821e843d186b10d6a1cfc3df8364a50f1a743ed528585a61d6a941c27901ca32440735281800a03940718281008d49fe2f585e30a8e15048c4527d8b1e15d293dc27b0d8149e6130827703e949de1a981cea4eb00fc16d814ea4e7185426683ef24e3005c1dc51f98d5647e4338526f8da215bc07784a6a4db1cdc312526b818a02fc934c27901d1499e1248db09537092410a8a9aa4cb139c1e45263859a0ae26e1c5c9089537066e18dc1070949862a0814ea4bf1e7c8eb88b2a3cb0a9c8f2525d854e07d292dc249054e340a54dca9b03ed496626e92578956129292ac4dd24a715bc07791eea4a30dcc1bc829ea49f0aa41474861872621828d4c3932351059e895885b02cd49360e680c4a4971cdc31452498d921be43c5524789661b8a922c7370dbd490e23b917ca4831464095523f8a8e052a91ec27f0d8148ee09485410a313ab679c83db1d5923d647a8560a47311e402252378352044a91ac79b0b0222ea919c4e7078d48c623883cea2c345843e5522f846e01ca916c48724570f5426e83d0a453201449b5169880e45a2911c50d23560f442379222a44f11b41d952258552438a911c3d123de0fe48fe4097a2420a32049c097000a024a910c6d1094e129427c91fca43f10f48c2521d869a098290dc78d0f060c8c3da521986521ed290bc2d30eb1485621e83f5079d47368e681e8a4270a9c69f521191460a32907c3d9073509d60478275065608fa906c2ed21e1482e26e83c6a4131b441fa83f923fa47bc2538505099217f2903c61307e20eda902c61509960eea901c707121148068f884a6a3ff14f429051fd8aca15ac2fe51fb8f161ed41b387daa3f324b457351f78c2a0eda8fac4cb23e712948f8c007077547be36884a8a3db0f541e75123a2460e6a8f4c20d055e07d28f3c19b03014796148828aa3c711c436051e185221c028efc1f923a1476e46883c6a3b31edc38c51d58cae2d828e8c6ab0c4d472e12a91c9841207ca8e0c18303be06742fe51bf896e121a66bc6c919ad20ae4158892a3731d6432051b5802a01128d0c2a9219946762558488a33700541f983b8a32b0b2c45d518587da0f3a8c1c3f1079d1e263db87878f1218243c35179849e088a85dc24f217545a600a8d10a2cb11b41db515d88560eca8adc3d50785455e8af8112a2a321cc1b2514f886206a4062514da2d62622472c8e5121145261f883d0a26b31c41e351318c26005c68883b70a76165c2fe51138c8618fc16e91058a7e1d62881d119044543961c786130c1d433614a828aa1930dc411f50c187aa12ac1dc50bf846607b285cc3d9078d42d658787caa073035c0224d0f8652343a74fc3e1078d3a161538e7f83f207d2729c7370dc12b8657086009c9b0edc1dd83d509560f1c724d129090d38de0888849225538d63ff88a5051538a60e080bc9c4f07dc0f981c305f30b3c15c42f785ee0be270fc2970515386e23c80e685f30be41c24e0d8b420cbc0d34e0792ba475c3cf4dfd921a22726f8c423077537be06480729bd308cc6da4dd785221c0a6e7c3db078d36ee2388dba9b9b12d47f04dbb850645f26dac1ff03d136c615381f69b5b137421883d29b4707e40f94d9fa22221fa6c4c8251125360612e81f29aef0cb43da4d73852634da6b6c4b7052e35766b684869ab70a9c6a8c1f703ea09240fc8d509aab0f546a9c431079d35463fc822292db12d44b64d4d819243a441180729a8f1ffc6a0c87f112634b269fc2951a6f0a2c699d0fd03d934be1768c1a9a5b07a41118d2783f230ae12481f29777016c00b838f00212d861c786c916c12d0639b86ad922e254438b422f8d5a08bc3384b0f921e2632583c737096e1b82570d111090d) (q (ReplayFast.packedGroup 6 0x5bc1c883d1079e022c29a80870fda1f9c2fc85e7067a07cc0fb802f008602bc06b84510d42195c73c40af86ee0e0411f81210b561fb43f487dd0bf217bc21587bd01ca32546288b2518fa02bc2c0834103b21184008890f024a4a3c4c687090f9100be1bb8381047e04842d585350fda1fa43ee85ef002600bc0d387bd15ba32546288b2516ee076c23482650b020d04165831b11750cf630d862106ee0e0411f84850242022c2d58535010e1fb43f487dd0bf217bc249801308561ef464a8c15164a31f42c081ef03b211844878c6f131a0cf438687c8892712141ea861b02de0e441e883cf0116154404385f90bea179c1c0837706de010c05a845101ca1a6c30784930cda4a0c43082fd0d9a1472242c48503ea00e40198377070208fc0b783910116154430d8535010e17e42f7849302a219b48cc917108561cf43ded1b7046608dc6c8473d824216ac3f687e90fba325456e8b7718fa16040ed8469063601ac73d466d8fd21f9c3c38e7889270ddc1c0823f0fda1fa43f3837d06de0bec3c38e991c162cfc1198c76890b0f540b7819707a105be3f587e902de05dc36690f50c320f542fa85ef090a38f426a8794890b1fac3f3816f02ee1b3439687e9011615443c38377090a49bc8a5448582de1f9c3f581770d9a1cac2488e450bf2179c0bb87e70fd2022c2a8816f0d9a1e0c32b844b0c3618643f685ef07020dbc1f08e6b1ae208bc21590d31b560984497824f195505de0438e7882df42dc30d8121010e0f5430c816f1d323154753864f0f2a1cdc38584ab21fe3a8c8868c0f090e3a020b7d0b70116154430d81210fd21f9c3c382e102ee1b240b7864f1cea1cdc38690ed1c4905de3f4808b0aa21f9c3c18e450cae39d432483e107ba186c39e808b216e14d430c8ae7125a05dc117c3d51c7a247c6b84177824216ac3ee84131cce3564735866d045e19c43e18581063222ea0b9c95b13061f22045c08b1ccd05be36486cd1d261cdc74a408b8c36021c3f687e90c9e05bc54690ff15ce4434496866d1cf218641ea888f082605cc3f687e91a8a38f471983971a620f4426e848d0116397a0b7c64f0c42186c1ea861902de104c33581771c660e2445a888103d237e20b7c0871cf2186c1ea85f90bde05bc21287950956121473892a5181e43fc9558e5e890b12ac3f587e70da61cdc36b8e750d9a1cac26e84931cbe0e3448d848489271fb41be8377091a0a7c661416f810e39e4310861b07aa18643f687eb0fd229bc68e8c2f21fe05cc8868e3d1c660f4426e808b1cbe1b4403d848d0dfa3092045c7eb0fd2121494d84ab225a39c2043c3d50fda1fac3f485f90bde179c3af808b0242399c3268a8f0ec61e44043816f0f7a109468e8571092632ec73844938fda17e42f7842514de2b9c87385e71a3a15c409087eb0fce12ac24992a90e56346c385839f1c751ef63ca87bd1ce24a9487f910d09560e5460788bf09ba121472f48bf82421fb43f587e71a721c2c64b8489117d1ef63af85ef0bce30ec2b847958bf217bc1dc81798766005c215416f8fda1fac2fc85ef0bce350c68f8c350aea10ac5dd8424810f2a3c04581210eca1d7c3f687eb010e343467c4087951e022c09087630ebe17bc2f3837706de021c0a88575060230ca043ce670c320f540458413151e19ac31081770242021c3dd8e750f221fac3f485f50bde38f4738807b0d8e2ea2043ce670c320f540458413151e19ac31081771bca356429a84610f2a1f7445c8087227205ba0bbc7ed076e30840b98c1482df17bc3af85e707aa022c7338121151e1d8c3ca87970c4205bc2b887910c321fac3f48e3d1ce21b2c37e92a907a105be20986190fda2f8c5da81730332106471940879cce2a3c3ca85350fba118445b8e01121e1e4404581210ec61d7c3f685f50bde179c5ca80870ae230cc0b78e75180a1ef438581bb1a72040c28e4087951e399c335808b02421d8c3f685ef072603bc606817702f232340438010981b18842098e67151e1e4404581210ec61d943af83d50c321fb43f587e9183a30cc0b98e750e1633bc24c92a90dfa33ac1cb8e38972b25944c681210ebe17bc2f387090e860d6c162913b0cee2e542b883930d9e45ca5cac7ed06fa0ddc14d8cc2951f022c3af87ed0fd217bc2f3837706de2a3c2b88d4511122e525dfc1d7062e01bc73d4b3d8fda1fa42f7875f0bce15c46a2857f187a054409085ab0fd6353c3ee85f51cea1ef4386870b19b634f428e8103023e049c59e8c0d03b22bd60dd880f0bbd2a3e3f487eb0fda022c6a78a8f07aa223c30c8bbf15ea183c3658c25984a39d257ac6090fd21fb4045875f06ee0dbc57a8b9585fa33ea57ac7e90fda022c547860f0ebe196430c8e6707aa223c5df8a8d0c9a17bc2f3888915ce351449685750cda19bc57a822908260f541e7869b042a314a57ac3d5111e18641c0837d042631fc57a91a9002a38f257ac7e90fd61fb46a781210bf20e045ca80e515ea07bc0368cdb0e1a368263fc01310c12efe3f487ed0ebe0f543f587e700f61b3c3958d0d19f622246a292a91d1e38f248fc015076d05ce0b983b6912b2434573408b8c361d7c1ea86190fd61fa42fc85ef06ee0dbc0458e3d1c6610941e888951a4a0e5c69a92a91a92222417e8cfe912b399c3f586670cca24e463f408b9cce19346ac861b08ce) (ReplayFast.packedGroup 6 0x366230bc5f90bce0e041b7845104c221d219ece67083238cc19e86151ce117d60098cd8890b399c6fc8233006e07e43098e33071207a487d8e670c4a2b9a19ec6d703cb21dc0f5417f806e0e041be82130fda17e42f3836f18fa1ef40098cd908a209844148855194d00de733803702fe19a473586ab19aa37e473186130c2238cc7388389116a22048d2417f9cd6121401b8e670d5633543f687eb0fd217e42f78e630c26191c2128e3307aa29cc8de4037890a07942fa86050fda1fac3f487e71a5600dc39583cb0c8e223c73140378bf2179c3f487ed090a079469584510bea399c73580370c2a1f7201bc7ed0fd20e041bb803702fe01841238df90476325201bc7e90fd61fb46a780370c2e39d4323870b079634f20bfc7e90fda31043f58d4f006e184c0bf83a707e60f2c6988d3d067a1c2c70481ff1b0505fe30980370c0a180c3f487e7111e0f446ce8e8b101a05fc3c14485890a1bec3eec6111cd6399c7318e330712079466a8919185230ac8bd46fb9cd637e42428e330712399c66a87ed0fd6185c73886010c8e231c1ea89310cd60e6a242c5f51cce39ac66a87ed0fd6184c30a86fb1bf2398c73887911cf21f0c73a8737187e2a3c24247c38fce1fa430186050f0a0b843c185510fd61cac396807b09ba0a9c72f91091c2d1bee3098e671cd61aac731417f8c0a180c3f487e70bde179c24d8c350ae605fc3c2433d8fd21fac3f68d4f1d121b6488a8cc4847345ac48341e59cd610c42fa8e670fda1fa46ac8df911ba00dc33d85b5151a31041e783d5151e38cc0f28e630c2239c411c84bf1a6108e67198e6b19aa0cf20f2c7ed0fd217e42f784251a42105420b87eb1a9e0b2466a861903fa185c11c84ab0df60e7466288c303ca19be48e866e84731b4c3f487eb0fda353c54680370fba34c438085310522243c2ef89650e861f0c62182391a092a3e30983f31cc607fc6b848dd9bf210c42fa8e671cd61fb43f588dd0c2618547318e710d560f3c1d383f31ae207fc6168c3e91bb399c73585f90bde109446e867b182123766fc8e331cce39ac66a87ed0fd6237473886170c8e0f54605866b12630e2445a8ae71102439c0f686db073923767358e33071217e42f784250862399c66a87ed0fd6184473188dd0cd630bc68f8621237923767198df90bea39ac66a83890fd61fa45738c4321ce0a4438084ab23da0e722face671cd6335430286030fd21f9c85b85f50f0a0b8446e88551bf208cc88e48dd86ee0e0411f85f90bce112c7338e6b0fda1fa42f788dd190a34ac35586691a3210943098ce091bb0ddc1c0823f0bf2179c2258e671cd617bc46e866b105210941d186131262338246ec377070208fc2fc85e70896399c73587ed0bde320c3558665105210943098e628beb0ddc1c0823f0bf2179c2258e670fd21f9c1b78df91cf208cc2fa8c85190e1d9417e8c728beb399c6fc82331cf20ddc1c0823f1cd61fb42fc85f511ba1e4473886150c22102c7318e3d0d5631e246ec7ed0fd200dc33d8c9488ab115446e4a6fa1fe2516875828a925f398c7388e330fda1fac3f485f90bea17bc6a7888f0e6e102c73a807b1cbe13442598d30923f187c0f4491ba39a0e7245fc0550151222648e867090af06ac029816b10ae044a41ac7b91289201e1c590da8f2b43ec0f6473d905602aa356cbed17be0424585466d8f3622ea19ec4ab2531048685b8e670c9e391419e84310cda39d43f587e907020ddc48b90c712261e547358d230cae39e40908e710f221cdc11f8df904663262090c02f1c8a19b473a8e670c9e42dc48b90c712260cf421886ad0f2a39ac3f687e70d4a048469186571cf2092430088c71232430c3f587e90bde179c37e84ab0e7a00dc3328667073232041108e3307420b844448c0f0ae2342a39ec2491cea391439e880704ba36aa403ce670c9e39143f587e90bf217bc02a83c7044e088c65b87650cd2303c2128d248f2b399c01786ab02430484311873d8e160f1a356ce670fda1f9c304869f122e39ac48986ab0c46048439b87b91ce21b2473c466d867a10c47228e670c9e42dc01787ed0fce17bc2f3837706de19b435686090d9a1b3c34f89171cf20bf42b88e6b1226477c56046ad8fd61f9c905872a8cdb399c32790b718e1124e255839c867b00bc19e43c18e160f0219ece670c9e391485b883482ef385c043c2ef21d900be3f687e70bf2179c0438177005e195c34f822f9c561132017c08707020dbc01785f90bce112c7358bc104c2194c85b83d50c321fb43f585ef1cce38f472286ab0f2a0f8469484ab045e43fc1df842b221a121c69d880d0922397a043c0871cf20f5419e87ed0fce195c35083d109ba348c22382490926399c057c64f1cbe36ac1c68055015d0cf61ea802f1cd6124c72f838d1aa6399c31286ab067918963258e6a8927399c32786d103b6399c01783d51cd612163f687eb0d56354c545833d9232245c614891322f6349c31241db872244f20b7c2a90d5902be3f487e7116a43fc402910d044e32cc245408b871a0e2472f8e3300f630da017c16f0c36048404585ab0a6a188404383d50c321fb43ee85f90bce0e041be8377079e00bc109823f188a07cc60a85810632201c3de8acf00c2076c234826b1172177c48791d7199e26343cf80d10e6e02643e2867708a100be24283d50c36))) (q (ReplayFast.packedGroup 6 0x195c60e4d258d8a48c48be4d238a7e1d52690c2b303ed347e27484869a3b11c435e4d1b88220f4268cc3570b9a073a686c5930f65342e16881f499ff15243954cfb84f202d40724cf986aa3292677c7870f1a1b243da4ceb8b9233961a887d699c31a7c66dc6a719b309ec8be4c8f8b76323a66ad2950f3d33462cf81a6998b166c0d34cc38f221db265fc47b0d8532f612e81f69977165c1824cb78a2e04b2216c46d08a110a621685ed085132ce39687330a7e1d72655c5c90fb1329e40e88c8994b17249434ca385b604a264dc1350055325e2a59274992b16f42e184a89927083c0f94c8f8a7a1aba646c1a70309321e1a78127190b171c0e8444f869e172c227845103a211bc09383d0990712fc1ce4c818796113263ec8f1090d31e602a800296770bf40c04b1383c607740f08b3b154a027c5894c7798ee11c4361844b089e0a142e580bc98ef11c434a827b0d8531ce468892898df11ec35e4c558b8e072a043c655010d314e3e7872a98a31a843538dbb03e531160998c3d854e04b2410c07300522054410417d869217040be81cc98771c8c90b4c258cce309261bc53f0eb530d629d848d0a3930ce32b8cd68bbb17542ed85dd0eca0ce492f4c2f81da143c36784a4917b0b7445e411b8236052a616c2c50dae1d0a612c26d0d6130762e28c1c9843030c06085c7024e0d3c02e81cc983b0d4439487d6982f193c9444c15865a1eca608c54d05be053a607c28501d1303629e854b0259302e2a6814a97fb18d43074be38d1e1b025efd17d0d822f3e3d986571797335c3da4bc18296053c0d184d709b603b428786cf0b1e12a25d7c51707a52ea611b922f1b124a225cac54d0eb92d8e58c8c1701ea2d8a374c6e90652183c32b87b2971b100c3224b778b22165c2534b3f904e457c0558dad02252cf610682b103e900be0179208964b00bc9114add805e44c2567c02f23812b060179220951f00bc8fe42f7805e0bda357c02f0d5d05b6017816c92c300bc8bf4939805e460246cc02f11b117f6017918a870b00bc8bb4305805e17f2181c02f07090a8e181836706090a861518371054124c627383c2925f08cc62446df912a1b7a48ac3811811237665f8b3301ea2e32447c157174d221e6518ca50ec6328243ac6e309122156888894a8fdb367c24447eb99a20e723f4c38921b51f9e215801708491c062dc8343232118961a187ca8bf30a5c53745ef922e244c8e845e789ba35b21becbaf17fa0554672437781de15bc0c1436f968a2f3c0ad8bca83b712342b9417f81ae010a0bbc37d197904860cc823d1016219208cc2cb0a721d1424b8a5312c502be1798226811708cc0f4407b900a089201bc04b0ffd00be01b802f0242398c3f687eb1bf219040fc8e67046607a487d864f216e2b9a017c0370bf217bc2f3807b02ee38cc01783f3002a309c1e883cf0856114406b880d0232010a017c08b00f639ac0578e63006e00bc73386251ae22b9c48591d103fe37e2045c07b1cd6399c0578e630d561fb43f5808b151505de6fc838900f602bc7318037005e399c31287eb0fd205dc738817f0c02231c1cd839d0cd612ac8f08c4282ff05dc73885f90bde0e54212838900f639ac73380af1cc61aac01b802f0c4a1fb43f48d21082a4a643f487eb0fda353c2fc85ef084a348401b84ab0a621bf436586c70d922cf473c4177872a0e2403d8e6b1cce02bc73186ab006e00bc31286d30c022b9c463890b073a474431186d503f224ba057c8871c660e246fc80370fda1fac31f83d50c8207e4733807b0c4a1fa437d86011102231c0f481eb07360e7414886690cd612ac3808d4f0db239c203dce670c9e01ec0f981f9015e398c4438df91c6608cc0bf40af8fda1f9c03d86a10cae39e405781f7054e399c327817680f7399c3278037049209746d5805510aa398c03d81db1cf221d4057ce670fd61fa41c4808b152a38cc3c892a480f709746d5805510aa0924733864f00f639d41b786d11cbe385c057838d09ba13ac45a83d11b7e2014113822305da08dc6f28d99235a25821b7ce631cce1fac3f4837706de39e44478e5f0d9639c470b82fd0e6e1e441778cfe911f39e4733864f071a21d645a8805044e0bbc70b407b84ba36ac02a82491cce193c03d88751cbe385c73c838d05de431243ac0370d9a076a42ace670c9e00dc3f687eb0c8207bc6fc8829846635423eec7370d562a2a3e1c05d1a011bee1c488b4870333d40aa8bb8845f014c95040378fce1fa430186050df61e1473c83811cea08bc01b87ed0d3e111c6d587eb0e5a0a9c733864d0d42092402a8e170f7b0bbc6814381806e1f9c30187ed0d3e08bc2238dab00aa1fa430286fb0f0a39e4733864d0d42092470b82ef044e430c1c0422f8fce180c3f680370d3e17e42f3822e8df7180c01b86fb1c5636aa37dce671a1a193c3f3860305c21fb401b86a104921a7c2fc85e70132015422682270f86430c73a8381870238cc1c489188703399c32787eb07020ddc30986151bf208fc7318e7104661cdc51589188c2f14342544485904e02a21bec66718c10cf68cb809282ff0e2448a40379272399c3128e6b0fda17e42f78df90466185c01b8413084a184c73186ab145247e201bce671bf208cc3128e6b006e07e43f687eb0fd20e041be84851cc6084c35585f502fe32546498a29067a) (q (ReplayFast.packedGroup 6 0x6fc3eb82e50e421c7c06682f303ba078409785f106ea1d7c3d981e303a6077c2fd837f17de2bac67a8ba1167233b466687e10b1a0c6c085852d0b660af419d8dc50f22372c3a4917d19e209cc23588ba819b1d7c2f4836d0fae1c243ec85f106ea1ecc0ee81d303c2154c2ad855906be0f0444787e1019a055c44386ad17da14b427ac90711ee13d2066c7e103ba078409781e303a6077c5a68ab517222e7c08282bd067614b427a8dc511f223bc3cb91c5116222dc066814286bf07740ef876685cb06fc2f883750ebe1ecc0ee81df05ca0d7c3b3c16102b61d9c5af435f8ebe17a41b687d70e121f640f181df15fe0d7c3c9888702ae2ad4235845f17461a445cd4793878214e416585f106ea1d7c3d9888f0fc215642a981e303a6077c2fd837f0ec2243c30c896522fa1d0c3c988bb14b2055c55a8273174529660f181dd158a09cc5f8435f8be20dd43af87b3111e0f042f4836d0fb219dc3eb870914b20d7a57fc1dd03be2fcc0ab8ba4911f07740ef888e94b3078c0ef888702ae0cfc55a8b7d08d61a4c5d1488783c60774562846b08be2fc43488be8878307740ef81e115fe055c585435f86ba0d6c1af85590aa607740e981df0bf60dfc29c8761121e18644b2894122fa1d0c3c886b117e2055c5d142e58ebe17a41b681bf0fb219dc3eb87090be20dd43d981e303ba074c2fd837f03c20f048be8b1505ca2fbc5758cf5167233cc67887e106360b2c29c827308d6221c6678d05035e0bae0c7823c85cb078c0ee81d305ca0bac3b28155180e30245658a5918092c560f181d303be07845d08bb9176e2af45818bb505ca0bac52cc7e1059614e4139846b1a0a221e4b389430e861e4435843c18ebe17a41b681bf0fae1c243ec85f106ea1ecc30c82f3078121ae0aa858d18111d960ee81df03c22c540aa8b028ec31f8c165853904721d121e0c67703c607740e981df03c22fbc5758cf517422ce467987e10b1a0b2c29c874512c625945298d4519e21a4467385b708be243a0dfc5f106ea1d7c3d981e303ba074c0ef85fb06fe078454987df0eca47345f78aeb19ea2e8459c85b90b1a06fc1e0826b04e609bc132886b19e2307c443923d22fa18e431d869519e6338c6738539003e11a404f89091016063c06743c183be2e842f883750ebe1ecc67a858d063607745f785b90686078459c81e315d61f7c0e985fb06fe477c1b28d05131e259c89d870923c233c48be8619078233cc31b8ce308d214dc45d43c183be2e842f883750ebe1ecc67a858d0ec207745f785b903c22ce40f18aeb14b21f7c0e9870b0a7233b4487874708d2117c3c88ce30782339c1e58e4aa3c3074c682894303c22ce40f18aeb0bee0dec2358d451176186429c875b19e5477e0ee8bef0b720d0c0f08b3903c62bac3ef85f706f6074c16382bd05960b0c60f8ccd19e632e48a88cf108d6477c3ad91770e121c8c674913b19da149c58751df8c3218f424b8ce3128214dc48751518bf60dfc48ac63922f906fe2f883750ebe1ecc0ee81df15261d948e68ba119ea0c6c5f785b90686078c57587df0bf60dfc33b86c119e219f4139846b110e078459c81e315d607745f781d306fe0db41308099037e33340f78c1f003a0b1c401c0d31016200a0dfc105057a45440df476583ba077c3b48765122947360ee81df0ec6223e4478bf4a3830dd41bf823ea37b1bc43ae51b789ce46fa8d7c3cf07a60f5426e8d309b9b12dc6e651ad846207a268dd1171a35059e0eb81d502cd44d61c583d9226946762a3814ea323093c3298686a3171f5c61987da824f049c8c0c5c7039945fe29485af0bbd45de16c86f30eb9452e0298002a26313342678304a25b08cc6f2511d80ae000a88dc2b71979445e1e8846f07a5445688d8224a21f469414c860121eb1984371473d8e7a089a869c015076942de2298541023a0da40a54ea78b2210aa751c3e303fe36d43138e99922621e274ad12b107a43ac080815b05193a4e1f983d09d1f001c00291ae9d1717343eb4e898ca618026f8c0171be13a0630486030dfa0b643824e7b87de0ee273cc4c31a2139d63258ae69ce308c488081ed1cd720f443e4e678026434259bc389166d398e2ce87ac9cbf2464614917a9c7b0e348874e3b9b5638f471d4e4587e2184c3214e3d802e0dd41bf804b03be078c11f808c9c77078c0ef83750bf617c41bf8425047e024a3fac7f511d138e611d81e89c67077c0f08b1d1c5703d45b54e258f9e1a7a41ac6511069385e0ee81e101d60adc0944e0983c6077405f4df980aa369a6f2cd3305192cee07783771675331e0ee81e101da331a6dfc7490dfd36ee36787329b5701446cb4da19c02217a6cfc5b9068606f26cec31b0f3d366630887490c89364687390fb073a03dc0f54d8981e60a226c1c20b1a16012267dc47319f535c616a82cd03e935661c487fe83b7163c2dd81da9aa7096417d4d4b80ba070449980eb159306042ca81a6954b0ff41e7424595920414552424184820dcc1224d49808e010429e847d06093516139846b092d22ae30686070dfa1c0c19482d50605148e1658539028622ac069451f8a46178c28f4d4385961d0a69ec389207934ee2a1853b07a134e6399872d09fe1d7269ac5e10bda1142698c487222e0e72695c3510b8a1ca43ed4d2980b2096405e834f03ed349e1e986a30d4a) (ReplayFast.packedGroup 6 0x2bac0ee8bef019a17dc1bd81d306ea17c41bf83651166107c18691d719c6162460f801d01ea33a410287b50eba0e0431b858d034a33c4235866701aa31d403082468b1305743b285db037e03342c4476594b607745f781df06860cec54987211999176e0ef815d174207745f783750be20c4c18d8cb90ece0e022c4c1e11672077c5d081e315d607745f785f703a60d9445991d7061a338c45e820501ea33a2186c41f06f9081636986ed070216343cf41bf83c62bac1378273183e4544678415d819a078c0ee81d303be1d940ae8155061a281456581bf0ba2176c2ea85330a5a14dc29c8c0118062fe460382050b0a2a4c2c487931a0a09bc1398bc70aa630123c9c5f703ba0b1c1618bc717b61bcc45e45898bee0dec0ee898f13021f2438487590da61bb42c445858bee17a41bd836d0e3e0d6e3ad8333a3161d62102c1dd140a077c199833917c21c8454941bf83ba05740aa81e3159628141868765019a0dec0e981df06ea06fc5e3801d04de0b1c1028a9306b630143f2846b0b0a0ccc5f08721180e18743c980d501e620c45ed916b0e8e1b4c152479383ba077c1ba837f00c201a4123836e8b0b0b1c137801d06ca107c185435b83c6077456581d30bf60dfc36086910d5a2ffc0618bd308be20dc19a8d57100508163b282c703c607740aa8acb04de007418681d30bf60dfc3ef83391a0a0d940c7898f083e03542e9846b0f96301433b86c0837f07740ae815503c62b2c5028765019a074c0ef83750be206fc2c2835b057a0b2c1618be1180e2f6c8a88c0508d61c8454982050e121c8c60185b10f922634487886b0ecf1bbc3da420583ba077c0aa8a050e422a4c0f18acb08d60c342fb837b03a608143ad921710d630243c386190da63a943cf897d12fe294c48787c11a891c862fb85e906f60db4390875b2316485a2c2c2e90b091ab62fd837f0d261b022c2c15d02aa06fc0f181dd159603340e981df06ea17ec2f8837f0b0a09941398bd3180a2f8c36085530cee1a543498bf917fe2a4c67784690b6a1ecc3e5886b161d16263cf8c088b0b05740aa81dd0b122f6c3b281e31596074c0df830d06ca107c1be8bf90aa63014682898106ea17c42c287b50df203d4600458982ba03cc3b2458582ba055406681dd03be0dd41bf886b181206942acc667047e0dba2a9c5fb06fe18ec8be437d803e11a4185c18f01a906fe0ee87e50fc630148a88c0682bb1d940ef83750be206fc5dc87b502ba1bbc3768b8701ee2eca0aec5f106ea077c0df8bb90f6a07745ac815d066e1d942fd837f176e0b2c29c837d22fa2ed42a98559061647045ba455983be078c55e846b04e614e416587e30da617a40e9836d1a0a22c41b289671286225c20f8d430e121f6c33b86b10c9e077c4f488b50c9e17a41b687090fb619dc0ef81e3157a09cc0ee8b59100a15645c18223194a08dc5d8809f0479156604e82508aa7077c0f18abd06fe17ec0df8bb90eca2edc165853906fa45f45da82730fc617c41ba87b50da607745ac8337019a074c54985b905c634144c789670f961d1c3558e6486fb077c5db87e30be20dd43d987b50da607745ac833703c62af44f581d30bf60dfc30c8c330e8e1b044b38bb504e63414185823f16e90b962f4836d0eea33748c541bf83ba077c5ac833703c62af43b285fb0f1e0c3c0df8bb7059614e4172878706fa18642a9826b04ca09cc5ba8b83176a1a4c91e45538a720b2c3f081df06f6074c1ba8d0512ce1d1c36986d7053e2e1a1bec78f059614e417287870fc2077c0f18abd0bd2074c2fd837f06da45f45da827308d634141b28967083e0df43a291370e1219dc3ed437d9302077c1bf85fb22fa2ed406681dd0be2186c5d585530f3a1e8436a85891766437c1be455383be0dfc2fd917d176a186c5d5898103c62af423585390fc227a40ee8b59019a074c332865b06fa154c3cf85df0daa1b5c0d888b5047a2104880455383be17ec2f8858521be2eca172c7e103be078c55e81dd16b203342f481d30bf60dfc1b68e9705ca1f5c54985b90aa618648be8bb504e61aac8b0455383ba077c5ac85b90fc2078c55e81d30aa62ed4139846b1a0a22ec4b387990e8d154e0ee81df16b216e43f081e3157a074c2fd837f0d8219dc3e58989131a263c8b58d050e8e09943cc8b83121e1a5422f8bb085cb1f840ef81e3157a03340ee81d30bf61c2417286190e8a256c4b389831a0a09ac132827316ea2e0c5da923d0d2619dc3e38a9285cb1c240668e970fc2077c0f18abd03a617ec1bf917d1d1a2ed4139861d0cce34145b38b7512ce1d0c61686d31a122e1a0dfc30f0fc21e3c0ee81df16b20cdc0f18abd0eca03342fb837b03a617ec1bf81bf0f0e2a4c74b82e522fa1d6c3ae8e8d176a1c2436986ab04e61f1c4c3898f23ae34143cf82c30b0a2e1c3798bb285cb033474b81df03c62af40ee82e5176a1994333837d16ea0d7c6c2801f003a2eac31e8b6686bf078c2fd85f103c20d7c31e8407184601021afc1e306ea0dfc0f08a5100850b960ef81e3157a07848a8863716ce0aae024801d1b0906fe3c785f70bd20dec1b681bf0fb61f5c3ac86570d921e2a0dfc30f0fc207740ef8b59066e078c55e8765019a074c2fd837f03c21c24390871f172604bc08282bd1ba21f3c3608bb504e60bb445891d3055503362f4836d0ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x5740d78aff03ba077c0af89fb019a0dd42f8837f0b4e155c2d48bed17d208145f882eb06861a5c29183810f663a5c2ac888e87031f3c1c0452383ba0f2c5f2861b1cc10e062fb85e906ea17c428c85210da203b43c581bf094d0d0e2f4836d061b1f6c2f485fb0896142c72d42eb82be07740ae85a917d2081452c85a717da0f040d78aff0a720b2c0f18ac503be2d342f485fb06da18640d887db0e121d144b2830d17ca0f2c6e141b18c32057c0ee815d078206bc57f85390596077c5a6858313f603340d9888f06360bac36986d703622f5a102c5fb06fe1a4436041af85ca07740af89fb02ba077c1a18205035e169c2d58bed0b0a2a4a172c1dd02be27ec06681df06ea17ec2f8837f0fca1f7c3f08d5f17e22a4c5fa917d05ca1ed2102c1dd02be077c5a6815d078217dc299853717d62f941af838122ee08121c0c2ab14b207741a181e3158a186431e8bc5003a0b1c06a88311106080a1afc1dd03c62b140ef8b4d0bf617c4030806b177a2f9a155c5fb06fe0aaa1a1c1dd03c62b142fd837f08d611a45f88be5055718dc8be41af82ba07740ef815f169a160c0e9890f12fe05740ee81df02be2d342c183c1019a06bc36981b1040b03cc5eb41b186f60dd415241af83ba077c5a683750be236745fa87b50dda03d45f5415f82ba0f040ef83750be2055c0d787b502be2bfc37686ef173a03dc5c2415f8be20dd40d787b3036233bc30187b50da6077c0ae8157040a2e8c0ee8a930fbe16b41e085fb059614e41a18e610c362e5c15581df02ba055c1028ba30b5a07740d88a930fbe078c55a846b0be20dd40d787b319de0f0429c864913ba057c06681d3121e263445a8589100a19f411343438e6a078c0ef8ab5174611ac0e985fb0be2186431f874712ca243c155c57f0afa2e6486f8b9c835f0aac0f181df02ba055c55a8205174611ac13981dd03622a4c3ef81af0b5a0f0406681d3111e1e1c2c08e971d3a199c33286ab16da2e64746834315fe0b2c29c88bb121e1e6c1adc9650e8d0d0e0f181df156a0d7c6c2801f003a2e5c31e8b648557078c0ef815d02ae2ad41028ba308d609cc0ee81b115261f7c0d785ad078203342fb837b03a60dd42f886770f96262c4c68a53092e186418a87b3111e1604487853915fe0aac3ae431586ea17c432b8cee85571b4c4c391d7131a074c0ef85810f3e243c18a8533170a1bcc5ce420583ba077c0d88a930fbe06bc0f1815d02ae2ad44ef85ad078203342fd837f03c21b048be86770c3206cc3e5888f0f0e26244c6898f0b023a5c8b5820515fe454431b82ab16c908160f181df156a074c16585390e8e243c3cd845f1a0a2e6c132869516f906c60d781e303be05740ab8ab513be16b406685f706f607740e985fb06fe06c45d186c122fa1ab4348868b03662df45cd80c3040a223c132809d08be36bc6dc87e10f9e30cc6db87591b662bfc39c873b0cd906c60d781df02ba055c4ef83c1019a17dc2f4837b03ba0db40f081b106860e0457f87210b0a2e4409781051ba21f3c1ad43818cee078c0ef8157156a2df404e846b04e61f942d683c103a614e41c0890f113209421c0c1df06ea17c42c08ba70a461eca1a1c15d02ae077c0d785e906da0d0a0d8c1af02ba055c2f481df06da06c41a1c7db0fb21c241a18aff070216045d385238eea08121c0c15d078214e416581e303be055c55a846b04e61f940d785ad03a60dd42f8837f1176243c4b287430da61ed411f8b78868717a41b687db03c6077c0ab8ab508d609cc3f289df0b5a0f041bd81dd03a60dd42f8837f03c21c842c28b91025e2e7c08282bd1b8a14b46e486ab1b821d243da8dcb246a223a0d8c1e303be055c55a846b0fca277c2d683c103a619dc34c869d1736027c10281b115fe1c842c28b91173e04142968084836314e40d8420583be277c1ba85f10b0215f45d38b9d037f20b43da41b183c6077c55a846b04e61f942fb81d30bf6243c45b85df1282238c66784970876034c30c861b077a006c2078b96835f078c0ef815d02ae2ad44ef83c103ba0d741a181af035a0cfc19d8a9316fa2e44356872117462bfc2358523003a07bc5b2415d83ba077c0ae8bef036233c40df8343067e2a4c3568ca0837f077c0ae8ba103ba2fbc52d85fb06fe06c467886c122fa06cc1c0831b0b1a19dc0f08b39037e33cc29c82cb040a078c57580cd03a6176c54985b90f9626344c7890f1a0a117c1328ce70d2a32822edc5fb06fe1b040f18aeb03ba2fbc0e986ad0d22328467382650b6e117c45d45898b721892175ce070e8d06ce1ba85f1179d06c60f0815d167206fc6798539059608140ef8ba103c62bac0ee8bef03a60dd41bf827308d606cc0d88317047e31d20d9c1e11672078c57581dd17de06bc0d6833f0676148c6508ccd003a07bc60f41b1836211ac1398193117506c613981b303620d9420f82ea837f08140ae8a5b03c22ce40ef8ba103c62bac0ee8bef019a17dc1bd81d306ea17c42ed81bf058e0af41618c1f199a32e48a8872119e22a4c23585b90b121ed43ac88bd07021c24671858d0a6e1c022c4c1e11672077c5d081dd17de074c36986f30dde33a41c085870a663352102c15d14b607745f780cd03be0dd42fd85f106fe1f943ef87e11abe33c454983810eea2f2c8be41bf82ba1d942ed81bf03c22ce40ef8ba103c6) (ReplayFast.packedGroup 6 0xadc0fb430b8a6a186c3a243098b261ec2175c267092d0b9633f849685870de41b9829a857b16fc3ec42ab85961d12132d10110721fba102c155170d06fe14a8801090d06ce3b990e483631b3c28584a8835f14e48ca41638f721c620afc6110e9218fa0aec6110e921902068c8d70d0901260ee81df030a01246f040cd859614e48cf407580b23822024c5f706f6078c0ee81d303be0dd42f881e1019a0574068816102b62be4554804916b61f94139846b02be06c433b807515260c5419c87b30f962d7c4c3898b1306160418791d714a622dc3cf84970a721b4c30c875d16b901d60d8867702be077c0ae80d102c2078c0ee815b155201245ad846b0fca27540e983750be206cc03a8d451282243c2c0857d16be2d543d987b50eea20b203ac15d01a205840ad81b30362057c0ef81e303ba2aa40248b5b08d61f940b180cd0bee0dec0e983750be2186403a87090f9e1ecc74b8b5f0b020c3c33388b9120e0dbc8eb916b0f3e1b4c3ae8b5d0c3a30b45a18d09169101d630c81b303be07744ea85f70bd20dec1ba85f106da1f5c3ad865716ba186c5a7820500ea16042be8b5f037e2d5203ac1b30cee077c0f181dd155211ac13987e513aa078457c89d303a60dd42f889091016294c06a86b121d2208c03a8b5f0f6a069441681af169101d6612866500e908160ef81e303ba2aa423587e513a617dc0e983750bf617c400d84110ffe2d843da8b5f0b020c3c30088b90cb6475c3d041b182be077c0ae80d102c2078c0ee815b155201245ad846b04e61f940f08af9019a0dd42fd85f103621ed45af8581061e0814549878706723a5c3328b5104ca14cc29b8b5521be2d3a132c1dd03c2077c57c85f703a622dc45d8983057a0b2c3e48b4b16ba1c2490b420583be0574068816103ba056c2f883750f6a2d7c187858102be078c554804916b611ac3f280cd03a60dfc0d988b923ae15643d041b383be07744ea81e115f214b429c8b570b0a2d720d8c15f03be0574068816103c607740ad8aa900922d6c23582730fca27540f08af9019a074c36981b116be1604187879f12fe243c299852d0a722d545ab8b5d0de616145a48a93058617720d8c15f03be0574068816103c607740ad8aa900922d6c23582730fca27540f08af903a60dd42f887b30d9206c437786f90dee2d745aa860f059614e42be8775121e2a4c19c82e306c906c62f8837502be077c0ae80d102c2078c0ee815b155201245ad82730fca078457c80cd03a617ec1bf836d16920c2416181b115260ce41b28d05083e263c3e5867d168e098404c823d00c210ac1218b5100da0dba0d8c1df03ba2d242f883750f6627540f08af90eea20b40d7c0f716a9057e0ae80d102c2077c0ee815b0bd20db42d385ab0aae16a45ab8a9316a60c340ef815d01a2056c0b081dd13aa0dd42f8815f061e0c245af8b490f6a069637b86e882bf03440ae816102b607740ef85ab152616a45a9869d168e0cd434b867703c22be44ea85a716ae16145ae82cb03c62aa40248b5b08d609cc4e98163019a074c89b861b169e0f2c1c08e5521960f0a024c15d01a2056c0b081dd03be17ec1bf86c1009216ac2d48a930d222d4a024c15d01a205840ad81a502be07740ef89d50bf60dfc360917d03662d7c18785810fc218640f18aa903c22be406685f706f6074c487890712fe23543cf86d3035e2d3c00f83eb072a06c45ae91510eb201246c287cf0f0d06c636981dd03be17dc2f886d509b62d520d7c6d303ba077c4ea85fb06fe1b048be81b316be0dec1ba82ab16ba1b5c1528b48834b07740f081df15f214dc29c8b4f05562d720afc0d103ba05740b0815b03be27542fd837f0d8245f40d98b5f061e1f8433b81e31552078457c80cd03a6174c22f846916a62d3c102869505562a4c5a38b5d06720994165916081a3057406681e303ba074c0ef83750bf617c41bf83c102be27ec5a68ac505ca06bc57f82cb01a2174c235845f17e22fa436082050d2a2f7c33b8a9317a2223c1a0826506364582068c15d078206bc57f853905ca07740ef815f169a160c0f18ac5019a074c2fd837f01a22a4c2d5890f0bbe263466781a50d8219dc3e5835d06fa0c2c5f2801d0aa62f120d2c15d078206bc57f853903a607740ef815f169a160c17280d1152616ac487894112fe26340ac81e3158a27e406683750be22fc43ff81b1034a19dc18a87cb0f8a1ecc1ac87370f3e223a0d8c6791a8906960ee81e302be2b140ae83c103be2d340d78aff0a720b942c181d301a22a4c2d58bf1121e05644fc80cd06ea17c40d287b321ba33ba0d2c1dd03be2a4c44787870d6a1aac74e40d182ba0f040d78aff0a720b2c17281dd03be057c5a681590b0627e406685e903a60dd42fd85f106fe0db4175890f12ca25fc06886c10fb62fc438487430da61ed444781a50cb6436a068c2e502ba0f040d78aff0a7207740ef815f169a160c0e982eb0bbe333c48789650596078c56289fb0bf60dfc1a18be9036245f4356861903662f443a3888f04ca028436a837d01a22fac1af8be4836307740af834317d219dc172815d078206bc57f853903be2d342c181d305d6177c66788b711c6078c56285f70bf629640d8837d06162f9400d840f077a10da1a1c15d03ba077c0af8b4d02b227e434e87ff03ee2294153828f1c250c2e667830a85d7)) (q (ReplayFast.packedGroup 6 0x398621a824f03561c9a72fc29303d53956302874b0e5539261498b7c9a8308cc6a04e3d8526015411990d49c4b015486d4e1b871632e2658c057196138261c5929c9c0f193c9064159820205643ff48978c9e225a6fec64f04662e7a6e8d0610c2241726e5cfb705da404a6e4c2ed052644b26e3c64f0ca6417a6e2c2931061370625b910e9b730a4c5674db7852642fa167c1f7059e07ca6d9c28119dd36be8ab889e9b3f10c45fc4d9d820603c26c2c2ed0449357e0fa925b03e5355e2a891089a870ac40fb4d3d8c063382684c13301fd33d63278653206933ce259829510a933c6863923299df07cc674c1f7059e084a673c64f122d06fe25981be99c7180448c8ae7118e247487d891f07352ec65d886709847308c43c4cdb8552371a666c2b703e932e63278293112d246e259891a99430a6425b8ca090eb39ac07f4795852e03fa330c4891c7a21d447386610f2932d61198d729963000c74a8ca791e21222652c1ff21b1328e09a8299096e07fc650c0ff1cd64ab25f2cedd1f064204823908303fe0f846008815103621e446089291b6a2f941cd4c7587b6320a629cfd918770f6c5f4c4b517d130d62a081488beb035c00385f4985b31c45fc45f582fe0df61be804484eb035c003800b04ea17d2612c5e10bda112a5eccbd90081308e40a8c009773002c60548c397724ab2444c8891185307e1198c1780ae435c8d24c0f826a2c6a605c0d717e2170405f4c09a1ae37a2603c64f21b50f0635582331d4500ae25a81ff026a0f8c1e08ca700552fc60058bf0923f247c3384c058c22300e30187cf19b6196a600c3e117ff07fc64d4bf989d20f22443c057110d1e4e003800b05321e4a3fac4e90fea347a5fac6710cfe088a5f8c0d721c202fc5f7c35303991fee3fd8d1e97d712d41ec8be9873a47ac5f14be787b243ec873890b03d2483c5f2c6690c4d2f8e27483c697c3193c5efd11d11692f6e02b86b097b3051c0a5854b00892f5e29d84d297ab0234048859f232d2f4e2de927c97a313741e94b39954a083c0f981f50aae2ce25e7d22d07392f2e28683d0978f023470d8094978b0f8c0ff87ea9783077c0f1808c977f14ec26d4bb9903621fa5dbc47908492ed63c8876e976707b433a8bb1923a21ea5d5c3d915c30e2494c489795ce43ec85f488f8c0a2b8242ac88f10aa225a5d4d107090d2e9e88e8ba58ca622d25d1d1a1174335ec61c4b9f80ae0bb46584b9d85da44b25cdc36b06f2082494f4b9998e2373a5cbc3550e592e561a2830285f307dc17c81f297272d9437b4b75868a2dd25c8c36706e60dc415c8b85842607d25c1c60517052d2639b816e840b2e141028b4902b62f6a102c16104092e165c28cb902ae2f5a5c6c321232d2e1e44082491b4607aa5c1c4f91a7612925bec2ed05192de61578ca303e92dd61a381f696db0a2c5b3c10901fd2d962f685f309b52d7e3e7878296bb082c0fa4b29996a2f540838b2896b31ff41464b2d96b22f640828b2c96b70b440a54b5982160424584432b811e0cac0484b4b894a2d2c2544b2b82922caa5abc35303a12d36325860096730f2c59c8b4c96ab09e40734b4f85320a4c7a14b4d8796191c23886950d812d2e2c784da968f13e41fc83d0928b07ac4a2887c96870d543ec4b3984f6191a4b3cd9f101e259a59bc5930f592c564648b0b9102229c3354aff852a19aa575cdfd0dc52b863e7872c959f21fc452866b959e07aa0dfc295090e06fc47390fb21ce07b4335839e959f07e492e828a959739fc0f548bda1ce22f41cf4ac5841e011a55ec2dd0eb928163298a04956b13e41e84a9387b60e724a1c94307a1296e273876094b3192c7aa4a5187f214041e84a058c9e3d7a4fdc8cb078d27ae099802a93bf193c7aa49d5873a47ac1e349818c0e06e24bec58f0609252639a8588928713743b0493fa1f6227487948f987fa0f42462d15f0221136628b83d089af13642f584d6917b0a6487d890d234a19ac92348b3852a42fa44cc2950cbf223c32f8897873e23244628881124243d40f6465f8cc6197c0f68837906e1b8a447c38921fe22d459b892111021b8c33581ec910f1ac445a486b89d244d242ac6630cbe07b49238837924221f2418c2ef2259200e02b82ed10031ff487947c58dc213743d8c2a70e6a1cba3cfc69d0e651e76178855b22111e6e42a86e08f2f19543278f608f2704048d2818d045202523b3c64f1aa106be0ec81ae8ecb192c72f4761871a2b8239ec38922451cee3ef8948819b07640664739868a0ae2393c0550e791c860288ba8834b069490c47018a8e2f022f7c64b0bdd1be62c58bbe8def016c56746f38b5624fa377c1d90ec11ba622d917e8d6b0144917435988da0d621a1c6cb06850b9613382e48d630e2c00146ad8cae454a33cc613171905fe009817e8cdb18548fa42ab8a720aaa32dc6571c4918de2018e788c2f03b430b411b85a2046a312c5bb1869177611b8c168bb71b3489f45898d9a314a093c34f024d16161ab8e8a8af30e2c69e45778a9222f22acc2df1729155e29f8c3a8aa711fc607452385be302a20fc5a10e4d0f0e91984e71c910f061f1839c8703004402180eb06fb0b6c0a5436f88e603921afc3910c1d0d7618e82a486b317b42f9846f076e0ed430a84d48687132c252800707710c562bc85e10aed0c3e27783c6861b) (q (ReplayFast.packedGroup 6 0xe247d74d299ec20a3a1c0c381008909d600580d704ea34a405e8f2921c143be2888f7d88860f4a703d0ef1efa456470384b5235e111c84b91818ca608e28bbcfc51a8e44a484b51599c0e3d527bed0ef096a3df222ac65108a944a63298a9aa1df381c86bc15920d5381e3278e06a16308cc696502f80a23be2703ce0702b208e480a502997b63f52444c889073d3df61c48f7c923f439c1cd892d21f6247a7e8c0d7011d3ebe0018f7696732ce447c4db385de0a3a610ccfd088e097465e8d811f4e36cc6104fa799fa111c12e8cbd1b02308401e83ce90b7216c0b54b3f84922cfa7d1c2ef20e52db64b6839f119221044538b6c87f713fc1fd83d082df1cdc275816e9c0f0e240ac84b51c0e3f944a191af1ff6111c7998f7d98f23dde47888c9179d381e25a8e069ed7231c8888bce9c0f0a4c1198db71ae621fc41f911101fe04242434dc19c861be24a1c64b047312d41c4823907aa250a6a3c00b19fa097465e8447024e031254dd0bd05da361454d90ce886f239421b4c1f869246025edc23317b5305e1c48fc70c9e08cc57390fb03d207e46c08f2f17b70e2402a8d46917b0d44655485587f21cf627f83d08d8b3ec430a8fd082cf185484c415982ce056480f42c1896e12220acc15902ce3f520acc2c102b2059c0fecf7501da406a0acc1fd0c2a0b040b386c50716056481146c582ce13b67ba80eb1f411386169875c882f0d240e642c187160b040fe8615183e059c81142c183fa18540b382c0882b3e8c077902885d33e9c077902e85830e2c8118dc107b907f60b381fd20220b040b38f7501da406c259829910a90b8e7bb80eb1f450b060b38f75204603b4075861120363e8480e84b507b20e745ed88c883fb1b140b381fd071608cc1608c1707b90b0625990d7117a239a0fec1670716385470890230c9e08cc308901d07b2381c02b911d0ffe1fbc86a873d11a6224c5f382c1082e10541e3822503fa13b427082e905c622ea6e0cfb7222237021eec3dd20353d8e81186112039381e0b383dd2036408c3088beb20391b160b3901087bb03bc7d0416787ba3fe41ee86c502ce0e2c70391de82cf059c30a83dd1ff9300e7ed80ed1ed51b161ee8ff907ba059c30a8f7d1ec51ae632d8c030d721b127bec38b1c0e3ff27b1cf6307ba12ea7b1c3dd02ce18542748ffd0c9e12dc3b0416787ba059c7ec4e1b81de03ac7be43dd9ec6386c1ee838b1f0e03ac4018fc49ec73d8c30a8e1b21313d8e70d8167209539e645a8a6f11024542735c64f2251374673c88b497733ebc0768f6291bf235446f43df9ba2185430990b087bb386c1c583dd07be200c5f244b1a10a03bc7e343df87ba0a4c70d8167071642b40778fc500ae0bb43ff887f114a07ac742828887bb0f747db91111b710f76081848101e2054427482931c36059c1c59177177236e4468883f22222fe41e38e6b1a3e122c2d483df07ba12c445b88fb0ac60bbc32a90eea25308cc4514e6f82a2040c8ac48a385da361445190f2977338c430a8e6e8e871d0c8488613209d1d0e30886152091059e0b38bb91ff1188e0768f6e82cf193c8eb8167177212ee7b780eb1f2d08e625a929882cf0e2c8e9805705da44ac875912923a60bb41c58057225643ac927911d12562324469810302a203c43278b9f0c0a47b41ec920f073a0f1c20b84150cd212ac25d84dd09da189c31184a10fc60b242a8874302ce08e28f6cbb9226d474e8e98bb923bd478684080ef1f85477e7fa80ef1f2d475e02b8806a3a7193c8e6c4e9233f12d43b0518b89661d825dcd18b1772467c7c380ed2105467e32782331b6e21ec8618d85225b44b407780ed1ec944b67e080eb1f0539ae0eb81d901f5361602b8d849773040c149838b0c0a2ee4735815100ae0bb488e880301e21ffc89588d3119245dc452885b07b20a241e3839d09ba042c255816b0aa21282735cbb923162f967e280ef21052ee61c582932246462c32782331b6e2e7c86a887910fe01548638815118e2ee4735912c9773040c1ca86050c320f64600920f078e311c1ce841309ba10c42558be501de128477c8f2f17723ada5f2cbe51e323d4413a90e0a25b4024077912c973f0e2c5cf519583da0864146518b896a386c149918b07163e1c0758cb11f89462e3fd8d1f11ce23c487d88a703da085c1464f9187b22f8a7b3cf9101de03b47b34f71a00603b47b8517fa2d60aaa865c38b21962f8a8bbd08d0c2242623d1c38b0f4545863e78784a2af209443f51519d0a397a89fc8d117c544de7fe86111fed44b68408611210d40267e486111f853e4e30a8f929fbb3f7430a9008a2530a5c1464fcf846e3a9274ac1ab1d293e467c880eb1f9d448e028823121a942b682a861521593ca62e581cc9e2343ec72f4f0d9e223c3430a8f289e2318443098f10912f0a6444b51079ed618547b946618f9e1e320acc2991b8212dc330883f02b137064a5887f1b8143d614c9036a1bf08c48d250dd853239c2671c2310832338a86bc4b31a3d0996027829904c942fe11d91a48ff70e2c3fd506197c644a468f505f9072227213fc27f22f94176176903584623792809d0fd05193ede25b8d1e9ec305ac42e88a49ebf22941464b7d852e2df2752c64f04493a761c58e9780aa1ffa74ac4ef02253a3648586289d17192c86d4e799102397a735c4bf0cbd) (ReplayFast.packedGroup 6 0x4bb45b3cae70ec229bc41c8b668aab221c2aa84ed05de19542aa88870df6229c146829309752ea67ca80eb1ed91db69418f808aab12d42aa84e90eda2ea22aad2f91752155425a84e90edb19243b04555a5b215547f246f9856a09640fb45559752192425a888705262db4177828d2522229444e88a10aaa20fc46390fb195203fc080839d03da1db437c4ba99752195425a92f909d21d8297cd2d920292ea625a8ba909d219543b04ba9896a221c96c82ef25f24bec5d49070a5f70bbc32a92d904ca003c1c48bf721e23fba97cc4b525b20a4c5b6828d2522229444e8555107e231c87d80ff02020e7472181ed0df304e423086f88edb1f7c3f0876ca5ef015411352f587aa2f8a979c64525df0a0c3604887a5de0e2444392c58c9e4b12978c4e7090d4bbe97792d920323fcc1498b9d20f92ed636387490df925c63268bb48edf43ac4b8876f05192f860fc81f08edf2f843b7497780ae25da977c0570caa1fa2976c65520e54b6624092d8a5d71e943c352e98ca6195485152e78502039a972c5c50fa922f6363874911794b66258901f25a34b649684f1185263c42971c4bf1ca538ce7198c609e23015c1768f10a5c3205464d52df9f1a03ac7e552dd86ae1f6a8c3c00f230d46be32891aea5b743ac32990fea5b3496c2588ff89eef12cc8e98f76a243448470f512580a2449296bcf8701d63f1296ac13502214b4e2b98048a5a312c484149438d8e250a967c2931cf12116422828aa59b0a4c14588a7245d2cae081801b026a2caa965c0511e354b260298f50a58f1954845416b835605aa962c65521394b063288fcca563093c1134bcf89662f3a04bc297097e0e741778096825f03ac09752878caa3e3a5efcf8f0ca23e225d8cbb103d121d643a81ea8963193c5ef84b0815f015c0574cb9856e03c2258c4b1090232e41ee523d8cae4a1a258d23d0962406a4a1c74925621bfc2cc84d2896348f496084b10c964b0c4a152c1a582250c91e8265001e0a4c11988311ae6422c15486ad21114b0e14983891cf14b062768cb992860e2465c525b8526496a95fc05303564a6c89552bd8c9e08cc02b8d2ea5770fe43a8863ea5730a54418485b80a606ac42d912aa56b1d240af86450506478a94ac4471b02308494a863b079d375e39a8dd6a537212408951afa1fe25540b14ba989d62ea492751878cae461a4a1c94325360e247fd91af088e4ad479952b78d8e4ac295acc79245d4ace407898ea35f12d48d752b18e921c0a957c00f204a1ab481052ab826a0a4407f52a987aa326a952c7490e55250e4a1929aa5430fd4360529b8c9e4a6a94ec49d0c1d1ff63fe924ea5372f7c8ef48bd8e5e1cac45e83d2a5330d2c3ed5295888e09746938cbca51f1c1437e928985b230da097c12f061a497c5d785cb24ed2f863c78be0a50f1b443074be185221c125acc5170a1603c2132c15916b22f84132928381d63ee2132c15904ca2d647c04be182b22f845ac901497c32d640ac8be120d549d614b8fee9ec324347294be19b9205647f28b5997c22d6413284ec97c3015c7b08be0a4bf2ebc09780bb06192f865f0925e9ec312d47b05271912608cc8bc525f96b209947ba4f799ef203ac7d24be181da406c5accb5905262f8492dd22f114e0a3444081ed043208e2896c69d19552d665ac826509753dc61c48e8897c32d64132912c855f0abc5ae4b5997c20bb45ac922f114e0a341498ff896b309945f08f7105260bb402b838916b12f7e1c48bde8d0f10c43434be187122f8291ec64f0471338e1c48ce2825f0adc28b812f09b148d6170828e825f07d464b812ea45f12d47bb5177a2ee41d2858c0f50219381e327906a89270e243fe4265892642c407782651c0e05641c491df1fca3f547998d4722523fea916c653212d124e24990b0917f092445f522183560bb49164d898ca61fa2040d12b10921ffc452889305da089c040824903ee0a9c6c4810c892701541328e07071218149108c790ffe43a446488a510b2477c7ea81ab05da493c0b58fff0aa2142c1e884a107aa124a916c24f0ca61c9a910c26502b23f923f8c7f107d145ee00386bf18de0a141038044a16309947038ff49d53192c8bd4c178c9e42c259fc233044509d66aa91d084cb09d459f8c1700ae12fc1c48265097e0a641c480070ffe000c3f7912510fe232441c8413255a0e7407f879303f20f540998135008e3aa28e9c881114e2bfa8bbc0ef1f7540a625f8f63826a03fa48fc2331a7d09d659f901f182e015c7b1917720522cfc60b81510712040c79d8d470466193c60490211d861aac13a891f23a509d6209841904ea3c1a8bbcb3f02b24052814cb3f203e2cfc32790289ec72cfc7b150d787c6326a59fcc1702a2435c59f9221245a0e248bb522d80ae488e17689df05263c461468d5f113a07e478852219b92305a906ce9923a1482e1828a8f099212825ffc3e317fd482606b8bd4967f0e2402981ab0fde1fcc87d8e5f03f207d40f982a7167d2f6e3278bdaa3fb142c1e950d7982e372486b428980a61fbc89590fb21d60a4c72f81f905da49741444db98ffe36e28fcc445087e0c128fac51123db11141e951d790fe397a8e9c88b176242c260bd1d71f420e241498fc523a6305a8ebce07071203bc1ee82932106193c73c51d38c9639e28acc2a71ae53ebe2e380be9ec3)))) (q (q (ReplayFast.packedGroup 6 0x2dcc626806916fd2dce04e80a117f525e65b58afb01ee2dca0b4c16910b243a201bce1312f200dc6638e409677017459d49799c760e2c01b80ed03ba078409482a712f139b63248a6e9c2f47040494d5792f6227a6a5c293128926161c589849717365c73690df1bed2cc61d784a692f31ffc452828b052637da4b6c8ed0ffe15444529235009100de01b83bd25a603ac4b68e1725a500de998803692db17dc2f481dd03c2490201bce41006e396c0ee81e1025204ac15384dd1716352c7178e5b03ba0784094812b09ba0a9c5988391096a4b3424388f1114e0a3c1708049000a17a42f8857312f237fc4b684191b2d2cc61538d5716624cf61ba836d05f5355e0ee81df1aad352e0ee81df25a62eec6a58d578302060c1708d569a9718542fd85f1000a10ac1dd4b8b83c2077409584dd02520a9c9a080371cb617dc2f4837b06ea17ec2f884ab09a62e2c2438615052223c4453828f05c201249698bbb1a964cd43648b610ef6195c37f845123061d6a5c5c1dd03c204a409582a709ba35725a9c3f11a2100de969933d006d2cc602485511c7623b201bc0eb1cb60e340ee81df03c204a409582a709ba0a2c45291110916154401b818295b32e2c07a8b3095a30e247174aaf83c6077456c8b53155e01bc56180a515a12abe0f181dd03be2abc0528aa896a707740ef806d013e01ac5a24ad9957201ac5a94ab983c6077c56c806f15714d0e0058b80a68307740f0812f0a2e04aa99fd33700ba2e02594cb291c264cf614b8e6c9a9b369c6b78d4d1b2d39f627484ef1cf94cee09a8d6ea673390421a8e6897034cdc59d933496a707740ef8b81013a2d4a99bc5e906ea17c41b68300a66b17a41ba85f106da0bf42b88048a667078c0ee8447017d4b4e2f483750be20db49694b3b83ba077c1ba836d16750c06180857500914cc62f483750be20db407592d2a2f3194c8bc4b63853207fc5b1532f871a396a969c2fb25a5362e1c58e4096bf1b345af485b9b26362c6c682ed10b54cb63278222a65717a40f181dd0bf602f405f825d08954ca617d80488d071ee4341532785b601e2992c54702914c8e3098644a643170c28e4c7387c218a463983c6a63f20e47b15319a632052a493c921124d4c760fa827703ed4c6e103825303e54c662a0854709494c5e2a38b5aa16714f48595315850203a2593c46f02da0f2c205840f0c2a005459353138a76166418253118cae478a987c05b0ae94c361a7812d0395458e2da87df04e619ec8b1530b8e5e1f5a8fbc4d323ee1352984c57f260f22e447e856288770efc21d4e578cf6125c72b87caa60b120c2b04cad894612843678cac810711e4041859f08554c0e2d087b4a46311fc9185301822e004297fc327034d4bf6264920a99bf0b4466f52fb80a21fca5cac2cd1729484617692111b094b8e1c687fea5bf193c11352d984b63482892c4192249337e2a08cde96532cb459452af8b1e16fc182416b80a605aa949cf972002156c7fa529188e21a5493d52838b2215d2923c5eb0ae148de28f851d0a7a0f3a794c0bd1e52030244dc89b131d48c614280e4a4171b2c25351cd8516227c863830ea21f0d3413d8302a1c715243aa45018a02053c09450d18b121ab42ed82d30c261d72865c6cb099612925afc65716bd42ee2c7848d17ad40e62c7853b0b760c127c9cf9307713e6e18e829a9f270eec64784a699770ee41db853b197539be1fa92310c7d1a163db86849cc3137491b495d8e8e158c47e895c9c3702246684dc18da2482a39dc5b10e7536fe3298e609b5f0e2c3ff48ed871a23b21e2c38b07891c863278720995f001c6574cd78caa4a4a5dcce1b177132c67c98f9a89cb184427249778caa25da5dac611176902be32a80ae85cb117417243438c2a0d0a408c015102119b6365866c98fb004c81c4beb9296443a5f0c65321752e9e1c890d096db0aa46d74b6785063492121c27d065a090a4bfd0eb21c51fa61fe86448edb0aa469746fb87b6432a358c6111671155610781f489cb1b1c6df406589ca0194276806509ca1ac42aa84b525be139c243876d11e11556132800f0aaa454c03284e50c921bec3b6c88125ae36dc25d46b1a5b21394032876c89cb12d44bf805709ca155413287e90ca64abc35884e718f925fe96c84e52029259e329823118851fd614b92e289cb139402b87a1a28a1fa2272c293096a0e246584319a1f60a9c5f081e8858b0e245d34065896a139418c82c50aaa192468f88e9218e3e4480e911111e2335c0328fd4858b0c642748e6f0f4212d45f58be90fea347c3fd83d711d2239c478910d22be254487d88a725223ffc1548d6d05891e8600782650aaa1394324915289cb473418c42c585521c6438b828b02260b1405189670e8d0c6696c901525b23f942728293063221fc452919489cb139496c8fe489cb12d41c4829316cd0c6625a829316da39bc96c883f118e444407f8101073a121c09c846109ca04246e08d7280cb252c4408841096a39bc2aa875f0712469414c910f248e040418c858d0f4225fc433819900ca000a66bc00f19ae408a6d7cdaf249d35ee38286fd05221cd414588879af61c5a2aac8870aaa4a0c97ccf8f01d63f32941c555204e4a0c25a87fb1a3e443447390fb25221554800529187120a4c87f821b03d94a0e96c85551fe60e2496c84b50526) (q (ReplayFast.packedGroup 6 0x8fc18087ff10fe01242658b8a847f0c0402484ab02ee08fc720430180ae2b4211fc075189a39f40bb8d8b225644342438e5a809308fc99e804885f71b44250423f80ea17dc01b85e902ee14842f8822d071e46242b9823f0c2a05647258e0f1bb637d47358e50847f08b42fd85f108561fda0bbc075045a00dc2fb85e906ea0db40bb801705f6012418083f1229214743128499047e4392180c1e1045a078c408837b06fe084c1b6803700ea4a7a11fc22d0bf617c4301915c82ef0dd41b6932906da00dc03a837b0572078411681e310220dfc5c2822d006e45243128b52827b4524116413b8c9e48b203ac23f02ee04ec1bf85fb045a01d4309917d0bee0dec30a875d0bd2078c2f881e1027a0054020857505ff180c3e7888f03de1a8211fc1770bd217c42b9417782760dd42f8822d00ea18543da836d00922d7c17f413d827608b403a86150bee0e3c2f485f1027a43442ba413d827608b403a837b06fe0dd42f886150f6a1814301836d05f604f40bb91611c1505de11680750c2a184c24683010c06181409d837b06fe17ec8be83750be21ed42fb875d053a0db417d823f027a05dc8b08ea082ef0a5462685f703be078456c88dd165605dc6bc430186f60dfc1098375053a077c0f08d691be638645b18e22827b17a42f8875f0ae904ee03a87090bd20dd42f8836d02761d7c180413b845a04f409d801503c208b40f1881106f60dd430a829d071e077c021801100820f541d191c1074e012c0fc8093083a37cc70e8e231b260a6411d8e32883b08b43098615083a397c43f88a31b5e391a451c87910fe244c6d78e4f23a2392a20ec37f0bf645f41bd81df06ea0db46ff8dd31bf6380c7028d8f0d560a5c0c78b8882770dfc2fd822d0c2645f41ba85f10c2a1ed41bd829d189a0784109813b083a228c6ff8dfb1c06359c3558297026a2cba451c37f0bf645f462681dd03be078414a88a312463a0c6f38d75026a2c245998b2f15fa26e4333815321a9248e14a81dd03be07fc6b28d791afa192c3558a4317ba2e240aa90f8914731340ee81e1163225140828bc2883b0dec1bf82130bf645f462681e11ad237cc70c8e1d1c4207fc3558c0e827b0dfc2fd822d0c2645f41ba85f10c2a1ed42fb837b0eba0a740f181e10016001c39d81f500820a9c09d88a31ad237cc70c8e1d1c4207fc3558c1918821b5c61f413b86fe17ec116861322fa0dd42f886150f6a17dc1bd875d189a077c0f08e051d223a6c7438d7f0d5607fc58d8b69188230fc09d813d0839228e1bf85fb22fa0dec1ba829d114637fc6fd8e030c961aac14b90f691470a5469f894504522f0445181ff1b3608ec74148a39ac208ec6bc473b82b2001c11686130c2a0dec0f1837f03c207e410988110086393c7288df51c1e391c72583d523a2474c49543a9800e2cc203ace3b045a0e3c96986cf0c1e31342f481dd0bf607848e093370d5a01d41d480171782327c02c81f308a207e48fe8d8b0fe620546d38d6f2676248c01243a9845a0e3c99b86ad25a61b3c1ba836d05f601242fd8ea70fee228c002873b0a160f4486583a88e7717ec1ba836d05f6012475391c10aa217a41bf8d8b08964cac1308ae90e75228e116838f25a60dd41b682fb00921b3c30793370bf63a9c3bf8e3b0c9217dc1bd83b7077648140ed916f0eba15dc1f88d8b03e6092487490c3114636342ee8dea914743a486290c305da088c6c98df3047638723fbc007092a0eea03ac22d25a647041ba836d05f601242fd801500ea002c24a8bc11d4e0eea03ac5e9045a0e3c99b86ad0bf607840f1881108960054021804125a61b3c307837506da0bec02481dd002201d4753805f0776481406181db0aee07bc5a5407583c208b400a81e3008207e42f485fb1022112c02193370be2228c64f8075074207dc49a82a709ba369c6c58e3b189a4ce495f87f7049e37b2568c0511b1908b62fd85f1084a08b2563caa3153a01ac561c06f15412a760f181df03c22a8c57d806d153908b61168e2e9147078c0ef8e168d6b07e48d6422d91461ad411684191cc91ad60308daa845b2b441168c4d0d6a47045518aa9020e04146f0838903ba077c02e83771cb625b47094aa995522b0a551c1df03c22a8c58046b59b4e47041c490e921861fbc40f8e65046e4cb435a809d15852a8e0f181e1163e01a45514aa983c607740ef8aa916a201a45634aa983c607740ef806f00da2aa2568c8a32382077c732818f083208dc5b74ac383c607740ef8bcd168a01ac5614abb835627e24b9c1e303be2bb463d80691759228e0f181df2382024c6cb485b89d223b239dc03710b6361a11ac231114508b699a837506da0bf402485e903ba077c2f89343266e060459d930f1b2e384c8e08e7715a2369c32a82ef189a012471d85510bd2074c2fd87ff112622944b98225044e36cc927828d0ee208b411a8249049e1cec4298abb1ce6142c2264c9f83c6077c8e080930bf617c41bf836d0cae09842128059002e2f02626c0371b792fee8e08bc095b3077c0f088dd0daa2b625f6c0f513712dfe8e0917096971b3439743a98bee001c25283a916951bae375875c8fef1fdc6e98dd50ffe475a5b9c29512892bbe25a8d3095d3214c6d34adb919e255461c4abb83c6077464f8bed013a2ba2557cabb15b601bc577485383c607740ef8aaf10a6) (ReplayFast.packedGroup 6 0x66406588bb059207bc6094b1b88c222e489c819900c201ac58cc0e515a52c5e07980f918ba21b4700913903320184074803b21a6316c23083970a5e376445b40f381e62c7407a8c6081e703e40798b20954f2a8c55346eb8c661baa042c1d508be027c0424b13829e08b416885c3026102162db80849623180c6b5434986920742586c5cd03992c267478122960b165c581c47504592c062cb8d13074211d4116850517ad0b7e2a682df0eb12bf638887c8887716bc21d4afb83b214e448743338e3e14fc2e28332953b11ac54e4af995f23fac11b8efe95f308cc1188f1495e712ac1ea801510652bc630a83b295db041c0a14333866630da574c6ab0c964744338891d12492b9690a8b47045a14147be4adf898608b256ec6032225182e30581b895b307fc9068de895af11bc2074ad5871631c49194ad188e64c52566ccdb249d2b1e7c58f6f052a3dd22dcc47508550b9e17385b905da0bbc0dd92b30f912b163f2827111612b0e21e822c919b08c44664ac1a61a073a55fc4191e012a9e5538ef2957337347ed84bf200d2ade149902295670a4c14c903295630a4c87a4aafa5b60a32553c061046e2a9a556c2ed1f592aae1198f00955319dc3e54aa79f322a8e11882331df52a862d4845926112a7e170878a951f14942f981d901e603d46328c5918c2316c63385a702b615143f285df120e31a443491c522d62354165861b03320c2c0308a8f028613bc1f44a9d84e6034a547c01b01d203cc62d801f15a525f62de83d292e70f4c88b85bd045925b62de858f098617a411682ad22c904f609581310a8e04f24b0c1c1025524ae0ac860e86eb46ac30b850d06ea29442de878d222e159c11640d18d56034448b4923a1320a547fc48dd840e082c0f148d98b420cbc8cb48ab9d6e3b8475f8ee51cd63b0a454c3a70d860f42330c6cd0cae1982451c46d07fe0eda429c5c3076e11b4378478d894a2f4c254473b8d96132c01b436d8c260edc210836c87330f641cc46f78aa2128a01bc0370949196e237847b0cb500de01b8f928de300dc65d46c3806e4c4a357c037221d1a6e01b8b268c4b00dc95745fb806e40e22fbc037172917c601b8dc08bd300dc8fc441d806e44c21c2c03711550dfe01b8d4886f700dc647402f806e00ba1bac03716490db601b8adc860b00dc5604303806e2a3a17bc03705ed0c0601b86ae82db00dc0b642ad806e258214fc0372345091601b88d8847f00dc1c2422d806e0c120f1c0370605078601b858f060a4abc2de87330e560f3416986312379077e01b83d30b7a445c2528b8312f9077615b81f50e5e18cc16e86f10a8a1d7208bc555158a045c98b41d3a3b21e320e2c05d038a49aa0dbc013115106d60e08af702ef04ac09ec2d1029d01261f98bca806f012411681df03c604f401b410583da455c6f740378be200dc2fd842a80eb0e3c30a8bf6806f01d46d38d9702ee01d462680370bee17a40f181d303be17ec8e0844d1552091442981b7036a4ce404f867703ba04140f085210e1208fc56b8aad15aa11642c587230e522b7c15687e30a722c3c3e6423f8e1207845548c4d03ba04140f181d303be08fc55b8ae5062e07bc3918729159a2bc457982c704d21f8c8c6423f8e120dec0f181d303be0dd40378ab303de1c8c3948aab157e0ab414d82c704d21f8c3e68ab1131e0c4468241e1989a2aa40ee810703c6077c55741779b2e078411681e3102235bc11691c102ee07840f18811189a032499d81dd83c607845518ac3153905de0f0822d03c6204403a8d871ac631340f181e1238204d45634075809207740ef805d00ea060c0778e5b009201740f181dd03be01d40c180bd01de4cbc0c282e1013238ec62685fb06fe1ffc709829f114a1374147932b04ba042c08481770d8608fa14fc1dd03be012402e80750306078c05e80ef265e001c71d822d000623c412e8e13090e25b425582a707761cec0fa424583be25cc55c806d00d62dc203ac55100ea0ef4024805d265505de02480ef000e08b42fb85f107e247dc5a940759c7605dc03a8e40827b005c5bf4075845a31340f181e110224cec26e83d107aa04f40f0822d03c6204403a89910fe620540138d6e80eb012402e91c100b6365c0f0822d03c620442fd85f100ea07840358069136a353209ec4dd0bd217ec1228bd108a204f4180869b045a0e3c62680370bee0dec0ee837506da07845c08b61053e434415c8b288603078411681e310220dfc6774245a666012459d932f0ffe4cbc7448e68847f07740f08b1703c607740f08a9f03be2be40248151045a470458283d100d20c5c09085870b162c441d08b0c82ef091402481dd03be05dc11f805d1b560ddc1804177848a05dc720430f8a16494a0bbc1e1045a078c4088df92382012418080ef0ade313499d8176860323b472d4245a67e39048e081e1045a078c4088049266a03bc62685e90be2369c99d8177048a365c00b930f178109160f0822d03c620446b78c4d2676032455082311bed05de02485f70bd2078c0ee81df0bf6078437b8b03154e2c8c0348d9680eb10ac54e4049845a012400b823f1b4e01d473981771b16378402987f322be452c46985e90bf6113403a85f7006e14847208c4d03c607740f08e9509de0c3c1228b1307aa007c0218d6e847f08b400b805917f501260bb8d8b045a))) (q (ReplayFast.packedGroup 6 0x1f7c19c87690f92117c2b084df0bbd061e194832d065e21bc5b5408582a22bca018c32f065a0ca45b5886f06520cb4042832f16d600c4079414382aa056c5e485c118c900c6196832906e600c4074803d18260e0c01d822d010a2c741b88143030e136c1d081a318ba1d7463487e30a7212042d2832f065a0ca45b581d7064631641b987ad22fa1d7c2b58c6718ca118c0ad88f486b723ec2b0418786520b1c01d822d0b4a0cbc1968b6b03ae0dcc36986ed099631a421787e30a7231740c386190e8e2594487845908c6317c63384490d81061e20584450a0a0f4a0a1c2c7007608b42d2832d06520dcc26981870742068c36986ed18ba45f46348c670fc6187429c846315f60d6a018c03b045a0ca41968a21010a2c741978b6b00c2119400d8031007a035c60982c701ea31840a181b700b603bc8ee809482870cb41948307065e2dac07a8c61064631641b38af30332217c4318e0111f6213c4368bc90b8e072463181030a5a050a436c5a5065a0c8c1948c59066e06ec0838b1f18c5119601d8329065a0214197832306e20c1c1b980e708ca016404c822d16d62884008880d00fe103458b8c5d0b8e16ec2828b01040a134c43691390ba9119601d822d00b20ca4196832f16d6001c04a846501e52c5e8f6840c9603169462c85c70b762f241028aed866e06f2232cb0123da344a042c3710a96021201dc32f065a0ca45b5832318b20dc418385eb0b3a16642c98c5d18ca056c2ea8865101603cc0a78c97003600ec6098ad300d6119413780d48bab066403580f315a6021601d814e805b032c1968329009a021462f832318b20cdc1978b6b02aa075c183886d10e644e44c68199164e175462d886f045a16742cc8c5d18c201ac0168ad290df150c2a580f28bab0c1c065832d06460ca462c832f16d60554436913903320184407804d0fc6075c29a85df08c231742ce842a81970cb4194804d010a317c1918c59066e0cbc5b581550fc6075c510830706e615ec2ea85870b16160c6308c5d18ca16f42fd822d18c6151c2a18b1d18b6041c16581bb10de380442788b115da006c00f802315a6304c07480e700fe01dc05a801118961254133857118ce1dec3bc92430c5e183a026c32d06460ca462c8337065e2dac0aa83670bca17cc026858b0b063174632830108f211dc2368c5b15a6319c62f861b013e06f44388a531a8a19dc33d8c6d0eee1f62026c457065a0c8c1948c59065e2dac0aa87e303ae0dc43c784f7009a380445b85350a5614e462d8c63163a11d403c8b1718b9013622b85ed18b20cdc0aa87e303ae06f40269139117214d42958c5b18c605b423e8c5f013e2b4a026cc59066e05540de81bb08ae13dc25587e3143e0c1c0cc804d10ce1ffc58e894b035e14e409b8afb01962594569847f08fa319c62d861b0dc61d1a27bc7e303ae318429885df101e219c079408589ee021258fc32d06460ca462c832f16d605542fd86c318ca171458ccc6d0ac71da42b144f786520cb427b8c63065e2dac2c38b290a763182042c329065a13dc631832318b20cdc1978b6b02aa1f8c0eb837116323184079853100f2219c081802d010a2b4a58cc329065a13dc631832318b20cdc1978b6b02aa1f8c1b883070b3217ec29d86c318ca17146368b190a722c7403c81030a122c8a58cc32d06460ca462c8769066e0cbc5b58155060e0dcc58c8b250f9513de19683230652316419b832f16d605543f181d706e20c1c1b9852b166221b4700880f227213dc0cc86e9116e018462d845f08ba11645698c6718ba03a458f859d177913de1b9837106520cb41978b6b064631640aa8337166221bc47b852b06ce161c2c18c6118ca2ca42f185470a862c7462d8107077e13dc384870b18da1ddc3eb4b29865a0ca41978b6b0b0631942bd8b2904592cc629587e303ae06f40dd8099013e040c0838ad3163a039c01c801b0076304c62d862108b60efc1f487071212161c91f8c609633075c4c3898d227221cc4878199037a117c030809916312ca619683230652316419b832f16d605542dd85bf18c631b43858b290f9a263443981bb0206042c0838c5716b62c72594c32d06520dcc5924b278b4a17242de85c318da319463187690e161f22592c6770cf61b046334b23837621b489c8e010fc6075c0cc84d3164622dc29a853918b62c741d0814f18ba00ec0358ad29647116c22c8c5b07423172590c6ed0eb12c5e081832d06460ca462c8337037621b489c880f1c0217cc22b85ed065e2dac0eb83070b1606640358ad308fe11f42398c6718b6317c3f286e9116e318c29a853718d22c7437682df0a1e1352579c15502b62f2463288bb8b82073a016c30710da44e40cc8061101e3804196832901f2288425580f306e20dcc45d814b029e00ec0168c5b0a5e2c842ef87e518ce11fc9188123162e1674579842e96430cb4194837308ae11842338c5d18ce2c7e2ce924322d210ba45dc5f30a9a152c2a080e918d2316c63180390fc6304c37482c918be22c467d82631895219e62c833702aa07541b8830706e606ec0de81030132052c0a3852300f217cc292854b18d2318c62d87e30216315c45d8ad3007203946098061059218840cc886310ce21a48b583650dd21d141318c5f0e121c2c6258cf918d922ee3f18c59066e05540ea8307013a11a462588b92272) (q (ReplayFast.packedGroup 6 0x15342a08c6918c6098c63683390b621c2c8c942f585ea1864196832918ca0d6c22cc677065a0ca40188c5b01a6319c233802d04de0cbc5b5832318b20dc41838373045a16742cc8c5d18c20e5c29780b318da1a7462582eb128222bc1f580f30036053a1adc32d06460ca462c832f16d631940ad803118b6034c6338467005a09bc0eb85eb0a4a0d8c63084590a9a150431f8c630c22120c2d387ad116e1d7c1ad445981e62daa1b1c32d065200c462d80d318ce119c016832f16d60c8c18383730d860d8a17ac6770c320cb4194803118b6034c6338467005a09bc1978b6b06463164183837306ce317c17a8c65030e1664361822d06c7318c2a38a8f16390bd62c9822d0b26098c34f86030cae18fc3a887ac84c7164c3bb87d702be1eb20c3cc610a5e119c0eb815b0b52243c2ef894110d2341c6a2819918262b4c079806100724c52069c02d04de0cb4194803118b60cbc5b581d7064628841b8837306ce034c6348535030e31b41b186770d161a4c3488c4b18be116c131917d0c320bd4631838318ca16a427b8bc901e610ee08e80788707164c3bb87d719ba1eb217ac45b077e16bc48388b711aa238c1f4843b003602640508458857f0bbc8224263865a0ca40188c5b030e31b4016836301a631a413783730b321b0c1168c630a8e2c74165917d0b320cbc196832916d6075c1918c5914420c1c34586930d2220b46258c5f0f5a0cd437487731a0a183c131862f1825061e196832901a631a4016832318b20dcc19c82f5045a45f436086190cee061c361854718c62c742d8870b22764534155418786e60cb4194838318ba1b0433b917d0c3200b417a822d030e0c8c62c83390062316c0698c690a6a09bc1978b6b03ae28841b8836708ca318c2a785b10e16464c89d845b08d2262462f8ad322d61d1415f82c918ae304c01c8ad101ce0ae402c807f260111961968329065e0cdc5b5445990122b4a1c1c02d05ea08b41968329065e2dac22c85b10705116619683290062316c230802d05ea08b41918c590672034c634853504de0cbc5b581d7116e260c1b1867722761c2c1c1cc630d860cde2a080f2816711840eb815b0ed22a842d58b1b18be177c04c8869101e2bb40cc8bc900d602cc56942f5865a0c8c1948c59067200c462d80d318d214d4016826f065e2dac0eb83730b3a164c62e86c118ca118433b87690b5642d20c3c32d065200c462d80d318d214d4016832f16d6075c1918c590e12061c116859d0b32164c19b41878f6e034c0168329030e0d8c17a8611256e1b1c361872a86c70dcc36042f58c3217ac384832d06460ca462c83390f6e31a433b87ad0ebe45bc3e38541131245fc58e40d386e645f41b98143005a0cb41948a2101a631b41b1860f0d8219dc346865718be0e0c17a87ab0ea208b21c1c5b5065a0c8c1948c5906720cbc5b587090e921f3459b898718ca23f40ad856286c70cb41948a21005a034c636803118b60cbc5b581d70646316437282f50e121d3438e822d18c616742cc85930a520cde62e8c6118ca118437942f5865a0ca41978b6b06e21d6416f81bb8a8a03ca069c37302860d9c0dd80d284df0ca41968a2106e60d9c3f287df0fc6319c6368c6901a6050c0c381bb8e9a1f5c3b987750c1d061e1b9917c828718ac8be40d386e20d9c11687a90f561f643eb875d0d161c6c315860e805b0cb4194803118b60cbc5b5832318b20c1c1b98143005a31740c380d30fbe31b42e685bf030a378a0c3c5e30bc20cb419483710a5e14d4294853718c231a46318b1d0dda2c843ae85150a0e451c0d184d081a711840a185a503ae2c6c2ef8099101e2bb45e485c10b9a31946368769261100b6194832d064631641978b6b0286178c2d285e10062316c0eb830706e6104c0168ad301a62f2419b8187131e06ec13785df08b6119c62f8c67053e16f46368c650d821da4554426f86520cb41918c59065e2dac0a185e30bc2316c3ef8c6d053e16fc2e28c5f030a318c1df83cd1bb906ee2f185a5065a0c8c1948c5906e214bc29a852918c231a46318b210b7617143848c6518da1da43e44187860e0dcc434880f03322bb4030809901c9034e0a185a503ae17042e685cb0b8e31946368c5f18c61da43ef833908b61ba4294890f115a21a44c682f503322bf4028828b00e6207c44e402d86520cb41918c59065e2dac0a185a50062316c0eb837108d2061c0168b1d0a6e034c5e485c10b9a319463687690fbe4c1a069c5e30b4a178419b80d3013e317c14f85c318da318c3ef810715e9034e0de88711c02202c45b836301a500b6197832d06522dac1918c590062316c1b8818708d216940eb837307062f2443381bb10e200b44058c69153a034c633826f122a304a1c1c5e30b4a17042e685c7023631946368c6318ae1da43ef83390a522c3c57e41bb88d2178c2d285e103ae027c4338c5f1c020a7c2e18c6d18c61f7c29488b6830f178c01dc01b003e053c58e4031860e0ca4196832318b20cbc5b5803b00622b4c0c3822d028606ec0cc806b18ba01840ba41bb98b22dac11681430b4a217c4c18e0111f60e0c22c8bc9066e027c0dd8c5f02da0a7c2de8c6318da31943b487c909d6158222cc5a50b82173458c8c648707217c47d8e01130621a462c8b6b028616940eb8b0118c62bb45e485c10b9a172c6328c6d18be) (ReplayFast.packedGroup 6 0x2c72026c32d065231741918c59065e2dac0188c6502b6160c3f2802d08ae075c18380cb18d201345e480b115a601ac066819922da318a058c36706520cb41918c59065e2dac01684570bca17cc3f2803118ca02c4636815b0b0617b40eb8a2108fa11cc62d8c5f0a6a186c48788b71542250447d875f05ca157c3ec8c4b09021a6441684d4819b1f940eb806b0332048489c8099117242dc29c8b1c81970cb419480b118da00c401685f314420dc41b386ed16420ccc3ae871b0be617b426a84db0952184c1ff8007076d02c61968323065231641978b6b006231940ad8583005a17cc2f6837106721da42d580b118d21bb459087090f92261c47e80b38ac2120426a40b18b560cb4191832918b21da419c832f16d6160c3f2802d08ae075c1b8804d179202c44c6890f15f614ac58e843b18c502c63e487cb0e161c3433d867d18c6315c62f8c4b0176321a018c02d0be617b4197832d06522dac1918c59016631a4018875f0f4e1ddc6368339016231742c580cd18c6123426a40b188ae11e423a846d15a6316c62f82730c3616d472b4031805a17b43d6832d065200b4065846d18be11d462d8479016631a43f285f30bca17b4191832f06e20c1c1b983670dce1bd42b88575092a132c246842918c6034c9879171002616bc0c0814f163a00c40588c6c81970cb419480b3005a17942f6832f16d631742c580cb0dce1bd495380d3865a0ca463487e5005a17cc2f2845706463164510830706ce318c0668c6d0fb24c2c3eb8bf70d2e1a6462f8c4b0b5e0cd4133804d035e2f2408d8b1c819b14ac3f2802d08ae17b4197832d06522dac0eb832318b20ce438585b109be464c30d867b18b611bc62f40cb805a17b43d640b38fca00b42f686ed0f5a0dc401685f316421c24376875d08ae17b4197832d06522dac0eb832318b228843af87770ef61de48a98c6d21ca18c419c84d118b612042468c630a5216c43e48989131a23dc48784f10b160efc62e846d18bd00b6194832d065e2dac1918c5914420dc41b9802d0af6173c2eb85870b06318463280b318da0ce40658c690a8a1bb41168b210eba16f4384861918be0334633867b2276262c529849704e22cdc609877b0c66454a066c1430d821ab459b40cb865a0c8c1948c59016631b419c832f16d600b42c18c650b0e31842fd8c630b1631742ec85cf0af60c1c1b9836701961c2c5e485c1045a150c2a38b1d0162319c92180d30c321d7c0b982aa81630b2c62d8c630e16316419c861b061603344ad827304ce260c5698c4b227602c48e340d3966e107421240b3865a0ca41978b6b005a160c632858b18ba161c6308a2106e60d9c2df86250eee150c2a285470fb2316c6348b1d0062319c921868b070500c61b3832d06520cbc5b5858318ca16fc3bb87d90fae1c2433b858718c2175c510861b0232099c6258699105a2cda016c32f065a0ca45b5832318b20dc418383670062316c016826f01a6319c0dd80b318da098c11687a90b321eac2c987d90eba319433b8c690c3611640c38c5e84c70cb419480b318da00c462d80d318ce119c016832f16d60c8c183837306ce17ac131853f0a9a318c58e8a8f0eee1f5c3a587ac84c70cb4194826318c214940598c6d0062316c0698c6708ce00b4137832f16d6075c1b38c690c360bd448788b712ca250447d846518c60cdc3ec87d70cee1c2424b83610e890cde197832d06522dac1918c590ebe1ddc632815b26090bd61968329016631b4016836705ea19dc3ec87db0eee31942d385a918c6153c62f42f5865a0ca401880d318ce098c0598c6d005a0cbc5b58337065a0ca462d8c690c3614942f5846706ce169c2d785b318ca317c5e487770b0a1f64384869d18960bac49d916b09061d02131c32d065202cc636803118b6034c6338467005a0d9c361854506c6151c6318c690eee2c7430d87d90fae19dc38481190dde099c2d78c4b0d3a317a059c32d0652034c633802d0062316c059822d04c61514634861b06b5098e01680b3045a0cb4194803118b6034c633832f16d6098c634861b09ed098e2a680f283770bd41968329005a0cbc5b5826318d210bc63680b3045a15340dd40b3805a09bc19683290062316c1978b6b0646316418383730b3a16642c98c5d18c2319429780b2885f0d9c3ec87db0f521d34116426385ea186419683290062316c0698c6708ce00b4137832f16d6075c1918c59060e0d9c29a84f718da098c3ec87db18ca1ea43b987750e12056c11690e50ac610bc030819910c644e48b588b90556169c58e854118c5158e62c8c6502b60d9c3ec875f0fb614d40eb8c5d1542317c42a8dc28a9f13fc22544f7865a0ca40188c5b0a6a00b4137832f16d60c8c62c830706e613dc116859d0b2631740598c6489ef0cb4194835b0646316419c803118b614d40698c6708ce00b4137832f16d6075c2f584df066f0cdc63144df8b621c2c487898d12ca1f243a0875f09071b4c3d6435b865a0ca40188c5b01a6319c233802d0b321b0c1168c630a8e16c438586ef16390bd630c832d065200c462d80d318ce119c016826f06ce0bd42c9822d06b62c74131848318da3184361854518c631a42d8870b0ddd120e194832d006200b413780d305ea164c116835b163a0cbc715435b8a4a19dc196832918b6319c233832f16d6075c1918c5906ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ec00b84210de1146e2f285f30a351b0690791eb21711a6688086e3108225321b6c01706d918ae1ec8c828bef438c3aa84c30771177e1418cee8baf001c15b853686eb0e345734251975e145c3678465185e03b4128861712da0dd22eac38d18591746265920a8b9f0e2c30042c3863a2dd498e82c28b6f12a425385b58a0a131c11645b3912a394a0b4c04f02d10b0e6b881e2812b0b0c21c408d8016001c0468bb7012916c630186090e0516ae1f6822c8b170ee40af84770839158e1c68c308ac3184c1e883cf1146156630983828a9f0f4499083ce86eb34ec68d80ed06e90ea630a84cb0d960ecc1d483b8828b03b427e81450259153658489330a8f0c840d34537825a3044397453388862b0a298c597045902d623980b48a5b1fcc8af810e8a07204c42144f7909a2562278c2591a41137e12d8c5106a207da26dc2a92399134e0948503029d1346368839322790a7614e82b8892f015c81744838be6459a056c20f015911fe2e0927684af06a426e813081b301640e080eb01b2078c17b91e681b3016412b80d90179119600384598a16114e254843b894a0d961e991170b7a163c69d822c83a307440c5431184d20c441b24439863a17da0ecc5af0a5a076422d83bf085f22dc47784f2881716f4236822c87d715243ac43e98c8a4a843204397871a1fca1c1c5c30de10d8e309801511f245a46138aa50a76165c2e188a304590d861f8850b07a10d6e3a486c7256e166437f411b962a320a08bc28b20be3d8a056c1f3071e101c00a91690346045c0228479002202b403b811a8693015495843398316060c1908cd0816b02d45aa4337852a08c469b43358e6e4a3214ec3670539038614080e086171cdc92289270c510c1e1e783d307de144c11642f581921c82172c0bd15a20312159cd2105660d4c0944047808e010423e840a859708ec5d942ab83060d240c4427387c607fc0f582719d3218a2137d2552001099e26e92570739098e20c8262820b08ec08242638476473a12fc1a903050776302850f03ba30ba128c50d02e5077e44a86e0837706bc7c6850d20e106be285850f1f01061e1f181ff17ce27ea0b9c60503be12a20aac3d3222e0a7a0a5c3571619050e3e786570d41050629e83cb15ad049e89d889b04a104861b3837304c104761f983ce823709e407241198b7a114208ac6150d96480207dc3550fad035614b828d20be03ea069c4c7019e032c2f685eb0bc20e3c1e580d31be20eec90080b1000a005430486d10d9e1484612844d01aa046412f8115161224cc0cf82fc823317b41e585e10bd61484612844d0232154c07486a106d61f5a08cc0bd038204567cb8fa11f9a37147e240d582a2472c65e825d01d2049c05e40d3898e032c06783cb0bda17ac2f086030c0a184c25380ed0a4230942268cbd04ba1ca462840cf876a0ecc00380cd8c0a129a065c4a1094618148f840b38c26442c72282dd220a4522058c3bb193a0eca026c2830c7632fa01dc4031a2100c630d87f1061500b6196832906460cbc1b8830706ce31645b581d7005a115c2f9803118c2161c01d804d15a611fc23e847308f2319c62d8c5f18ba1f941cb80f30296053c058801b0072242460987070c3e0faa026c031005a0ca4196832f06460132042c3bf087101360638367060e0dc462c8b6b007631842c385f308ae075c079814b029e006c0428c6708f611c423b8c5b21a6317c62e8093072e02c40358d95009a177a042c0f306e217cc0a7801b0296040c1b3830718b200ec630858708ae075c3f2808500d6317423a846d18b6317c05888b712123804477870710ce2f2408e8c63077e0f9c25a84f2816316bc2db8c63023a2f22042c27318c2161c2f284570bda288406a882f227206640a8815502b62f24632811d022a462201dcc610b0e17cc51085d10a5e14c4299852718b631a458e8c6308ea11bc23e847b0666317462f8ad318ce31b419c867b007617540aa843b179100ee42f88651306294c89d8d450e1218643ad4031805a17cc196832906e200c4633847b08ee316c01d85350a6e31a458e86ed16421c042ac403b865e0cb41948b6b005a00c4633847718ba162c23f8ad300d611ec62d85f308ae0c8c62c8371060e0d9c01d804d11c202141ca841a810b0d9c1838329065a0c8c62c832f16d600b422b803118ce11fc569847718ba01ac2c583710be611ec62d803b009a11c462f85ed03ae2d9426986ed18d21f8c2ef86e90b52318c2468c64809b21a46678199019e02640424031805a17cc22b832f065a0ca45b581d706e21f940188c650b06013423c847508da2b4c62d8c5f0b5202c46318529077e241c46a803b07ce0fa41ca861b16ca1bb463440b1865a0ca40188c65005a01342368c5f0b5211d462d847915a60c8c62c832f16d6056c2c187e50be6179422b85ed03ae0d9c0588c690a6a186c48788b7128223ec6a286770cf631b43ec875f0f4e02ca058c32d06460ca462c832f16d600c4632802d009a11b462f85a908f22b4c2c187e50be6115c2f681d714420dc418383670dda2c8419984d50e121c7463684910a1e0ce433d931922c6464c0a08b1c809b0cb4191832918b20cbc5b5803118ca056c2c1802d08ae0c1c1b38c5d009a169c2d485ad18c6317c5e4847308de2b4c62d806b04e6066409088650132202c22980d5003e) (ReplayFast.packedGroup 6 0xff492e808f09ba142c31a90cd113e457c4b0408f84ca256c2f3863307fa1814007860317fa49741fc8103029218b430882a1011e0f7c7698293026a34dc14589b9165e229c32e88b4811f181413284d712b618cc007860317fa49742f390cd113a43ec1fe8d3f0452023c1e980ef0206001c00581f503e60d3405a82b906e22f5486f8f0f1cd63bd2047c3d304ca135c4ad85e70c660ff43028631001e180c5fe925d07f20fd430880ef000e002c397872b06a205542e481f3049202d434e912d0606128425582bb0b3616646e3808f0f160b844b290cd1a7e22849458aa292cb3ecc78682931ce118ce4ad84d70bce1844077826507a2137428586330c6a25941548fb51cd6418a4b2c95b09ae179c132861107a2137428586330c6a03bc866889f22be18441328961a5aa259475a46359da6419409a82a9052625a2319c6b112b5179e1328fd889af256c30882650c6a3f8414b82650c6a256c2f381591fae0aa47f188550c222ce475d86331fc212dc15084d7165518d631985e7054e256c132874304ca056481e829503ea07e431a83d109ba07ac48fc87f222246fa319c5e705520a9c4ad861104ca0564302903f20aa41647ed905b052a07d40fb86330c6a092439683cf16161edc34e8431126e415c32586888bcf256c308826512c2179c82a891f20b1179e4b0895b04ca056430885e7196a0f7c5588ed1096e045a2f3ccb507be179c820496d8aa219824b2ced31cd63b424b0c95b0c2209947ed89611d763f8455c8297022d258613286111fc205647eb85e78bce23e241ed12b107a3d8a4adc2652091256602a911e92870a4c7ec494180160f4c7d7871c925701947b34927a5e618fa15ec7490dd61cbc1a882bc922b0a541a045458dfe1c142a29284921f1404098490788da241c1c149098b2205d42ba49078b8632022b9c5bd057615cc2c8893491eb0adc09848eb85de1e443f8440d8e9218440ae864508f61032466c4f90622174245cc0151d260fcc1ac8383079d0d661ac918487330f641cc9259078d0d060ff81ea824f0d0409348a38bca2c5a439c0511199078630281e090e318444a1480b80aa2f820b7c38d02dd1c0e02a870288cf1b3c397429d859a0a72079c0f312f100c62338030810b16bc04241b581d606d20e2c5e50389156630892b48a87150c2ac47218c9e1c823b9c4b70ee51d9e1c58b4c82a718440a94731825e1cc2375c6c725490456265811486b718441ad43498ca60d22374c05522f119ce07589608bb30b74375458b801e24aa2a1c61311450d161a2926288cb11bc85944338b7a4a0a205c611256d0f2622383ce86770c8c37443138d9e1192188c59108150aee2a18b0484d7173496e423d8c9e35020fdc87f17d507561198766837b1d2436386110dfa0ca495b41998e5e1714396415f81d604aa0a9c20d0ea6190201ec47d007a4b9a07ec3892249028e003856081370edc2c5815f0e921794977932280c723a48af84e900c606a409a810e80c723d448788f1071a000c47484e911ce20e48af881502b2001c00581350222043c153897b07aa0ee405184ab01fa3d8c0fa81f9004a031c04d8063017e22e2051c06111d2457c274813502220a9c08788f1071a000c47390fb1072205400d8159000e002c1dc83b70956104c07e818d014623f40fa931d178e07e41148025013607a448440a3826a239c41c80fd1ec60c4c474915f09d2044415d88f1071a000c08781530676075415388eb123a2054863800b120e0f240518433037a06644388e0110e617642c6880b116204ec0fd8025018e08f413580bf0ce63d520fdc8b1158a0c440fd86731ff1241e40a89070016031c04d80bf1e820a4c79a490f91d2431c6cf4909997a3cca47ac8e9218e367c478838d000623a486384e922be205409a8111021e242447a80a317f123d647484e911ce43ec00d80651e6223d47568db71e912426153800b017e031c483ce7f004923f6005825d01890666473883911d2457c09a80fd1ec604440878313067606f46d0819891eb04d440a915f19363a1408843e5a4060f92477c5910b7a15c4077928291c708dc37746a78b86171435348e185da431245cceeb05263bb2072c0e5008522de2e185c50d3d22be23886a690db0a5c43648ad852a2ada44dc53d08fa08b2018c5350061225627f822c81cb08b42a080e486ff12d452d40e581ca038c140837e90df219480b82991fa521b6149900a90d308cc781486789561d82432c29324e9218e14792e31149217e02b8952909f0c0c8f7482f8b8a4a62416c2a91af5207e7a380651ea1203e2c885bb045915ce2c885bd0ae51fc6575828c8fdb34cc87947dfa3b6173a3e6c5b70e8f15b4116473189b22ebc28b82b7061a3334098863d06a61cc434e8746856b0ad415881e28f97004c5d347c9930a232413341b38eea06ca3e3c00707060f423d5c6ab07aa31bc50c85ee8efb231c8888bce8ef31b3c25447738fda46923b4c2d7247d1d6e02c80d71e511d361c892d100211d2e16d81468e8f2ebc28b8b4b19561cc23a0c3f10c2618fc95d874d01651cee3d2842a8e43015459f456187e2158238ec0bf17de030238dc00b000a1c1e30a873a8e07093c8bc92291d511c061a98c848de73dcc14b8f688dbf0a5436f46ef95563c72376c59d0f651ba63be8d0c8dcf0c9c70d46e586f6)) (q (ReplayFast.packedGroup 6 0x9243428cb28103023c30982751842040c1c080ef0c62023c30a82a109020ba40ad8ffd23be3ccc14b8053035627d4040438182b63fd40ad82751b3a0ba404786150c263fdc7fe8f3307ba193c02a83df02b60e34174808f001e001c005816f052e12dc41e88eb1d823cdc80783f31d2618cc1e784dd070210c48df8d6d018e23a41538827117e07da1eecff71ffa3fd43b98ffe84eb023c30a815b1ffa0f742d1808f0c2605ac17486ab011e185414b82a1148609d22d1c08f02b6184c7fb441583ea07dc0fc82490ba50f760ad8ffa85d3056c7fc41678d6a07ca0adc15b02b2059c80a42e3a5c221e2117c24f045d056e0b3808f0c2a184c0ad82e3206240dc7d28f7901de40ac1a98ca31d910b8e0ad8167011e185430982e305d240cc20a8ec706a70f7474942e985c6193c119815b02ce023c30a85a305d20a648d2887f21f622043308ec507e618b45d2902d07920d4c3ff4661811e1854150861301de3acc7498b5909f23ea43aa8737148a2b9a2d1c1670e7a0e3444b43dd89ba1982171c23302b6059c04786150c260f7481982e3082a2acc8d284b710fe20fc7b143dd82b6059c047861503fe0f7427685a320450d4e02a8f3a82b70d4c0a8808f0c2a22ac415882900ae059c04786150c260e340ad8c09206520ae414808f0c2a0a841a9805702ce184c80e9023203607f40ff829901da04d460489b90e962842414c167203d1b5e41486d719121b6c64c46d78db21b5c645482998d631a436a8c60900717ac2a0817f10650d4e0b3901f02a2023c7498b590c2a0a8426e835302ce184c119864f10063cfc7a18b4f1e8a198439b8f3d188613e43aa8a449007193c119808f0c2a0a841f981670c260f240b5901d2046408414c86ab1486310a117c721105608ba1a9c167203e200c14c808f0c2a0a84029809902a2059c119815b234a406c0fe887f01da06ac1a987fe9007059c39ec08f0c2a408a330c4b7053246fc32d88e703f220e468489108cb7247c956463387de1cf2318cc550396172c1e9462d871a406a313c2db1a15034632580d08bcf406c2ecc55b204d174e3b28d550bdd168e09a8ca08b0707dc1678cef06d60ae22aec6ab0356281a13ac64b1cea29bc48582a703ee07d412481f904ea1d92197c73709d60aa444391a08583108c1da42879d260fbc0a44265811e18540ac8864849b15044084225865e4c0a10fca43147e28ec4dc866501ea291c46c89da82d731bc68e83ce82cf05ac0b3813b043e08cc143421f8526059c09d8f111616425c1328ba482d70a4c5858001116a087c10d8de482cf023c30a8613044a308490f816702d6093402a8f58849b0934144c2330c9e0a1e8ac8828849b17641c68db882d709340b58db904cb0e345f2424d85262c2c4a688f100aa3d54797883101de3d741268f5082d708cc327816a82cf015c0b38b7d1e2222942ff87fe82cf0a4c5ce8167011d093604786050c06003c00384b7237e0b0437184dd0aa21e3c1e883d30f061e2c1d183ef074e0a7c8cc85a2849712dc8df86e109ba2522112c29302b2089412586551b8a2c2c7888fbb01de41d41c688b48497023c30a815920fa41fc119864f1a7e0a9c65e882900aa3d3a112c08f0c2605643018191044a41ec3e78c5104ba3d3402a8db90bfe0e347889176844b0a4c047861502b241e4585894d0c2641dc72984b720ea03bc7dd82019e22015c2ff8db8832336dc87d864f046635cc153882900022b9a0b5d2131051023e04785e70c6205ac2ff8f10811f064404786610c6203bc24086330cb609942ec8e3d19610646319865b00a61984047863101da09940c891071fba06ac040c64f0101064631886330512196a047c6610c620a5c36980ed01de18cc32d862d011e0a840b581ab05da200c4fa9143146d05ae33080ef0449023e33080ef04ca3eb4319865b0c5a023c02a86610c62120413281590c0a06ac1768b7d113e229444e88a122be244c41f885d121a430c0b581650aa2075c2c181911ff24b7c752824b049a080425580f5094213740874201852e23ac7b186e301fe1f843338139026e22c414388fb110623542ae82010ba60f9c313462d8cc203b44b0408f8cc218c4076848104ca023c5dc862d18051e6e7d880eb1efd176e25b85db111e137439a879b237d25861328f7a8cc31984319865b00aa0e3413292e30c02256e327904a8ee7193c0b743df8c0a1f3c1ef84ff19fe0f42362c65520a505ae176816a8d3b0a4c8098e5e8cc3099482345d984ca42b407786c486a727d42ec81c906a607da32eccbd1b020a9c0fc8d4a8c6718cc3184635896e413a319c5e70cba099431986351f5918ce1328661209a03bc8089047071a179c14986328cc31974132866101d640447bd808f0c323082330cd470cb9056e327815a8cbb09940ac903c8c6b099432e904701da3dec0478619184218d4826465d84ca0e346fe904a8cb709947a346358ca63c42319cb0b174918c61329010844b09947d6415b896e0a6402b8233234a1dcc43f887b107e430c080815b044918b67358f7e8bb30a844fa834f0391135e6d88db287bf43bc1ef8569045a10f432d83ce87bf1f3c301866116be314417082551abe34942ec82fe811f256c308826502b2135c07785e7011e41048218e6b1f55023e4ad84d70bce03bc30882650c0a180c007863317fa) (q (ReplayFast.packedGroup 6 0x1cec364808d0c060b5c937856f0dea1e0a16bc38905b23eb4369808d1fb218443a180810e7615e428590510a1a3dec16b84dd130e1ba47a387cb1d9e07fc3bdcd4b20211ba630181ab0226211c861904b04661c84374824918a24132046c2d907121cec2bc850b20a214347bd82d709ba023480882a9108a2182046c08d07120b647d6873b0af2142c828850d1ef613743bd8f47035624fc808477b87120b6439d82d70d9240441c485790a1641442868f7b09ba20b41548491108a2e9a046c8d90f4a0e2416c8fad0e7615e428590510a1a3dec16b84dd202215e41c482a90ef608a40468845174e3d1c496c1ab127d21161c480131d9e3f6496a829310891dee00085ff1a5d0b6616b873b0d920e341c584dd0c2a132c38d801710c237c490280370772104c21080ed0a7a08b42838505116241ac7dc90151f0220b4154878f0f4e48941c58fb90bfe227c44e915f125a4b5408986751daa06ac11492091e950b5e39d86c912861854265877b0e0a1bf416c82d71f361e1a16bc73b1286132c30a86c90ef61bf429f870524de159424d8303034200dc00a82d70c2a0e2c12089b513ae2be4512d18507da489a4dac2410dde289407a89b48ef71e942dc877b16c11bbe553818f0ddd16e608a85b90751294e0d08a378482063c4eb49438e760e2482585790a1a142c8288f7b1e160e247ec823b20220aa44a18d368e771cec4c6c38923aa1f1239dc38d0716419c3648389131a17cc29e853f0a761f1430a92730dfa1cec1d94a238e3a03a4934836b249926361c4838d131a411a4fdc6ab139526364fd85c3071a420c84283cf23060f541f99081131a3b724fdc38d13f6288c842898f138208b440792ea938311b48c2498f871a420c1c68615184e263c20e84cf07da0edc7fa80170466461412085e908e627024c7cc27071a3b741d983d507e2263a511c3890f8928860c789ec93f70b841c68ff5071a420c00085ff03aa08cc1538c1b2035278e12089c19292265a4c7d081131b2b647fa498b8e6e28224c4c7b913a111f63dc86190e6e1d5454b401d8712413c1ea905107ea11f482490e30e6e30e447489a9129e0074746498787120aa4808498381d24c542a98379237125e668b928505ba07d24b4c3b321c630d41dd801707aa230c4b4897903fe42447c2829912f704d415089b892d33afc7738ee51dbe0a6439b82a11489230e4618ebf1dce3b944b48ede9187230c4bccffd1fee3dbc7ff89658e6e04d44e648c3918625947c58f8512d309c49564965826a326c4e089b3102a4c5443c899103d24ab40368f2091870e2c0dd90a51186326a4b0c18f1f85253609a899080d72534034806b144525364f1806d13ad25261c68f191dba03247a8493f85da2db2138c73704e1247e5d08e1e91f7273c3b189d091d3044427b87168afb15f498348d590c60a8c3dc8a62917f1cdc4f748b1a112141483842798246017446d80bf04f24a5a455c76121822b5244bc6d1045a0c0c28484a887f3445c1fc83d0911f122c89392d48e4b1c9467248878c762d9a441d1191b6903ee07d8ce090c7372c351c2f305de3e7207dc0fb0fae1a8c1b5924284ff490c13f837317a920ae11b82331df9079e32782332206079a1fcc3f9045920a614991228fcb08c40288881100a34b23f1cc2107e20f221f5c55705a60fac1e84335866a48ac5a041d783ae163466a47e18fca1f843f18d4e8dff1b243d386fe8d2709ec34986be8ff32f8c8608d1e882300d42a584108f8b0e34823479f8102181464a41e78466079a3b9c2330ff103463dc80d08e97170c05f473d95b642e235ac51312f91a2e1a08cd31d3d099e040860511a2231c13383c68d0b07fc639468185da218a330c1550e5518b66ab90cc8c4b012c6d744b9810212e2264c4c9045913165df859b03110af636784a509520e4c3088cdd0dd60af43a484c50d161894204863e8bb7137457b45d3983a33ac1e94349886a313c1a445a389d2044a2b1c283248512e6285817287af12e41eb839c8a5b005c21083b48a370e448c74357879e146a199c357066510be01c812885af0b5c0a743df8b5e0efc294842e87bb0174062438188f2038a174c93f122909d646e81f284cb014486d415b83ee1e7c1e9415987122e92047cd0315c61a04566408185d2193c0ac808f02b602047b680ed1fce2ea47e9838d1535023e0ad808f0c263fdc0ad8fd50102056c04786151ede12ec7fe80ed025e0a5c5be8ff51ffe227425b8f60810302040ad8fd484970fbc55a416f8356014c09a852c81030564040808f02b609947f386151fde184c7f482e904963fb4325856302de44344908ff1071a181414b84b70bf21f148df424b82b20204047815b04ca3f9c30a8fef0c263fa4174864f02de3fc41258297096e176c4758ff284970ba4047815b02b218541538fef10ca12dc70f88eb114a22747f99111121a092a132c15b011e056430a80811fde040c17486130c0603bc7ca826509be193c1768b7d1142430c65490cf04920b3c0fb8c5105721edc3e78cc31fe50996040808f02b2056c13286150542184c7f4810305d23fb432586ab04ea3af409a8381054e29bc4dc81478c4e051a1c0c1f5263a1d2c35f8b2e84eb05640ad808f0c2602047f48fed05d21aac32582650c2a0a84302917b148629bc48b82a70552235c0fb8b5d1fe2) (ReplayFast.packedGroup 6 0x5f6368817d0aca17b4090850b0a0a143427c808d0ebe00042ff84c70b6e49bc00580070102028c19983bb1be2466c69186bd0796104c2ce859f144630d40718c5503a2075c112821f1342027c500421f843e027c117c9a90daa26aa112cf551eb63cbc7958eef1e7608dc3b6421f94121b5450541d7a132427c7908ee51eb2093c17a41d18fc227fc53b8a7b14ea279453c89c314fa267c2d685390daa0c6c23581d682fb048428585050a1a13e4046822d02fa180c11284ab091a124410f83ed230a10c42f4847108da2b741db8005002e0b3411782ab198a0d9c19081d0845f180c1f683b7002e08bc7ac8f2f1dde4374799422f85b242347e1908f045e3fda16cc60307da0edc00b834505b2427c7e38f1f21ba3fea1a2cfc51e3a3fe486e909885b3238c38142cd9f0e3cac7c48ef11f0a08dc381421f82fa048427c8505045a142c2868389043d08960be8603024213e4282822d0a1614341c48a25043f3dec1c490510242023426e8987043e0fdc00ec01d1d9d087e090808d079e11c456e8d230db905f6090817d1a56141428582d90fb505f604686d10242141428586b9091a15bc2a884f9045a143426e82250f0a0d1487283ed1a4614b4166835d02fa0c7c36d902321323f247fe8f8b214a0aa495e417d8ade123404681210a1a13e4282822d0a16348c1f6852d059a0d74374914702fa0fb4296918502d617a4236821f0dea426484f8fc91f1615747ac46f58db63454123827d03e5087e84690911fee0a6410f46e987da270486942cd86f20dc412386e9059a1b6a374c37106f2091c35f90992122427c7fe8f210d5608ec51446db8dae1b6c374873721363ffc11d8f228dd342347fb823b1e351b6e5408a450db62a521a2c6d10f0a0b841c48fad20a23dec5ba834506e20b3c4c38d5310ae3d1a166c2cd05850d161c4904f0da21e14374834505851ba61c48f7b20a2404415c82a9149e293436d8a34844b023436881210a0a142c35c84f9045a14341c492191aee1ed41b3837306e20ae411290e5209e41447bd901105523f6414a8a34844b0234090850b09f21d64112848d0a1a1afc36e83ed0a5a01e437486f50e26186c53f8a4301f227b2389c9bf14ca03d44f046f5a11a3fdc78d823b01e51ba65408a4501f227ba36ec3892092413482790510fba412a35cd21b105e47ea20bc511112906b61f88613124d061617087888243061436e86d10aca17ac2f0812107120e341c5903d098e49bc2538fb9000e02040768df107763e042908f130b3a167c384818f0f0e27cc4f489f1082e24040d689d2830b0484046838b0d723f941c5906f20d60a640c2823306a906163c382e103091ae61c58fe520d608cc36e838b071240f424d86d1091a02342b786e9006e184c83486031fca41bc83581210d7241c46918737150228ac6bb8785152a0b8436d81848d731b741c586f51e260e2481e849b0da212342b786e9006e184c8348fe520d613ec181852d07aa05b420086b91daa41b46da81ff24191bd636e856f07163f94835823b00c2294c7dc46e987163f947dc906b071240f400b86e88dbb0e341c590668d2710041164121871a0e2c09090668667001c04083b8824304842e28333000e020407684910a4214f41dc8578866704843db808d07120e2c26e903d20de41c4199861320d2348c7f28713129e43ec486838b20d21cdc8358299255a469492281f90cce2a2c34981f286670e2c090808d20d60e2481e85c50f6e1374199926f0ade12ac29d84c7045a1b74268882f0fb609ac1b38c8c86670e2c3688389207a0484838808d20de41ac2e287b709ba3ee437a84ab0a761234263822d0dba3c4c0d0873b031e0ccc13586570e511b761c5907120de0e2481e801708420edc23d83ff20d21d5439b871314e22a2c4a78665121a1b7239dc38b1f720484838808d20de0e2481e8f130342063c4f4816113ba1e04394d0e520d21d5445f46f587163ee43688389207a41ac25380370aca005c7f286e99e26068411d8a3686670e2c838906f071240f429d84c7045a140400b8421076e0ffc19990688a030e2c7dc8f13034213360c789d286671d544c541218f9e1ca43e986cd0e1202341c4838d07161374833903d20d641bc0dd850f0666123424884c702423f9414c8233030a0b843c58355805a1ed20c2c0010bfe08cc88a412187160e348338389207a41ac3c09015052e0d547dc8185002a2d740fb931d235204840f1418587160e348338389207a131c2558ed5264a04d47b189b91076457c08781a9030a062c02d92fe86ab0e2c7358fe486670e2c1c6906724de3ee4046906f20d63f94735901485af295453086d514bd02361c4838b011a0b5c199903d099613343ba865716221c7c1aa44cd86660e2c1c48b6120790d561c5833306aa41a416b8389207a132c9378fb920d602342e2906d0fb620bc355836b0d7e40541768a5c86ab0ccc1c582d7071240f404686c921ca132c2e287750efe2c445da85d10a7e03b4290435187e20ea2199c08d05ae142c28685c50f6e0e2426e83330fb64754828904b1ef63f644c38719129e43ec6db9010866702341a882d986aa07da16bc08d131a34ac1c6908507121f1430a838b20ce171436483870c1e1dd416b84cd083a27044c742d78c2a17148cd8b111d0214fc38f8333186e14740518500811b)))) (q (q (ReplayFast.packedGroup 6 0x37c20b5c02d03f20e2426e850d0a0a05348288f7b02d60f54152c987048b4b542818c9a82d70e240168505029a0234829850d20a213e426e816b048a1eec1c48f7b1c5a38c430c801b071608241068ae5130e485407391470af604d44df899111d211a429a83e4848b0e247bd89870e3207464ab884b25a905ae1c4808d20a600b428690510a0a13e400d92e5209a1ee453683cf041a11448a3847313a2007c4d6414d87e20db2016c08d07120e341c5908b20ce1f140a683631dba05ac842802d21124b943dc81d1048a005c2b04245929203844d641d187e229b41b180a3101a0f3c568843f135a06b400f8c1113a100b60b5838d07121f141c59067029a0d8c76e83f12106023484585170a223e0c1b68f19264e04d40e883cf0ab210fc84381ad1fea1e4414c874f0476273c01682a5137107460a683890f8a0e2c1c6906707e214441b6851706c6074476e416b871a0e243e2838b20ce05341b18edd07e20f240b585170a220db40e8c94901c207420b5c38d07121f141c59067029a0fc41e783890f8a0e2c1c69067029a0fc41e4836302d6202431c908903f2150c34882d9135a3fd44d4870d02f3352c80d416b871a0e243e2838b20ce05341f883c906c6184c3a0885118220b7488284ff0b86150c21e841d05fe0b6411683b3132226842cf80f5132505361c487c507160e348339081029a42240b5853d07960fb41f988871dba05e41ae8245099e107464b83070b8a3e0c3528979026a07bc4e689d10e1a26ea122c38d210205341c5906702d6221c1ae817907121f141f983ed0a7a0f541c38245045a22dc4bc81a58b620694588424587121f1430a838d210637c4122435d871a4224841808d06ba422a122c38d1e323b7484083890f8a0e2c83381f91fea38e443c8815122600a48e889490fc642120bcc38b071a419c1c487c502d60fcc0a690892102420c046908b210e348c3c88737152a1ebc1b98371042505ae1c6814d211242041c487c521060234845816b210e348c3c88737152a1eb42cc87af06e209120b5c14d071a0e243e2838b20ce18540b5846b09fe170c26a851d065210fc2f5853b02f113fe1c6838b079e419a26ac38d1dba0e243e2838b20ce170c19482ff05b20742235c1f9071a42040a6816b21120e243e290830716419c046908b0a260f3c1948431002e3c645688ff5047638e443c88d708d6421422389e288d717fc355868282d70e243e28615071a0e2c8338015233614ec0b5851306510d7684292e503cf1aac3dc8a9082d70e341c5854f20cd05361c487c507160e348338511029a05ac1f98015065105ae1c5838d20ce145c0a68f832102420c0fc8edd03ce0d741e49327210a05ac09a89fa86bb0e243e28615071a0e2c83385171f06144484183d507da107420b8df11e323fd41718e38868b1b1c2ce86fd0e6a18a4494881b1935079e1c68edd0716419c28883890f8a185417f81e705b2252419483ed083a37c420b43298c2a0d6437842ff81c20a0400b835901cd079e1c5838d20ce145c0e8c38d1f0605f6993894c829b02341c5838d20ce145c27f8abd02fa420c84590870f2242040a6908502d61aac5458a8d0f5a1ebc2f6832903a2290a0a6c38b071a419c1c487c5243e0bd41c5838d20ce0e243e2921f082e13fc55e9083011a422c8438791029a2a2c54a859d0f5e29c41968669145505361c5838d20ce0e243e2921f082e023428b84ff157a05f4841908b210e1e447c1908103a20bfc1f9814d1dba0c6c0f387ae863704d44e742ff871a0e243e29083011a422c8438791210207e47fa81eb10fa248437184ab048a2a3430d8a6a848b16743d790d303cf0dcc10941d187160e3483384172106023484587910db207440f3861b151a166453f41e794d6166453241d187160e3483385171f0614441c487c507e6053476e8135138a1b0c4e7417d871a420c84590870f223e0c84083890f8a0e2c833837906e20b6c3d789cf152a3494546861b14d60fcc09a8edc811b0e241c3808d024200743e2817d03a2487c17a81e7048a1b343e786ad02860bfc0f782dd1a710916046838d003a421c0be81d103ce07e47fa92ad10fa248443c89130532195c26f9081210642246918737248a49b41228a4483cf0e3400e812102fa0e243e2908121060234843800103ea07cc0cb82491fea244414c8edd03fe079a17ad17d19b20a0c0f942458cce091451542d987121f1400b80151291074600e838d02fa420484190850d5604840b5808d210e3fd480d82950542290a0bec121071200743e2838d2106023400085ff0c2615847fa80171e3208ec0e8817d035a155c6a8417d8bda17cc0be41d1871a421c1c487c51fea0a642b08017230602b421e87e301c60a844a4899882fb1354512401d8242023426e84f90a1a1414285817d03a2007411642cda43e08b2112c225151629a430f8a1a844b0894509861b14310896310861d14cd007621e8389079e487c1fb90511ef6261c00e41d1870e05f432b86d10242183c040850b0a1a13e41c484dd0bda159418285b70b3241447bd87830f161edc1708acd202105f61c4817d209607440ebc2331fb107460e8838902fa04842868f7b0a164144046904f0bfe137480882a9052e211490888611f5907461c4817d024214347bd850b20a202348278f0b20220e2415483371fb1) (q (ReplayFast.packedGroup 6 0x7e426e830b01c205841ea83f107da08b412d90e307561674993822f1dca3c8429c83e7132108be11783070ab23b7a183c3e71de23c8c1838f068ab33b9c7588ec30aaf0aa448f43e781923d6c79583071e7508be11789a0875700c416a816107e200b428284f907da08b4049830b0a1a0e1c16b860501020eac25380110ace017a16bc96904b71854365928f0b3a164c08a4161812600b416a830b01c200c419983e707620ecc0b088cd079d058601882d5005a024c18580e107ce0ec41d98413000a0ccc282850d09f207e404685ff04b6460c0598a2506221aa431c822d0b3a167c15082ab18aa155c12082a30dae0b5c3778aa713d205844e94557a1323c847fe823b1761096e01882d5005a024c18580e107ce0ec41d980050666141428684f9011a348c1e78a25062210b4116859d0b3e0a842c18b9104820aac5ab825b05fa1b6c7e48205156e3ff21d8c02d0a1a4c9c199808d0c0a185430983b1079e129c6918b370a6a11c417a45358a26147429a89cd137e186c4e545358a7214d453489a914e22a2c00f86651dc114d636a85348a733e2c09a8ee48a6b29fc30d8a648a3b425484687912121144e4e78a95135629ac546801f0c363b7a1f3c33307720ed43028b77079e11b4419430b802a0fcc374919b06660ed4419860516ed0b560188093005a07e41c5907107ce0b5400a916920d2107c266906f0a06348c39b83d5007e2a044e680f70615133630a86cb240a00dc1dc817501da47fa20fc38b20d60234839878f0f2241bc30a86cb251d0b561f3838b01263c4c7a5906b011a41cc018802d1daa038406489a105aa26ac3c8906f0c2a1b2c38286fd2512304431e899107720ecc07a86e713250b564d0808d083e264c07c80f51332264416a926087cf0e2c0498f131e9641ac0469073006200b426584c720de1eb43c8817d1daa038419ec0c9135505f61c5906b011a41cc01684cb20de1e4426387ad0582140c309817c85830e2c8379071080e438c19e417d802a0e2c835808d20e600b4265906f0f2217fc1db84131fca04de11d8299176500c6049802d011a0e2c384850b0a0e143c27d81af20e641ac7a58f1302fa132c26382a520de08b43d69327003600543c88401139e29ac09b8031076e241c23c8a7d1356027c05083e7141500c60fc838b0bfe184c55e8fe5152a08ec71c80310cde21ea0bec38b012600b42858f1320d6023483984fb0d9e05f400a9169058241bc55e879108ca02042538fe5166e08ec54a8a83145a1b6413e8247064b0c94523446587163c4c36783bb077200dc23a842b01de16742cf8fb90837063c4f842c18716142c7898f4b035e143c3678615240a0ee401b8475085603bc2cf8fb918aa06ac266417d8716024c016850b1e263d2c0d7850f1daa0384064817c82830e2c835907320de1e444d58b370f5a167425380812401024e016808d07120e2c049850b0a0e143c27d81af20e640f48358f4b029a41bc3c88139054a087c2f687ad0281087e11682ff0582184c2074141950614b41ff8141007a15dc53e89ab043e02841f3c70114650a961c58ed520d641cc8378791071240f426393250f5a0c6a09cc38b005a142c835808d20e6141c27d8389207a05348378791035e143c030801b054a1234263822d0f5a4c9c22b842108022a244e78a7314d604e42bf83e711be106a152c38b20d641cc1c4903d029a41bc3c886cf03f217fc8b48abd02d602042538fe50aa22cdc5418a950db207ac43d8ca90ed61edc39682a7128a40520b5c01705fe1a4c1dc414d802e1854265920505fe2c0c1dc4093805a0e2c0b580930026053406f8fe50416142427e80ed0e0e03361c5907120d60234839906f0f220a9411684c7058203348b490e30b260cf626a9068854b108420081a30a05033626380cd05fd082e1c5907103f23e04103c38b202a0aa46a540df89f2143428283f3058208b406f9327102105360b58093005a0e242bc905120963d1c2868f7b041631fc1078207130e30dc62a8fad209234940d58a07141227dc355861b03de41344fe84651a4d024e016838907163b5476782a50a0a053401e8092854b14140a6833c82d700b400d816b0a260a9428e833d867a0b0600b84c705810cf61e7801710c213e4282822d0842487c239833d042633a41b48260867b0dcc13e833c8a3b0a94016816b0a26143400d838909ba41447bd9049264e04d44c389bf11d226ec30d81ef0bbe272a152c02d02d6144c286801b03f20e2426e83d5007a024c82882a51ef5024e28284f907da08b42da842305fe181404084a70b2a024c13e90c90425144e00d802d011a0e241c59073207a41ac8389069002e0f9429e840f0bda10849028d2320de1eb427f43e5871641a41c4903d005a0e1c1f280ed0a061c6c0084503871641a4838906b071240f404690731a4641bc3c88737152a2cdc3d685990b3a033a27fc79109ab1cdc54a43e587163e048388389207a0234839802d264e04d41f285210be614fc37889cd0c2a1cdc83743e5811a17842dd85c5075227244e887ad0ec6273a0b5c02d03f202341c4838b02d641cc81e906b20e2005c30982ff07ca0db46888509264e132c2348f8088d71e444e743e587120e2c81e863709ba0f541ff822d0a120f947c044698f5a41bc21ec79106350f961c59015060f0aa412242ff898e) (ReplayFast.packedGroup 6 0x69661a808d041606941f3420b9dca06960ff82068283285c50e8a1b136604e636a853881f703e41e583a10746466c1ea801f011a0e3407d8baf082e167476e90812116420c7c18137143a0d143c89086826f07fc7fa40fb826e03e41e583a1074602341c6842b02ea420484590832112167417a835d01f6182409c928f1a4504e61c68b1109fe421a09bc0f907960e8429e808d071a108c8408137045a17144bc81390d7a490c67083730f662c4209cc38706ba069434f4137871a4224841808d211642043d690871a4613fa07cc0f9075a0ebc1c183cf01f2165c29d822d0b8e0eb41d783830bf6007c046838d071604dc833907320d60ea4248850901ea1eb48378f8118fa1e447a58a7d1416027c0d589ab1f72020c03b8182826f03e42cb842a81f3104c046838d07160ccc03981371a22005c3f391831d4e3c4c2cf859d20ce3f94839906b047603e497e879120dd04de03983cf06660e341c59067026e005c1dc86050c2a129c28184fb101d04de1c5838d20ce10ac7538b7725fa1b3c28140738272170c209801f00020e341c585ff1fea419c84181370c2a0ca48cd80171e3208ec0a081ed10fe21ec412891d00e619c44a486a90792391484286ab210105061c68293203503e62ff89f1150603e45d9413782720e34841808d21163fd42e1801f210e1e4409b822d0f5a14fc33c8a1d14d62a543109080826f104c1c685ff084604dc78c41398b860ccc00f808d027216442cf859d16ee4bf430286f1002a0a840a0850d186a05f60be8207a0023dbc75f8ffd026a273c3c88ff882fb058429c8ab71371058614c89db17da28fa0a0cc251b02113209cc5c3045a13e427d87e70a860ee430a850281bf2a6433d8a7c819b033479382312005033611b88688077020494e402d8b3e0aaa00fc01f071200b40b08578806307e4122401f85aa00b4046838b019a007c2f585f30a7a14ec27e84f91daa3e0401887e715e2082a018c38b019a00b400f84f91daa13ec29d853d00760f9200fc0cd05aa00c401680df027217b4263801f0a16050417f817d07920ccc1d992ef16ee167436580f70166348c0bf417d819a04e42f6802d02820bfc98a8031003e142c26385e101be0b5404683f10796096c691817d074a16748d48941006e182407d80f702ff0a8412086da82fb00b409c84c7003e142c1f8825b028217b406f80cd12d10506018801f005a142c09c85ed01be033416a81f90c0a020430a8613101a2ddc55e814107aa230a0a0c0cd027217b4018801f0102203498a802d0c0a2ddc28584c707620ed200fc02d0272131c2f685e101be033416a81f9011a0e2c839906b1daa3e04290821f0d9e4c547898fe51c7221e440a817d0102185430984a720de05042078b370f22007a0bec6cf098e326c1ea833316ee0eca09cc1390062037c1c5802d019a05f47c08ed520d6023483982d503f23f94234838d071605fc0a6413981be0e2c0168031019a04e40be8f811daa41ac16a81f9011a13747898fe51c7221e440a915f040e08b410586150e3604d464d8025021e0f5406381a9076611b405f420b871641ac2349072840f0e341c5817f8a0e081c458417d8a0a17a48c2822c8273037c0668031005a023426580f50b6a17a48c240f78a72429404690a725ca262484f40f587160a947c040df806200b4046838707161434076907320d6037c265848d098e41bc3d68791101a3c4c2a68fb90342106a06fc031005a03b406f85ed101a0e2c016850d20d6023483982d5027241bc3d68791139e2a0c07a80f713e24bfc5234139806200b40768509019a0b54046871b0ba215d40e0812903de0b9206fc38b019a00b42868ed5011a41cc08181bb0a1e03b4284821f045a037c83786150d96096c2e88b770b2645541d940df871641ac0fc8f131fca38e443e892110f6247443c8815047617fc3c882990cea491420990690c260ecc1ea802901be09f4123832d0649037e03585a11459033616a8031005a0e2c066817f0272037c081850d0a12143c0dd906b1e2608b40be916904b6107c11b9069157a41bc28187370582090c5154139802a14f429d880281bf00c416a817f005a04e426385b5045a141c06f4139819a00b4185813882ff005420080dd008504e61c580cd1e2641ac0469073002a00c401681f91fca38e411d887b218646a44bb8fb881bf0e2c1058fe4819b00c416a802d02fe016409c80df01ae14f406685210b863eba16ac02d0a820b6c16a8307029e04e406f9327019b1424076814d01990c1e16d8541029e00b4993850f07160b541838f13002a05f401f84cd22d2140a183c50d264d0b5616d8541026600c4016808d071213742bc90530a1a142c7bd914720a200fc1e4904d130e058c27b8110806300b401885790712058628590510a1a3dec0fc898701c31dec7ec4093871610da018c02d05aa13e428681610b6a4c9c018881108e60472018c2d5005a13e40b085b507da1434993808d0996131c3d6848f0062024c070822f0756156400f8307026a1354691851d139a1cdc8548791213513561f684d4803f273c00f8a6a8ab30fb41f384d58c260d7c56e86391cdd0f9e0468ee91dc21e447738d2309aa3b7a1d5c9ab13220c1c09a8ee90f223b82183cf870f223e3a117cf591dca3c8429c80c91321058601682d50a0a143427c80310126))) (q (ReplayFast.packedGroup 6 0xc941ae43ad871641bc3bc884f20e211f4839435d87163c4c00580ef18ee3ee40d08a20827301fc23680fb00d20e2c06a81390896178c2de840f06460694837413980fe01a423680fb01aa0e941d1844507de0fcc18085e90646128c250859d01da1b3c35e81490bee2a345458a7f0272272a0bac07f08da03ec034835d074205d422283ef07e60c042f482df0646128c250859d01da1b3c0a487d507ca1aac1d6909887cb3e2477182db21450eb6355909b08fa42720bac38b02e90d7603f846d01f601a41c580d50b2e130c2f48175a0da1aac83540d588da0ccc25185bd0622092c225406980fe11b41c4838d0716419c3e2806901f20f42049ca85139a02160838a0880d30e3403f838b20ce111c84283890f8a11b420983ef07e60fc42f48edd2102108c2cf90830d7a3c6435589ed026e1aac1ea87ab15d22b4403489a680ff0e241c6838b00fe419c3e29183010a11d407d83d2810b0e243e2838d0716419c8c183cd010a145c1c6908107121f141c5906701f611dc90f835c810b0e243e2838d0716419c8c183cd06ae03ea03fc38b07ca05d403f80d5202a024c25583ad0b2e0e8426184cb20de0a5c042842120d60c94427840191d641ca192c38b20de0a5c7c085f51daa4c944bd408587164054265906f052e12ac7c08e431c7e02647898325080203bc24a8fb90342063c34c89e513ce27844f485af0a52116c042858111c9100614b8401070e12a420f82a7197a1ccc30781f70b7e1dfc5a1441f87160cdc7f2432587163e04192901488030e2c3678325a0e20aa408b828b1daa22941b8883f22023ee2049c07f071603547c0901502ea0f940498333068612948378fe50c0a1b3c1dc9071002e0aa413fc3371e25024e1c580d502ea11d41f2809308060b7c839840707460f5403f9015054a0c04753838b0ada3ee402c906b05be41cc76a8f81029204d413f906f166e11aa152c38b20d63b547c0832320de052414b8791026a0a944dc42df86060bea13fc38b0bfe1b2c19185510606170483980bf05e2031c3b78819004d024e1f283a508ea01fc1c580d51f02390c71f817520d20b7c837871b0646432c0778fb920d63a9c13f8c0b081e3b542f185250a9604d438e89c71386272c04185af08ba1aac4d7819301250b7e23a807f071603547c0901502ea0f9416f8405034a0c0475385c100b244ca0d2c38b20d61b4c25082fb0d9e41cc3c881a485bf1b4c23a838b081e3b542a4854b052e04d44e289cd13721b54152cd0f139d03560ba83d280ff05d41e9807f0bca035203fc3e502ea06bc1c580ed219641bc80a8e431c7e071c0818387071a01fc22b842108f241ac78987c31f7224d425581a1031e0a5c4f289e713c21a643cc83de838f16442cb84a280ff03b411684c3126a017446d81c100fe02fa06ac3e502ea0e2c07690cb20de405400085ff0bc2178c0e38897025604c48398133054e035406282490f7903561c5901500ba01647dc8f13064a063c06a41af8716405407690cb070e0e841d284a3094a30bc2c886d120e2048c8398fb923120bc40e385bf054604ac52b8a6305be1c2c52f417587ca0e1c1c5808d06360a940ba84fd0a1214348359073035e03e4407822d074a17442ce812303cf41bc7dc879105e20a8c53041af82ea143428483e50636007c046838b0bda11d423c91b51daa0eac2e8871b1a0215d20bac08d07ca0e2c0ba81bb035e3e047c78f872306141407d8f8508ee487c3ea81e71f110a9604683e50716405480f902723fa460c282902501f6407423b921f20421f540f3417587ca05d48c1918501f505d61f282a502ea107c00f838b0bca17cc23b84010a4205747f2837120d23b540a481ff026a26ca20fc3e5063603e407d841b080e20340e24401871617b423a847907560dc476a42a5803e02341d783a109960a9491c80f882eb0c6c200880d02e91006046841b01f214b42f989090801106e1bd853d0803129c3678520863702341c5849b092203b419980ef08ea14f407d83f1080e40547dc8ed520e63e040a482f1026a27244de831b135e055c60f89b087cb0e241c3838b207a40448fe905107ca1374282850d08523dec02c82a9108a00448d4849108021c742ce8bb688030e241c5903d0a1a3dec0469053209613e428284dd23fa4144040849d01de20b45f8904f1d9e052421e43e587120ec61c583d320790eae1c5808d20e6007c835906f0f5a1e444d58a6b0043008450e4371802a46a203fc479002201fc213801524d10d164d8809f13850cb623c8b54865311d41e64325864a0bb41799018864b3e7c1778fbe85b704d416d432389961b2c250427fa4860a1413f431b8b3e2e32185c9cb13a219f44db4307802a0042172c54b02550b6e47d89c885ab269c4cd861b13510b0626182478666128a121c1ab1415037e06f8a8c8417148c37e416b8ec6282a07dc0f90a7a03ec20783a106f60e8c1d2808d071a0e2c833907320d6082c28386cf045a05ac5bb859f0b3a3c4c23280ef0f223ee4837818f0dfa27a438f876313e5082e1c583a106f60e348339015011a41cc1d1841f20e2069436585d104b64a3c07680ef0f663e047dc836706e20c8c15482f10572292a0d2ce63058103ee07c83a107460e9429e801f011a466c07d85050a161434116859d04b617dc61a8141034a3b7c28e831b1f09) (q (ReplayFast.packedGroup 6 0x15b403486b31c8601cc1c684ab074205d4210829720d62cdc78980a10f22252c5358a8714fa20fc3ca8101021206540ec408580fe03bc039838b014a432c042906f0d9e129470f8297113a243405040a580e60e2c1bd906b01f210847f28f13013f08ec6b94085871641c403f80690d66390c71f80ef00e6432c8378085035205c40448e1f052e227c44e915f121a02840498fe5054204340998160811301fc0bd807301de0e1c1d28010810b0e2c039807f01de432c837856d00d21acc7a58089013e0e9418086370a9210142a59069014a1cdc042409f871601cc03f80ef219641bc03486b31e96387c14b889d121a028425282a10c0a28f44fa83b9013e005c00a8381133102861c5807f0ade02848394089871601cc03f80ef219641bc2b790730ada01a43598e431c7e3e0470f8297113a24340448093014312ac07186e281270e341508a3d148228e451f845b097a0f7a044c2e50601020e153813080ff0e2c03f809300e6020c1d0901507463ee40348f4b0002022483982f1014241bc3658323219615442c8857501da17047c081ab1a5227e450181090676082c4d840a1871601fc049807301060e8480a8fb9011241cc17880691e96000414b8139051a227c45288a122be217465480a10aa2128c25080ed0d9e3e0483881ab055242c40b240a1871625c4835408980e6020c1d080a1012601a41c5807f1e961b4416f82fb0ad6129424184050a9603b476a8f81039604d405240838142024c1c5807f1f7201a47a58073068641bc0419015048e12ac09c859702ea41cc8f780ed1f0206ac04485cd0392450c1b387b50f0d02261c58f8120de405414b8fb9140627d4928876913620224176843913f104e614b838b05e21fc4071c79120d5020e03980930686028403f838701c617042b5838b20e601a4359906f1f723d2c7218e3f071a41ac59b879114d62a1c53e8a0b08b6027c0d583df1356064c04189f081c716440ba83332311028603f838b00e61084789847908da17942f68fb900d23d2c0d0818f13ca264c04f80a10a0249dc4ec4093871601fc039808d003e024c07c85ed0bca108423c85750b720eac8da8ed481270e2c03f808d20e641ac7dc80691e9601cc23a853d06f603ec203831b1daa174483787910126108c2ce8f1301c60cf2049c38b011a41cc835906f0f2208b43d685c70a12282c0d58f8080ff01cc049807f08ea0fc407d407f80d201cc03f809318aa142c282801f011a03e42f684770aea39141d48d230f5a08947a98fc31f0a1474121409380e601a41e98093020e16442de823f07a1041e367846d0362128404083a10f8d024e039914900e601fc049828707a1024e03983d300d201fc09c8f2b01260f4474983ef06020c8c3aa8106812701a47ad8f5300e6178c2e585bd06461d547ac8737012504e60398e9307a601a4039807f07a20e8c1d083a5055a0bec25186310646438c0d2853902723d947ba8f8f02d60a5c1788a4514be0a741614139835e021439b8138810b021454241af826a3b7a0d2c38d139a26c40b581ab1f96478439b8fc882d73e347c287371f1504e609a8ee6814b01a44e189b1068a02944c8832d136d041e0348eaf1ea63d6c79589651eb10226084810713ed01fe28683d301da14341e883a10ae6128a039c389071a411c039807f08da04e47bd80ed011104e603f846d084a0e241c5903d020601fc236807300d23d1c1c690470bd6165c0e382df01de414c7d686310d460a8c55d410ba4a62ab2044c1c7084901fe1c483b100e70e241c5903d00e611b423a83ce80e70e241c69047071640f42868f7b0a1641440469053085213740348f47084a167480882a9108a21847d6863105e206ac566816b10ad01a61c4838b00fe11b40348073207a111c044808d003e0f2c28584f90a1a10a4212905318fa4b944078f7b0b3a3b3c0a482da811301a403f8389071601cc81e844502720aec223846d011203bc0858389209a1b3c36890510faa23548294089871201cc034807f071640f42228139057611b40e384a5126a109c1fc86cb2352104482780891fb20a840b0413987120e2c03983d12079042e2508591084901ce034807f08da0e2c09c8613054a01cc1d783a10986132c0ba838320de172c80a8297015a0e2c2558ed501aa3e040a48135022e271c08589b081ab03b409e4073854a01a403f846d070e0e2c06a8449034a0234039837b20d641cc0b6859d0b3e405418d841b25fa2c240f341a580fe035409c806908da06942f587e70c6d035609c916907160a9476a806900fe11b4225906d1b86178c2e185bd05be03542509073035e1b3c7c0814920e204d44c442a5827201fc23683f101f2452209cc06900fe11b41c580fb027241a4223844502ea03541d283ef0bd20c4416f84230b3a167c19191a91e3614744b089f0827301fc23680fb00d20e2c09c8cfd089205d480a81a50bd60a9419290cb094a24d483786cf06e241c476a873710ca3f9415081ff148a284416e8756864b01fc03483870102127c89e88ee854b0e2c19184a309420b0483780ed0d9e1524202854b1f0241c44b28ed4834b0e2c67e806900fe11b42248175202a0c4416f8323094641cc83780ed0666069415241758b2e2b7a09cc07f08da03ec034838b02ea04e42cb83a10986132c2f48311053e41b480a83ad01da) (ReplayFast.packedGroup 6 0x3714811404d849207dc00f83d107a6445c06183ef009a0084749803700d219dc1c681191a6a11447a88eaf053e032c64b80a5061604d4795404d80d219dc04c844f007a34d414f804d0cfa26b404e8a0c809b00dc4d3809d140d00de12480371856030c034867700420e341c5804d07a2419c336838b20de030c01080690cee01347f2829905061afc30983b7002e0a8457c8241143d030e12481f303f20e2412481f7054e0382034c24907120e1c000838d071617fc034903d208e413406181f303ee007c15383d307a2110c01e9011019e227c48980e3247a414c1778c1b01221c94074409184520e241c5903d071a411c01084530016001c8258091105503a60fc8389071a411c30486cf0d961a84828904f0d5218ec936904881c702040b940cf87120e348238db3051e042c82940c387120e2c81e838d208e0f242238cfd23fa46ac26e808d0a0a41447bd9053130e033c352847b018606a4089915f113e36cc80840c3818a030c02c828501d22a9469240cf8712174c2c287d707ba0d2c4318a4a80db03b4897406980d209241c5906d00da3f941c5838d20ce033c2558021002a481483781a320d20a6401b8da3255a21f44908e530dc61b8483887350b12038c83940cf87160e348338021002a0eec302808101f101b6034838b20da0e34833824900423b540368fe501ea41a40ff8105019e0ccc1d986050c2a1294835906f011a007c8398b370f222872082c1ff071a0e2c83384ab099641bc14c92ad10fe21f441f89211ec6394c7c0830d20e103d61c580211fca0e34833861307660edc26884ab0996005c839906f1e2641ac14c8791106e42fa036c069071641b476a8105071a419c12480210212184c1ff80370cda41bc07a91f307763f9480a82a105321b3c00b8a3b13063c4c4cc806d019234fc7a582a7197903d6034838d0716419c83681090c261344034838b20d604241ff8ed5020a0e3483384c7045a16940108249006e19b483790730f5a03d43c88103150e07cc0108a730c320e341c585770c762a54546852b08c60bac27988f712750426034838b1daa0414010840f20d217b423d8109011a007c8358fe503fe286450a86650cd2287460a8a0e821301a41c58ed520d20f541c58021071a419c336906f1fca40540ff8915052a21e44a28913054e18a439a8108820b0e341c5906700423f9408283d50a7a100c2a4866d20d241bc80a81ff122a0a5443c894512260a9c31481098e6e119c8384105871a0e2c83384c300420ccc1d986050c2a184c25284fb0a0501a603480fb84920e340f9808583ee07e4153901b1a963fd2034c249010a01a43028081074e03e601b84a480d300841248069010a0fb41f980370152020c6158ce906d60dcc1bc827d07a607dc07c80d3019608b414f80a505721b3c39540f987a60084336808300d225cc18183650b7a0c2417f91f300e61f5c150860918a21b6c84f40a98cda020c871875d06261b3c16983bb0e66131c0aa40a78d9e1982052c0ed027a172c8d540a1803e0f42042c2490109024e26385b5109e1f343c683cc810b00dc1e8408389860fbc1998b83076501fe0bb813080e70c4c25c83ba80e309242c14069a29200de00f81f280430e341c5802120ce00dc039807f229100de03f838d00420e2c83380731d2601cc010838d210200dc03880830846420c0fc807f071a01a40108f510716419c03983d107a60f5411f803d0862110c2e5908523a21aac49289a7140e30a404e8ea8810700841c680732106108c76e807f0716419c034813714321aac84283d107a6110c11f407181060bd201bc38d00423b7484080690702252401b856300e100de1c68021006d01c6034838100fe00844a489a300e602141d089a10a4e0e941d183d5134e0e3478c8edd21023d4472e8e590716419c2098389000207e40148821102e206c1368823228224a403886290b0e0c5c1e98431055a029c05489a50b5a0cfc0ab855f120623fc68288f30e7e1302042c021071a01fc1c583d120cd020e03f838d07160084833846d065101fe1c6838b0042419c0398069003e0214210847708f2391448290811dba252401bc13713290086039807f006e008423a83f101f60222010c021006e01cc0348083003e142c042842108ee11e4722890501423d647908d230125028630a84cb1449024e8488ee501920b52010c083003e0082044c0ef038e11d41d083ef0e8e128a010c6d3006e01cc046850b010a008423a84771c8a348c112851c810700dc039807f01060e841e8408381de071c25184a50ada1814512822d0fce39ea010c6d3006e01cc2858083010a17b423a847708f21ba43d68a6b1c8a26ac01083e6810b01cc07d83f101f1020e01b850d09f2142c0398597074216d43d6847708f239144828d23264a144a01bc38b202a0e2c041808d20e641ac039807f01de00dc2e8906f07164ae47f24083871641ac1c5807300fe03bc01b85d120de405414b84a30956494c200403787164054034838b1e9601fc07780730826020c83786150d96432c26586e5006e3c4c00a906b1fca0a4c0828ed481070e2c03f856f20e601cc20985ff01060dec83580f90f2210847f28f13052a0b2a041c6d3010a01fc03486b30716390c71f80ef01421294367907105523e040418089052e024a050c6d3010a0e2c03f856f20e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1374081810b0d961b447e48fcd052a46848d7894511423f1c0fc90c303e636041248f2f05de195497b410b86be04260008649055204161498a6e82071374286850b1f963d9415486190c2240248668b39113e3adc8af92d481ef03dc14a91491f5a0f441ea811a81f712fc08b40f98002194422a8b87116903de7e08fc901ee3eb405190ca81ef3f047e486cb08a612c47e240f589564aaa074cf631ec9039e25f82990cbe3f12070c6cf08b1037e308835e819f090419840cb8002012c60340c3856e155205ac00109ce2d02054c56525f9029e116853307ee0f3a052c24f00022562048c29310e9023623685308107143407684a280870df4021406f8bc6053a036cac9236101a627c85e8808b17243ea403d80022aba01bc23304623c22010cac10255007e329801da1b600061c4802120220e24010838b207a01a401b80010bfe00746818227054e223444888d721d607d400f83d3222e0f44218803d209a1a243db80451b764142022c389004201a402287b91ef6414c0768c0d109d00f61c4838b004240f401b85ff0002007468182a703ea007c1e98431044e2244875806f00d232f401e8f4701221b3c3939051035201140368f7a803b0e24010806905da0bbc7d69053003a494a037c3890042412c2ff8001006e088c44590fb071200848088db71fb101161c48021130e033c808402180d20e2c2ff8045004212ac265906f00de41ac04686e30f2241cc09092531f72020c9089014810701141c5808320d50236022838b20d600dc00085ff128e430c111808384663f92037c045071601a401084cb10dd0086037804500d2008409086d1094a02048f9406f808a0e2c83590151fca01bc1c5804520de0a54418907280df01141c580211fca01a43369205003e005c8358f13047649746b9406b8e561384399404580d2011428580c300d20114367850b0042020c035808103620784252406b80d20114189850b06c2008404183bb076e02a40524045804201a403580450106029c065850501c216d4116806f07660fc416b406f804201a404180cb01c216d4282822d00de023497280b500d6011405381490c0a020430a86130b6e03dc3aa86bd0b260f9c0a0820703fe423c28e80de81c302d48c240cb87a602d6035802100d202d433680a7010601140a480cb01a6164c26382a10bda24e4181817c816b032c010806901a6164c2f680830606131c0358045014e052403783cb0766185430987550d7a14d405a81f28197008403480830bd201ac053806f03e607d41a682b906f20982061c3ed07a1029e037802100d201ac02280830a1a02848d585cb014e445c11640a780d20084041806b008a02848d58d35017607ca037c02100d2020c037853307a60084034808300de141416640a18a1a03b403f4073829e0524168806c80df01a426385ed004201ac02281f500de460c1e991ab011a307469e82d680df17b40358d81004201a402281f304aa039c0fa84c70106034c34a83030b263914942806f0a1a0f2c66f825b0a6901be0108069010601ac72292850ace11fc2c984c7008a19b407182ff0fee01fc0bf8b5b045d01ae00f80a107a601cc0378cfd088601ac11f406f80e60084034801f22923a4c1e9808300de040c2c1827704260da405385e904c1029e03580738042007c8a48069010619b455e8073014b131c053406f8042007c7499149014201a433682a107a6325c0418abd00de03b4096807f089e01ac2f4406f958e05ac522406b803e01a401091491d26038c1e980a107da020c3368abd098e034c17f859312722b440bf824100d63c82034c38d00d201bc7fa406980d20e243e2838d0716419c01083f1240e068c06180170aa63912037c38d07121f141c5906700de0fcc74980c31222065c0fa406f871a420476e806f0466420a037c037000217fc441822280d30e3406580692102420c1c487c50716419c01b80010bfe3fd4119822311161f8c87d90851b6a01bc4828edc80d30e341c487c50716419c0109207002e01a488c80a481970e341c487c50716419c0108f5101c2241476e908301964204903801705b20904066899681970e3401b80ca81c30e341c5906707121f1400f914921023a4c76e8f51006e420c065cff50e4244646f4406f871a0e2c83383890f8a007c8a4908101860f540fc80370bfe420c03791d1124a0f4c614868681870e341c580a120cd02961c6838b20ce0e243e2802107e2028c8a491830c260ecc40685c3087e3fd420e8f19210642fc843406b804201aa04ec21306d249e201ec01f007a0f42034c03700020e342ff80cd0445013630a84cb0cda05b41d94037813a01341c58fe501f6030c1248021202a02940348037054219b4902801f002e3c4c11d8d37054e07c2034c04d07160a4c7f24037813a013401b80c300d219dc010838b148619fc33e86ab147a29248348dc30c260ffc1d940a581f6013401b80c300420e2c26384cb0542219451d8a430cca19a41aa8a46813b01341c5906a810b11bc14f404d809a30aa022c083002a309c08e83f3008a1814040847301260ed2037c38d010a4202035c06b133a264c0378996810b1aac841404d871a01341248084809b007c1e9804d01860f441f785e9222e45240108e930492038c33684c701a60bfc05482df00e6164c67482a104fa1b6c8538ffd2132) (q (ReplayFast.packedGroup 6 0x3ee47e58fa100763eb40238fc9004602b47e180f71eca0aa42778ba281ef00047cb8fcb1f4200ec7d680471f92008c0568fc30e6e005414a80311f820e4c076801100960a8471a80ed054e0514098875519821c44664826b197a3462011cf971f423f2c01d8fad008e3f2414a809f1f723adc0118f6501ee3f0c0ff834107c209c2011c295055213bc8d084db128a227c01188c481ef00047cb8fa11f9600ec7d680471f920a540188fc123d2019c153816a80cf03b41c981f5025a053c64b927f0581011e018809f1f723f04865834301da0f5414984db1ec900ee7e58fa11f2e027c7dc803b1f860f640238fc9052a05fc0fc81f5054e448431540478062027c7dc8fc10d960a4c26d8f6501da1294255839d1192210445380ff188a0a2a01dcf971f4200ec2aa82a702aa00040c9403b9f2e3e847e58eb700763f2425f81568077027c7dc8fc1052600ec7e181ff0d1609cc3878d4a8077000436583930c22183c3248e78806303dc26e809f1f723f041c98f9700623f0c0338fc9008e3eb4082868b1d6e00547d0828b007622943128010820b0a547d040678002047c7cb80f7008e3eb403a8649020a3e82023c001013e3ee47e0811f0a1e3d9427d80311f863e5c07b84dd072a0f6485c86c11196233c46990fb109205d475b8fa1000604440998067008e07e46c8406780263be4149806703d9047e0188fc3023e3f2400084dd01ee3f2c61c895119ce3f1208fc11f1f5a3f2c0188fc31f2e03dc26e809f1f723f041c986cb09961c6c30a81391d6e005400883b91f4203b41ea829302f504e63428dd70d15047e7e580311f8603dc26e809f1f72047c39e8fc8823f04e40fc811e82733e840b88f96823f05cc7d08f971f960a4c26e8f9700623f0c09c8eb7013e3ee41ec80f7023e05ee8e68f64823f3f0404f8fb900623f0c1ec83951f2e13f408f804700263be41318fc482e73e847cb803102f504e604f81751f7100c67cb80f709ba3f040b981390a1e0ac47b28fa100623eb40568eb705264b54421915f1072227c7b18e1f095605f47e4403182e63e847e0850f1eca027c7dc82b10e46141c27d87090c3203dc26e80310036083c64981951f920a5469f828b128a09a444f88a5113a457c463890d02220f5c1638203110a258c3a284bf0dc10656308815d0c8a1abc20484c9037900c61ca8fa1013e3ee407b84dd1d6e0f6c018862d1f9100c675b8fc10a1e3d9427d80f709ba027c018840c82733e5c07b84dd1f823f2c09c820f192606547e480ad01ce3eb20d0c00114dd065600083930d9618443078649122e254438b87350c821914347814d881249ea09cc0011f2e3e8407b8fc11d6e06547e4814d1f5a068436881388343000487286490bf105360ca8fc91f420a540a6419580023e8407b81939f820e4c36586110c1e192408241879f8e46bc7e641739cfe3e840b8c0f71a95053626e817081ef00041538fa109ba027c7dc8fc107263e5c07b8fad029a3f2414a81731f861a2c75b8015030e1b3c0fa81f91cbe436487d804b15ce0044324858a830f03dc7d682a71f4205340b98fc31f960aa47b2809f1f7213747cb8fa11f920a543458eb71f820e4c00a80ed002207d40fc800100963f247cb8fa1052a43620b9c0011f2e3e8407b8fad013e3f0405681731f9613ec28388291df20db41ff821e82e700047cb80f71f5a02b40a68fc9054e3e8414a8fc105523d94076850909fa47a40fb81f503f207ac87d8ae70c924394368814f258204a47e38cbd24ed053607b8fad1f2e0a9c7d084dd013e3ee47e0861509960a4c0a68fc30d163adc00a83b907aa05cc1e3414d854e3e8407b8fad1f821b2c2658f9721ca07dc0fa8649041a05347b282a91f9605f60de829b0815053600082490a1213f40a688731df103de7cb80f702fa3f0a0bfd24b1d3207aa0bec09f1f720a9c7d084dd2172232c87d81f503f2397a0bdc293013e3ee47e18fc11f420f640bd8267159d05ee7e086cb072600040fa860f03f219240f24175830e3f1207bcf97054e3e8426e809f1f72155475b80f71f920a540ba417789562b820bac2a71b9e05ce46590fb159503de2aa8eb709ba027c7dc8fc107261b2c30880f70c1d05c6000809f1f720f6c6e788cb218e43ec873891703da0e6c3318fc482db000414a816b8bf235cc10d8e3482c300040ef415791323f1201dc001072639b401d415581ce3f2207bc0010c922e6204fcfc101ee3f0c04f8fad02aa0f44749814107aa3e847e48f971d6e24540ff8879102a244c9258fcb04a2326c7b24155813e3eb407b8fc31f821374286850b023a3d947e58fc90aae3e820a0c3230cda092c18883d2823b142c28284f90c2a132c12d8a250459021e000808682371b2c076843b16f5027e7d08f9701ee3f0404f83d107aa04747e48295023504e696285f8823b000407186cb06be042632492ce813f3f0c7cb839309ba14342858f651f960aa4084803b013e2e8c7e4409f9f2e3d9408482a90d960d7c7e280cb023a3adc4c0809f1df104767cb811d1f8501a603483ce826f194c7e34121800222d46718881100a3be44c0804b182d04765ff881910924b5208cc055182d0436000860f0c9222d440288811f8a338c60b8ef90096182a07bc0f71f41042e737892682071dfc39540f79f2e3f0407b80010a163f2c2868f650552) (ReplayFast.packedGroup 6 0x1efa132c00104c9034600080d082df00040b7426d80024362135c001082909a60008ca484c7000441e425b80022d22128c00111c105a60008168848f00045a6424380021ff211dc00110e508be0008e348453000486242258002259a10dc00125f5084e0009128842300045d2420b80022a6a103c001257d080e0008e8a83f7000440541e7800217e20f2c00121a90786000912283bf000488e41dd80023a220ecc0011ce90756000876483a3000463c41c9800230c20e3c0010bdd06fe0008454836700044b741b1800238da0d7c0010fe5069600087ee834700048744195800244aa0c9c0011169061e00090fe82ff0004573417b800224620bac0010c0105ce00089168007000400141718002310a0b6c00121e105ae00090ec82c70fc430984cb06a2460c21983b282c3139c4764157802a3a4c1f98853079d052e5128304823b04740a0411f80021ffa08dc00121f103a6286811a80d301a41e8409f8a1a185c076843a8047027c01140e787c22b52065cccd056e04b40fc89ea816b13ac08f402380023e847cb90ff116a43ac440802315fe3f22011c0010046180446890ff221a032c240861501ce3adc45c80151f7202d43fc8f64816b00047d08f97016a33340fc8dd081cf00047d08f9701ce3f0c0ff8dd081cf00047cb80cb016a039c7e480e91f7243fc45a910d1102052c7b28ccd03f24ab20a5cfb7004504fe00082ef00aa2002074c0ad1d6e008c8a4873109ba3d9414c91bf096e4c7c47340e78002008c05a80cb01d23e847dc90ff221a04fc15382b714de3d9414880e71a3d04fe000860111a21d2436386130e5a1cbc26e8761078e12ac1ea8bb5037a0ecc0d986ec821b1cb40cc8b4303ed03a63a486c70c2645240748e6f167a14441048155083a06f205ac0011f2e008c7e5810d1f9204fc7e18737116a2b9c440890b1f8a052c7dc80b5054e07d47d081f90dbe3124333926c829700047e28fcb1f2e04347e4813f1f8622d444080cb02960a9c19a8b4103fe13747498eb6829707d47d081f9125d04fe7cb810d1f92008c7e580cb027e3ee42e79111236d04fe3098fc9004645241f884dd0cb607e40fa83eb0c89048627388aa821b00047e5810d1f72008c27380cb0c2a436c4558017092d047e0e88162821b0004065861500463e5c24088b91d6e04347e188b5110237a47e2410d8002158400b8ef901d207e47e2823b1c7243ec73a8fc7021a0a9c6b98fa081d3460c0f992911c89032e7cb80231f5a03a47e280cb1f9212cc08f8fb917563f0c0908f65199a083c75b83db15c1048608f8fb9004613a40df8fa0819700047d68fc5027e032c7dc81211f862f9c5734121827e04840a540cb80023eb409f8fc502ae032c7e3808b184221fc74b8f2e819700047e18fc5004612042f78ce307c63be47d08eb70026032c3a641578d8e008c3a48b3d1f4204c41048155037a12ac7b591d682ab0ad40f18b9703ed04c609881f2827f008c0fc8ccd1eca04fc7dc814b10d63f0a0a5cccd1eca008c3a486110c8a0f545f44145a27e1d9a09fc02303f204fa098c6c702ba1d2430880df04f61a3c1f44121841e3adc1ed8001116a2b8444084ab03d60a44205411f80461df443f88a515fe3e82074cf971f8a03a47e4802319e63e82074c0011f9603a443b808a821b32f4797805503a903a600081f901d23f1c6c081f31e5e092485e872081d300040988eb70046377c6f1811f21fe1804886895511a203a47dc84e7021a3f0c5d583d90f4612b44988aa10915043601184e70da618642aa82a725e2122c38c8717095a12bc3e082c912b903a60988eb7023e3f3436481f9004601941c881f5054e03a47e18121021903a630880e8826307e400080230c0223440988fb9027f07d415392cd1f4104e600081f303ea092415384551b5a46ba099c0011c4904c62738dce823f00043dc90ff12322554614811f1f8607e40f981f504920a9c38a411f8002008c2aa82a7235e137427388f91f71041600a83f302090426003810587a20d6428886f081ef0a4c25a8d5c81d3000447c8aa507fa0d7c26e864921fe255438b87350c8a18fc108868d2622061a073c4ab0815027e3278fc481231b3c1c980ed185e0adc0ee87790e66183c2df877f24f900c600091bb18e9008e04f8fb91f823e5c01186cf1f4200c4023c2930b16192401dc0011cf100c600080471f423f0401186cf1f2e00c404f8fb907261294255803b1f860a4c0488fad219600547e4801100963f146d781fa81230f6458a839c807700c47e080230d9e12942558779008e3e847cb803b1f920a540488fad21ca19240b687b102c102467e0803100461de4023803b1f92039c7cb40479f423e5c04f8fb91f823adc0238fc303fe02440768e5f18463d92048c09f1f723adc0238fc307c23e5c0ff8fa11f82008c36787090062377c6f184a509560a4c72f80910d162f1443c887f10fa04d409f8fad218e205441f89212196311c01481011f9216bc22f84f50b1a1b8a023c0011f2e3e847e080230d9e027c7dc80470212162a033c323068619b437585bf0601011e0118eb71f423f043678f970062027c7dc84a509560a4c0238fad2196130c15080671eca052408b82a7165a052c3994067a3d20adc033404787b62a4c3f588c903f2210466680e880770e4c15e8cdd0efe1baa011cf97013e))) (q (ReplayFast.packedGroup 6 0x3d52053c1cf01c1025e07180a71ede3f6428683d1013e03a41ea9001012e3ff2053c0a702b7015418140a78822038c0e98055014e027c0ad40a780aa3e3c368865709a2494c2b7926f080a14140538f8b033a3bc41188b6506d21b0c54f40a7a4a614140778391186602a47c280a7052609a475841d38046074c029830283a7038c0e9415b85b2056a0e9c02300a60b6408f815b047a027c7c3415b9f1e03a485340e38822038c0ad831303a60c3c7ff842d2001074e18981d3055201541a5415b81c610440ad830f200203bc070842d1ffd0c3e7ec86d10cae15bc937830f09563ffc02a81d104862324170839d0f160f542cc841e82b7038c077841102b60384077839100222184025842d08663c8a0adc0ef01c2056c43082079e4a4b14132415b82b6074e02a811f047a426a0add25309ba15bc07782a90cae1b441c880110096047c121895705c2074a071c4110046081c02980e320020bc408f8439114a3ffc147850b0d9e0a9c0ad40e389a2038c25c84dd125a3ffa103c02300a6081c178811f114a110c14742078822081c04084d120a612c484e42078822110c029811f114a081c86684dd01c6114c26886cb214d110e029811f10fe4542208c4111e76104421fc3252041104621f8f57087e3fec21f8055023e104221fc3251e660c9450282c2887b194c161443b827604ca0a4c655029110e602982f1048510de14690eb030d0c0e32a8302886719541188d51054e335a216c2ef00aa090a215c655026510a61648f58884f2f7c161441d85de0292168cf07204e408432882d0882308f484b41cf9e8e12c47aa4163a09a12c484b409da63a02740fa40798c4e01e20a0c6cf0a160e441b0814101c20204319911707a6183c20e806a80930084024414985e608a2010c50d1efa0082024c04901da143488b91ab0042092c69a85cb029204aa039c6cb00e60472059d2c50039022605990e507e21a341e7407382c6092c2124021a3562f2c076850d0092092c044802100e6073c0a7427581662d4c8a486b7082109560f1825504e9109690f83e6883f0f441e784f90a6500060fb81f3054e07e4000430589a2487c04080e308220c120ced26f033a2efa20ec5c90d2e114220dc4ab0ded052e28680ed0092494c0a541098102042220ac5e311450f961f287548127028c0494411898616d2206c92b0f3510262dd897c880f14f434d440581022e0a0a4cb130291026e308809a84a3015c12843e781de0f9a200c76f03290de636583e308a60ac627c82b0835b02cc0d691e306f21d621fec0a306c21d0405981630d9648541f343f785520d2a1f3c7cd0ace16da11fc24921d6135a044c50d0092092c04480a10b9608fa102cb4705460bac1b0804d22920fc48c180b3242a14cc15092910d1a16d40fb90e5067e0a9c24c859f257a2ac410243e58eb2485c10681f487c703bc2b392fc847f08fc2b380d287bf2e6c2aa921d192501368a491830a0a34d4216845108e20134059402da43e03bc30983f12292460c2b085050b6a14cc00283b30ace00b21ebc7e50325067602d80ef0bc206742b382aa879b152c0da435d86ba347a1dbc43f23090ec6075802281b7036c05e43af91020842012c13500490e062b7838124dd0eb6040918685070a4c14143ab89d205141ae876087533c6c7338ede874f004c06b8bd88747015c01143a18116407a1cdc05d06c90e568388ee70f963c8a1bec37d1d850e3609d801c86bb0f541ae438ba03e12c480843899b5e22921c3d011202a12c480f42b18a0a0ac21c1c80d07032c242cd854c84f3070413c437d9e0e1f2c80a437b865a407a1b6c23b1e0d00be054802f00d10dae3c1882f0f150da614a87ec837340f478581b91d9d097e2a8825e86cf231c888839f073a121c24485a70afe14a4230930686cb0e3c18341b980b606e20b8cf5513be08cc0b8435f8276064a1aec4ab06650d561ed8003130a232426e92571525052e36886170a1a15ac2528021027a46741b488ba81271b44872861306c20fc432b814b0996130c05980930d76478c8c143518cae1f3c457814286970a4c117434585da046a19fc6130765095e1538256867b07b488c8ea483730e440dc433b8ca6099219ac64f03250a1e11b8286866310c42ea41cf86d2073a196c64f00390ca63258ce28117193c045432583a2084218dc653062f015c00e4107820e4ab2188c11f11250436363810c86170aa40d0410d8e920432156c2ad04d50c264408de886070bbc166808686030d8404242fb855205aa17ac2a9010d0bae0b1811c85cb0a540d042099b5e07720aac11f0ecd027e368809e82631b3409887490c22082437f815485bb12ac0de42db84a6472216cc29505af047c56742d5841e324c59c83fd154a1844948864285a31f9410842cda4ce08a2165c62f0285024628780908593064c440818721d62bfa163ccbd054e021a161c29300750b061778228857b083c3f442bb849208a206fc6cb01bd0ac611683f500d10ab615381a0854b0a640f2429f871e1b1c30a860f22de1f443ba841d0df9041e4408192810b047428586cf04960f4488b83d300d60c0c08380d301090a766d7887e851717b42ba428783262014752428585de0a0e08f8f5e84fb0a4c145408b82fe43ec045400180020cd213dc0010b6509de000882884e7000495142718002) (q (ReplayFast.packedGroup 6 0x8400080ed01c201ac01a809f0a1a33f404691ab086200b481390251faa408c810829901f100b604f806b004200042868cfd25d247a452880ed029e30f4016408d806a0232050c001004202dc8d54083800203b428683910256028406a927f010500d6000850d07a20f4c0768021072202e400891c3006a07cc05d812a8173000428683d107a603b401080b7017204ac01f81f2813f01ac00080ed0a1a00843658b7b094a102493e81c10279023600080ed0a1a00841e983d11a3611142f58d3b0a9619cc49a406b813e000601080010a161b3c67e806b0119021680090a7046a3c92035c0010a16008488b86cf072212e430780e1062646a4011864907a20f541de806b06c22d1c1c382df074612ac001811f1192224c1ce8d8503ae412a035c00100d60212046c391097245ca042c6cf072212e4307850b07a2021468d8d3b0a92040c250406b804247f41fd85e90d9e0e4425c860f01c2002c189850b222e33f48fa86f9263604e432c86cf05be17c43d4859b011a0a840358fd10f02033a09cc2b511ba07d208ed29b032903ee0cf818880f701ec0c940938c9e338a044d2e900e70e8c00e4045a5ca01141e9404d8caa409a01dc64f203d00be07792530ade13149374001804200bc12583b700760004049804c80774a5401040018076408409d803b005e00841db824b000203bc1f38bbb0da23c7c8518ffb00d301442194001823a008c84790a1213e0bb402b8000805f008494a803b204200ec7c48069168e00ec01783e500e6413404482a921410226771909f10da03ea039c6b1057900be034803b209a42840c282a9005e008c8518057092636ca017c02102c600ba034c021184200ec8108021184200ec850803b004230847c4803b01120084610806925d205ba034c021184201a409d92530a0a1374937856f16ca061c36190eb12aa01ca034d26f0956008461083e3027601a41ea8ae12099042e176813e8113008c17680570042308409d813e8077008433b81410112092c1db803b009b460c0858185035900ee01d8f7500760504044811d00420c6c01183710b0609248139025042204e40df881d110207e4218819d25520f3a01dc1410112008418d804d004603bc5dd83710b0609247c7803b00a23bc2026c1410112047402640978572070c0c5408981123dd40a48089811240940a58097030a02240a082111102409c09c81f91faa4ab4811419d9d724ab476540978112409404481410296404404b9027027208440fc881d203a435c76140978cee31fc04b418581de0de401040df80a23c8a044c1410cee19640c280df009b02240268fff214a42a495c909a830b052c0c29051212606747ff909b07823b9a0cec02101de0ef400d909b1ffe0ca41ca41858282194c0b7c2a903262204043909d1b6e40020a5c31b004505060a08f750282052621e8f6e82830c6c36880210282092c1db83e70045050633b831b029205040119011203a008493784ab01de194c1de8fd5203e1aac11988891d4610641be41418cee0c6c0a081498da200845a38b9b0046017407792530ade49bc01782b107ca166c2cc818906d60bdc301820d07d1050618d81410046424c828802124de12ac0778653077a3ffc84d86ab04662224751841907290506329821105f6213417082a90042008c07792530ade39848d8413f859a05aa085c24b05d60f9430983f10215025e1688fd4811319dc97440738552493c0c2871880e31ee4566404d855200b2024c3910c92183a01dc655058100b604381e7214d008604b803b00920d8404980211e6645240268b470a0a00b40e58023040a3cea01dc021012e00ec0a08f5a8077008404b811d1eb20124795803b1eae0c147ae82f51e7500ee0108f331eaa0a64325803b1e7500860108071012e05047ff40718042025c7ea8071009240047ea82f51edd01c604b8093060a3fdc08e8ff91ff63ff414b80708043008404b83bd00e60504125808906c60fc402691491dce2f2c26e81bb005a05bc0114089812e05048549025023a04fc8524073812e024c1808305204a424c84d90a1052601c632582ac80431c2404b8021010203bc07680a30046014c0398089060a055c038805302960524813414b80a60fdc15d8f8e811340841fb8f8880e7008407781ce80431c2404b819d0042024c1f8804d00e62f2c13a808922920ff400284f90a0a126424786b7055608b42cf833e8043069c0ce8097029600840e98709012e00841258bbb084a18140ab8583049209c432a836d0577195402a82c084e3409c12dc2771e49052e0d3819d0e12025c810908f02960154851811d0caa0bbc000909e834f1c2404b8677009a19dc0ce8709012e052c0d38651177604e40fc841d035709c478341a783f62eec1188f248297025c92984f90da215bc2db83ed24de131c2e8850502960f3c03c8bbb08e61ae440886031722160c42981a70e0200141bb419d804606740118709012e073c12d902721460a8c176802100e618c47c790a7049608140d58755212a1cdc5f9425b812e052c0e9c0930da2114c08e830509ba04ec84f9021211e096c7c441cf8cee008c029838c833b014c32a801c812f025c0718fd481d3099478340e39e760154053c11f047a407a000c2bb0001025e04b8f33014e027c07487970851029e04b80a71eb63cac1548f33196a) (ReplayFast.packedGroup 6 0x1540288f331e0203541ea820f18f903e615b8ccd006604a2066c05b1fb1032e7fd805b019a032c7ec8ff51d7e0e8c37d8f6e8197033402d8fd91fea3afc1d183db130a06bc26e84e7102a032c7ff40cd80b63f647fa8ebf07b602e479980cd18763dba066c05b1fb23fd40668ebf01cf0f6c06a40cd8382033206ac3c7119e443425a8486819b137427388f51ffd03260e0923b15ed02b646881dc81370a9c2ed405b80b63fea035c6cf056e143c29b405b9faa026c02d806b0159031691080b58046015420e826f127902b60568023074606541e2893d21d60f5426e8b7d06863ff2056c65301de2eec78080511b5e24f444984dd01aa494c800406b8ca610d4799806b1d7e0dc4050c213004501ae2188f6f00d646a401183a305da02847808059032a090c12890eb1ffe09245be86f91a8603147fe81f7039a171c2e084cb1959028617680cf1ff101ae00380171e0201446d788a500d6008c1768b7d02d202847fe406b802e3c0410d881500a206544248daf112604d40028027049201aa013c43107ba03040d480c7021e0efc013405b8ca6016c75f80ad1fee064c0bd88a7185202d47998435049e3aa47fc40b581da0d9438d8ffd06e2039202dc0ed0ca60e3c06680b51e66039c008824f00aa194c0648f0100b6008c1768d030692095c39340c9819212140d740e7802e039c78040b581da203405a40e780a203b46d7893d1126229426e80d5219640047fe925301cb2df401140cd8ca610c421a8f33019a46a403940cd81da20347808051000a068c42c80e5049203347fc40e580a2236c062802303520bb40c78164819b005c0668f0081c3014478040b584ca3c0204dcff5013604ec7fc8ffd039244343b380b51d3a3cca05ac01d00ae0144780880d1f6e12ea04dcff501c204ec7fc809b015a00541c78ff70d56084c0bd8023185202d4799812300ba3dbc1d5830681a73afc7ff80e71fed026e3648615077a3afc0728f01002e03e40818ff701a61d2404d83d507fe0a7c26e8e4d078e108c68988cf045a102c87591e50331040e1f081c7028a07e46668f6e81f3005c30a81211ffd0396028815481c304ec32c80e120020bbc0b68ffc81c30e3c30a8bf71fea40047fc82ef071e033c78080171ffe0bbc273883500e20d249498f6f02463cca067c64f019d03561778227047e0652069c6150be6100c3a88926819f014414340cd80a20c442ee40b9886a01541e240b7886a499205ac435232102862a885d0813f0f6425a83c2812f05d446888c70731025615480b4812708ec933822e811b24cc0e086b50105021602e8933012d020e2b885950301017e14982d68087215459e80010d8e22f43a488710e5a39bc14d8327012a105c0de858f031100b6000801b203600b4040806502ae404201dc7e50832232425a839e805b006c7ea8391005a008c0db801b006b3c1c03c901e8037006c00a836307e600b401180010722017c7fa8ff711720f441e780810c2a3fe42e181b700223ff4780805d1e66193c11b81fb1ff6487c01a8043096e0a5c01d827b1ffd017e00d802d0046000402f8083010222e2041c015072206dc008804b00ba020c74983f3000200541ac83cf0b8600d422881570c2a180c26e823106c6137c02182af04aa0dcc1b78905102207e40cb91ad1aa221fc3279111237e4262041c00111720d4c30a8f2080bf005400083911172020430a81b70022421c84180cd1e32012c327805e80ef03f47fc406b8bba3fe200dc02d004601dc00d806b00020e440418fd91ffe4b440db8f01010a3ccc7d391811ff50216028839103a205640d18ffb21861ab48008ff905de3f3a041d25b072241441498b0b042241347d386ad1e8e414c02a828480d7006c03b82d501063f647fb84b51ed6252c0ba87f500d5020e03b925b12b60b0a00dc077005a008c00d8fd9096a48bc7b581d11ee23ccc7d38ffa8037496c040801b077a09dc0dc4079866a022c40281f91856177203bc001208e000401680231fea0b54840839125a206dc0008f190126420a021c391002a000445c808100220fcc1e88359008601e4940405f9ab60cda01fc29503c100ee26c8ccd056e00fc65b40358a8217ac072402d806a00ec0168fd5000222e430a8353204500ee01a83f300760f2409d8316807700b401a801507e60544000839100ee041474983cf01021374288801100be00ec25581db090e44440ba813b258a487c4548b5e80ef00d40a8802d00ee192400a83f300020e4445c83d1079e181404084dd0b86004409d92c500be487c01d88a90956076c3c58783090e0b8467c88f103ee229c6654077806a00b400a83f302a200041c888b907a20f3c04084dd0022017c433803b8b8600541f986e9076a11442118077049a14ca01ac03500760c5a024c6cd009101ae32483910c1e195480086c91ff900d618b9145005a256c91782931102229c8ca402d8002406c01680350c9e420a01ac0011f4e4b24085402d8002421432980010416406a010c293086d0006000802d0045000601a80010a1a008433983cd07a100b601a806b00420004076850d19fa00b486591490106409c7ea902320424074761865103fe041a041c15101060e4400080ed0042028400881a90a1a432c406806b19fa0f4c1e8824b0bd202ec1d292e900ae02140fb80d305e20a9c2a88d28805b)))) (q (q (ReplayFast.packedGroup 6 0x203404f84e9018601447838eab1e360a4c34540bf8df201740e0812b056e333407c88f511ba10bc28a80bf089630942368571065604e2064d04918763b7a061c397102a08248478c011dc5027e7c4833b1de10106064801325d20174020836501ba061406d8f851f1a027c7bd40418192004c9748041018603740c280db89d20bd4849913520a1010640680c925d205dc1388041054e036c12481f681b70db40cc82ef01bd03260e092e902ee017403f80c904a6036a064c05d06ca07045bc812901922bdc0fa842f0e95037684a90a9013e414a03fc1c100ba01fc09e89330272060c0cd8b7505f9030e7c68eb11ef6139c073401380262cf4974817700ba03741b28c93041e030c12483a706da08ec0a340dd80264ba40bb80dd049204ac08982a703ea07e4086808702820576177869c828f4b0c785410d83ea07e4406810d033213a411d865b1e41044e09582db0df22cf40f1805d00de20340cd8087022605067ba8ec318764042089cdb3019a227c274915f2366097c08940dd82560b6c59e805d03ee07cc15381f900de203404380d7854e035c7ba8ec3202213a41ed824481af0a9c6d9889f22be03342748113236606a42a8813e819b4b0c7bd40879dd23e3c61d905280df01bc020c0871eea3b0c0208f06810f36cc44f88a522be047c0288eab02ba3bc2037cee91e4a3e3c020c13500a213a40d84013819a096412492e902ee0174037851f010e0d941078555054e0ae431380dd07aa004c0a0818b0309004e06b80130081021e124818f028e021c0c38185830a40420c3c187258641420c3c2a9084d051e0a3880d06da061c17781970332037e15480df0451066611d8ef0832f340c06f805109ce3aac77881351669063e12c8249054e07bc15c82d3031e021e0a08087012b41348088f7b20a2025476741418282414a0c7c80d26460f541b6818703170bbc6d98d03113e33c406f418784763c92037c2db00ba07048f4806f06ca1554094c2a7027e154409480878282021c0c2c37f2049050696190268253414c80891b309ce4142037c1c1030a03240378128819b0b6c0fb82cf192606140a08739184a0334042418580ba070403f813d027d05f6274888e82ef05b4012405b84ba0b3c6c08cbd00ba05cc98d805b0107050415c873908920d3c041405b80ba070409f80bd00b600e433941739b02097402e8cef0b060a04714416f81c23dbc75f880d18a505b665e82a71faa0596043900082bb13a496a4157852608920aacd59047901ee118807a82a7195481d40f981f204aa0a6d02d21563714857414b816a42ec37540bb8b062e4412c80bb00d905260e180bb05f105161ec83db1dbd050671383dc827f062c2fe818280db0bf4036413d80b615c42f181b48273070402e89330a8e060a03fc5e10bd6146403f40cf8cee033a047c5eb0bc6023a098c3d3038a48da096c0570405033e0878105005a028605083251e6502867ea80a1003f3f54082801f019e3fd207acb3d016a03d409840cfa3023f6200fcebf020a054400f80511e02203405184bb1fee04d43298ff9048e09ac0c9884b054e229c088828f09ba087406783d28257070415b88f516f2134a00ac0150e0d043e0008104821700047f241079e0208dc7fc4105804a3f9206ac4ab1ec5033e21881d4819b16f42b840b9a2ea02041dc8e7b1be247d42d5408381060212056cfeb019e3bfa047c5710a99016e2dd85710bd61462012c05b015a3fec7ea80ed01de023c7b780b905da36fc02b8653173e09440d78249102a002c79986f91ff207cc794823703f2031c7808025018b035c75f408f8c4602e402b82ed011e3ffa05cc0ef0045023e32982a909de023a056c05b015a033205acb3d02f902b60328ff480e313bc038405b80b63fea03bc3d900ed01f61ed807782e6431c1e3925915c100ce28782b7199a00cc065406b824601f400c405b80b603340358f6f00ee3ccc7ea8435018901de05a8fd501420e4c0568ebf1cce3c0493784ab00ed02b636883db015a008c1d181df0f9102b692984dd015a0f1a05acfd5072602d475f8e671e0201446d78f70816b0f6c8008653016a13742778fff0d9e05dc25240b587b60f1c46588cf102643ac6d98e85193501ae7ea806b1e66093c21a865300b6094405a406b9faa016c1c9806b1cce3c0402886530172042c01140b980b60e4c0358e671e02014404d900105de194c09f409b87260e02019c033025901ae0668ebf07b601ac05c8f3280d7033475f83db00b60e4c7ea80d500b201ac0088fff01360414929926f09ba12ac4ea409b9faa0e4c329900105de1ee4082807d0aa21dc44b58975218e229c6e7809b051d01f60e0805912662c24190807d05fa0d1c05e40d581aa0416162802281ab3afc1c991a901963ffc06a8381200103561ed865305de1f7c57081b309ba106a065c6cf0a1e175a02dcffb1fea032c32980d500b63f647b784e910d6462c7fb8ffd0aaa083c6498105167a36640ae83d50d5e0b7483041058aaa324c1a683df057203740a6815281bb15541698c93041e360c32380dd24f5035606a8ff4820710d449e40d581aa0e8c02d8d891fb1035606680d5019503e615b830d199a03e498e80330566070413040d58ca603547ff8d89009601540288f331e02070406b80bf086209cc0618ff681ab139c89a8ff7003a) (q (ReplayFast.packedGroup 6 0xa9c12e80130cae360416d8c9300e2002403f860d00ea1be488d81430f9e18e439586a70a3614ec1c2816f157208bc3fd86f280eb009465e82a70112004c012800900fe0034306807505b632f4153825d059e0bdc042855100f63dbc28f84e910b628c410e910880f7097416792d901b101d612e8c9305b632f415382cf1b02038403a86f92236050c3e785530c721cac0018f2909ba23c417b896d091501d60708c9300ea01ea03fccbd054e0044025805d00f706544bf80228013097464982db197a0a9c6c0800900e601ec03f808980460e8c340407f84ba0b3c17b8063195d01ee07080750d02008a039c6570596454a038c25d192632f4153838f101a184c07086ad00ea008c176809280db09240b340638382389a022c4ab1525007e06790048027004c00f80728027007c80d801f00264b1c161402185de0232009c01302a2477c00fc021252a02240228021252a004c032802d003e404403280eb252a018c829802d00ca0bbc7bd8ecf05260a34452889d107e43ec7b18341095612dc82480b5209d018e0168065012a414a00fc01f1fbd011603880630026008494a8045025e03c408483d502a24ba40518081117201fc0368ec3203a07fc64d881306e901b604088b905de18cc1db91f5045a04bc003800b052601b414680b90846229444e84ab099e20fc87d87930a7203fa022d2e90146020445c8045011e0c5401182a30ab601ec9748f10811f03ac2c18249011e0b0c810408f8586407481280d1203d01fe16184ec80e3004c010808111724a540508ffa80c7008494a92e9204e0b0c800405b85e61dca010c01300ca008402d903d0026018c02b80650d8a254a031c01300ca018c6c081f920220574829406380260194808801300ca1b140119053209a03ac1778f7b02360a4c2748071209e0a3482888a52222030c04784868043008402d80d720e500860108cbd00b6004c0318151062a0a8c03f85e7204e0bcc0788cb9024a40942738cec80ff32f4153867701320bb414788a1218632a403f86550ab61e744bb80af0ee2139c271822b024d01fe65e82a705da0a3c44f90c722be229488880bf00ae3e3c88d807e80c736040fc8cbd054e097432e804d09da201c0288f0700c63b0c19890e080c713a4031835d048902fe65e82a709d2168c68f81a9095623f4199843122b5008601080bf00b6035e80a8dc520d50086974885f017e4ba402d8013004213b481083ab203d032625592f5066502fe02d80bf2032064483e40bfa5d2004c42f92f921460eac84e405b9fca004c0829001017e054465e82a7002632e402d40bf997a0a9c12e80bf1fa903160708dae817f02fc0058db3113e457c25d84e90b4604440d48135018a02f205fcfd501c2195417780bb820e306a046c233066a201411082490119024e1c4828e811f12ac01e405b80b63f92043c0251fcd01d604381c100e902360bf831902d5021e0fb82f9069e01d602e83dd017a2b440f9403d8df20b6c59e81bd03c500de0fc808b2105004e01b8013252a00f40a69004807b004c94a8037007a033a01bc03700ea004a03dd021204a409c3dc82f319ed01d694a80be8087014403d4037802601748ba9295006e03e404392e9008601ac0168ec320223dd425a802b203a01d41ea8aef073a137446488bd1082408c14c8f6280eb21540168ec307a20f3c26e85e9090e239c41c8f6305220a641ad902280d72034074404380264a5402e9175006e03e437c91f50fb200b4043925b00d60a4c0168ecf1ef6414c177828d114a227441f90fb1ec60d0425b90490e86010c827406ba52a4ba4406806b00db0a4c177828d113a43ec452911121d6371403683f100ea01a4755407586824b2c0ca406d87a213748df865900ea4262035c80d05263c940288092806f004c0168087252a0e4497480d7006e023c046841500da01ac81284eb1ee901ae03592470369023e1e8808d89ba01b68cf9010806f0174009802d101a0edc064880d00ba004c01683cf088a00dc2a780bb0bd634ec2b8833f02920ce201bc3d1076e203402e802d07220704278808d011e01b45bc831d06420c7c0a78373121e04fc2fd803701e5035e009929525d20b0c04340c987e20fbc06483cb036a02ea064c39104f204c2043c01300df4a54020c0cf1ff5004e020801325da3f9401090148083004c9768fe505864062009c0131fea4b1c0204013810e004c1d1806f019232f415380d70caa254a06bd027071209f2064c013017f4ba404fc3a312a501be01186f9004a4a4c12e8cbd22360a9c03740878026021c039d2c700e5021e00983a30112008c65e82a700ff1a042ec8161204901be8008f6f05e605f475f81690eb63c0202dcfd520023ffc273879c802705dc02e801304ba32f46c082a703f201bc1b28c9300b6446c0bc82a700fe13a406186c501ee013203fd2870185016e009806f04ba324c02d406f802636040fc8cbd054e05dc03f911b02f236040fc8cbd04ba0b3c037880d00ba021c32a80c305b6035a037ccbd054e01ba03fc07f0025020e2778ae3229e047203fc25d059e32f402e807f01050086177802080830b0c80d4013802605dc01ed0852116406c14982ef0079004e974817700ba004c02080bf013e0d94061c0c301b640749619048813f027c06180c901b721ac066c2c32021030e0668f74813f) (ReplayFast.packedGroup 6 0x9488d8f6f1b0207e4003839300323f640158ebf1cce0312015c3db19350066406810701c23a947fc400f9e0e000480a83931cce2034761901100fa00c43659022801b194c0a9400b800e0004005800f001a0204077802309a2041400c901f025a408200cc00701021344077802302760d12006c0191b0207e401680191b0207e465e82a700162dcc0078007003232f41539145041605ac01182e10ade00348d84019800e003c0058001020a00ac80f902103b243ec00c901e80570d7c00386d31102229c459909b23423e1c072839324a649bc2b781c10136142427e83831725003e005800f197a360415381f9005600b61d08fd480574b141728164801f002c0038001020a003c974901f0326220400cc2332349003e9748193114e064484e82ef21e5002e0059099204606447fe400b800e0004240800f0032002c0778023075a04140159015203e40940fe90210c96015c11981a51b5e43ec44981e9044607e412481f1054e020a015c0070002003c1d6810501de008c076802b21363e1c149813b061500ae00380011b92041200cc0190056003c80f80070726000480a802d20221b2c327833500fa3b0c73387e51e0d00b600384cb101a49bc7838023009e0cb2015c65d00c5007e6db904a8033003c00386cb00020e4c7ea8ff91fca009412e865709a2475461984df228a44dc7ec820b05f2025c011807b157d003e0078d8103f2006400f83a08053000431b821e803f006496282c2803305b4007c019001e001c3658393003e00a404091728053001c9748001072619643078029202a01dc80e402980020f5c0149073004241aa014c175072601f413383d90751007e00386cb072618448b94019801e4ba4066800700271b2c1c9861522e5003e0878007801e420c00380130052003c82392950032007c92f8f83005a3b7480d8135052636dc43c887f102a20fc5ff80ff210212fc07a9086801f001c007802b006a496c80f40358052412c015c013000e4a54014801924be003c01580650276058c7bd8065005a0e2c76782931b6e04d4156887f209220fc07a8034805700e400980070032003c016925f0df247d492d8ec31eea12d401580fd203a3c1c16d8b3d10aa01640f18155074600dc1fc84170bd20fd41ab40398052001c0098019005a003c92f9295027640447678f7b209a372401182931b6e04d4156887f209220fc01c80358c6a03fa00cc0192106003c00c8191203500660148007252a04ec00c823920950066003802d001e08cc0038029252a04ec00c808100ca058c7678211011620140fc81ff03ea07cc824824904b2094c1f4822307d61d4c1d180eb057100660038029001e4a5401a80190322404481083c1203900d61de8ee303b201e487d8db706f9006600980070052003c94a813b0ebe00648088e111c2a0cd40ba8881100a305c02b807e8033003c1198013000e00a41c88dc9004601740088019006a01ac1548d7280d7496c8284035a4b63dea014c007252a00a405180811172003c031901f20423b0c80e8309042100a6007880d006a00a400740378ad20bdc07d4029800e4a54031400f80de001a004c3a3023d001e003901b000e002432e8ff4801300a4003c009002600dc00390151faa36040fc8081001e1ab41d690252046139c32d4007801200dc03a865d0102004c00786ad075a32f41538065228a082c01180071b9a296c7f140078102001c0758f6f09d204846b6900c806f00dc80a8037001201948088009006e021467a806b00ae01c40a88cb91aa208cc80f4071a04a02040038a5b02f605d425590c3123a234419983bb07aa104c810901f126208cc5fa406b99ea008c075803b1ee900de08280710012041403280130ebe04ec01b808700d613a40ba85d50ec223448888be3091614bc22d85a91c6238b42be40879b92412a035c191081900de09d8009020a00dc01dc4e902ea1d8446880c8806f3c440c892d6801301ac004803b006e3602035c0091fe900ee004901b001200a6043819121050026004801300d636040fc8fd5202a407c32782330052408c01d9011101a06aa01dc1f90966246c5d583db203a083c76140299faa08cc6c081f903d221fc01483a325c500a61198d8103f2475480881e910f2457c40a90c70c9e32f4153825d00ba00ec783807b1eea3e442d1901d0352083c05e8ec3018e0f6c014406b801201ac0094085804a3f4a035c13b013e04ec0ba81511c2a38443af806b202201fe25a836680eb36040fc8cbd054e352c7f240398df2017416d8b3d0e92184401e81e305ee1bfc3d38327007206243bf814a801300247f28071832241aa00cc2db00ba07048f484f105ee078c0c0819b003100e625582db167a139417b829124922c2c2a88ca68013002432e803880c704ec161403982760b0c004400d84ba018a004c025002600248a2807100ea00341058022801b4c6c009865709be0974167838f0c1a181c0068c510f9e0be465e82a71b020bdc03d81c111b6021412080bd030211042a885690eee00e497f893902be151429d84dd157244245178215144d01d612e865718a21f3c03a4071a28a097432b8c510f9e137c17c8cbd054e01c400881230096016401182ed017501d67fc864f01a501c612e865718a21f3c00280711cce0d9407087a11fb101c665e82a702e60222004c025197a))) (q (ReplayFast.packedGroup 6 0x9600a84a480230054008401f802a062200ec0151019005e1768030802b001c077801c8027004c00080092029004e0008013002a03bc011800904023f92009c013006e1d7c30a80010056005c21080250c6e007c005402b806e0004004802905de0a0c0564013802600dc38d86cb0c2a132c0009205022a0ecc00b85510b7600240058003007200f41f1840711360304124825d020a00ac01482ef005e00d4448402b80563c1201cc013099618541d9853d022a16ec01b875f0aea00e42c98bb48027132c30a86cb23e60c8c2c880370ebe432c47780ef0aea170400988fd0005004e01b875f002500e601b875f0c2a132c0008115051602c201bc037000200248394037899649bc00e402b805608ea01ac02b0edd00ce0158d50806300ac867402f8056089a00ec3a3003900b67338393000d007600e802b827600ac4ef92950012381a015c099000500860108ed6803f019c283801e804b1c1c90284cb05fe03bc2108025077100a60288f12804f00048374025881e178c29e8575064500867a68e671e29007e00b8028800b0014017401b81da00ca004c0090005002e0058002800f001c001400f81aa3b52006c2330679000e00680031e650036013800380323cec00780190006277c0158c7f07ae3bba001c0191e76003400c80030f2e4b0a001c019001a000c7a881510ebe0a4c25a8acf1b5236941b3400d801a006479c81911e9100660128018801b006c0068f3a8037003400cc05506f5003600c801b0042003c006802d004603bc00a80551b5e21fc452801f0cd500b60298e09114a21fc335820b003e4754962401b801a0084007838f003603bc183804b071900860128f5100560094007800d00623d544ef82c9004200b2018c38f1eae00c40db8c911e56296401d40319eae055c777402d9eb247547ae401f865a248a00dc0551b5e229400e8e49026d003e0078f3b0036003c8088bdb203d006e099801b001e013200dc01b001e475421f401b801e408c80f823300aa0a92007c00f00330a4c0b8400f8036003c001800d00aa0064077801f00aa1b2c018802c803f01546d7887f03a2232400c839324a649bc26e84ab020600d4619801f028a0e7201acdb7212d006636580ef0c2a132c00c85d124de154412d865505de1002018c6cb003a19347708355209500b682983551dd1003e006800f005a01546d7887f1b6e420a016c05503a22324196904b1dc212d4549400f801a006c007802d03a24b1c0c9402d80aa36bc8ea81dd2109003e0078055065a02cc8ea90968037006c7ac829502e1006e02a800d1b5e22940168295003643ca016c055065a4262001c02b005a3cb402a8003066a3e92016c02b1e7600ac006901f1c12224c43f81188057008c01583a3244500ae00680231c120bb445282930519006e0f282190039003e02a81af104e074449b88d3086a194c12780a5016e2e3c34482e7015500360078fd5001e00340ad8f32801b003c0069000801f003c79d842b001e0034813400f801e1954161400f804a3d74006c00f001a3f52007c0e3001b00347f2800d001e3d2a00cc0170e0d003e0068055051241aa006c02b00323ccc007801b001a0eb4000881f1d5e3d5c7aa80a304663d4c1d78db4801f00047a8400d803602041c8800d0146003c3568f5b1eb23abc7a9832f05d23cac17683b0801f0034051801b140a00c4007401980560004968802d1fb200ac01680a300320eb40204019826600047fa805501023ff40248ff71ffe047c4a58018805b0004968802d006a0eb409d8055209a412c08f9270806b0004968805505b2413a016c02d075a10ea018c2a7115a0682016c0550146006c16c8ee521222adc134402b800200ac7a88f33003600b492d8f46805b00b48ea8031002e2eec2b08023001e0a9c95e8f5480633bbc03c8f54805b00b400b8bbb0ac2008c1768eaf1eb20ba47a9402d9eb200fc777402b804a009e8a28132804b015402f4019852e2c1a007c09d03ed00360008f591e8e3ddc7a84009800e002c0068019004a002400780ef0746029a007c0070016003400c800919ea1b3c1c9800f1e0e399c4068ec300fa4042007c0090016001c006801919ea0f5c012400d8016001c367800d0b1619240778009001e36040fc802307463f54813805b203d003e00580070d9e003432c858a801b001c0058009001a01347ea800f202200d47ba8d8103f232f415386cf0726009c0288f071cce3b0c1ed82451936137440a84a511820112013c6cf0055003e0048fd51b0207e44068f07203e014414e8e38801b001c0058009004a0034013902705e6010c783880d001d009e004800d004a001c00580351eea008c013800fa0220034367800f00570e4c6d7835510fe3b0c7338f0700da08ea007c051001d009e02e880d07363c1c761823100a204d40ca82a50476086c424902304922054013895f21950026003800b00120064012800700c600661c9825d1b02195c3e7807318a10026003800b00120064367804680330064163802c8033006400383931cce081a00cc0070016002401680191b0207e40158ee920a60f6c018402b8056002201ac091006646a200cc0191f1d00c61718e5e805b002497482c28057203413840198122032c8d440098016009465e82a7000e4004177828f113e229445088152186006407780088033) (q (ReplayFast.packedGroup 4 0xc00090148007001400580030726006c00a8090800b00240858293000a00047d18de504660042002c02f000a000c0008011046600340f68029074621fc015926f107e003a008c00120d500160028003005a00441c98019005e000417082ed00460174937856f0956007c0c6801303da08cc10b82630041004e43f883f02010046001806100a208c481a905d00660b84011805d24a615bc695801f1c1a1e1a002c013000600041c9801100a208c481a905d00d200cc17082a71a7e3ef483f8005002900460138013000600bc1c9801d054e07d40fb81f90492009402c802b002207ac43f887b10fa20fc86190eb002e43cc17082ef00620014011403180023b6c81482be804b0004001839303d621ec43e90c321d6005c8798ef705c20bbc00a80051e2d00760018001003a00ac13f401da19a229c009800b000600bc000894503f2360400e8ecd02b23b6200ed0cd113e457c3678117004a4b52009c003003a00c401a81f903ea0a9c1178013000221ba01ac013000221bc001801d04da00c60008028805f00040048f80805b000c6c081f9197a0a9c12e80010012002c7f2906b202a00b4119907303d243f46d9402d805a13441a887cf180a1e7c11684fb1ca9009626e84ab0049005600a91a680430054010402d802a02a2015c0150059) (ReplayFast.packedGroup 0 0x70012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41382 : (runProg 6 (evenMask 217) (s41382,get4 s41382 0) p41382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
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
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s41382 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3326,(R (R (R Z7545 u37 37) u82 82) u101 101),(R u1 Z14 1)⟩,⟨(R Z1010 u19 19),Z4227,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1857,Z5293,Z1857,Z1857⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6384 u82 82) u118 118),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z287,Z3496,(R (R Z7797 u37 37) u101 101),Z287⟩,⟨(R u96 Z1244 96),Z4663,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z5480,Z2083,Z2083⟩,⟨Z2807,Z6652,Z2807,Z2807⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3739,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R Z1516 u85 85),Z4912,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2224,Z5751,Z2224,Z2224⟩,⟨Z2995,(R (R (R Z6951 u37 37) u82 82) u101 101),Z2995,Z2995⟩⟩,⟨⟨Z665,Z3879,Z665,Z665⟩,⟨(R u96 Z1656 96),Z5107,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),Z6020,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3146,(R (R Z7362 u37 37) u101 101),Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z160,Z3373,(R (R (R Z7708 u37 37) u89 89) u101 101),Z160⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4320,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1963,Z5369,Z1963,Z1963⟩,⟨Z2648,(R Z6518 u89 89),Z2648,Z2648⟩⟩,⟨⟨Z310,Z3557,(R (R Z7813 u37 37) u101 101),Z310⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4736,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2130,Z5537,Z2130,Z2130⟩,⟨(R Z2835 u115 115),Z6706,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z550,Z3793,Z550,Z550⟩,⟨(R u96 Z1548 96),Z4959,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2240,Z5812,Z2240,Z2240⟩,⟨Z3032,(R (R Z7013 u37 37) u101 101),Z3032,Z3032⟩⟩,⟨⟨(R Z719 u74 74),Z4023,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1749,Z5143,Z1749,Z1749⟩,⟨(R u112 Z2390 112),Z6096,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3182,(R (R (R Z7436 u37 37) u89 89) u101 101),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3420,(R Z7736 u118 118),(R Z188 u67 67)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4447,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2013,Z5413,Z2013,Z2013⟩,⟨(R Z2676 u115 115),(R (R Z6570 u37 37) u101 101),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3633,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1424 32),Z4767,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2157,Z5640,Z2157,Z2157⟩,⟨(R Z2890 u118 118),(R Z6805 u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u10 Z581 10),Z3831,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u32 Z1581 32),Z5056,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),Z5862,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3073,(R Z7124 u89 89),Z3073,Z3073⟩⟩,⟨⟨Z761,Z4087,Z761,Z761⟩,⟨(R Z1786 u51 51),Z5192,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2431 112),Z6270,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3228,(R (R Z7461 u37 37) u101 101),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z247,Z3452,(R Z7760 u118 118),Z247⟩,⟨(R Z1198 u85 85),Z4547,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2041 48),Z5436,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2743,(R (R Z6606 u37 37) u101 101),Z2743,Z2743⟩⟩,⟨⟨Z400,Z3679,Z400,Z400⟩,⟨Z1466,Z4812,Z1466,Z1466⟩,⟨Z2198,Z5707,Z2198,Z2198⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6858 u37 37) u101 101) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z634,Z3861,Z634,Z634⟩,⟨(R u32 Z1636 32),Z5072,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2318,Z5954,Z2318,Z2318⟩,⟨Z3107,(R Z7166 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4151,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,Z5253,Z1828,Z1828⟩,⟨(R u112 Z2472 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7528 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R (R Z7558 u82 82) u118 118),(R u65 Z23 65)⟩,⟨(R u83 Z1022 83),Z4243,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1863,Z5305,Z1863,Z1863⟩,⟨(R u113 Z2515 113),(R Z6396 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z291,Z3515,(R (R Z7801 u37 37) u101 101),Z291⟩,⟨(R (R Z1275 u9 9) u17 17),Z4703,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5491,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2813 u51 51),Z6664,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z522,Z3759,Z522,Z522⟩,⟨(R u32 Z1520 32),Z4924,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,Z5779,Z2228,Z2228⟩,⟨Z2999,(R (R Z6987 u89 89) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z669,Z3883,Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5123,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2362 48),Z6032,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3155,(R (R Z7373 u37 37) u101 101),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3385,(R Z7712 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1095,Z4355,Z1095,Z1095⟩,⟨(R (R Z1973 u101 101) u118 118),Z5374,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6532 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z323 u3 3),Z3572,(R (R Z7817 u37 37) u101 101),(R Z323 u3 3)⟩,⟨Z1376,Z4751,Z1376,Z1376⟩,⟨Z2135,Z5557,Z2135,Z2135⟩,⟨Z2840,(R Z6720 u89 89),Z2840,Z2840⟩⟩,⟨⟨(R Z559 u67 67),Z3799,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),Z4979,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z5832,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3044,Z7024,Z3044,Z3044⟩⟩,⟨⟨Z724,Z4039,Z724,Z724⟩,⟨Z1753,Z5147,Z1753,Z1753⟩,⟨(R u48 Z2403 48),(R (R Z6139 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3194,(R Z7442 u89 89),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3427,(R (R Z7742 u37 37) u101 101),(R Z192 u67 67)⟩,⟨Z1148,Z4467,Z1148,Z1148⟩,⟨Z2023,Z5417,Z2023,Z2023⟩,⟨Z2681,Z6580,Z2681,Z2681⟩⟩,⟨⟨Z354,Z3641,Z354,Z354⟩,⟨(R u32 Z1431 32),Z4778,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2168,Z5651,Z2168,Z2168⟩,⟨(R u113 Z2924 113),(R (R Z6834 u89 89) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z613 u74 74),Z3847,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1601 96),Z5060,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),Z5866,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3080,(R Z7132 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z771,Z4103,Z771,Z771⟩,⟨(R (R Z1791 u3 3) u51 51),Z5209,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2435 112),Z6278,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3234,(R (R Z7465 u37 37) u101 101),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z261,Z3458,(R (R Z7770 u37 37) u101 101),Z261⟩,⟨(R u32 Z1212 32),Z4579,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z5440,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2750,(R (R Z6614 u37 37) u101 101),Z2750,Z2750⟩⟩,⟨⟨Z405,Z3699,Z405,Z405⟩,⟨(R u21 Z1480 21),Z4853,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2204,Z5733,Z2204,Z2204⟩,⟨Z2979,(R (R Z6862 u37 37) u101 101),Z2979,Z2979⟩⟩,⟨⟨(R Z643 u9 9),Z3866,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1644 96),Z5084,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2331,(R Z5986 u89 89),Z2331,Z2331⟩,⟨Z3121,(R (R Z7309 u82 82) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4171,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1843,Z5260,Z1843,Z1843⟩,⟨(R u112 Z2476 112),Z6328,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7533 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3341,(R (R (R Z7689 u37 37) u89 89) u101 101),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1034,Z4263,Z1034,Z1034⟩,⟨Z1870,Z5312,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3522,(R (R Z7805 u37 37) u101 101),Z296⟩,⟨Z1307,Z4719,Z1307,Z1307⟩,⟨Z2113,Z5501,Z2113,Z2113⟩,⟨Z2821,(R Z6678 u118 118),Z2821,Z2821⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3763,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z4930,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2232,Z5785,Z2232,Z2232⟩,⟨Z3018,Z6998,Z3018,Z3018⟩⟩,⟨⟨(R u10 Z677 10),Z3975,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5127,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2376 112),(R Z6048 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3163,(R Z7378 u118 118),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z180,Z3394,(R (R Z7718 u89 89) u118 118),Z180⟩,⟨(R u21 Z1101 21),Z4400,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1977,Z5393,Z1977,Z1977⟩,⟨Z2668,(R (R Z6539 u37 37) u101 101),Z2668,Z2668⟩⟩,⟨⟨Z334,Z3614,(R Z7834 u118 118),Z334⟩,⟨(R u83 Z1395 83),Z4755,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u10 Z2143 10),Z5582,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z2864,(R (R Z6771 u37 37) u101 101),Z2864,Z2864⟩⟩,⟨⟨(R Z564 u67 67),Z3820,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1570,Z4988,Z1570,Z1570⟩,⟨(R u48 Z2254 48),Z5848,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3050 u115 115),(R Z7085 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z739,Z4055,Z739,Z739⟩,⟨Z1757,Z5167,Z1757,Z1757⟩,⟨(R u48 Z2407 48),(R Z6152 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3207,(R Z7448 u118 118),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3436,(R (R Z7746 u37 37) u101 101),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1173 u19 19),Z4511,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R Z2027 u101 101),Z5427,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u49 Z2692 49),Z6590,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z377,Z3649,Z377,Z377⟩,⟨(R u96 Z1445 96),Z4799,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,Z5671,Z2183,Z2183⟩,⟨(R u113 Z2936 113),(R Z6843 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z618,Z3852,Z618,Z618⟩,⟨(R u96 Z1605 96),Z5064,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,Z5870,Z2295,Z2295⟩,⟨Z3092,(R (R Z7145 u37 37) u101 101),Z3092,Z3092⟩⟩,⟨⟨Z775,Z4119,Z775,Z775⟩,⟨(R (R Z1815 u67 67) u115 115),Z5224,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),Z6290,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3249,(R Z7480 u118 118),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3464,(R (R Z7774 u37 37) u101 101),(R Z269 u2 2)⟩,⟨(R u32 Z1219 32),Z4611,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z5453,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2757 u50 50),(R (R Z6620 u37 37) u101 101),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3706,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1485,Z4873,Z1485,Z1485⟩,⟨Z2210,Z5743,Z2210,Z2210⟩,⟨Z2986,(R (R Z6924 u37 37) u101 101),Z2986,Z2986⟩⟩,⟨⟨Z648,Z3870,Z648,Z648⟩,⟨(R u96 Z1648 96),Z5094,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2342 u101 101),(R (R Z6000 u37 37) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3131 u57 57),(R (R Z7315 u82 82) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4183,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1847,Z5264,Z1847,Z1847⟩,⟨(R u112 Z2480 112),Z6348,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3318,(R Z7537 u82 82),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3355,(R Z7704 u89 89),(R (R Z87 u74 74) u82 82)⟩,⟨(R u21 Z1051 21),Z4299,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1943,Z5348,Z1943,Z1943⟩,⟨Z2628,(R Z6510 u89 89),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3542,(R (R (R Z7809 u37 37) u101 101) u118 118),Z300⟩,⟨(R u10 Z1327 10),Z4731,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2121,Z5506,Z2121,Z2121⟩,⟨Z2828,(R Z6688 u118 118),Z2828,Z2828⟩⟩,⟨⟨Z542,Z3769,Z542,Z542⟩,⟨(R u32 Z1534 32),Z4939,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,Z5794,Z2236,Z2236⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7009 u37 37) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z695,Z3999,Z695,Z695⟩,⟨(R Z1734 u2 2),Z5139,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2386 112),(R (R Z6072 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3175,(R (R Z7406 u82 82) u118 118),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z184,Z3412,(R (R Z7726 u89 89) u118 118),Z184⟩,⟨Z1113,Z4431,Z1113,Z1113⟩,⟨(R Z1999 u37 37),Z5409,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2672,Z6560,Z2672,Z2672⟩⟩,⟨⟨Z342,Z3618,Z342,Z342⟩,⟨(R Z1409 u89 89),Z4760,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2150,Z5603,Z2150,Z2150⟩,⟨Z2876,(R (R Z6795 u82 82) u89 89),Z2876,Z2876⟩⟩,⟨⟨(R u10 Z569 10),Z3827,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u32 Z1576 32),Z5007,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),Z5853,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3055,(R Z7118 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z743,Z4071,Z743,Z743⟩,⟨Z1762,Z5185,Z1762,Z1762⟩,⟨(R u48 Z2411 48),Z6166,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3222,(R (R Z7453 u37 37) u101 101),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3445,Z7751,(R u65 Z221 65)⟩,⟨(R u83 Z1191 83),Z4535,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2032 48),Z5432,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R Z6601 u37 37) u101 101),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩⟩,⟨⟨Z382,Z3658,Z382,Z382⟩,⟨(R u96 Z1452 96),Z4805,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2187 u74 74),Z5697,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2962,Z6852,Z2962,Z2962⟩⟩,⟨⟨Z627,Z3857,Z627,Z627⟩,⟨(R u32 Z1627 32),Z5068,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2311,(R (R Z5922 u37 37) u101 101),Z2311,Z2311⟩,⟨Z3101,(R (R Z7149 u37 37) u101 101),Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4135,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,Z5241,Z1821,Z1821⟩,⟨(R u48 Z2463 48),Z6311,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3261,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z281,Z3489,(R Z7788 u118 118),Z281⟩,⟨(R u96 Z1235 96),Z4635,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z5469,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2789,(R (R Z6628 u37 37) u101 101),Z2789,Z2789⟩⟩,⟨⟨(R u10 Z478 10),Z3724,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1508,Z4904,Z1508,Z1508⟩,⟨Z2217,Z5747,Z2217,Z2217⟩,⟨Z2991,(R (R Z6938 u37 37) u101 101),Z2991,Z2991⟩⟩,⟨⟨Z654,Z3874,Z654,Z654⟩,⟨(R u96 Z1652 96),Z5100,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2347 u101 101),(R Z6010 u118 118),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3137,(R (R Z7348 u89 89) u118 118),Z3137,Z3137⟩⟩,⟨⟨Z989,Z4211,Z989,Z989⟩,⟨Z1852,Z5272,Z1852,Z1852⟩,⟨(R u112 Z2484 112),(R (R (R Z6372 u37 37) u82 82) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3322,(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3327,(R (R Z7547 u82 82) u118 118),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R Z1014 u19 19),Z4231,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1858,Z5298,Z1858,Z1858⟩,⟨(R u113 Z2507 113),(R Z6386 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3510,(R (R (R Z7798 u37 37) u101 101) u118 118),Z288⟩,⟨(R u96 Z1245 96),Z4667,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z5484,Z2084,Z2084⟩,⟨(R Z2808 u51 51),(R Z6654 u118 118),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z512,Z3741,Z512,Z512⟩,⟨(R (R Z1517 u85 85) u89 89),Z4916,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2225,Z5752,Z2225,Z2225⟩,⟨Z2996,(R Z6952 u82 82),Z2996,Z2996⟩⟩,⟨⟨Z666,Z3880,Z666,Z666⟩,⟨(R u96 Z1657 96),Z5110,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),Z6024,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3152,(R (R Z7370 u37 37) u101 101),Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z161,Z3375,(R (R (R Z7709 u37 37) u89 89) u101 101),Z161⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4335,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1968,Z5370,Z1968,Z1968⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6522 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z315,Z3559,(R (R Z7814 u37 37) u101 101),Z315⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4742,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2131,Z5540,Z2131,Z2131⟩,⟨(R Z2836 u115 115),Z6708,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z551,Z3794,Z551,Z551⟩,⟨(R u96 Z1549 96),Z4961,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2241,Z5813,Z2241,Z2241⟩,⟨Z3035,(R (R Z7014 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨(R Z720 u74 74),Z4027,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1750,Z5144,Z1750,Z1750⟩,⟨Z2399,(R Z6116 u82 82),Z2399,Z2399⟩,⟨Z3184,(R Z7438 u89 89),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3422,Z7738,(R Z189 u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4455,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2020,Z5414,Z2020,Z2020⟩,⟨(R Z2677 u115 115),(R (R Z6571 u37 37) u101 101),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R Z351 u67 67),Z3635,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1425 32),Z4769,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,Z5643,Z2164,Z2164⟩,⟨Z2891,(R (R (R Z6831 u37 37) u89 89) u101 101),Z2891,Z2891⟩⟩,⟨⟨Z590,Z3832,Z590,Z590⟩,⟨(R u32 Z1582 32),Z5057,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),Z5863,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3075,(R Z7125 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z764,Z4091,Z764,Z764⟩,⟨(R Z1787 u3 3),Z5195,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2432 112),Z6272,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3229,(R (R Z7462 u37 37) u101 101),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z249,Z3454,(R Z7761 u118 118),Z249⟩,⟨(R u32 Z1206 32),Z4551,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z5437,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2744,(R (R Z6608 u37 37) u101 101),Z2744,Z2744⟩⟩,⟨⟨Z401,Z3680,Z401,Z401⟩,⟨(R u21 Z1474 21),Z4817,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2200,Z5712,Z2200,Z2200⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6859 u37 37) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z638,Z3862,Z638,Z638⟩,⟨(R u32 Z1640 32),Z5075,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2319 u37 37),Z5958,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3108,Z7297,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4155,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,Z5257,Z1834,Z1834⟩,⟨(R u112 Z2473 112),(R (R Z6319 u37 37) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7529 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3335,(R Z7561 u82 82),(R u65 Z28 65)⟩,⟨(R u83 Z1023 83),Z4247,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1865,Z5306,Z1865,Z1865⟩,⟨(R u113 Z2516 113),(R Z6398 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z293,Z3517,(R (R Z7802 u37 37) u101 101),Z293⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4711,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5492,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2815,Z6668,Z2815,Z2815⟩⟩,⟨⟨Z531,Z3760,Z531,Z531⟩,⟨(R u32 Z1521 32),Z4926,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2229,Z5781,Z2229,Z2229⟩,⟨Z3005,(R (R Z6993 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨Z670,Z3884,Z670,Z670⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5124,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2363 48),Z6038,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3156,(R (R Z7374 u37 37) u101 101),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3388,(R (R Z7713 u89 89) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1096 21),Z4359,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1974 u101 101) u118 118),Z5377,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2665,Z6536,Z2665,Z2665⟩⟩,⟨⟨(R Z326 u3 3),Z3579,(R Z7823 u118 118),(R Z326 u3 3)⟩,⟨Z1383,Z4752,Z1383,Z1383⟩,⟨Z2136,Z5562,Z2136,Z2136⟩,⟨Z2841,(R (R Z6723 u37 37) u101 101),Z2841,Z2841⟩⟩,⟨⟨(R Z560 u67 67),Z3800,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),Z4984,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z5833,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3046 u115 115),(R (R Z7060 u37 37) u101 101),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z735,Z4043,Z735,Z735⟩,⟨Z1754,Z5152,Z1754,Z1754⟩,⟨(R u48 Z2404 48),(R (R Z6140 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3203,Z7444,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z194,Z3428,(R (R (R Z7743 u37 37) u101 101) u118 118),Z194⟩,⟨(R u21 Z1151 21),Z4471,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2024 u101 101),Z5418,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u49 Z2682 49),(R Z6582 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,Z3642,Z356,Z356⟩,⟨(R u32 Z1432 32),Z4779,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,Z5652,Z2170,Z2170⟩,⟨(R u113 Z2927 113),(R Z6836 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z614 u74 74),Z3848,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1602 96),Z5061,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z5867,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3081,(R (R Z7137 u37 37) u101 101),Z3081,Z3081⟩⟩,⟨⟨Z772,Z4107,Z772,Z772⟩,⟨Z1796,Z5211,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z6282,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3235,(R (R Z7466 u37 37) u101 101),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z262,Z3460,(R (R (R Z7771 u37 37) u101 101) u118 118),Z262⟩,⟨(R u32 Z1215 32),Z4583,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5441,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2754,(R (R Z6616 u37 37) u101 101),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z443 65),Z3701,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1482,Z4854,Z1482,Z1482⟩,⟨Z2205,Z5734,Z2205,Z2205⟩,⟨Z2983,(R Z6887 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R Z644 u9 9),Z3867,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1645 96),Z5089,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2333,Z5992,Z2333,Z2333⟩,⟨(R Z3126 u57 57),(R Z7310 u82 82),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4172,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1844,Z5261,Z1844,Z1844⟩,⟨(R u112 Z2477 112),(R Z6330 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7534 u82 82) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3351,(R Z7696 u89 89),(R u65 Z62 65)⟩,⟨(R Z1041 u82 82),Z4275,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1924,Z5314,Z1924,Z1924⟩,⟨(R u113 Z2551 113),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z297,Z3524,(R (R Z7806 u37 37) u101 101),Z297⟩,⟨(R u10 Z1315 10),Z4720,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2115,Z5503,Z2115,Z2115⟩,⟨Z2822,(R Z6680 u118 118),Z2822,Z2822⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3764,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z4931,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2233,Z5787,Z2233,Z2233⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7001 u37 37) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u10 Z678 10),Z3979,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5133,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),(R Z6058 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3165,(R Z7401 u82 82),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z181,Z3395,(R Z7720 u89 89),Z181⟩,⟨(R u21 Z1102 21),Z4415,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1994,Z5394,Z1994,Z1994⟩,⟨Z2669,(R (R Z6540 u37 37) u101 101),Z2669,Z2669⟩⟩,⟨⟨Z335,Z3615,Z335,Z335⟩,⟨(R u83 Z1403 83),Z4756,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2144,Z5585,Z2144,Z2144⟩,⟨Z2865,(R Z6782 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z565,Z3821,Z565,Z565⟩,⟨(R u32 Z1573 32),Z4989,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),Z5849,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3051 u115 115),(R (R (R Z7087 u37 37) u82 82) u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z740,Z4059,Z740,Z740⟩,⟨Z1759,Z5173,Z1759,Z1759⟩,⟨(R u48 Z2408 48),Z6158,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3208 u118 118),Z7450,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3437,(R (R Z7747 u37 37) u101 101),(R u1 Z205 1)⟩,⟨(R u83 Z1180 83),Z4512,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2028,Z5429,Z2028,Z2028⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6592,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨Z378,Z3651,Z378,Z378⟩,⟨(R u96 Z1446 96),Z4800,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2184 u74 74),Z5679,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2946,Z6845,Z2946,Z2946⟩⟩,⟨⟨Z620,Z3854,Z620,Z620⟩,⟨(R u96 Z1606 96),Z5065,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2305,Z5871,Z2305,Z2305⟩,⟨Z3093,(R (R Z7146 u37 37) u101 101),Z3093,Z3093⟩⟩,⟨⟨Z777,Z4123,Z777,Z777⟩,⟨(R (R Z1817 u67 67) u115 115),Z5230,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),(R Z6294 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3250,(R (R Z7513 u82 82) u89 89),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3465,(R (R Z7775 u37 37) u101 101),(R Z270 u2 2)⟩,⟨(R u32 Z1221 32),Z4615,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z5456,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2758,(R (R Z6622 u37 37) u101 101),Z2758,Z2758⟩⟩,⟨⟨(R u10 Z471 10),Z3710,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u21 Z1486 21),Z4875,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2211,Z5744,Z2211,Z2211⟩,⟨Z2988,(R Z6932 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z650,Z3871,Z650,Z650⟩,⟨(R u96 Z1649 96),Z5095,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2343 u101 101),Z6004,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3132,(R Z7317 u82 82),Z3132,Z3132⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4187,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1848,Z5265,Z1848,Z1848⟩,⟨(R u112 Z2481 112),(R (R Z6358 u82 82) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3319,(R Z7538 u82 82),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3357,(R (R (R Z7705 u37 37) u89 89) u101 101),Z141⟩,⟨(R u21 Z1052 21),Z4303,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R Z1946 u37 37),Z5362,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2645,(R Z6512 u89 89),Z2645,Z2645⟩⟩,⟨⟨Z302,Z3543,(R (R (R Z7810 u37 37) u101 101) u118 118),Z302⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4732,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2122,Z5507,Z2122,Z2122⟩,⟨Z2829,Z6690,Z2829,Z2829⟩⟩,⟨⟨Z544,Z3771,Z544,Z544⟩,⟨(R u32 Z1535 32),Z4948,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2237,Z5803,Z2237,Z2237⟩,⟨Z3026,(R (R Z7010 u37 37) u101 101),Z3026,Z3026⟩⟩,⟨⟨Z705,Z4011,Z705,Z705⟩,⟨(R (R Z1735 u2 2) u50 50),Z5140,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2387 112),Z6078,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3176,(R Z7408 u82 82),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z185,Z3413,(R Z7729 u89 89),Z185⟩,⟨Z1114,Z4435,Z1114,Z1114⟩,⟨Z2002,Z5410,Z2002,Z2002⟩,⟨Z2673,Z6564,Z2673,Z2673⟩⟩,⟨⟨Z346,Z3619,Z346,Z346⟩,⟨(R u32 Z1414 32),Z4762,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u10 Z2151 10),Z5624,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z2885,(R Z6796 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z573,Z3828,Z573,Z573⟩,⟨(R u32 Z1578 32),Z5030,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z5857,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3056,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3056,Z3056⟩⟩,⟨⟨Z747,Z4075,Z747,Z747⟩,⟨Z1763,Z5186,Z1763,Z1763⟩,⟨(R u112 Z2428 112),(R Z6240 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3223,(R Z7456 u118 118),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3446,Z7752,(R u65 Z225 65)⟩,⟨(R u83 Z1192 83),Z4536,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u48 Z2035 48),Z5433,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2736,(R (R Z6602 u37 37) u101 101),Z2736,Z2736⟩⟩,⟨⟨Z385,Z3660,Z385,Z385⟩,⟨(R u96 Z1456 96),Z4807,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2188 u74 74),Z5703,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2965,Z6855,Z2965,Z2965⟩⟩,⟨⟨Z628,Z3858,Z628,Z628⟩,⟨(R u32 Z1628 32),Z5069,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2314,Z5930,Z2314,Z2314⟩,⟨Z3103,(R (R Z7150 u37 37) u101 101),Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4139,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,Z5242,Z1822,Z1822⟩,⟨(R u48 Z2466 48),Z6314,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3262,(R Z7524 u82 82),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z282,Z3491,(R Z7789 u118 118),Z282⟩,⟨(R u96 Z1236 96),Z4639,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z5473,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2795,(R Z6636 u118 118),Z2795,Z2795⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3733,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4906,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2218,Z5748,Z2218,Z2218⟩,⟨Z2992,(R Z6941 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z659,Z3875,Z659,Z659⟩,⟨(R u96 Z1653 96),Z5101,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2348,(R Z6012 u118 118),Z2348,Z2348⟩,⟨Z3139,(R (R Z7354 u37 37) u101 101),Z3139,Z3139⟩⟩,⟨⟨Z1001,Z4212,Z1001,Z1001⟩,⟨Z1853,Z5277,Z1853,Z1853⟩,⟨(R u112 Z2485 112),(R Z6378 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3323,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R Z7548 u82 82),(R u65 Z20 65)⟩,⟨Z1015,Z4236,Z1015,Z1015⟩,⟨Z1859,Z5303,Z1859,Z1859⟩,⟨(R u113 Z2508 113),(R Z6390 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3512,(R (R Z7799 u37 37) u101 101),Z289⟩,⟨(R u96 Z1247 96),Z4683,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2105 u9 9),Z5486,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2809 u51 51),(R Z6656 u118 118),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z518,Z3756,Z518,Z518⟩,⟨(R (R Z1518 u85 85) u89 89),Z4922,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2226,Z5764,Z2226,Z2226⟩,⟨Z2997,(R Z6983 u89 89),Z2997,Z2997⟩⟩,⟨⟨Z667,Z3881,Z667,Z667⟩,⟨(R u96 Z1658 96),Z5116,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2360 48),Z6026,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3153,(R (R Z7371 u37 37) u101 101),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3378,(R (R (R Z7710 u37 37) u89 89) u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4343,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5371,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6524 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3560,(R (R Z7815 u37 37) u101 101),Z320⟩,⟨(R (R Z1359 u74 74) u82 82),Z4745,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2133,Z5541,Z2133,Z2133⟩,⟨(R Z2838 u115 115),Z6710,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z554,Z3795,Z554,Z554⟩,⟨(R u96 Z1556 96),Z4962,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2242,Z5814,Z2242,Z2242⟩,⟨Z3038,(R (R Z7015 u37 37) u101 101),Z3038,Z3038⟩⟩,⟨⟨Z721,Z4031,Z721,Z721⟩,⟨Z1751,Z5145,Z1751,Z1751⟩,⟨Z2401,(R (R Z6137 u37 37) u101 101),Z2401,Z2401⟩,⟨Z3190,(R (R Z7439 u89 89) u118 118),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3424,Z7740,(R Z190 u67 67)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4459,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2021,Z5415,Z2021,Z2021⟩,⟨(R Z2678 u115 115),(R (R Z6572 u37 37) u101 101),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z3637,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1426 32),Z4773,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2165,Z5648,Z2165,Z2165⟩,⟨(R Z2892 u118 118),(R Z6832 u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z600,Z3842,Z600,Z600⟩,⟨(R u96 Z1599 96),Z5058,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z5864,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3077,(R Z7126 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z765,Z4095,Z765,Z765⟩,⟨(R (R Z1788 u3 3) u51 51),Z5197,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2433 112),(R Z6274 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3232,(R (R (R Z7463 u37 37) u101 101) u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z255,Z3455,Z7766,Z255⟩,⟨(R u32 Z1209 32),Z4563,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z5438,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2748,(R (R (R Z6610 u37 37) u101 101) u118 118),Z2748,Z2748⟩⟩,⟨⟨Z403,Z3684,Z403,Z403⟩,⟨Z1476,Z4840,Z1476,Z1476⟩,⟨Z2202,Z5720,Z2202,Z2202⟩,⟨Z2973,(R (R Z6860 u37 37) u101 101),Z2973,Z2973⟩⟩,⟨⟨(R Z639 u9 9),Z3863,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1642 32),Z5077,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2327,Z5970,Z2327,Z2327⟩,⟨Z3109,(R (R Z7299 u37 37) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z894,Z4159,Z894,Z894⟩,⟨Z1839,Z5258,Z1839,Z1839⟩,⟨(R u112 Z2474 112),(R (R Z6320 u37 37) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7531 u37 37) u82 82) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3337,(R Z7564 u82 82),(R u65 Z30 65)⟩,⟨(R u83 Z1024 83),Z4251,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1866,Z5308,Z1866,Z1866⟩,⟨(R u113 Z2518 113),(R Z6400 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z294,Z3519,(R (R (R Z7803 u37 37) u101 101) u118 118),Z294⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4715,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2110,Z5499,Z2110,Z2110⟩,⟨Z2816,Z6670,Z2816,Z2816⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3761,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z4928,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2230,Z5782,Z2230,Z2230⟩,⟨Z3006,Z6995,Z3006,Z3006⟩⟩,⟨⟨Z671,Z3885,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5125,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2364 48),Z6042,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3157,(R (R Z7375 u37 37) u101 101),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z178,Z3392,(R Z7714 u89 89),Z178⟩,⟨(R u21 Z1098 21),Z4363,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1975 u101 101) u118 118),Z5381,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2666,(R (R Z6537 u37 37) u101 101),Z2666,Z2666⟩⟩,⟨⟨Z329,Z3596,(R Z7824 u118 118),Z329⟩,⟨(R Z1385 u19 19),Z4753,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2138,Z5563,Z2138,Z2138⟩,⟨Z2853,(R Z6737 u89 89),Z2853,Z2853⟩⟩,⟨⟨(R Z562 u67 67),Z3810,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z4985,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z5836,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3047 u115 115),(R Z7071 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z736,Z4047,Z736,Z736⟩,⟨Z1755,Z5157,Z1755,Z1755⟩,⟨(R u48 Z2405 48),Z6148,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3205 u118 118),(R (R Z7445 u37 37) u101 101),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3430,(R (R Z7744 u37 37) u101 101),(R u1 Z195 1)⟩,⟨(R u21 Z1162 21),Z4487,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2025 u101 101),Z5422,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u49 Z2686 49),(R Z6584 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z372,Z3644,Z372,Z372⟩,⟨(R u96 Z1440 96),Z4790,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z5658,Z2176,Z2176⟩,⟨(R u113 Z2930 113),Z6839,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z616,Z3849,Z616,Z616⟩,⟨(R u96 Z1603 96),Z5062,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z5868,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3086,(R Z7140 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z773,Z4111,Z773,Z773⟩,⟨(R Z1812 u115 115),Z5213,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2437 112),Z6284,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3236,(R (R Z7467 u37 37) u101 101),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z263,Z3462,(R (R Z7772 u37 37) u101 101),Z263⟩,⟨(R u32 Z1216 32),Z4587,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5442,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2755 u50 50),(R (R Z6618 u37 37) u101 101),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u65 Z447 65),Z3703,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1483 21),Z4868,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2207,Z5738,Z2207,Z2207⟩,⟨Z2984,(R Z6890 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z645,Z3868,Z645,Z645⟩,⟨(R u96 Z1646 96),Z5091,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2334,Z5996,Z2334,Z2334⟩,⟨(R Z3127 u57 57),(R Z7311 u82 82),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4175,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1845,Z5262,Z1845,Z1845⟩,⟨(R u112 Z2478 112),Z6334,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7535 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3352,(R (R (R Z7697 u37 37) u89 89) u101 101),(R u65 Z65 65)⟩,⟨(R u21 Z1044 21),Z4279,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1936,Z5323,Z1936,Z1936⟩,⟨(R u113 Z2556 113),(R (R (R Z6503 u37 37) u89 89) u101 101),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z3525,(R (R Z7807 u37 37) u101 101),Z298⟩,⟨Z1316,Z4723,Z1316,Z1316⟩,⟨Z2116,Z5504,Z2116,Z2116⟩,⟨Z2823,(R Z6684 u118 118),Z2823,Z2823⟩⟩,⟨⟨Z539,Z3765,Z539,Z539⟩,⟨(R u32 Z1532 32),Z4932,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2234,Z5788,Z2234,Z2234⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7004 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u10 Z689 10),Z3987,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1712,Z5137,Z1712,Z1712⟩,⟨(R u112 Z2378 112),Z6063,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3166,(R Z7402 u82 82),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z182,Z3397,(R (R Z7723 u89 89) u118 118),Z182⟩,⟨(R u21 Z1103 21),Z4423,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1996,Z5399,Z1996,Z1996⟩,⟨Z2670,Z6548,Z2670,Z2670⟩⟩,⟨⟨Z336,Z3616,Z336,Z336⟩,⟨(R u83 Z1404 83),Z4757,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u10 Z2145 10),Z5592,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z2866,Z6783,Z2866,Z2866⟩⟩,⟨⟨(R u10 Z567 10),Z3823,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1574 32),Z4996,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),Z5850,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3052,(R Z7091 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z741,Z4063,Z741,Z741⟩,⟨Z1760,Z5183,Z1760,Z1760⟩,⟨(R u48 Z2409 48),Z6160,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3210 u118 118),Z7451,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3439,(R Z7749 u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u83 Z1181 83),Z4527,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R Z2029 u101 101),Z5430,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6598,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z379,Z3654,Z379,Z379⟩,⟨(R u96 Z1450 96),Z4801,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2185 u74 74),Z5686,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2958,(R (R Z6848 u37 37) u101 101),Z2958,Z2958⟩⟩,⟨⟨Z621,Z3855,Z621,Z621⟩,⟨(R u96 Z1607 96),Z5066,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2307,Z5872,Z2307,Z2307⟩,⟨Z3099,(R (R (R Z7147 u37 37) u101 101) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4124,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5235,Z1818,Z1818⟩,⟨(R u48 Z2461 48),(R Z6306 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3258,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3467,(R Z7777 u118 118),(R Z272 u2 2)⟩,⟨(R u96 Z1229 96),Z4623,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z5459,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2759 u50 50),(R (R Z6624 u37 37) u101 101),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u10 Z472 10),Z3716,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1489,Z4899,Z1489,Z1489⟩,⟨Z2212,Z5745,Z2212,Z2212⟩,⟨Z2989,Z6936,Z2989,Z2989⟩⟩,⟨⟨Z651,Z3872,Z651,Z651⟩,⟨(R u96 Z1650 96),Z5097,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2345 u101 101),Z6006,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3133,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3133,Z3133⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4203,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1850,Z5266,Z1850,Z1850⟩,⟨(R u112 Z2482 112),(R Z6366 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3320,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3359,(R (R (R Z7706 u37 37) u89 89) u101 101),Z158⟩,⟨(R u21 Z1056 21),Z4307,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z1948 u37 37),Z5363,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2646,(R (R Z6514 u89 89) u118 118),Z2646,Z2646⟩⟩,⟨⟨Z308,Z3553,(R (R (R Z7811 u37 37) u101 101) u118 118),Z308⟩,⟨(R (R Z1355 u82 82) u89 89),Z4733,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2125,Z5508,Z2125,Z2125⟩,⟨Z2833,Z6698,Z2833,Z2833⟩⟩,⟨⟨Z545,Z3773,Z545,Z545⟩,⟨(R u96 Z1546 96),Z4953,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2238,Z5807,Z2238,Z2238⟩,⟨Z3028,(R (R (R Z7011 u37 37) u101 101) u118 118),Z3028,Z3028⟩⟩,⟨⟨Z706,Z4015,Z706,Z706⟩,⟨(R (R Z1736 u2 2) u50 50),Z5141,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2388 112),Z6080,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3180,(R Z7434 u89 89),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z186,Z3417,(R (R Z7733 u37 37) u101 101),Z186⟩,⟨(R (R Z1142 u82 82) u85 85),Z4439,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2009,Z5411,Z2009,Z2009⟩,⟨Z2674,Z6568,Z2674,Z2674⟩⟩,⟨⟨(R Z347 u67 67),Z3620,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1419 32),Z4763,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u10 Z2155 10),Z5634,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R Z2887 u118 118),(R Z6797 u82 82),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z574,Z3829,Z574,Z574⟩,⟨(R u32 Z1579 32),Z5052,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),Z5858,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3061,(R Z7121 u89 89),Z3061,Z3061⟩⟩,⟨⟨Z748,Z4079,Z748,Z748⟩,⟨Z1765,Z5189,Z1765,Z1765⟩,⟨(R u112 Z2429 112),(R (R Z6262 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3224,Z7458,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3447,(R Z7754 u118 118),(R u65 Z231 65)⟩,⟨(R u83 Z1193 83),Z4539,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u48 Z2038 48),Z5434,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2738,(R (R Z6603 u37 37) u101 101),Z2738,Z2738⟩⟩,⟨⟨Z386,Z3672,Z386,Z386⟩,⟨(R u96 Z1457 96),Z4809,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z5704,Z2189,Z2189⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6856 u37 37) u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z632,Z3859,Z632,Z632⟩,⟨(R u32 Z1629 32),Z5070,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2316 u37 37),(R Z5934 u118 118),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3104,(R (R Z7151 u37 37) u101 101),Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4147,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1824,Z5243,Z1824,Z1824⟩,⟨(R u48 Z2467 48),Z6315,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3264,(R (R Z7526 u82 82) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z284,Z3493,(R Z7790 u118 118),Z284⟩,⟨(R u96 Z1238 96),Z4643,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z5477,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2796,Z6646,Z2796,Z2796⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3735,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4908,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2219,Z5749,Z2219,Z2219⟩,⟨Z2993,(R Z6949 u82 82),Z2993,Z2993⟩⟩,⟨⟨Z660,Z3877,Z660,Z660⟩,⟨(R u96 Z1654 96),Z5104,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),Z6014,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3141,Z7355,Z3141,Z3141⟩⟩,⟨⟨Z1002,Z4215,Z1002,Z1002⟩,⟨Z1854,Z5280,Z1854,Z1854⟩,⟨(R u112 Z2487 112),(R Z6380 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3324,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R Z7549 u82 82),(R u65 Z21 65)⟩,⟨(R u83 Z1021 83),Z4239,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1860,Z5304,Z1860,Z1860⟩,⟨(R u113 Z2509 113),(R Z6392 u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3514,(R (R Z7800 u37 37) u101 101),Z290⟩,⟨Z1255,Z4687,Z1255,Z1255⟩,⟨(R (R Z2107 u9 9) u57 57),Z5487,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2810 u51 51),Z6662,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z519,Z3758,Z519,Z519⟩,⟨Z1519,Z4923,Z1519,Z1519⟩,⟨Z2227,Z5765,Z2227,Z2227⟩,⟨Z2998,(R (R (R Z6984 u37 37) u89 89) u101 101),Z2998,Z2998⟩⟩,⟨⟨Z668,Z3882,Z668,Z668⟩,⟨Z1659,Z5122,Z1659,Z1659⟩,⟨(R u48 Z2361 48),Z6030,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3154,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3384,(R (R (R Z7711 u37 37) u89 89) u101 101),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4344,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R Z1972 u101 101),Z5372,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6528 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z322 u3 3),Z3561,(R (R Z7816 u37 37) u101 101),(R Z322 u3 3)⟩,⟨Z1360,Z4746,Z1360,Z1360⟩,⟨Z2134,Z5555,Z2134,Z2134⟩,⟨(R Z2839 u115 115),Z6712,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z557,Z3797,Z557,Z557⟩,⟨(R u96 Z1557 96),Z4971,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z5816,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3041,(R Z7017 u118 118),Z3041,Z3041⟩⟩,⟨⟨(R Z723 u74 74),Z4035,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1752,Z5146,Z1752,Z1752⟩,⟨(R u48 Z2402 48),(R (R Z6138 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3191,(R Z7441 u89 89),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3425,(R (R Z7741 u37 37) u101 101),(R Z191 u67 67)⟩,⟨(R (R Z1147 u82 82) u118 118),Z4463,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2022,Z5416,Z2022,Z2022⟩,⟨(R Z2679 u115 115),Z6578,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z353,Z3639,Z353,Z353⟩,⟨(R u32 Z1430 32),Z4775,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,Z5649,Z2167,Z2167⟩,⟨(R u113 Z2921 113),(R Z6833 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z612 u74 74),Z3845,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1600 96),Z5059,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z5865,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3078,(R (R Z7129 u37 37) u101 101),Z3078,Z3078⟩⟩,⟨⟨Z768,Z4099,Z768,Z768⟩,⟨(R (R Z1789 u3 3) u51 51),Z5203,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2434 112),(R Z6276 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3233,(R (R Z7464 u37 37) u101 101),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z257,Z3456,(R (R Z7769 u37 37) u101 101),Z257⟩,⟨(R u32 Z1210 32),Z4575,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z5439,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2749,(R (R (R Z6612 u37 37) u101 101) u118 118),Z2749,Z2749⟩⟩,⟨⟨Z404,Z3697,Z404,Z404⟩,⟨(R u21 Z1477 21),Z4848,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2203,Z5727,Z2203,Z2203⟩,⟨Z2978,(R (R Z6861 u37 37) u101 101),Z2978,Z2978⟩⟩,⟨⟨(R Z640 u9 9),Z3864,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1643 96),Z5083,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2328,(R Z5974 u82 82),Z2328,Z2328⟩,⟨Z3115,(R Z7302 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4167,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1840,Z5259,Z1840,Z1840⟩,⟨(R u112 Z2475 112),Z6326,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7532 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R Z7566 u82 82),(R u65 Z32 65)⟩,⟨(R u83 Z1025 83),Z4255,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1869,Z5309,Z1869,Z1869⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6498 u89 89),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z295,Z3521,(R (R Z7804 u37 37) u101 101),Z295⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4716,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2112,Z5500,Z2112,Z2112⟩,⟨Z2817,Z6672,Z2817,Z2817⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3762,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z4929,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2231,Z5784,Z2231,Z2231⟩,⟨Z3009,(R Z6996 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u10 Z676 10),Z3886,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5126,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2375 112),(R Z6046 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3158,(R (R Z7376 u37 37) u101 101),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z179,Z3393,(R Z7715 u89 89),Z179⟩,⟨(R u21 Z1099 21),Z4396,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1976 u118 118),Z5386,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2667,(R (R Z6538 u37 37) u101 101),Z2667,Z2667⟩⟩,⟨⟨Z330,Z3613,Z7829,Z330⟩,⟨(R u83 Z1394 83),Z4754,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2141,Z5581,Z2141,Z2141⟩,⟨Z2862,(R (R Z6740 u37 37) u101 101),Z2862,Z2862⟩⟩,⟨⟨(R Z563 u67 67),Z3813,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1561 96),Z4987,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),Z5837,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3049 u115 115),(R (R Z7074 u37 37) u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z738,Z4051,Z738,Z738⟩,⟨Z1756,Z5160,Z1756,Z1756⟩,⟨(R u48 Z2406 48),(R Z6150 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3206 u118 118),Z7446,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3434,(R (R Z7745 u37 37) u101 101),(R u1 Z199 1)⟩,⟨(R u21 Z1164 21),Z4507,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2026 u101 101),Z5423,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6586,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨Z375,Z3647,Z375,Z375⟩,⟨(R u96 Z1444 96),Z4795,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2179,Z5662,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R Z6840 u37 37) u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3850,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1604 96),Z5063,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2292,Z5869,Z2292,Z2292⟩,⟨Z3087,Z7144,Z3087,Z3087⟩⟩,⟨⟨Z774,Z4115,Z774,Z774⟩,⟨(R (R Z1814 u67 67) u115 115),Z5217,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2456 48),Z6288,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3248,(R Z7469 u118 118),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z267,Z3463,(R (R Z7773 u37 37) u101 101),Z267⟩,⟨(R u32 Z1218 32),Z4607,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z5450,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2756 u50 50),(R (R Z6619 u37 37) u101 101),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u65 Z450 65),Z3704,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1484 21),Z4870,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2209,Z5739,Z2209,Z2209⟩,⟨Z2985,(R (R Z6893 u37 37) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z647,Z3869,Z647,Z647⟩,⟨(R u96 Z1647 96),Z5093,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2340,(R (R Z5998 u37 37) u101 101),Z2340,Z2340⟩,⟨(R Z3130 u57 57),(R (R (R Z7312 u37 37) u82 82) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u83 Z967 83),Z4179,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1846,Z5263,Z1846,Z1846⟩,⟨(R u112 Z2479 112),Z6344,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3317,(R Z7536 u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3353,(R Z7702 u89 89),(R u65 Z68 65)⟩,⟨(R u21 Z1050 21),Z4287,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1941,Z5345,Z1941,Z1941⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R (R Z6504 u37 37) u89 89) u101 101),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩⟩,⟨⟨Z299,Z3536,(R (R (R Z7808 u37 37) u101 101) u118 118),Z299⟩,⟨(R u10 Z1317 10),Z4727,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2119,Z5505,Z2119,Z2119⟩,⟨Z2827,(R Z6686 u118 118),Z2827,Z2827⟩⟩,⟨⟨Z541,Z3767,Z541,Z541⟩,⟨(R u32 Z1533 32),Z4933,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2235,Z5792,Z2235,Z2235⟩,⟨(R (R Z3023 u51 51) u57 57),Z7008,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u10 Z690 10),Z3991,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1723,Z5138,Z1723,Z1723⟩,⟨(R u112 Z2385 112),(R (R Z6070 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3167,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z183,Z3399,(R (R Z7724 u89 89) u118 118),Z183⟩,⟨(R u21 Z1105 21),Z4427,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1998 u37 37),Z5408,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2671,(R Z6552 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z341,Z3617,Z341,Z341⟩,⟨(R u83 Z1406 83),Z4759,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u10 Z2146 10),Z5597,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z2872,(R (R Z6785 u37 37) u101 101),Z2872,Z2872⟩⟩,⟨⟨(R u10 Z568 10),Z3825,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1575 32),Z5001,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),Z5852,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3054,(R Z7094 u82 82),Z3054,Z3054⟩⟩,⟨⟨Z742,Z4067,Z742,Z742⟩,⟨Z1761,Z5184,Z1761,Z1761⟩,⟨(R u48 Z2410 48),Z6162,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3211,Z7452,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3443,Z7750,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1184,Z4531,Z1184,Z1184⟩,⟨Z2030,Z5431,Z2030,Z2030⟩,⟨(R u113 Z2718 113),Z6600,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,Z3656,Z380,Z380⟩,⟨(R u96 Z1451 96),Z4804,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2186 u74 74),Z5692,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2959,(R Z6851 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z622,Z3856,Z622,Z622⟩,⟨(R u96 Z1608 96),Z5067,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,Z5883,Z2308,Z2308⟩,⟨Z3100,(R (R Z7148 u37 37) u101 101),Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4131,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,Z5236,Z1820,Z1820⟩,⟨(R u48 Z2462 48),(R Z6308 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3260,(R Z7522 u82 82),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z277,Z3488,(R Z7782 u118 118),Z277⟩,⟨(R u96 Z1232 96),Z4631,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z5460,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2787,(R (R Z6626 u37 37) u101 101),Z2787,Z2787⟩⟩,⟨⟨(R u10 Z475 10),Z3719,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1502,Z4903,Z1502,Z1502⟩,⟨Z2214,Z5746,Z2214,Z2214⟩,⟨Z2990,Z6937,Z2990,Z2990⟩⟩,⟨⟨Z652,Z3873,Z652,Z652⟩,⟨(R u96 Z1651 96),Z5098,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2346 u101 101),Z6008,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3134,(R Z7347 u89 89),Z3134,Z3134⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4207,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1851,Z5267,Z1851,Z1851⟩,⟨(R u112 Z2483 112),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3321,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3372,(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),Z159⟩,⟨(R u21 Z1062 21),Z4319,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1950,Z5368,Z1950,Z1950⟩,⟨Z2647,(R (R Z6516 u89 89) u118 118),Z2647,Z2647⟩⟩,⟨⟨Z309,Z3555,(R (R Z7812 u37 37) u101 101),Z309⟩,⟨(R (R Z1356 u74 74) u89 89),Z4734,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2128,Z5536,Z2128,Z2128⟩,⟨(R Z2834 u115 115),Z6704,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z548,Z3774,Z548,Z548⟩,⟨(R u96 Z1547 96),Z4957,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2239,Z5811,Z2239,Z2239⟩,⟨Z3031,(R (R Z7012 u37 37) u101 101),Z3031,Z3031⟩⟩,⟨⟨Z707,Z4019,Z707,Z707⟩,⟨(R (R Z1737 u2 2) u50 50),Z5142,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2389 112),(R Z6084 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3181,(R Z7435 u89 89),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z187,Z3418,Z7734,Z187⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4443,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2010,Z5412,Z2010,Z2010⟩,⟨(R Z2675 u115 115),(R (R Z6569 u37 37) u101 101),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3632,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1420 32),Z4765,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u10 Z2156 10),Z5636,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R Z2888 u118 118),(R (R (R Z6798 u37 37) u82 82) u101 101),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u10 Z580 10),Z3830,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u32 Z1580 32),Z5053,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),Z5859,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3067,(R Z7122 u89 89),Z3067,Z3067⟩⟩,⟨⟨Z749,Z4083,Z749,Z749⟩,⟨Z1770,Z5191,Z1770,Z1770⟩,⟨(R u112 Z2430 112),(R (R Z6264 u37 37) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3226,Z7460,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3451,(R Z7759 u118 118),(R (R Z244 u85 85) u101 101)⟩,⟨Z1194,Z4543,Z1194,Z1194⟩,⟨(R u48 Z2039 48),Z5435,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2742,(R (R Z6604 u37 37) u101 101),Z2742,Z2742⟩⟩,⟨⟨Z392,Z3674,Z392,Z392⟩,⟨(R u96 Z1458 96),Z4810,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2192,Z5706,Z2192,Z2192⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6857 u37 37) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z633,Z3860,Z633,Z633⟩,⟨(R u32 Z1631 32),Z5071,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2317 u37 37),Z5951,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3105,(R Z7163 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4148,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1826,Z5247,Z1826,Z1826⟩,⟨(R u48 Z2471 48),(R (R Z6317 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7527 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z286,Z3495,Z7795,Z286⟩,⟨(R u96 Z1242 96),Z4659,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z5478,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2797,Z6648,Z2797,Z2797⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3737,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R Z1515 u89 89),Z4910,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2223,Z5750,Z2223,Z2223⟩,⟨Z2994,(R Z6950 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z663,Z3878,Z663,Z663⟩,⟨(R u96 Z1655 96),Z5106,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),Z6018,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3145,(R Z7357 u118 118),Z3145,Z3145⟩⟩,⟨⟨Z1005,Z4223,Z1005,Z1005⟩,⟨Z1856,Z5287,Z1856,Z1856⟩,⟨(R u49 Z2500 49),(R (R Z6382 u82 82) u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3325,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41382 ok41382)
