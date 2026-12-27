import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 8781596016378737475604) (lf 57349)) (node (lf 104465417232526) (lf 7379400270195359711248) (lf 1071972167417741362) (lf 104465417232526)) (node (lf 1712209) (lf 7600977385056530694184) (lf 1712209) (lf 1712209)) (node (lf 140204310323415) (lf 909801896485797896) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 42334217805837) (lf 927831143905607708) (lf 111060741341206) (lf 42334217805837)) (node (lf 65425170161715) (lf 774711497837576216) (lf 9003083075740035301450) (lf 65425170161715)) (node (lf 103367511432038939215052822) (lf 8043708252224643252268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138711701987074490430) (lf 9002677717688710758412) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 29138736029701) (lf 981879287706239020) (lf 15972810778) (lf 29138736029701)) (node (lf 16980091053) (lf 1144030862041055256) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 7896107283534492270646) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 7305586271203111387150) (lf 3359007) (lf 3359007))) (node (node (lf 270353) (lf 918844286085726280) (lf 1108015258624950308) (lf 270353)) (node (lf 99135164195684672269221896) (lf 7600833264370896437278) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507192058031) (lf 2105380) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539279) (lf 9003083042754686468110) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630618117) (lf 918823943845543952) (lf 10066542614) (lf 4630618117)) (node (lf 11879702701) (lf 6715389541134645952528) (lf 1126008766681628740) (lf 11879702701)) (node (lf 16174948557) (lf 9298122875837170237480) (lf 16174948557) (lf 16174948557)) (node (lf 1153058410315284664) (lf 9127116808) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 43433863553039) (lf 927831144039825438) (lf 2550431770) (lf 43433863553039)) (node (lf 3825655849) (lf 954857684640038936) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 9371756733043346669614) (lf 1777753) (lf 1777753)) (node (lf 2105585) (lf 909804095509135372) (lf 2105585) (lf 2105585))) (node (node (lf 84023517546408279781031942) (lf 1116988376039227438) (lf 134148203528228) (lf 84023517546408279781031942)) (node (lf 12819325087) (lf 7527046286976412385308) (lf 12819325087) (lf 12819325087)) (node (lf 1056861) (lf 7896161328929044070458) (lf 1056861) (lf 1056861)) (node (lf 3195179) (lf 78067876003854) (lf 3195179) (lf 3195179))) (node (node (lf 1324083581899038726) (lf 981896879892283468) (lf 115454224400422) (lf 1324083581899038726)) (node (lf 981897982156300482) (lf 9371783745845017919518) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507192107217) (lf 1108019656671526945) (lf 132507192107217) (lf 132507192107217)) (node (lf 3391835) (lf 891794094777647124) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134925950981) (lf 107213926793240) (lf 82466727837718) (lf 40134925950981)) (node (lf 1378131176279400466) (lf 7527082309176361648144) (lf 1071986461069115460) (lf 1378131176279400466)) (node (lf 1089990970819895490) (lf 7896017206044386557996) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139105067229371) (lf 1071931485487398920) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1187857) (lf 837761900606865448) (lf 311322) (lf 1187857)) (node (lf 1531963) (lf 954862082686615576) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 9371765743541136310324) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 1098955282677383180) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 981883685752750132) (lf 557092) (lf 50031738724379)) (node (lf 1548473) (lf 7527091322972686172188) (lf 1548473) (lf 1548473)) (node (lf 958501) (lf 9371900864724097204300) (lf 958501) (lf 958501)) (node (lf 3391797) (lf 1071934784022036494) (lf 3391797) (lf 3391797))) (node (node (lf 3959808045) (lf 1144030864524427348) (lf 1098993765584617510) (lf 3959808045)) (node (lf 130305886871693) (lf 6641611585233067819048) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867061) (lf 639585918440816648) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408241) (lf 1125981278890655764) (lf 3408241) (lf 3408241)))) (node (node (node (lf 5033271307) (lf 119857706909720) (lf 1062931982679687190) (lf 5033271307)) (node (lf 93089501971846011145191444) (lf 774704900767711256) (lf 129755660517446) (lf 93089501971846011145191444)) (node (lf 134154915848402) (lf 8855274919476792344620) (lf 134154915848402) (lf 134154915848402)) (node (lf 139105067180221) (lf 137448081276936) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7674638256168252850316) (lf 783720904101576748) (lf 129749620391962) (lf 7674638256168252850316)) (node (lf 4094124061) (lf 918844280247222296) (lf 4094124061) (lf 4094124061)) (node (lf 137453652033738) (lf 9371864822732938641460) (lf 137453652033738) (lf 137453652033738)) (node (lf 3408153) (lf 135249326424076) (lf 3408153) (lf 3408153))) (node (node (lf 103364831715476) (lf 1080963977066709046) (lf 1062960569982205988) (lf 103364831715476)) (node (lf 11953868503918762827780) (lf 8855364982673246896156) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 132507057627309) (lf 81372517711892) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293511) (lf 1098956382189158414) (lf 3293511) (lf 3293511))) (node (node (lf 103365905588364) (lf 702640708586242064) (lf 130849266237490) (lf 103365905588364)) (node (lf 100949364644900102929432590) (lf 9371756729744811786280) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69827109511255) (lf 9076464691784659927048) (lf 69827109511255) (lf 69827109511255)) (node (lf 3244411) (lf 1107966880112853012) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 155655) (lf 734172510832263184) (lf 134150351650836) (lf 155655)) (node (lf 130854635823246) (lf 6346436645261274316816) (lf 16375513138) (lf 130854635823246)) (node (lf 5436465169) (lf 9371864816135868874792) (lf 5436465169) (lf 5436465169)) (node (lf 9150697582724241866934) (lf 74771354386440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 95118293082253) (lf 981891931620196380) (lf 115458787917846) (lf 95118293082253)) (node (lf 65424633159703) (lf 900812289282998296) (lf 135254024044626) (lf 65424633159703)) (node (lf 135804250415303) (lf 9298113870836938735660) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310388927) (lf 675616914483101708) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 83418980840616371454885892) (lf 1135001675037114412) (lf 1108016358136594458) (lf 83418980840616371454885892)) (node (lf 4228341815) (lf 6641539521041959993372) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 7822338321638029361206) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 9076473702282449567758) (lf 3490079) (lf 3490079))) (node (node (lf 29140078370853) (lf 954873085252239432) (lf 1126030756914511908) (lf 29140078370853)) (node (lf 119310502125705) (lf 6715425577628246376478) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203773452495) (lf 130849265991713) (lf 140203773452495) (lf 140203773452495)) (node (lf 3293523) (lf 675621311321653268) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1006706695) (lf 954870333050617872) (lf 1125982378402201622) (lf 1006706695)) (node (lf 11879686313) (lf 7822194185559232315408) (lf 1098989367538040900) (lf 11879686313)) (node (lf 16174948497) (lf 6641611587432091074604) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 1125974681820905480) (lf 2056315) (lf 2056315))) (node (node (lf 81605370723245044522893318) (lf 981891931754414110) (lf 111055640756250) (lf 81605370723245044522893318)) (node (lf 3825639449) (lf 819750793317302296) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 7600959373956556062766) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 1071933684510392332) (lf 3227907) (lf 3227907))) (node (node (lf 14362787991) (lf 878301994975412276) (lf 108856349179940) (lf 14362787991)) (node (lf 17114325175) (lf 9371720694350722990108) (lf 17114325175) (lf 17114325175)) (node (lf 1777873) (lf 9371927876426256826426) (lf 1777873) (lf 1777873)) (node (lf 3326251) (lf 909805195020763150) (lf 3326251) (lf 3326251))) (node (node (lf 26940786663461) (lf 1144026466477916236) (lf 135247849619494) (lf 26940786663461)) (node (lf 1679437) (lf 8855337962174994251806) (lf 1679437) (lf 1679437)) (node (lf 1153054011731837136) (lf 630578719186059272) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3408225) (lf 1107966880112656404) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926082057) (lf 107214463729688) (lf 945838390623125526) (lf 40134926082057)) (node (lf 31339638579237) (lf 7379517363785671557136) (lf 1108016358136594500) (lf 31339638579237)) (node (lf 64327135158341) (lf 9371756731943835041836) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144052860663513306) (lf 8707754990291166740488) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 82209907429036952849072140) (lf 918826693899681832) (lf 4563812378) (lf 82209907429036952849072140)) (node (lf 3959840795) (lf 900819985864507416) (lf 3959840795) (lf 3959840795)) (node (lf 51133398212635) (lf 7822257255745224917044) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 909804095509397516) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 1135006073083625524) (lf 135247849619492) (lf 50031738707987)) (node (lf 9445588753034933305504) (lf 7822257242551085383708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577781959) (lf 9298122900026426048596) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 891790796242960398) (lf 3391803) (lf 3391803))) (node (node (lf 163831125229578) (lf 1135024764781297750) (lf 16375513126) (lf 163831125229578)) (node (lf 129756131049612) (lf 7600842277067709333544) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104933028083) (lf 9002650693891923230728) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539313) (lf 945837291111497748) (lf 3539313) (lf 3539313)))) (node (node (node (lf 221195) (lf 139648916504600) (lf 891795194289618966) (lf 221195)) (node (lf 134702591025301) (lf 918820090991050776) (lf 137452242026566) (lf 134702591025301)) (node (lf 134154915848340) (lf 7822320301741961707564) (lf 134154915848340) (lf 134154915848340)) (node (lf 1153060609606975676) (lf 639588116256112652) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1812111379) (lf 819749701120606252) (lf 137447141310490) (lf 1812111379)) (node (lf 8389107765) (lf 981894675969933336) (lf 8389107765) (lf 8389107765)) (node (lf 137453652033738) (lf 9298113875234985246772) (lf 137453652033738) (lf 137453652033738)) (node (lf 3522841) (lf 9076897039547911536652) (lf 3522841) (lf 3522841))) (node (node (lf 17044242358287) (lf 900822190994817082) (lf 14093533220) (lf 17044242358287)) (node (lf 1468220762355195910) (lf 9371900838335818137628) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 131957301805228) (lf 1098959680723755028) (lf 131957301805228) (lf 131957301805228)) (node (lf 3490121) (lf 111060204470286) (lf 3490121) (lf 3490121))) (node (node (lf 1433647) (lf 783705503086870544) (lf 909835981346619442) (lf 1433647)) (node (lf 131405666967751) (lf 7822239234749645635624) (lf 131405666967751) (lf 131405666967751)) (node (lf 1684415537855774774) (lf 675614714251886600) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3375485) (lf 945837291111743508) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597579) (lf 774708755769425936) (lf 9076870022348193775636) (lf 1597579)) (node (lf 3288719377) (lf 7527028265980833103888) (lf 1126029657402867762) (lf 3288719377)) (node (lf 7583965257) (lf 9298086847040151207976) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445950812216) (lf 9127100424) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 774704907479523466) (lf 774708756708950046) (lf 130851950936086) (lf 774704907479523466)) (node (lf 135802505322647) (lf 963862685005709336) (lf 134156391448686) (lf 135802505322647)) (node (lf 118211661586583) (lf 8855419034664868462636) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708850118846) (lf 76969169600524) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14228553877) (lf 837765199141748782) (lf 3355754532) (lf 14228553877)) (node (lf 4228309039) (lf 7600815248872875294748) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 9371900852629469298742) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 78068681228302) (lf 3211559) (lf 3211559))) (node (node (lf 3557138469) (lf 1080973872671359048) (lf 4563812390) (lf 3557138469)) (node (lf 118761216090248) (lf 6863008537417445982238) (lf 118761216090248) (lf 118761216090248)) (node (lf 1080995317645164718) (lf 115457378631748) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3424597) (lf 82473304375316) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1543626759) (lf 1116982327450206224) (lf 891795194289356822) (lf 1543626759)) (node (lf 16174686377) (lf 9150359758868735950864) (lf 1062964968028782660) (lf 16174686377)) (node (lf 1522263958689046546) (lf 7822203208151649861676) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 69827243499579) (lf 1071931485487251464) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 113811198713999) (lf 1144003926154002462) (lf 130849265975322) (lf 113811198713999)) (node (lf 8120639513) (lf 927837185984806936) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 8043699246124900122670) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 76970377658380) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846101) (lf 900827139937992756) (lf 129749620244516) (lf 48932092846101)) (node (lf 516145) (lf 7527082315773431414812) (lf 516145) (lf 516145)) (node (lf 1892515) (lf 9371873840927309676616) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 1107963581577854990) (lf 3506477) (lf 3506477))) (node (node (lf 10920724719606218145828) (lf 1080977171206242382) (lf 1107994367903711270) (lf 10920724719606218145828)) (node (lf 42336231399437) (lf 6641602578033813061672) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 8707493781512778776584) (lf 16577896691) (lf 16577896691)) (node (lf 3514795) (lf 891794094777729044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13422952585) (lf 107214866432024) (lf 1098960780235423766) (lf 13422952585)) (node (lf 29140480991253) (lf 7600959357463881646096) (lf 111063962566726) (lf 29140480991253)) (node (lf 64327135043605) (lf 8043600165833586163756) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 9002920909869565952008) (lf 2072701) (lf 2072701))) (node (node (lf 97316511015053) (lf 954870334661230632) (lf 409626) (lf 97316511015053)) (node (lf 94905178124558541550665754) (lf 963870381587218456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 7527172400960118521908) (lf 67626072694859) (lf 67626072694859)) (node (lf 3457297) (lf 1125976880844406796) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 900827140072210486) (lf 13288128548) (lf 1286173)) (node (lf 46734412161093) (lf 7822320292945868685340) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584194605) (lf 9372081014206750490710) (lf 7584194605) (lf 7584194605)) (node (lf 3440961) (lf 1062927584633176078) (lf 3440961) (lf 3440961))) (node (node (lf 3020201997) (lf 1135026963804553306) (lf 1108016358136594470) (lf 3020201997)) (node (lf 43435743043599) (lf 9371729708147047514152) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 666607513386516488) (lf 136905641074869) (lf 136905641074869)) (node (lf 3408249) (lf 1107966880112754708) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13624254603) (lf 783715955829489692) (lf 1098960780235669526) (lf 13624254603)) (node (lf 134152768102548) (lf 756691601501437976) (lf 9224471024023693590598) (lf 134152768102548)) (node (lf 47834326425623) (lf 9150485875051465343020) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243729007) (lf 8781289767206029213708) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3422740499) (lf 900827139401121836) (lf 1107994367903711258) (lf 3422740499)) (node (lf 12685107381) (lf 927853678659469336) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 9371927873127721943092) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 81373390077966) (lf 3293467) (lf 3293467))) (node (node (lf 105014031999119) (lf 954865386523361338) (lf 1126015363751493668) (lf 105014031999119)) (node (lf 8486466157489772093634) (lf 6420223629252828135454) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 69826572574767) (lf 1107967980363235350) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260747) (lf 9076743918260092289038) (lf 3260747) (lf 3260747))) (node (node (lf 3154436111) (lf 918813493921251344) (lf 1098987168514752562) (lf 3154436111)) (node (lf 113813078204559) (lf 7527172394363048755240) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204444672231) (lf 82472499068936) (lf 140204444672231) (lf 140204444672231)) (node (lf 3473789) (lf 1098959680724041748) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 2483101701) (lf 837759150552727568) (lf 82467935698966) (lf 2483101701)) (node (lf 7583703085) (lf 9297915697060171284496) (lf 909835981346619460) (lf 7583703085)) (node (lf 14027448521) (lf 9298113868637915480104) (lf 14027448521) (lf 14027448521)) (node (lf 136905775554745) (lf 1107960283042971656) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 918828892453732493) (lf 837759151492251678) (lf 9003083047152732979222) (lf 918828892453732493)) (node (lf 1107989974287310998) (lf 819749693805658136) (lf 137455463252086) (lf 1107989974287310998)) (node (lf 972895731106496662) (lf 7527082325669036064814) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1056881) (lf 76968364376076) (lf 1056881) (lf 1056881))) (node (node (lf 30238650343447) (lf 954858789453594670) (lf 115454224154660) (lf 30238650343447)) (node (lf 8523341871) (lf 6641602571436743295004) (lf 8523341871) (lf 8523341871)) (node (lf 1056863) (lf 7896107285733515526202) (lf 1056863) (lf 1056863)) (node (lf 3326247) (lf 945833992576516110) (lf 3326247) (lf 3326247))) (node (node (lf 30239724216359) (lf 927853684363739212) (lf 130849266090022) (lf 30239724216359)) (node (lf 1486237360156401674) (lf 7822239229252087496734) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 13577380161132323242064) (lf 134148203773985) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3424599) (lf 81366276587540) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 89620801110040) (lf 1071939182068531222) (lf 4764917767)) (node (lf 30240126951443) (lf 7527055287578597376016) (lf 15972810820) (lf 30240126951443)) (node (lf 133605361377491) (lf 7379508371979579588652) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204713140467) (lf 891787497708224520) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 927828394321764490) (lf 810740302842593320) (lf 3355754522) (lf 927828394321764490)) (node (lf 12416622761) (lf 837768490630152216) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 7379517383576880857140) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 1107962482066243596) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107210760) (lf 954862087988478004) (lf 137447141163044) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 8043591149838238384156) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 133056343589026) (lf 9371900862525073948744) (lf 133056343589026) (lf 133056343589026)) (node (lf 3227955) (lf 891790796242862094) (lf 3227955) (lf 3227955))) (node (node (lf 12349472937) (lf 963886879429279828) (lf 1107996566926999590) (lf 12349472937)) (node (lf 100344827939109294114947084) (lf 7600833269868454576168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880275) (lf 639585915622244360) (lf 16577880275) (lf 16577880275)) (node (lf 3285391) (lf 1062930883167944724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 113260637044760) (lf 891795194289471510) (lf 1138699)) (node (lf 64325255864357) (lf 9371846788543219826704) (lf 8781596043866528170054) (lf 64325255864357)) (node (lf 134704738771155) (lf 7600896322462261133356) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792889672121417788) (lf 129751499767816) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 114910844559503) (lf 1080956280485314600) (lf 135247849472026) (lf 114910844559503)) (node (lf 16778772667) (lf 918836583665713176) (lf 16778772667) (lf 16778772667)) (node (lf 104575551798932480008470554) (lf 9371846808334429126708) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3211543) (lf 8707773006888699510796) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280076) (lf 963870386754863158) (lf 1107994367903711268) (lf 85837127663781805736280076)) (node (lf 4899512325) (lf 9371846795140289593372) (lf 4899512325) (lf 4899512325)) (node (lf 7315497005) (lf 666609719321985036) (lf 7315497005) (lf 7315497005)) (node (lf 3547567) (lf 909805195021025294) (lf 3547567) (lf 3547567))) (node (node (lf 59926403915789) (lf 1144046257687216240) (lf 111055641018418) (lf 59926403915789)) (node (lf 61028197523471) (lf 7600869298665473605672) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117027414004367540) (lf 666607516205088776) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3506553) (lf 9932521492) (lf 3506553) (lf 3506553)))) (node (node (node (lf 24740957921293) (lf 837759151358033948) (lf 7748524306153106620438) (lf 24740957921293)) (node (lf 31339772796967) (lf 927828389891653656) (lf 130855440597066) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 7896125292435443646508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 115457138711704186634747998) (lf 666609715228344332) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 5570453523) (lf 954857689941966892) (lf 1098993765584617498) (lf 5570453523)) (node (lf 12685058221) (lf 1080977167783411736) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 7896044233139708969014) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 675618011847245838) (lf 3440925) (lf 3440925))) (node (node (lf 104464343359630) (lf 1080966176089964602) (lf 16509747236) (lf 104464343359630)) (node (lf 1035945575865442498) (lf 7895963155152276619294) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1648379043718479918) (lf 8657600548) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3457357) (lf 134149948997646) (lf 3457357) (lf 3457357))) (node (node (lf 61026049777679) (lf 1134986279256260624) (lf 1062960569982206002) (lf 61026049777679)) (node (lf 936862535504150670) (lf 8043681228427855724584) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905775440055) (lf 9224047651573859532808) (lf 136905775440055) (lf 136905775440055)) (node (lf 3383707) (lf 9002902902068126203924) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 9002956945263654748180) (lf 90117)) (node (lf 130854635831471) (lf 7822122127965194256400) (lf 1108000964973576242) (lf 130854635831471)) (node (lf 5436465229) (lf 7822338313941447966760) (lf 5436465229) (lf 5436465229)) (node (lf 140204310192311) (lf 9127018504) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 81000834017446539126980612) (lf 954852741669879836) (lf 8781559988681230073878) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 783718697226534936) (lf 9076870052035007725642) (lf 30239992635415)) (node (lf 119311441748167) (lf 9371873825534146887724) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578889967) (lf 9076464693983683182604) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 46732801155093) (lf 981891932693938220) (lf 16375513114) (lf 46732801155093)) (node (lf 16980091037) (lf 1080981565829988376) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 8043681236124437119030) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 7453160223793056235534) (lf 3408159) (lf 3408159))) (node (node (lf 1319071) (lf 918844288233209928) (lf 1126029657402867748) (lf 1319071)) (node (lf 12101460473106039095304) (lf 8043555122140730982430) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140203907735759) (lf 135247849357345) (lf 140203907735759) (lf 140203907735759)) (node (lf 3195219) (lf 9224443971639603740686) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2483200005) (lf 918841536031588368) (lf 1062931982679490582) (lf 2483200005)) (node (lf 11879702697) (lf 6862963493724590800912) (lf 945866977925742660) (lf 11879702697)) (node (lf 14027432081) (lf 9371909852132142661672) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812229816) (lf 1071931485487153160) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 43433863667727) (lf 954852741804097566) (lf 3355738138) (lf 43433863667727)) (node (lf 3825655833) (lf 963864884028997656) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 7379517380278345973806) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 945832893064970252) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 1135002774548742190) (lf 135247849373732) (lf 118209782210711)) (node (lf 17114325179) (lf 7822194192156302082076) (lf 17114325179) (lf 17114325179)) (node (lf 761889) (lf 9371900854828492554298) (lf 761889) (lf 761889)) (node (lf 3244331) (lf 78068681310222) (lf 3244331) (lf 3244331))) (node (node (lf 1324087979945549830) (lf 1080976071694614604) (lf 557094) (lf 1324087979945549830)) (node (lf 927853687049044106) (lf 7600959365160463040542) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192107185) (lf 5460866824533992112136) (lf 132507192107185) (lf 132507192107185)) (node (lf 3539291) (lf 1062930883167862804) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541666230281) (lf 95668450738200) (lf 82467935797270) (lf 22541666230281)) (node (lf 1378133375302656018) (lf 7822230214356251344912) (lf 1099008059235991620) (lf 1378133375302656018)) (node (lf 1089990970954113218) (lf 8043591158634331406380) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139105067032763) (lf 1107960283043233800) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 9346855575561) (lf 878304193193394216) (lf 130849265991706) (lf 9346855575561)) (node (lf 4094124059) (lf 963869282075574296) (lf 4094124059) (lf 4094124059)) (node (lf 1117012018962530504) (lf 7379535397975390371892) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178765) (lf 1107962482066341900) (lf 3178765) (lf 3178765))) (node (node (lf 32437673615379) (lf 981891933230809140) (lf 129749620391972) (lf 32437673615379)) (node (lf 1548465) (lf 7822239228152575868956) (lf 1548465) (lf 1548465)) (node (lf 565285) (lf 8855392031758801862734) (lf 565285) (lf 565285)) (node (lf 3424565) (lf 1098956382188912654) (lf 3424565) (lf 3424565))) (node (node (lf 1342104577880981514) (lf 981902377450422358) (lf 1108000964973576230) (lf 1342104577880981514)) (node (lf 130306155323533) (lf 6715398561528040243240) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528305913909) (lf 7305550239107557474312) (lf 66528305913909) (lf 66528305913909)) (node (lf 3457393) (lf 81367216209940) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1812062219) (lf 131952334995480) (lf 1071939182068645910) (lf 1812062219)) (node (lf 93091568025198314593337380) (lf 783712100156669976) (lf 130855172161606) (lf 93091568025198314593337380)) (node (lf 118761551708308) (lf 9371783753541599313964) (lf 118761551708308) (lf 118761551708308)) (node (lf 139104664527037) (lf 9003083039456151584776) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7674638256168252850312) (lf 878297596391964716) (lf 130849266237466) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 927851479636181016) (lf 8389107771) (lf 8389107771)) (node (lf 14698561738) (lf 7822347327737772490804) (lf 14698561738) (lf 14698561738)) (node (lf 3424537) (lf 8781713105571002810380) (lf 3424537) (lf 3424537))) (node (node (lf 103364831715468) (lf 1116992774085738550) (lf 1071967769371164708) (lf 103364831715468)) (node (lf 1630279) (lf 7896161312436369653788) (lf 1630279) (lf 1630279)) (node (lf 139104127393965) (lf 81368424128532) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342663) (lf 1107963581578117134) (lf 3342663) (lf 3342663))) (node (node (lf 129754989985965) (lf 711647907975200784) (lf 134148203774002) (lf 129754989985965)) (node (lf 114912858300615) (lf 6863008542915004121128) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827109511223) (lf 675614712641273864) (lf 69827109511223) (lf 69827109511223)) (node (lf 3277179) (lf 1125981278890770452) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 155659) (lf 734173610343907344) (lf 137448886583316) (lf 155659)) (node (lf 1450033) (lf 6420223621556246741008) (lf 16509747250) (lf 1450033)) (node (lf 5436448841) (lf 7822347321140702724136) (lf 5436448841) (lf 5436448841)) (node (lf 9372058511608756486326) (lf 891787497707962376) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 112710479126669) (lf 1116982328255512604) (lf 9002956946363166375958) (lf 112710479126669)) (node (lf 93696104730989123407855638) (lf 918826688060915736) (lf 9003083080138081812562) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 9371900847131911159852) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118619886) (lf 82472767504396) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 117110136348821) (lf 1144008874291871788) (lf 1126030756914511898) (lf 117110136348821)) (node (lf 4228341807) (lf 6715326497336932417564) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 7896125297933001785398) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 9224047654872394416142) (lf 3522847) (lf 3522847))) (node (node (lf 3020234789) (lf 963880282359513160) (lf 1108019656671526948) (lf 3020234789)) (node (lf 118761216090310) (lf 6862999530218191224862) (lf 118761216090310) (lf 118761216090310)) (node (lf 140203773255855) (lf 135247849472033) (lf 140203773255855) (lf 140203773255855)) (node (lf 3342675) (lf 675621312529612820) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1543577607) (lf 963859940119330832) (lf 82465922514966) (lf 1543577607)) (node (lf 11879686289) (lf 7895981161854204739600) (lf 1107996566926999620) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 7379481350381815316524) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827377979483) (lf 74771354501128) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 87420906365067) (lf 1080953531370700830) (lf 115454224138266) (lf 87420906365067)) (node (lf 8120639541) (lf 837765192095219736) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 7822320302841473335342) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 1098955282677268492) (lf 3252619) (lf 3252619))) (node (node (lf 117659959279767) (lf 837768497676632116) (lf 111055640870948) (lf 117659959279767)) (node (lf 12819226783) (lf 6641611578635998052380) (lf 12819226783) (lf 12819226783)) (node (lf 140751985574048) (lf 9371864833728054919240) (lf 140751985574048) (lf 140751985574048)) (node (lf 3391789) (lf 945833992576598030) (lf 3391789) (lf 3391789))) (node (node (lf 31338833174565) (lf 954876381639639118) (lf 137447141310502) (lf 31338833174565)) (node (lf 44535388921925) (lf 7896161313535881281566) (lf 44535388921925) (lf 44535388921925)) (node (lf 9445818464107209818288) (lf 7305541231908302716936) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3440993) (lf 81366410887188) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760605864921497911300) (lf 100066497314840) (lf 10066640918) (lf 79791760605864921497911300)) (node (lf 33538661834789) (lf 7527091316375616405520) (lf 1108019656671526980) (lf 33538661834789)) (node (lf 46734814781461) (lf 7379517379178834346028) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144052860663513274) (lf 7748542312855034740744) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 82209907429036952849072136) (lf 918841537642201128) (lf 108856349179930) (lf 82209907429036952849072136)) (node (lf 8254873651) (lf 918834384642424856) (lf 8254873651) (lf 8254873651)) (node (lf 67626206978075) (lf 7896044232040197341236) (lf 67626206978075) (lf 67626206978075)) (node (lf 3375377) (lf 945832893065232396) (lf 3375377) (lf 3375377))) (node (node (lf 85232590831888008332066826) (lf 1144013272338382900) (lf 137447141310500) (lf 85232590831888008332066826)) (node (lf 1630403) (lf 9297996768450533867548) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 9371909876321398472788) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 909805195020877838) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 1144031964036055126) (lf 16509747238) (lf 1417261)) (node (lf 129756332400780) (lf 7822203205952626606120) (lf 129756332400780) (lf 129756332400780)) (node (lf 139104664576213) (lf 9076437670186895654920) (lf 139104664576213) (lf 139104664576213)) (node (lf 3211639) (lf 9932423188) (lf 3211639) (lf 3211639)))) (node (node (node (lf 5033385995) (lf 756694358065217564) (lf 909809593067536406) (lf 5033385995)) (node (lf 134702859460757) (lf 954848888546885656) (lf 9003083073541012045894) (lf 134702859460757)) (node (lf 1761367) (lf 7896107278036934131756) (lf 1761367) (lf 1761367)) (node (lf 1153060609606910140) (lf 639588117464072204) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3422724115) (lf 878301994438541356) (lf 909835981346619418) (lf 3422724115)) (node (lf 4094009373) (lf 1080973869248479256) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 9371900851529957670964) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 666610812592488462) (lf 3162395) (lf 3162395))) (node (node (lf 86441664369572614550798358) (lf 900827140340645946) (lf 1071972167417741348) (lf 86441664369572614550798358)) (node (lf 1468220762757849094) (lf 8855401011470265925660) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 138554371571884) (lf 1107966880112713748) (lf 138554371571884) (lf 138554371571884)) (node (lf 3539273) (lf 8781559984283183562766) (lf 3539273) (lf 3539273))) (node (node (lf 3288719399) (lf 810727101253746704) (lf 945864778902454322) (lf 3288719399)) (node (lf 114912858267791) (lf 7896026211044618059816) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672243) (lf 675614715459846152) (lf 140204444672243) (lf 140204444672243)) (node (lf 3391869) (lf 9932668948) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 13020446858) (lf 783715955024183312) (lf 82465788215318) (lf 13020446858)) (node (lf 7583703087) (lf 7600815242275805528080) (lf 1099009158747635762) (lf 7583703087)) (node (lf 5436416017) (lf 9371873823335123632168) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070710259286072) (lf 1062924286098178056) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 918820095555379338) (lf 783715955963707422) (lf 134150485868566) (lf 918820095555379338)) (node (lf 104465954168982) (lf 1144006672784883736) (lf 135255903092846) (lf 104465954168982)) (node (lf 135804116164759) (lf 9371927868729675431980) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056895) (lf 1062926485121351692) (lf 1056895) (lf 1056895))) (node (node (lf 116560313417877) (lf 900815593925050414) (lf 4563714084) (lf 116560313417877)) (node (lf 4228309023) (lf 7822176177757792567324) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 8043744286519220420662) (lf 778333) (lf 778333)) (node (lf 3227943) (lf 78069889187854) (lf 3227943) (lf 3227943))) (node (node (lf 3020201989) (lf 1117002669690388552) (lf 111055640870950) (lf 3020201989)) (node (lf 1663051) (lf 7379517371482252951582) (lf 1663051) (lf 1663051)) (node (lf 1144046262788145326) (lf 557089) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3490133) (lf 8781325800401094754324) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2617368583) (lf 1134996725959720976) (lf 909809593067274262) (lf 2617368583)) (node (lf 16174686353) (lf 9371720687753653223440) (lf 1108000964973576260) (lf 16174686353)) (node (lf 1522266157712302098) (lf 9371729710346070769708) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1702429936701104186) (lf 1098953083654127624) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 113810124955787) (lf 774711505823563816) (lf 134148203511834) (lf 113810124955787)) (node (lf 12416639157) (lf 954858784151683096) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 7896161322331974303790) (lf 5973286937) (lf 5973286937)) (node (lf 3318163) (lf 9395552268) (lf 3318163) (lf 3318163))) (node (node (lf 84626873552489231146975240) (lf 918833290969448500) (lf 130849266090020) (lf 84626873552489231146975240)) (node (lf 466993) (lf 7600869292068403839004) (lf 466993) (lf 466993)) (node (lf 1990851) (lf 7896161336625625464904) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 1125977980355772430) (lf 3457327) (lf 3457327))) (node (node (lf 10920724719606218145800) (lf 1117005968225271886) (lf 945866977925742630) (lf 10920724719606218145800)) (node (lf 59928551710733) (lf 6715389554328785485864) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 8781280757807751200776) (lf 16846332147) (lf 16846332147)) (node (lf 3539297) (lf 909808493555646484) (lf 3539297) (lf 3539297)))) (node (node (node (lf 109962438246537) (lf 109962102112280) (lf 1107967979624382486) (lf 109962438246537)) (node (lf 64324987412517) (lf 7822320286348798918672) (lf 9076707920249398837318) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 9371765739143089799212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658419804) (lf 9224281838754483224584) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 114908697059469) (lf 963862690173468712) (lf 129749620244506) (lf 114908697059469)) (node (lf 12752224443) (lf 981884780365135896) (lf 12752224443) (lf 12752224443)) (node (lf 50033349713947) (lf 7600959377255090946100) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490065) (lf 7453376395475658784780) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 918834390481076278) (lf 1062958370958917668) (lf 15944730714125)) (node (lf 5167980613) (lf 7896107269240841109532) (lf 5167980613) (lf 5167980613)) (node (lf 68727060930637) (lf 666607520298729480) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 1071934784022134798) (lf 3473729) (lf 3473729))) (node (node (lf 7315234853) (lf 1144034163059310682) (lf 1126030756914511910) (lf 7315234853)) (node (lf 52232104534031) (lf 6715425583125804515368) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104664330421) (lf 666607514057605128) (lf 139104664330421) (lf 139104664330421)) (node (lf 3424633) (lf 81368424267796) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13624270987) (lf 810737553593761820) (lf 1107967979624628246) (lf 13624270987)) (node (lf 134153036538004) (lf 783713199668314136) (lf 9224480031222948347974) (lf 134153036538004)) (node (lf 65426781003799) (lf 9371846803936382615596) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243728991) (lf 9002650696090946486284) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 5570224147) (lf 918828892922937388) (lf 1126008766681628698) (lf 5570224147)) (node (lf 12685107373) (lf 954875276826345496) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 7379535399074901999670) (lf 6241820749) (lf 6241820749)) (node (lf 3326235) (lf 8781316789903305113614) (lf 3326235) (lf 3326235))) (node (node (lf 855771900802154638) (lf 963872585778118714) (lf 15838576676) (lf 855771900802154638)) (node (lf 963883583378350274) (lf 6715371534432717832222) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 62129856700463) (lf 3355738145) (lf 62129856700463) (lf 62129856700463)) (node (lf 3293515) (lf 9224317870850037137422) (lf 3293515) (lf 3293515))) (node (node (lf 7449468967) (lf 927820693310210064) (lf 1107994367903711282) (lf 7449468967)) (node (lf 131405532717199) (lf 7600959370658021179432) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204444672215) (lf 8781325793804024987656) (lf 140204444672215) (lf 140204444672215)) (node (lf 3506557) (lf 1107966880113000468) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 4630585349) (lf 878304191582781456) (lf 891795194289274902) (lf 4630585349)) (node (lf 3288670225) (lf 9371702673355143708688) (lf 945864778902454340) (lf 3288670225)) (node (lf 16174948559) (lf 9371900844932887904296) (lf 16174948559) (lf 16174948559)) (node (lf 136905775325369) (lf 1125974681820889096) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1171471) (lf 878304192522305566) (lf 9076870023447705403414) (lf 1171471)) (node (lf 135252682399894) (lf 900814488306286616) (lf 9224480053213180903534) (lf 135252682399894)) (node (lf 1108004270019068054) (lf 7600869301964008489006) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105599) (lf 76969169682444) (lf 2105599) (lf 2105599))) (node (node (lf 47830836387863) (lf 963865988708352046) (lf 311332) (lf 47830836387863)) (node (lf 8523341855) (lf 6715389547731715719196) (lf 8523341855) (lf 8523341855)) (node (lf 778273) (lf 9371846811632964010042) (lf 778273) (lf 778273)) (node (lf 3424553) (lf 1071934784021938190) (lf 3424553) (lf 3424553))) (node (node (lf 25841275035655) (lf 954875282128011340) (lf 135247849472038) (lf 25841275035655)) (node (lf 1486237360290619402) (lf 8043600158137004769310) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 111225898279995991998988336) (lf 135247849619489) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3473751) (lf 81366410805268) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4765048839) (lf 92369915805720) (lf 1098960780235407382) (lf 4765048839)) (node (lf 32439150206995) (lf 7822203192758487072784) (lf 16375513156) (lf 32439150206995)) (node (lf 8929206034056162730178) (lf 7527082324569524437036) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204713140443) (lf 909801896486141960) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 927837190414786698) (lf 878300894658461736) (lf 4563714074) (lf 927837190414786698)) (node (lf 16711622837) (lf 900818886352863256) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 7527091336166825705524) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 76970377756684) (lf 3482023) (lf 3482023))) (node (node (lf 84628054252200188107194376) (lf 954870335466537012) (lf 108856349327396) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 9371756723147742019612) (lf 1564861) (lf 1564861)) (node (lf 892997) (lf 8855401035659521736776) (lf 892997) (lf 892997)) (node (lf 3277107) (lf 909805195020779534) (lf 3277107) (lf 3277107))) (node (node (lf 11812544648) (lf 1080980469741125716) (lf 1126010965704917030) (lf 11812544648)) (node (lf 100344827939109294114897932) (lf 7822194198753371848744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846315731) (lf 639585916293333000) (lf 16846315731) (lf 16846315731)) (node (lf 3309935) (lf 1071938082556903444) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1006739467) (lf 116559171977240) (lf 909809593067388950) (lf 1006739467)) (node (lf 33538661720085) (lf 8855391997673941401616) (lf 9002956972751445442630) (lf 33538661720085)) (node (lf 119311307530389) (lf 7822257251347178405932) (lf 119311307530389) (lf 119311307530389)) (node (lf 114852675792886373586534460) (lf 130851011411976) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 114908697043081) (lf 1116985077504344104) (lf 111055641018394) (lf 114908697043081)) (node (lf 1548349) (lf 954865381221548056) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 7600977391653600460852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 8707809035685718540300) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736230924) (lf 963877534855512118) (lf 1126008766681628708) (lf 85837127663781805736230924)) (node (lf 5704884293) (lf 7822338307344378200092) (lf 5704884293) (lf 5704884293)) (node (lf 68726792233005) (lf 78073982828558) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227973) (lf 945833992576860174) (lf 3227973) (lf 3227973))) (node (node (lf 90673421238059478307602444) (lf 1135043456478969976) (lf 115454224400434) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465414) (lf 7822230227550390878248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135041812513849524) (lf 81372987424776) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3539321) (lf 1062930883168059412) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42333143965709) (lf 878304192388087836) (lf 108861718052886) (lf 42333143965709)) (node (lf 65424767508519) (lf 954849988058529816) (lf 134153975529546) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 8043699245025388494892) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 115457138711704186634747966) (lf 7453151215494289850380) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1220629) (lf 954870334929666092) (lf 1108000964973576218) (lf 1220629)) (node (lf 12685058205) (lf 963886874261880856) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 8043618185729653817398) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 675618011981463566) (lf 3473693) (lf 3473693))) (node (node (lf 270367) (lf 1116994973108994106) (lf 16778215460) (lf 270367)) (node (lf 1646665) (lf 6420241643651337650206) (lf 1646665) (lf 1646665)) (node (lf 1648386740299874350) (lf 115454224138273) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3490125) (lf 135249460641806) (lf 3490125) (lf 3490125))) (node (node (lf 91277957943850287122137102) (lf 1143993478645219344) (lf 1071967769371164722) (lf 91277957943850287122137102)) (node (lf 1071971074416656526) (lf 8855337967672552390696) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 136905775308983) (lf 74769206820872) (lf 136905775308983) (lf 136905775308983)) (node (lf 3408255) (lf 9076707892761608142868) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 89619861536784) (lf 9076743921558627172372) (lf 155653)) (node (lf 130853696299150) (lf 6198817656675055681552) (lf 15838576690) (lf 130853696299150)) (node (lf 5436465225) (lf 7896125290236420390952) (lf 5436465225) (lf 5436465225)) (node (lf 9372063017957968363734) (lf 74769341120520) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 86321394720907) (lf 954870333855924252) (lf 9076707893861119770646) (lf 86321394720907)) (node (lf 65424633258023) (lf 810740295393411096) (lf 130855977467986) (lf 65424633258023)) (node (lf 135804250415315) (lf 7896161321232462676012) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578889919) (lf 675616912335618060) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 46731190509573) (lf 1080958479508570156) (lf 16778215450) (lf 46731190509573)) (node (lf 9298010295745849426076) (lf 1135039055815114776) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087583) (lf 9371846809433940754486) (lf 6376087583) (lf 6376087583)) (node (lf 3440927) (lf 7748308128972945932302) (lf 3440927) (lf 3440927))) (node (node (lf 1319069) (lf 927851485340483656) (lf 1099009158747635748) (lf 1319069)) (node (lf 12101460473106039078920) (lf 7379481342685233922078) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203907735727) (lf 137447141048353) (lf 140203907735727) (lf 140203907735727)) (node (lf 3227987) (lf 675621310382129172) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630683653) (lf 927831143100301328) (lf 1071939182068449302) (lf 4630683653)) (node (lf 11879702673) (lf 7379472327789397770256) (lf 13556596804) (lf 11879702673)) (node (lf 16174948553) (lf 9371927866530652176424) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410315055288) (lf 1098953083654029320) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 81604190059559036492267526) (lf 963859941058854942) (lf 4563697690) (lf 81604190059559036492267526)) (node (lf 8120639543) (lf 1144008871808172056) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 7822239238048180518958) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 9395535884) (lf 3195139) (lf 3195139))) (node (node (lf 12215107735) (lf 1144009973803499566) (lf 137447141064740) (lf 12215107735)) (node (lf 12819292335) (lf 7895981168451274506268) (lf 12819292335) (lf 12819292335)) (node (lf 663585) (lf 8043744288718243676218) (lf 663585) (lf 663585)) (node (lf 3260715) (lf 78069889269774) (lf 3260715) (lf 3260715))) (node (node (lf 1324087980348203014) (lf 1117004868713644108) (lf 130849266237478) (lf 1324087980348203014)) (node (lf 981896882577490058) (lf 7822320294045380313118) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507191877809) (lf 630578717038575624) (lf 132507191877809) (lf 132507191877809)) (node (lf 3318163) (lf 1071938082556821524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 107214061027352) (lf 891795194289373206) (lf 40133852274697)) (node (lf 1378133375436873746) (lf 7896017190651223769104) (lf 1108015258624950340) (lf 1378133375436873746)) (node (lf 1744981) (lf 8855247897879028072492) (lf 1744981) (lf 1744981)) (node (lf 140204578857179) (lf 1125974681821151240) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 26939175854093) (lf 900812295390167080) (lf 135247849373722) (lf 26939175854093)) (node (lf 4228341811) (lf 1144013269854748696) (lf 4228341811) (lf 4228341811)) (node (lf 1794139) (lf 7527109350565335220276) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 1125976880844259340) (lf 3211535) (lf 3211535))) (node (node (lf 50029859659795) (lf 1080962877555081268) (lf 130849266237476) (lf 50029859659795)) (node (lf 1548449) (lf 9371765730346996776988) (lf 1548449) (lf 1548449)) (node (lf 16577847527) (lf 9298239990318203011150) (lf 16577847527) (lf 16577847527)) (node (lf 3359031) (lf 1125977980355788814) (lf 3359031) (lf 3359031))) (node (node (lf 163830319906826) (lf 1080981569252753494) (lf 1126015363751493670) (lf 163830319906826)) (node (lf 129756332400842) (lf 7379481348182792060968) (lf 129756332400842) (lf 129756332400842)) (node (lf 8389566517) (lf 7748272096877392019464) (lf 8389566517) (lf 8389566517)) (node (lf 3482023) (lf 81368424169492) (lf 3482023) (lf 3482023)))) (node (node (node (lf 122891) (lf 136350381572120) (lf 1098960780235522070) (lf 122891)) (node (lf 93091568025198314593337364) (lf 819740897712504856) (lf 134153707094086) (lf 93091568025198314593337364)) (node (lf 1098997070630109332) (lf 7527172396562072010796) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153060609606975724) (lf 639588115316588556) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7674638256168252833928) (lf 810742501865848876) (lf 134148203773978) (lf 7674638256168252833928)) (node (lf 4094074925) (lf 954873077803057176) (lf 4094074925) (lf 4094074925)) (node (lf 16779010258) (lf 9371873829932193398836) (lf 16779010258) (lf 16779010258)) (node (lf 3473689) (lf 9003074034455920082956) (lf 3473689) (lf 3473689))) (node (node (lf 846764701413179532) (lf 1135007172595253302) (lf 1107996566926999588) (lf 846764701413179532)) (node (lf 47834058006599) (lf 8043735265026314502172) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554573168844) (lf 945837291111456788) (lf 138554573168844) (lf 138554573168844)) (node (lf 3424585) (lf 1125977980356034574) (lf 3424585) (lf 3424585))) (node (node (lf 129754184654988) (lf 756683904919994384) (lf 135247849619506) (lf 129754184654988)) (node (lf 131405666967755) (lf 7379517376979811090472) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440148023) (lf 675614713312362504) (lf 66528440148023) (lf 66528440148023)) (node (lf 3309947) (lf 891794094777991188) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 1161938600137375748) (lf 756694357259911184) (lf 9003074038853966594068) (lf 1161938600137375748)) (node (lf 3288719405) (lf 6641584550441164013584) (lf 16778215474) (lf 3288719405)) (node (lf 7583965261) (lf 7896134297435675148328) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 909801896485879816) (lf 2039929) (lf 2039929))) (node (node (lf 112711552868493) (lf 1134996726765027356) (lf 9076743922658138800150) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 927833887449874456) (lf 9076870056433054236754) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 8043744281021662281772) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619838) (lf 9076473701182937939980) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12080873621) (lf 810743601377476654) (lf 1126034055449444378) (lf 12080873621)) (node (lf 4228341791) (lf 7379454319987958022172) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 9371864823832450269238) (lf 8523604047) (lf 8523604047)) (node (lf 3178789) (lf 78067741704206) (lf 3178789) (lf 3178789))) (node (node (lf 3557105701) (lf 963880284506996808) (lf 1126034055449444388) (lf 3557105701)) (node (lf 114362699792520) (lf 7896017198347805163550) (lf 114362699792520) (lf 114362699792520)) (node (lf 1144046262788341966) (lf 108856349327393) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3375445) (lf 7305586274501646270484) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617319431) (lf 981874338628845584) (lf 82466727821334) (lf 2617319431)) (node (lf 16174686381) (lf 8043555114444149587984) (lf 1126010965704917060) (lf 16174686381)) (node (lf 1728595) (lf 7527055302971760164908) (lf 1728595) (lf 1728595)) (node (lf 69827377979451) (lf 909801896485994504) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 96217938927759) (lf 1116982328389730334) (lf 294938) (lf 96217938927759)) (node (lf 3825541145) (lf 900815587817930776) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 8855337970971087274030) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 1107962482066227212) (lf 3260675) (lf 3260675))) (node (node (lf 117659959279767) (lf 878304193998700596) (lf 115454224252964) (lf 117659959279767)) (node (lf 17114325167) (lf 6862999529118679597084) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 7822347338732888768584) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 9529753614) (lf 3440941) (lf 3440941))) (node (node (lf 22542605918217) (lf 963883580894396494) (lf 945864778902454310) (lf 22542605918217)) (node (lf 51132458688581) (lf 9298122870339612098590) (lf 51132458688581) (lf 51132458688581)) (node (lf 1153054011731607728) (lf 7453115184498247565320) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3473761) (lf 81367216193556) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110512261177481) (lf 107214597963800) (lf 1062931982679588886) (lf 110512261177481)) (node (lf 33538661834773) (lf 7822239221555506102288) (lf 1126035154961088580) (lf 33538661834773)) (node (lf 64327135158293) (lf 7527091331768779194412) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135045111048782010) (lf 111059801817096) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 82209907429036952849055752) (lf 927833893154439208) (lf 111055640870938) (lf 82209907429036952849055752)) (node (lf 67623924949019) (lf 927841584031383576) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 8043618184630142189620) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408145) (lf 9395798028) (lf 3408145) (lf 3408145))) (node (node (lf 85232590957988797898440714) (lf 837769597188259894) (lf 909835981346619428) (lf 85232590957988797898440714)) (node (lf 1663171) (lf 9371783744745506291740) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 9298239993616737894484) (lf 8389533805) (lf 8389533805)) (node (lf 3375425) (lf 945833992576712718) (lf 3375425) (lf 3375425))) (node (node (lf 3288703013) (lf 1080983768276009050) (lf 16778215462) (lf 3288703013)) (node (lf 1695823) (lf 7895990182247599030312) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 9224011622776840503304) (lf 139104933028053) (lf 139104933028053)) (node (lf 3252619) (lf 1071938082556919828) (lf 3252619) (lf 3252619)))) (node (node (node (lf 614411) (lf 878294296783290396) (lf 945838390623371286) (lf 614411)) (node (lf 103366442524820) (lf 963856087935844376) (lf 9076870049835984470086) (lf 103366442524820)) (node (lf 65426915254343) (lf 8043681230626878980140) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153060609204256956) (lf 78074720927756) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 5570207763) (lf 837764099630121004) (lf 945864778902454298) (lf 5570207763)) (node (lf 8389107757) (lf 1135017065582231576) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 8043744285419708792884) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 666610813532012558) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614550798350) (lf 918836589504331834) (lf 1098993765584617508) (lf 86441664369572614550798350)) (node (lf 127008023060679) (lf 9298122869240100470812) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 82472029437974) (lf 1957999) (lf 1957999)) (node (lf 3195211) (lf 9224281842053018107918) (lf 3195211) (lf 3195211))) (node (node (lf 3288719375) (lf 819734300642705424) (lf 13288128562) (lf 3288719375)) (node (lf 131405666967695) (lf 9371765736944066543656) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905775538391) (lf 7305586267904576503816) (lf 136905775538391) (lf 136905775538391)) (node (lf 3416479) (lf 1062930883168206868) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 872488965) (lf 810737552788455440) (lf 82465922433046) (lf 872488965)) (node (lf 3288703017) (lf 7822176171160722800656) (lf 1108016358136594482) (lf 3288703017)) (node (lf 7583965201) (lf 7896161319033439420456) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710125068344) (lf 1071931485487136776) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 918828891648401546) (lf 810737553727979550) (lf 135249997512726) (lf 918828891648401546)) (node (lf 135252682408119) (lf 783720896249823256) (lf 137454926381166) (lf 135252682408119)) (node (lf 135804116066455) (lf 9150666019036560490540) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056893) (lf 1107962482066145292) (lf 1056893) (lf 1056893))) (node (node (lf 116560313417877) (lf 918829992434565166) (lf 108856349081636) (lf 116560313417877)) (node (lf 8523341879) (lf 7895963154052764991516) (lf 8523341879) (lf 8523341879)) (node (lf 778329) (lf 9371909859828724056118) (lf 778329) (lf 778329)) (node (lf 3260711) (lf 891790796242763790) (lf 3260711) (lf 3260711))) (node (node (lf 3557072901) (lf 1135017068199903304) (lf 115454224252966) (lf 3557072901)) (node (lf 50033081294923) (lf 7527091324072197799966) (lf 50033081294923) (lf 50033081294923)) (node (lf 1144045712428351662) (lf 1318980) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3359063) (lf 9002686729286012026900) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764852231) (lf 1144003925214478352) (lf 945838390623109142) (lf 4764852231)) (node (lf 8855234388183685070992) (lf 6641611572038928285712) (lf 1126015363751493700) (lf 8855234388183685070992)) (node (lf 1522266157846519826) (lf 6715425585324827770924) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1702428837122097210) (lf 1107960283043086344) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 113811198828687) (lf 878296496611885096) (lf 135247849357338) (lf 113811198828687)) (node (lf 12416639145) (lf 1144009971319816216) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 9298239972726016966702) (lf 8120901657) (lf 8120901657)) (node (lf 3326211) (lf 1062926485121449996) (lf 3326211) (lf 3326211))) (node (node (lf 84628054144109948558278664) (lf 918841538447507508) (lf 134148203626532) (lf 84628054144109948558278664)) (node (lf 1056825) (lf 7822230220953321111580) (lf 1056825) (lf 1056825)) (node (lf 1990819) (lf 8855392028460266979400) (lf 1990819) (lf 1990819)) (node (lf 3522863) (lf 78068681326606) (lf 3522863) (lf 3522863))) (node (node (lf 10920724719606218129416) (lf 1135020366734786638) (lf 13556596774) (lf 10920724719606218129416)) (node (lf 59929625468997) (lf 7379472340983537303592) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662547) (lf 9076428662987640897544) (lf 16443662547) (lf 16443662547)) (node (lf 3211631) (lf 945837291111481364) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13423149193) (lf 109964249595928) (lf 1125982378402299926) (lf 13423149193)) (node (lf 64324987412501) (lf 7896107262643771342864) (lf 9224281872839343685702) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 7379535393577343860780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658419772) (lf 115457848393736) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97316511015049) (lf 963877533915988008) (lf 130849266090010) (lf 97316511015049)) (node (lf 137451705696443) (lf 1135007169977434136) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694811) (lf 7822320306140008218676) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522833) (lf 8707754992490189996044) (lf 3522833) (lf 3522833))) (node (node (lf 85835946946058649289785356) (lf 927841589735833654) (lf 1071965570347876388) (lf 85835946946058649289785356)) (node (lf 42336097181701) (lf 8855337961075482624028) (lf 42336097181701) (lf 42336097181701)) (node (lf 68727060930605) (lf 909801896485855240) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 1098956382189010958) (lf 3506497) (lf 3506497))) (node (node (lf 4094009357) (lf 1117024659922944112) (lf 1108019656671526950) (lf 4094009357)) (node (lf 61028197556239) (lf 7379508369780556333096) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135043461982863572) (lf 666607514191822856) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3449251) (lf 891794094777843732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 111060205011083) (lf 878300893853155356) (lf 1125982378402545686) (lf 111060205011083)) (node (lf 1098981675520925844) (lf 810734797835190296) (lf 115462277578826) (lf 1098981675520925844)) (node (lf 65427317907527) (lf 7600977387255553949740) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243663455) (lf 666609713080860684) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 3422773267) (lf 918841537910636588) (lf 13556596762) (lf 3422773267)) (node (lf 12685107357) (lf 1144026463994478616) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 7527109351664846848054) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 9002677718788222386190) (lf 3375389) (lf 3375389))) (node (node (lf 87971601760398) (lf 981886984287633466) (lf 15972810788) (lf 87971601760398)) (node (lf 1035941177416278210) (lf 7527028273677414498334) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 69826438094895) (lf 8657453092) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342667) (lf 129751902421006) (lf 3342667) (lf 3342667))) (node (node (lf 7449600047) (lf 954842291477086224) (lf 1126008766681628722) (lf 7449600047)) (node (lf 131405532684431) (lf 7822320299542938452008) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204444672183) (lf 9002686722688942260232) (lf 140204444672183) (lf 140204444672183)) (node (lf 3539325) (lf 7748524305053594992660) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1409392645) (lf 900809545336029200) (lf 909809593067192342) (lf 1409392645)) (node (lf 7583703081) (lf 6420241635954756255760) (lf 13288128580) (lf 7583703081)) (node (lf 14027448465) (lf 8043744278822639026216) (lf 14027448465) (lf 14027448465)) (node (lf 136905641107641) (lf 74770146443272) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 25840603766799) (lf 900809546275553310) (lf 9076897045045469675542) (lf 25840603766799)) (node (lf 1515577) (lf 918828887084204056) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 7822230230848925761582) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105597) (lf 76970377641996) (lf 2105597) (lf 2105597))) (node (node (lf 47832447000599) (lf 981880387217866798) (lf 129749620146212) (lf 47832447000599)) (node (lf 12819325111) (lf 6862963500321660567580) (lf 12819325111) (lf 12819325111)) (node (lf 761945) (lf 7896125300132025040954) (lf 761945) (lf 761945)) (node (lf 3522857) (lf 1107963581577773070) (lf 3522857) (lf 3522857))) (node (node (lf 30239321546759) (lf 954875284275494988) (lf 108856349327398) (lf 30239321546759)) (node (lf 120410416455883) (lf 9297978755151535980574) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323012656) (lf 1098993765584617505) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539287) (lf 81367216111636) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1122313) (lf 107213658325016) (lf 1107967979624366102) (lf 1122313)) (node (lf 11289668611578937106450) (lf 6715425569931664982032) (lf 16509747268) (lf 11289668611578937106450)) (node (lf 981902380739748034) (lf 7600869300864496861228) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204713140411) (lf 9127362568) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 927837191354318991) (lf 819747502097350696) (lf 111055640772634) (lf 927837191354318991)) (node (lf 16711622825) (lf 918833285130780696) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 7822239241346715402292) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 9395650572) (lf 3514795) (lf 3514795))) (node (node (lf 32437673631771) (lf 963869287243235380) (lf 111055641018404) (lf 32437673631771)) (node (lf 1564857) (lf 6863008536317934354460) (lf 1564857) (lf 1564857)) (node (lf 892965) (lf 9298239987019668127816) (lf 892965) (lf 892965)) (node (lf 3309875) (lf 945833992576614414) (lf 3309875) (lf 3309875))) (node (node (lf 12349415560) (lf 1117009266760155220) (lf 1062964968028782630) (lf 12349415560)) (node (lf 130306155323595) (lf 7895981175048344272936) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 639585916427550728) (lf 2007157) (lf 2007157)) (node (lf 3342703) (lf 1098959680723779604) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1812045835) (lf 116561319460888) (lf 945838390623223830) (lf 1812045835)) (node (lf 64325524299813) (lf 9298239956233342550032) (lf 9076743949046417866822) (lf 64325524299813)) (node (lf 134704470319253) (lf 7896044227642150830124) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245805) (lf 134149546344456) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 114910844559501) (lf 1134999476013858856) (lf 115454224400410) (lf 114910844559501)) (node (lf 4094124085) (lf 963872580610506776) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 7822338320538517733428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326231) (lf 129751768203276) (lf 3326231) (lf 3326231))) (node (node (lf 103914386137229) (lf 981884785264377910) (lf 945866977925742628) (lf 103914386137229)) (node (lf 5167947781) (lf 8043699236229295472668) (lf 5167947781) (lf 5167947781)) (node (lf 139104396091597) (lf 78073982910478) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211591) (lf 9530015758) (lf 3211591) (lf 3211591))) (node (node (lf 130304007577741) (lf 1144050655733727352) (lf 557106) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 7896017203845363302440) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135043461982617780) (lf 8781316786604770230280) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3187075) (lf 1071938082557018132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217707533) (lf 900809546141335580) (lf 9076689879462610255894) (lf 42334217707533)) (node (lf 34638307680295) (lf 1134993975837704216) (lf 135253487173706) (lf 34638307680295)) (node (lf 103367511432038939215151126) (lf 9371864818334892130348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138711704186634616894) (lf 81373255860236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29139004497941) (lf 963864889196724268) (lf 1126015363751493658) (lf 29139004497941)) (node (lf 16980091061) (lf 1080980466318344216) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 7527172402059630149686) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 675618012786769934) (lf 3490077) (lf 3490077))) (node (node (lf 270365) (lf 1135009371618508858) (lf 1071986461069115428) (lf 270365)) (node (lf 44535120453701) (lf 6641602572536254922782) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735783) (lf 294945) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359055) (lf 137448483930126) (lf 3359055) (lf 3359055))) (node (node (lf 131403519221903) (lf 6198808649475800924176) (lf 1107996566926999602) (lf 131403519221903)) (node (lf 1071971074416623758) (lf 9298059825442386935848) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204310421719) (lf 74771354304520) (lf 140204310421719) (lf 140204310421719)) (node (lf 3441023) (lf 115458653700116) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 90119) (lf 107212047581200) (lf 130851816718356) (lf 90119)) (node (lf 1071961176731410574) (lf 7379409277394614468624) (lf 15972810802) (lf 1071961176731410574)) (node (lf 7583965263) (lf 8043699242826365239336) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957968363702) (lf 74770146426888) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 112709673787531) (lf 963859940924637212) (lf 9224281846451064619030) (lf 112709673787531)) (node (lf 65424633258007) (lf 819747494782369816) (lf 134154512400466) (lf 65424633258007)) (node (lf 119311441748119) (lf 8043735273822407524396) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578824383) (lf 675616913275142156) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 46732801187861) (lf 1116987276527599660) (lf 1126029657402867738) (lf 46732801187861)) (node (lf 1564735) (lf 6346391615862070296604) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 7600977392753112088630) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 8781325797102559870990) (lf 3473695) (lf 3473695))) (node (node (lf 1319057) (lf 954873083104755784) (lf 1108016358136594468) (lf 1319057)) (node (lf 114912455614601) (lf 7822203200455068467230) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507191861423) (lf 311329) (lf 132507191861423) (lf 132507191861423)) (node (lf 3277139) (lf 675621310516346900) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 954852740864573456) (lf 1107967979624284182) (lf 4630814725)) (node (lf 16174686383) (lf 7527046280379342618640) (lf 1071967769371164740) (lf 16174686383)) (node (lf 14027399313) (lf 9298239969427482083368) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410180837560) (lf 1107960283042988040) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 81605370723237347941498886) (lf 981874339568369694) (lf 108856349065242) (lf 81605370723237347941498886)) (node (lf 3825639465) (lf 810743593928343576) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 7527172397661583638574) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 1062926485121433612) (lf 3219847) (lf 3219847))) (node (node (lf 14362591383) (lf 819754099167117364) (lf 4563812388) (lf 14362591383)) (node (lf 12819292319) (lf 9297933718055750565916) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 9371909862027747311674) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309867) (lf 891790796242845710) (lf 3309867) (lf 3309867))) (node (node (lf 1384489) (lf 1135019267223158860) (lf 134148203773990) (lf 1384489)) (node (lf 981897982089117834) (lf 7896107270340352737310) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057660081) (lf 630578717172793352) (lf 132507057660081) (lf 132507057660081)) (node (lf 3375457) (lf 1098959680723697684) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926016521) (lf 98966985670680) (lf 909809593067290646) (lf 40134926016521)) (node (lf 1482805) (lf 9371756716550672252944) (lf 1099009158747635780) (lf 1482805)) (node (lf 51132995625029) (lf 9150395803058917769260) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578660539) (lf 108860778528776) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 82209907356971112272592904) (lf 900827139132686376) (lf 137447141064730) (lf 82209907356971112272592904)) (node (lf 4228341787) (lf 837769590141796376) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978131) (lf 7600896326860307644468) (lf 67626206978131) (lf 67626206978131)) (node (lf 3244303) (lf 891789696731480076) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 1116991674574110772) (lf 134148203773988) (lf 50031738740763)) (node (lf 1515697) (lf 7379535384781250838556) (lf 1515697) (lf 1515697)) (node (lf 16040911047) (lf 8855401042256591503444) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 78069889384462) (lf 3424567) (lf 3424567))) (node (node (lf 163831125213194) (lf 1117010366271782998) (lf 15972810790) (lf 163831125213194)) (node (lf 114362968260748) (lf 7527055300772736909352) (lf 114362968260748) (lf 114362968260748)) (node (lf 68727329169461) (lf 78074452492296) (lf 68727329169461) (lf 68727329169461)) (node (lf 3506545) (lf 909808493555662868) (lf 3506545) (lf 3506545)))) (node (node (node (lf 5033287691) (lf 138549404860440) (lf 1107967979624480790) (lf 5033287691)) (node (lf 93091568025198314593222676) (lf 900805692213133336) (lf 135253218738246) (lf 93091568025198314593222676)) (node (lf 134154714497172) (lf 7600959372857044434988) (lf 134154714497172) (lf 134154714497172)) (node (lf 9445872513900345131196) (lf 639588115450806284) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1543675923) (lf 878300894926897196) (lf 135247849619482) (lf 1543675923)) (node (lf 4094074909) (lf 963880277192015896) (lf 4094074909) (lf 4094074909)) (node (lf 16779010250) (lf 7896161325630509187124) (lf 16779010250) (lf 16779010250)) (node (lf 3490073) (lf 9076861010750892507148) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 1144014371850010678) (lf 1126010965704917028) (lf 1302559)) (node (lf 1468216364308684806) (lf 8855392004271011168284) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 138554573168812) (lf 9932382228) (lf 138554573168812) (lf 138554573168812)) (node (lf 3457353) (lf 7748542316153569624078) (lf 3457353) (lf 3457353))) (node (node (lf 129754989961356) (lf 774698303697911824) (lf 137447141310514) (lf 129754989961356)) (node (lf 114912858300559) (lf 7527091329569755938856) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826975031351) (lf 675614713446580232) (lf 69826975031351) (lf 69826975031351)) (node (lf 3342715) (lf 909808493555908628) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 1335435) (lf 878294295977984016) (lf 9003083046053221351444) (lf 1335435)) (node (lf 3288719401) (lf 7379454313390888255504) (lf 1099008059235991602) (lf 3288719401)) (node (lf 5436448785) (lf 8855364989270316662824) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710259515480) (lf 945830694041714696) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 112711552966797) (lf 756694358199435294) (lf 9224317875248083648534) (lf 112711552966797)) (node (lf 135802102669463) (lf 954855485616750616) (lf 130857722298476) (lf 135802102669463)) (node (lf 135804116164807) (lf 9371909854331165917228) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061709118554302) (lf 76968230076428) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14228357269) (lf 819750800632234030) (lf 1126035154961088538) (lf 14228357269)) (node (lf 8523341883) (lf 7527028272577902870556) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 7896161326730020814902) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 78067875921934) (lf 3309861) (lf 3309861))) (node (node (lf 2751766533) (lf 981894680869027912) (lf 1126035154961088548) (lf 2751766533)) (node (lf 118760746303624) (lf 8043591150937750011934) (lf 118760746303624) (lf 118760746303624)) (node (lf 1144046262788341934) (lf 115454224400417) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3391829) (lf 7748308132271480815636) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764803079) (lf 1080953530431176720) (lf 82467935780886) (lf 4764803079)) (node (lf 11879653521) (lf 8855211853688846254096) (lf 14093533252) (lf 11879653521)) (node (lf 50033618231379) (lf 7600842279266732589100) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727731871803) (lf 9127215112) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113810124972175) (lf 1134996726899245086) (lf 129749620129818) (lf 113810124972175)) (node (lf 8120639529) (lf 918829986595848216) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 9371846805035894243374) (lf 5973385241) (lf 5973385241)) (node (lf 3285391) (lf 1125976880844144652) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 900818892459933748) (lf 409636) (lf 13745439023113)) (node (lf 17114325151) (lf 7379508363183486566428) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 8855365006862502707272) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 1071934784022020110) (lf 3457325) (lf 3457325))) (node (node (lf 26940786647049) (lf 981897979403911246) (lf 13288128550) (lf 26940786647049)) (node (lf 59928551710789) (lf 6420241649148895789096) (lf 59928551710789) (lf 59928551710789)) (node (lf 1153054011597390000) (lf 76974940848136) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3490145) (lf 81368424153108) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11275468937) (lf 102265520603160) (lf 1071939182068547606) (lf 11275468937)) (node (lf 64325524299827) (lf 7527172381168909221904) (lf 7748542346939895201862) (lf 64325524299827)) (node (lf 64327672045637) (lf 7822239236948668891180) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144052310303523002) (lf 8707773004689676255240) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 79724190736521) (lf 954855490918711336) (lf 115454224252954) (lf 79724190736521)) (node (lf 8254873627) (lf 954863182198259736) (lf 8254873627) (lf 8254873627)) (node (lf 67626341195803) (lf 9371783757939645825076) (lf 67626341195803) (lf 67626341195803)) (node (lf 3440913) (lf 1107962482066489356) (lf 3440913) (lf 3440913))) (node (node (lf 85232590957989897410068490) (lf 900819991971561526) (lf 945864778902454308) (lf 85232590957989897410068490)) (node (lf 1728707) (lf 7600959364060951412764) (lf 1728707) (lf 1728707)) (node (lf 7584194637) (lf 9298239994716249522262) (lf 7584194637) (lf 7584194637)) (node (lf 3408193) (lf 9529868302) (lf 3408193) (lf 3408193))) (node (node (lf 4094009381) (lf 1117012565295038554) (lf 1108015258624950310) (lf 4094009381)) (node (lf 61028197556295) (lf 8043564134837543878696) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028021) (lf 5534689829625983565832) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375481) (lf 1098959680723795988) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9597722763) (lf 774708756574732316) (lf 10066886678) (lf 9597722763)) (node (lf 134153036562613) (lf 1144000075715018776) (lf 9224444002425929318470) (lf 134153036562613)) (node (lf 65426781003847) (lf 8855337969871575646252) (lf 65426781003847) (lf 65426781003847)) (node (lf 2089087) (lf 8707502790911056789516) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 900814494413422636) (lf 13288128538) (lf 1812127763)) (node (lf 8389107741) (lf 1144024264971190296) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 9371909858729212428340) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 666610814739972110) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550765582) (lf 927843788759089210) (lf 1108000964973576228) (lf 86441664369572614550765582)) (node (lf 127008023109831) (lf 9298239962830412316700) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574799) (lf 82472029683734) (lf 69826572574799) (lf 69826572574799)) (node (lf 3244363) (lf 115458251046926) (lf 3244363) (lf 3244363))) (node (node (lf 4228243495) (lf 900799095143333904) (lf 1071965570347876402) (lf 4228243495)) (node (lf 131405532717255) (lf 7379535391378320605224) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775538359) (lf 7453160220494521352200) (lf 136905775538359) (lf 136905775538359)) (node (lf 3441021) (lf 1071938082557165588) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1409359877) (lf 819744752043212816) (lf 82466727739414) (lf 1409359877)) (node (lf 3288702993) (lf 7895963147455695224848) (lf 1126035154961088562) (lf 3288702993)) (node (lf 14027448525) (lf 8043735271623384268840) (lf 14027448525) (lf 14027448525)) (node (lf 136905775554777) (lf 1098953083654012936) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 918828892453707914) (lf 819744752982736926) (lf 9076861016248450646038) (lf 918828892453707914)) (node (lf 135252279746710) (lf 810742494416699416) (lf 135256305746036) (lf 135252279746710)) (node (lf 1108004270019068102) (lf 7379508373079091216430) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056889) (lf 1125976880844062732) (lf 1056889) (lf 1056889))) (node (node (lf 1237015) (lf 927837191689322542) (lf 111055640772644) (lf 1237015)) (node (lf 4228243487) (lf 9297915703657241051164) (lf 4228243487) (lf 4228243487)) (node (lf 778321) (lf 9371927874227233570870) (lf 778321) (lf 778321)) (node (lf 3309863) (lf 909805195020681230) (lf 3309863) (lf 3309863))) (node (node (lf 10773132750418941878276) (lf 1144024267454660680) (lf 409638) (lf 10773132750418941878276)) (node (lf 1486230763086635018) (lf 7600878300367170224158) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1974385) (lf 2105412) (lf 1974385) (lf 1974385)) (node (lf 3408215) (lf 9076473705580984451092) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617434119) (lf 89620666875928) (lf 10066624534) (lf 2617434119)) (node (lf 32439284441139) (lf 7379481334988652527632) (lf 15838576708) (lf 32439284441139)) (node (lf 120410953392339) (lf 6862999537914772619308) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702429936633724986) (lf 1125974681821003784) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 783713206245908618) (lf 783718705078321192) (lf 137447141048346) (lf 783713206245908618)) (node (lf 16711622839) (lf 819754091852234776) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 6863008549512073887796) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 1071933684510408716) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210772) (lf 927840490224205876) (lf 135247849472036) (lf 84628054252200188107210772)) (node (lf 1056817) (lf 7896017197248293535772) (lf 1056817) (lf 1056817)) (node (lf 1597603) (lf 9298113886230101524552) (lf 1597603) (lf 1597603)) (node (lf 3195187) (lf 78069889286158) (lf 3195187) (lf 3195187))) (node (node (lf 101166882300040) (lf 1144027565989544014) (lf 1071967769371164710) (lf 101166882300040)) (node (lf 59928551661581) (lf 7527046293573482151976) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846348531) (lf 5534662808028219293704) (lf 16846348531) (lf 16846348531)) (node (lf 3244399) (lf 9932406804) (lf 3244399) (lf 3244399)))) (node (node (node (lf 109962438246537) (lf 112161125400600) (lf 82467935895574) (lf 109962438246537)) (node (lf 31339638464533) (lf 8855337954478412857360) (lf 115462009143366) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 7527109346167288709164) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672658288700) (lf 8781596009781667708936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114908697059465) (lf 981877088682983464) (lf 134148203626522) (lf 114908697059465)) (node (lf 16778756283) (lf 1144014369366392856) (lf 16778756283) (lf 16778756283)) (node (lf 67626072629275) (lf 7896107282434980642868) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178773) (lf 8781541968785162420236) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280084) (lf 954863187500105782) (lf 1098987168514752548) (lf 85837127663781805736280084)) (node (lf 5704851525) (lf 9298059818845317169180) (lf 5704851525) (lf 5704851525)) (node (lf 62129722466349) (lf 9127075848) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522881) (lf 891790796243107854) (lf 3522881) (lf 3522881))) (node (node (lf 7315234829) (lf 1135039058432458864) (lf 108856349327410) (lf 7315234829)) (node (lf 52232104501263) (lf 7527082322370501181480) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135043461982863540) (lf 666607514997129224) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3473785) (lf 945837291111596052) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155085) (lf 819744752848519196) (lf 7453376400973216923670) (lf 1155085)) (node (lf 1499191) (lf 900806791724777496) (lf 129755928952906) (lf 1499191)) (node (lf 65426780905495) (lf 7822338316140471222316) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243663423) (lf 666609714020384780) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 5570256915) (lf 927836092177694764) (lf 1126010965704917018) (lf 5570256915)) (node (lf 16980091067) (lf 954876376337989656) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 7822257256844736544822) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 675618011176157198) (lf 3391773) (lf 3391773))) (node (node (lf 104464343359638) (lf 981891933633462330) (lf 16375513124) (lf 104464343359638)) (node (lf 1035945575462789314) (lf 7822176178857304195102) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1648386740367253550) (lf 4563697697) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3391821) (lf 130851414065166) (lf 3391821) (lf 3391821))) (node (node (lf 7449468943) (lf 963849490866044944) (lf 13556596786) (lf 7449468943)) (node (lf 1071971074416656582) (lf 7896107275837910876200) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 136905775440087) (lf 9076473698983914684424) (lf 136905775440087) (lf 136905775440087)) (node (lf 3359103) (lf 108861583835156) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 2483134469) (lf 900827137522073616) (lf 945838390623027222) (lf 2483134469)) (node (lf 7583703057) (lf 6641602564839673528336) (lf 1107994367903711300) (lf 7583703057)) (node (lf 14027432137) (lf 8855401018067335692328) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410315284696) (lf 74771354402824) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 43432789811215) (lf 918823944785068062) (lf 9224480004834669281302) (lf 43432789811215)) (node (lf 3825655861) (lf 927836086473162776) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 7896017207143898185774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105593) (lf 891789696731217932) (lf 2105593) (lf 2105593))) (node (node (lf 47832447049751) (lf 1080959579020197934) (lf 130849265991716) (lf 47832447049751)) (node (lf 12819325103) (lf 7379472334386467536924) (lf 12819325103) (lf 12819325103)) (node (lf 761937) (lf 9371864826031473524794) (lf 761937) (lf 761937)) (node (lf 3162411) (lf 1125977980355690510) (lf 3162411) (lf 3162411))) (node (node (lf 1324087980348211239) (lf 963882481382768716) (lf 111055641018406) (lf 1324087980348211239)) (node (lf 120410416439435) (lf 9150422816960100646942) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132188794928) (lf 16509747233) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3359067) (lf 81368424071188) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133315338245) (lf 94568939094040) (lf 1125982378402283542) (lf 40133315338245)) (node (lf 1378133375436881971) (lf 7379508356586416799760) (lf 16778215492) (lf 1378133375436881971)) (node (lf 1089988771796639938) (lf 7822230229749414133804) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139105067229403) (lf 1062924286098440200) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 927837191354310794) (lf 878301994170105896) (lf 115454224154650) (lf 927837191354310794)) (node (lf 1116994424628740264) (lf 927840484519739416) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16711885013) (lf 7896026217641687826484) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 1062926485121548300) (lf 3547567) (lf 3547567))) (node (node (lf 50029859676187) (lf 963877534721294388) (lf 115454224400420) (lf 50029859676187)) (node (lf 1564849) (lf 7379517370382741323804) (lf 1564849) (lf 1564849)) (node (lf 958533) (lf 8043735291414593568844) (lf 958533) (lf 958533)) (node (lf 3326259) (lf 9529769998) (lf 3326259) (lf 3326259))) (node (node (lf 101166882300040) (lf 1135023665269669972) (lf 1071972167417741350) (lf 101166882300040)) (node (lf 114912724082829) (lf 9371720700947792756776) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867093) (lf 639585917232857096) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375473) (lf 1107966880112738324) (lf 3375473) (lf 3375473)))) (node (node (node (lf 106507) (lf 117658683621400) (lf 10066739222) (lf 106507)) (node (lf 64324987297813) (lf 711654505045000216) (lf 9224317901636362715206) (lf 64324987297813)) (node (lf 134704738771093) (lf 8043618180232095678508) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067245757) (lf 135249057988616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7674566190327676371080) (lf 1144006675268616232) (lf 557082) (lf 7674566190327676371080)) (node (lf 4094124077) (lf 1144016568389681176) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 7896125296833490157620) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375385) (lf 130851279847436) (lf 3375385) (lf 3375385))) (node (node (lf 87971467526284) (lf 981891933365026870) (lf 13556596772) (lf 87971467526284)) (node (lf 5704818693) (lf 9371864809538799108124) (lf 5704818693) (lf 5704818693)) (node (lf 139104396091565) (lf 1071934784021995534) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227975) (lf 1071934784022282254) (lf 3227975) (lf 3227975))) (node (node (lf 130304812884109) (lf 1144052854756982908) (lf 129749620391986) (lf 130304812884109)) (node (lf 100949364644900102929465358) (lf 8043591156435308150824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 9002677715489687502856) (lf 2023543) (lf 2023543)) (node (lf 3219847) (lf 1098959680723894292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217674757) (lf 918823944650850332) (lf 7748542320551616135190) (lf 42334217674757)) (node (lf 34638307680279) (lf 1144001175226662936) (lf 9003074068540780544074) (lf 34638307680279)) (node (lf 103367511405016791359471638) (lf 7822347323339725979692) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 115457138711704186097745982) (lf 8707529812508821061644) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 46731190542357) (lf 963877534184423468) (lf 15838576666) (lf 46731190542357)) (node (lf 12684992669) (lf 1135023662652096536) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 7822320307239519846454) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 675618013994729486) (lf 3522845) (lf 3522845))) (node (node (lf 270361) (lf 1144016570873266234) (lf 1099008059235991588) (lf 270361)) (node (lf 40136939708425) (lf 6862963501421172195358) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058063) (lf 1318948) (lf 132507192058063) (lf 132507192058063)) (node (lf 3457359) (lf 8781713106670514438158) (lf 3457359) (lf 3457359))) (node (node (lf 131404458745999) (lf 6641530507245635469328) (lf 14093533234) (lf 131404458745999)) (node (lf 1071970524325265550) (lf 9371846801737359360040) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140204310421687) (lf 891787497707880456) (lf 140204310421687) (lf 140204310421687)) (node (lf 3473791) (lf 8707809040083765051412) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p38912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5016022821700f24ef22e5c5cb0a71500e34c821d0b3d500611580e0a7ff15e41cb92c30f750e3e214823301c50e361c68529071d4ff6181866aa7f7107c295459d8d3216729fcc42701c105960c28164a7ef0bbc32c53f58e021b7a9f9c4b9083214aa9d8c35108160eea5a5c17b0806028c3a7c527276205ba2e3c2e90d2a08342ad8b4b0e9e171a1c0c4ab06a20e023d1c17d05c205040ab470b82d6136c3d1870aa7e312a408d8136a7df060403d84fb02b54fb60be82eb00f2056a1a2c3450686108c04580e48b8f1a5427a85c70cb54fae129825f1fa94fa62da834f08ba11029f3c2b1096a1b4629386d1026d4f9638c81a2a7c70abc0da46d58daa1dae3ac876aa7c303fc27b93aaa7bf1f1c369c7b10da54f7610f841501914f661a58012a76b13f49da93d90cb54f6e0bf82b1096a04dc9dd8614a7b31fcc37ec7b10df94f5e2d885388e9f1fac3a753d586960fc41d352af869616d495746bf8d7e1c2a9e9c2af27a34c442cf53cf859e071a9e5c17d27954f36256817d056203fc9e5c13b0dee055a9e4c2ef09fa195c6cb8610a78f17041558266a78b0aac0be84b501fa04da9d5c17f27554f0e19c81390ea21b8e3ea86e2a7831d4419c53bf8a8e16329bfd37f06714ef60bf813b019a1e4e37187d50d9d1af635e87928e8b1fe43a24bed97da05629ddc7d90dcf1ec437353b98426167a9dbc07300254ed6177815aa73317049cc53b38a4e032435d87aca7631c043d353af8a4e1b4637187d50f551aee35d86d08f471afc3d153ad8f7e1c063fc8700a72b4e543c853ab82761bdc0ad53a98bd21cdc3e5c7df0f954e9e38a92d304814e3e268938ea74b13549c753a3821617529d0c6bf0da94d160be9344a73f099c3a086e0a73b09f498946f78dee1fb437047c38d761f0a3b3c7c50ecd1c7635f871ca737087c20a859ea7330ba432d539785de13f430a865b1b2f1f443f5c7ed0fd536066c085431b2d4e563ea87eea7271afc374539180ce0e5a9c7c2cb25bb03e496e538d886a1e1e00687870f721ab29c5c5450b194bd62a3837881870ec40e880c3144d1c6638c92f506d14e2626b8cfaa70f12441bc53858d3614aa9c1c32102f12d2e188829f06712c9e27884ff26f92c7658e82e305be2c9a58ecb1d05da2d2a9c0c3390c264dfe35c875086f30d2c1bc537d97da056a9adc52726b6115a9bcc52726f219f29bdc527262e4de63fb87a6a6ef0bd40b0c18502c14dd60c282f5063a0d229b9c32505254dc621e84e2a6df0d1c19e8200a6db0d0419e82d294e7028404f8a72a6d716cc29c536985e20b4a9b3c4bd08c916be35085aea6cb29e404e8ab097471d3c19c443d887a10fc2dd84e6970b2e8c050809f17092e8e5d1809d19514d569aa833882eb060c0ba4fd185063f429b1c7f70de94d862db8604a6bb0b2c12247d38d7e1eca35cc6b90fa52fb629386f70fda1ea25e1cbed06322f0a99dc4eb26b9055699d81548e571fb4395535d89fe4d72130c30904c14d7e0c2808f02c54d76251842f0a4e114c9adc7a90f1f1fb43c747af8d7a1ebc293477b8f621dea9acc29f0bce4d5e19c931726ab1d343fbc7f90fed4d4e1ce84e28db31f7c36c534fa2e2134c8b3426185ba0a7c11b8339269e09823a0c7ed0e814d461338339269f1d043f6874ea69b1304312534b829e4d263c286ed8f9a1bb29a3c22905f207829a2c15b04ce1be43a1c7d50e854d0e2db8538a6830be4137533f85f208a41a44173830605ca99ec41f07214cee37e83390d7a1d5299cc14f266a071a99bc31d05a54cd637793338f721c92962c397258a071a90dc3d124354cc60c1832102e51b1636287df0ed94cbe3b78784a65b1e943f2532b81524c8c3af53298a8e14e2993c0a9264b1c4c991c7cd0d8d1a0634985090d014c862a285388d4f1d74353876d072d4c7e34185450c154c762a391748d571b1c355871303410dc61a58370a6371de43e286faa6331a4c2868680a62f1a4c34053158fda1bda989c6990b3a4c4619c87c30f8a1d4a357c0050006053c37786af0ee20e6a3f0c7cd0fc11e563fc8794a61f1efc3bec7f90ef94c3696292c6a6174b2439053098a8a1822983c7150db71ee436d47618f4a1d82982c39b26074b140e4530180ca07c40e452ff81d20074974800d259a1bb2974c0e925d11ade35b8728a5fb1c9c359c00d0d631acc35852fb87364b1495a52b9a5720d9a97cc6b70e314bde38c836b25eb1adc3b152f38fbe1b12388c71103494bc6248812ca5df10d4976c7dd06d54bae237836b25421f763ae87df0f051dbe3e6876e8dd70a1412246d78dd61f7436b52e982a60532973c28508de4b723c4c7a50f114b963dc8786a5c700ec0d152e183e6071296fc2d30c954b7621a82450f121e9439e52db806607e40d2410981d2054c00e8108a5b3068c388c7110d4e1cdc12252d7a54e1cda386c7dd0e194b5612982428d871f7436152d38f721cea968c399259f00343b792cd8f9a1aa2965c06f01754b2695381a0a58f01b41cc52c58e4e4b0e3d28772a58301ac1cd52bf879e4af61cd92bb86d64ae6958876ca56f01bc00952b580d20722959c72703914ac63ef875c8e471f3439152af8922110a956c1f325464aae0d292a98e424a9e3ef8710a54b0f3c1b552a380d207cc0e452a181ee10d294fc03b03494a76208821d0b39) (ReplayFast.packedGroup 6 0x106c2d754cb850e03c412254c98b5e0d0c33654c782ee02faa62c2f904420d22a61c54706e95306a4a864aa61f0f84987859ca97f16cca5ec5d30c9952ee142819ea97310842d754b788923f3aa5ac3b3075e3ac2a59d04308924142a58c2410e760712a57c37f1c0552b62379450a9570c64a54d3550cfd529e3b78398a94b164411980baa737108c9cd54a381f203b47e15461a8c21dd2a50c2c92665156600d8e048aa301b42a8854f0ab215e40e286b70f79527e96986aca93b527400d80171f5d527670480251ba5526e2dd843f090614aaa4cc64b06521a42a4bc64f0c920bdc336549585fa19b2a49c2b70c4552460e3829b8e76090a14bc29b067a0a5aa47c0f505921baaa46c0251f59522e26283a9258d4fc60f493f08e1714143855489850a37a2a43c4c508d651eaa42c3850ece1ea2a41c4bd071552060118fc4a8ff1934336833b0d2151f68d081f11eb551ee2dd8442a8f30344048547784d21762a3ac1d71d351a9e1e786a7254951ce21085aaa8e3106c2d5546f87364cbe99784328bd319bc2f4546d860619329eec4d327b951ae3648726a8d31e1c218455180da1542a33c2dd0ead51961128202a8c70a2401b81a48aa30e5c9ff87750aa2518635b81c4a8bf0ac43ab545d83ee0712a2dc285266551663848338a8af0f340b380bea8ab07c401981a4a8a74aac0e2545180760da2a27c77f0f51513625d8622a897009c00c8e1ea893094c120544783c6242aa22c1f103894f4e9e9867ea57700d41e892bb072d510e01486b2a8831acc39e8240a86b14ec8ee540d86060592a02c7d10fd6195aa00c03906d14ff66f2801b205d4fe6237847320614fde07c9126a7e319bc2ca4d779aee1d5a9f3c53d0a7645029f0c46b079a0de29eec39b265e4ee29edc4d327724cbc96353c981f201b49e44b4b862e2d2a9e9c7af10014f36a1a8368a76b00d49da53c989a60b241cd82450e7e1dd29e3c595098a50329dcc4d325414ed61e8836aa763166c9ccc7c30f514d6618a93588dd312cc374470b82f61c2a9cbc21d27a54df60be937c82ab05f40aa4b2782fa2c9a9b9c41328094d9634a93c8a68b05fc9f3533f82fa4ed2539c2e726891fe634a93968fdb0ad49b9443d869e10f23efc4af27c11f5627b93cc8f8b29cc9b2476b895e1daa3dcc69727b50e0620583808f670ba49e347b182fe4fc23d6c4f327611eae34a93f68f4b1a5c9cc47698d324ee23acc2b9267d185634b86148c271a5c309460f8d2e183a0acc17d02b1055e0be815682b705f40ad467d8d2619f233fc6930cfd19e634986788cf71a4c33d40c78302031a308c6970c21195634a8654819b060406640c9830203222ccc6990b31167e34c859e827705fc09d413582fe04d209bc17f026d04ce0bf8132827305fc09c46578d2a195a32dc6950cb5194e34a86528cb31a5432c459b8d32166a39ac7590e691bfe3ac86fe8e971ec43b447098f621c2235ac74b0d691cfe3a5873e8de71d2c37946dd8e961b72378c7a50de11dfe3e2877e8ef31f143bc47338f8a1cca397c7c50e5d1e663ea87988f231f543c847658faa1d923a3c7d50e8d1e863f687a08eef1fb43bb47498fda1d223cfc7f90f3d1bbe3dc86ee8d831f7c36045278f66149a3d4c7ad0a4d1e9e3d585268eab1ea429347538f4e149a19cc75506711a8e3a98338801b1a8c00646b58d6a0032352c6a5001905ae0bd816a82db05ec0b640cb8302032a0b7c17b02dd4d3620894028d3f1a7c9a6469d8d3a4ff29cdc18728014e0e0c393f8a6bf06049ee47a389e21e8a94ec69927351a860c19382830b0ae49a040e5830e039206fc18701bd038e0c380e281c3061c070415f830a057a0b1c18502c50e8e1a683a282ef060c0bb45ad8d4216b22d5c6a10b5516a635085a8887f0d3c21f443b869e10ea34dc69925390dde1a5837686e70d2c1b9437586960dd2220c34f0881110e1a7844287430d341d043a7869a0e9a1d2c34d074919b634e866c8c4f1a7c31346918d361a42312c69f0c49188e34f86228c431a7c310461f8d3e187a0bcc18302f11a3e34d868e8d1b1a6c346468b8d361a2a335c69d0cd519a634e86688ccf1a7433346658d3a19921c7c187071d1d4617f935e8e370ce43a887d50e351f4e122873b038d1d5e19c85270fa61d5a3a6c74d067150fe19c87590ead4cce12281c90e774ccc39d543d8a8e0fd41bc543b898a10caa1cc0cf016d4b9e1cd932f0869082607c92e6840b081419f8208a59b018c96653e580764f92a1bc0f908614cb62dd8538a57b00d495e47738c6e4cb43b946ad8d5a0032a1ad2b10e6d50ce26a8432a863135421a542fa64e0692364c7a50d9150b626a92a08d531aa4006479b8efe1f143cd47e38f721f8aa15c36b283b4ac439047cda83a1d7a3dbc7cd0f6d50a6967839aa5d30174974542780d6509626b839aa8470694358c00d0d621c5aa05c03b281550863af941f8ce250763e687b70af5506e0e881c6a833118c2ea52fb80da4bea394c7290c6e1d2c3f3541786d61d76006875d0fbe1a92a0ac2850e21504e2988012a82319c42bd540f8eda15ec3dac7df0f6950361e6839aa8174bdc0d2540988d60daa962c06d2589501e1d981d7261b4c340e34083803a020a966c0ef02d200c4363c0a9001a4b34363476b82fa03fc156813a8dd304ec1c1876b0dd1)) (q (ReplayFast.packedGroup 6 0x583e150960eaa0f05fca83542580d25092aeac4052ba9562e0c0958aaac301acab0534b81ee4d2aa9cc2dd2a714aee03392baa6e712cc9b953458d2e4d1299fc2ef267d588e10f9622ac2b084cb0a530d80da4c32ad8c0ed2b6154ee154953aac37173cb0f560b857a586aafac4b52c15568620a95f4837b13f4ad041bb837a0d1c0dd5589896a5622ad5c0732b554c7e2db931eaa9f16dcaa7562b807606823d5c4fd0f55060e0398182ac530cbc3465627865e05caa49c4bb292554b6214952caaf70c8cabd5625867e0d1c1495623882a03249ef95f4ac4312c4309561f85fa19a2b0ec2210401586e25f86268c830bdc3208668ac33084c2ce561785ba0a7c35156158ae61672b09c325040158461a3834304d9583e18c84a9023a179c0cc960d82720a343a286deac170ac4309560981fe581e09d84570f1e1b82affc6312bfd4f0e25a82b12785581627e865aa7a3087c20a93d0ac071a3cafe868ca73310549cc929cac0316c499085acabff0c3c33e55cd80d6134cae64b39827a2ce2afec54527ad57ee2dc848f088557e61f983a6abef178ca0555f5843e166a9d8c21f082a4ec2a2fc4b528bd57ce03883c1074957c607886b2aa33546406655ef808a3152af2c2ad2bc957b61ea81f728c14e0615884b527012c2e2888b0aa80b501430a55eb8be61892af4c0770795579e01e81beabcb010c10d95a302750a6608b8298abc71d34af0c7450515577e3d3879908f9541e34b82b1096a541c30955dd8d761a8aaedc119054651640b755d98d06181cab1931ea84b07cca2d477380d60b3426b94250ce21dca8a3d58706913ef6a228fbd0896451aa22c449089a3eba6c3c0652889355e6ab81ad1b0d15e60fb8578abaf362c1298d82abab12942838526aba7015407155d184560392ae7c06301ea1ad2ae6c0f92719572e97a955d2985572603486b4ab8f00ec35a53dd80d64f72ae2c37708320de2ae1c2f904d951ae180822103c150c6a3581c8a69750c426a934aab830e9420b83a6ab7f16cc32e864ca80f017ca0355bd8afe56ee20d85acab731dd41cd55b78e721e141218433048e111408955b583ca23caad9c4170b7651ecaa88440ab63112c21955af840602daad6c6832715505600580072829061e238828325b9060e0c381832b570fc405c55a984a2090aad3c15702d61c0437a55a5826e568e37193c0ab430bbc32b559f86160ce2abed49f0489079e20e957c83cb07941a181e6ab3b00d41e89416ab37015402784b9084e0d22accc21f082a1672acbc34b069a160c20d83f6ab2b0cac2c28690ab270ac425a81392b231e4c065558f8972125aac6c09d062e05baac5c40f09e61e9a1d5c3ab075a1e9aac4c2b10c2150ce07b9432ab0f12f425b8376ab0b0ca43018690ab0701cc1f883a2ab0355b42d6842900a547ee1f983a2a3df12ec30f51e988e210c27a4cf4923de0f541ec91e8a3df47ec1e891eeaaff0cbc0bc4f4b8b8241927a4cf531e920f3c7a5557d844a02c4070557b8c8e1a32a72c32d29c955e6194868caaef16342ca9575844e16baab9c3752aba0de2a37c4d128dd55c62a38590aadf1bcc3ba556d884a16b2ab5c3150ead55a68f6837f23b9559e20b83faaacb181c30595638976189aab0c46f27b9557e26f947aaabb12e49ba555b87aa0e6a091c327024605ca362c3d507361b14054555989ae18daa62c5492989555e3c58430aaab019435a45878836161c11385acaaa715ac2b384210b591b76090836b0dba1d8aaa8c4b70691553e2a286830c0955362a18fb6aa97137c1d25549864205daaa3c28301e2551635881a2aa870bfc0b055418b1a02c42c754938bf6524aa9ac5552a6954fe25d8624aa7b12dc21b849a83631c74a1f827d036154ee07e84a9026d54e6184829f174554de15585c10c2154d610c859aaa67048c1938176aa630ca4301868caa5f0c042b1866aaa5b08cc072552b897204a2a94c15d0219531624a8378a93716dc99053fb865a16326c0cd8129894fce6c0949aa6eb36049fd4f9d9b024fca3accd810eb114ae6c093748693360429542d99b020d2216bc2cb059e3e72139c2d706760b62138c273068209c2a93c03506cd549626283cd074d548e46e88d90aaa22ca9bcc51106364de2585c31b0cfd2996585811b14c92dfe3fb867e960f2c1c5c1814116fd548621b84e2a5bf14d496f551f819e0142a8ec1592a374d7ca8cc6bb0df5545e15884b50c2654562ce95138f861f5aa88c283006e1c42a87c2cf039154362ce93df0195542e0788283048154262488442a5f7135c16792fa8dab1b541c155078d721e9aa82c065014d540e9588366a8d751ac0545501808a4ef29c8c3d1006a4ae49c84bed82fa0bac0408beca60701b498194eea60b01b4982546180da51841cb54ff82d202a2a7ec3f129d51ca639481c8a9f710dc23054f983f200cc0d054f791b2237c2b888b6a9eb24942b7891ea9e71fac3aa54f1a53a4f7c9af54ef80da0e5aa76c7c30ffd53ae03883c1074553a63bf87fea9cf017c0e254e58b161a42199c1810f521e9c35d86e301960ccc09d54e382be058c17d8110a9c30bd40b154df865605e2a6ec75d06cd516e07a945aa9b7089407254d9879e0e5a955c0092555516e164945aa9af0b8c32b94d58fd62e8aa69d2fd038d534605080caa99f0c8416954cd8b2a) (q (ReplayFast.packedGroup 6 0x446c6bf8283255a4c748ba92dd22be01c4a92576d869a4d0abb5d761004e4542bb4c1f126655d9e164951183e25442bb2c2f305a55d8e32e8648aec35d84b915413a826060abb0c0f92af95d660a89758a5eb0fbc97a575f85924c02baec169112d5d6e03594a0ad8700dcb615759848e044ababc01b1c354ede1a693b6aeab0fc41bc575388164df2ba8c65d0ad55d3e1429454ae9b150c81b571f80663c02a34c65d0acd1f762a191508f9716ccb8f45e98f9617a23aec7dd007211c43ae94688f0f00e43c3574ba73e04eaba4c1a725c55a9625b86088c671a4c34a8632aaaf13441e795f0a6c74d8c3eec35f06b21f729b1c0692aae1d761ab875c8f0f01ac3c396a48ca34d8c98b4635888a4b4c3f182430ca218d2ba3c0211d3d4f3e03493cea4ab135492a57458e2e53e2ba1c65d0ac95d0629f854322695cfe29f90d6ae7b134c960573b8a5a554e32e864b2aa65ce619f86908e5319c439457378a8644bab9ac42707215ccea4f86eaae630ad414a572f865e1a42abec069059255f2b96c01b1c315cae02a80512e5308bc0dc57278a8645e2b92c1f72a1d5c8e2a1911aae4300cc03192db8d624b6a9a4d34925d15b6632e96d92b7d5c7e32e85daae3b0a1496d555580665552b8dc3b11d6949de29d9276a5bb134c16493c927c24b72b8cc53f22ed5c5e29f927aae2b150c8b9571380d6018c7b3571182d2053ab87c54322d1572e2a1970ca65f134c99795caae1b14ec8b9557d806e0a0cabe570b83ee0722b84c54321594c361d881d126195ab601b82832d595c1e2a496aaae0b01b4165957cae0715d431b56ad85965ab2b80c4d105964c12b7fc1f325f5463629f918ca21b14fc88656fd80660b2c03296c4adf71adcb5c56f980da0e6ab7bc53f21255bd603690f4a377134c8dd56f38a7643fab78c22b2cad5bbe9bf8610aa1f01a4a8756ed859e4c02b75c2872da11b6e031803102d21b6c356567980ca59e2b5bc063006205a4b5b86acadd34e4c40146db8db60482b73c2cb1c355b9639181cb2cd95b8e98b96e182de1afe35f8802a31716cc8c556df89ae0e62b6ec4630bb15b6e16590c6ad571824b558604adb31924b6bc3230d215b562ed85d52da70aeca9f56d1a04e0a0c86246518ca2091c2ed52ad806e0b2414192aca84700dc1419422ad9f01a4951803725f95b3612a9156ad971254a1e5679806659e2b64c32d0b161a3ab63c7790dc95b1697e9300ab9f00ccae756c385065102ab7c06d2add5b060b482c928615afe1e18348ad7b0fac1a4556fa58e55bc0a75687ad0e0912b5dc33f03c55ae6269878b0eea4ee42358379079a4b02b3cc6b32cf15ade377814ead6b0b2495156b3965a0e92b58c48907120ddaab9c2010b21060eac183f1030655cab57c28325b55ab60f98710ad570ca434755cb80d6572ab37c4e30c9d56e603583d12cde56e2b54c2b70c4d4af61e892bcad4f1de43d4545783d2515ab52c47127715a8e0e9873b859259b439d92d4ad430b2c0e4569f8a0e577ab36c0692cd95006afa93bb02714ae63c884548ebb00e43ae9400872f4ae41cb569d804e0084750569bad2e3a728f4c02123d150261e69408ad331a0c3275697803e00747d7520f84be483a8f4c0251ce91f76a0087dd23d15a56027938300a95a4e225844920195a46225844920115a3e9c987f4ad1b0944740568b8f3e1372b44c05b0d655a1e0a786f10e794cae01a932b06cd5a1623b82870db95a0e89380231fa55a0601c902aa91b009ca46567f804e00947d5567d80720f640fb8169286159ee1288dda8877116421d56798e4e361ab3bc03b0d6559d687482c923cd59ce166934aace3033c027566f806a018c35a566d8592071a950c7630f164a82b35c48d2a9d59a62378368accf112c6e95665805e0dfc1b353a9850e4ea2976c03925d958b6269806b2c59598e00c80231bb159860348dfcacbf01a47d252ed88e24bb48f454a7865605da3add4a70eb550062389400acbb01c4596834907c60e8ab2dc22d04660252b2cc4e5074d595e17c81e2acab09bc17d810eaca712dc23455f188e200e49774ccd807257c25c7c2f104dd2e2e0218a3e96730c7416c4b2d877e0d22584cb2d16722c240a08b8e9673051c59c4b2d965a333409f8b8aaca30cf40b9564f85ee0582b26c2c90485592eae08348ac9314a423456478d06192278ac32b0b292e2665f8b8902362ada5c6cf171e360f3c78a4a7594ea2e3408c8ac2ac8b3bf41648ef694eb047c08e8a74ac8711a421f563f9ea6094c7c04f55844a038a77ad63f1dea09447aa5641865a1a3a0efc1df03ba0b62b1fc25304be3bb2b1ec6830c0d572e2698398a3d303cc8f4552587de572c1d152a1a54254941b5563b859e4a8ab1cc4bf0c3d542e129950aac6f121c21f55b386d6549421a554b89be552cad983a6a5a3134c03592d0ac6b01a4164949f25a958ce122863704ee19bc305563189be57cca4b562f844e0802aabc0f3007211c4ae49556ac5b1e1c21941b1854206c2a2fc17f28bd576e0bf95daab6f03e4adb53598d264d62b04c4af2c114e6634c9398a78705fc9e153d183024f429d8c18127614e060bf9380abcb0604af2559d80ce5672a18c0652861551e01b95468dbb00e436e537982f64de25f6c4fb17d9516e034945a8dd305fc37453978d2e4e5ab0bc3092c2d) (ReplayFast.packedGroup 6 0x4252583ce211cbe0a147174613855e184a518c0e3145f28bc05780b116f528be5c080ad185d28b6109959e94471284294817f08d6288c07e80ff188630dc61f8c39188a13fc0a084bf0d32149c3d38c470dfe4e4c35c876505620564b108077145e04e423b8382944712842948a31145a00f45118c9118de1a6407180e500ee4df42858507170602bc6404a23807a1284294817f09fe2c1c593852700ee1bfc07287a32bde288a583c69918c232540a084bf022a3582516c4a102fe28b427f8b070a4e1a6419a8c6118bf05049e54b078dfe4e4c3d1813b055230da516c4a102fe317c6218c6d19220aa434c93cb027604f43729393160e1aecaea81791902026c0578a2d18e3087c0654a31894205fc34b82b1146204ec37386e30fb21e9c27f8c6d2c4211d43744a318d2e183423584a10a5200f4517807726fa2c9c2858507170631bc64080af01c528be0bf803d01ca52dc5178c6f09e213fc51886970eaa4c5463880fd1872011450f4c71a68a045c08d815702ee2c1a518cc71008a28c2637cc6d008a28b2517ca2f18de10545124a2f808a104451754b798d601145155327aa621652983c011001e4ca293fc03328c605a49934e51806e069498381209c9f0f54a5b839a9c6749fc12991609c2f0c0c0b04ddf9bbe381c70b82551ba538067008e4f1c1a3944b518e2c9bbf377c719825f1bad377e12982511bbd600e72e8e1104a638bab4cc5b72d3160062738442affb02bcbcd8179067a0cfc19397fd0251433e87e82cb219d5ffe01981f128615ff620e80e32ff706e4acd57f9a5ee58aabcbc419084a56b24c1c981130614e26bfcd7f2f2d5e466bf9790af1735fcbc5564b9afe592aaa8cd7f2aa12ce66bf8b38a17f35fc85f56bf9afe5afab5ecd7f2d7959766bf965cad6735fcb59554b9afe552a596cd7f165954966bf952483bf35fc0ef559b9afe566aaaecd7f2ab936066bf8d80a7e735fc9f953759afe4dd27cecd7f1f394e166bf93848eb335fc3ac43499afe0d2216ccd7f05b15fde6bf955106e557e603995f8afeb1a4c18a93c0afe70234ae857f183e64acabf7c5490c095fb639e94caafd71ad43ba839b01464aca6cac2cb256535fe6bf8d94a3f701cc8fd52b38d664acabf4c2c92cf95f9e0f888e0afcb07440e257e381fa2b92bf0c2c903855f7e34987568e334a7c01d8718afbb00ec358962aafb70f54b9e4a0b978a282c0228a82afb319742eb57d78b5a15a2be8d7d12601298658c8a6102062c8abeac1f128b51aae35580a6872f0f3c1cb53e5834e0dec9f24ba7974e340408d8b92974f047408c8ba6afa7361cbe8d2a928a95f3e024804713d135fe2a18d7ead6f03bcb5b56478b6e591abe6c04913e95b0e07896c2af9707cc1e79460af93000c0009452af8f12fc08857c58c4a54fcbe1c4bf087d5f0616797bf8596428abdec33d067609b2bddc327025205d29abc50d0d26087c2b79356a61304a40bb525f8d1e4c2434652558c7a1a32927c63d2c511b5625880470daa032a875d25f21d64954927525faf76497c26b90ecaf77134c26890f289bb0e5427687550f421372bdcc36507050f861b283e0a9db15bc2ce94ed0cfd06ce0d9871d8e3a1f6abdbc421078d2116bda8845002620fc0e08842908b21040e08844af6b213c4288012af67108c1e357b184560782bccc08903c1367617f81e09137226444d80129b3308941004d9785ea0b4a6c7c08b02c535a66cb86148297134c0a54d6588525e626b1cd631b1e35942288d9c9ac735a46b1844d1b3135a6224844b1ad15ebe1939730ad1300ccb4457ad80e2004abd5c2fb02c95ea618b816c96730acc59c429b85920a6cb36571181ee1aca9a7c1f303414ba627195bea3a70b24393873d2cda47160c88242a377523c034949e9713058c0864a7594ea2e228dbc06301de5c4286dd0db236746cc26984d5245946ce91a84d72445436e87490dd09a2436a8a3d0c3216e42ac26890a8a1874d3c26b84d522b942fe8a383fca17b474c86184d7236d1b5e36b91c5217e135c8d946d78dae135426890bc8daf46ec8634109a5d21b5c08457a7873a139abd2d0c302d2413aa5bc76d28231ed4a0851c1a38246848d3844d1f8947068e094b71f914706228844b2381126e24f849b09720dd2bd1c177016d5e862e087f8af3b0b74bce579f885216b2bcec2a70e995e6e05781748e6b1cd4401579984660382bcbc325044e0b62bcac4c10c3d5e4e2d985db0baa130415d8624af2312dcb25439980c20ec41cc578f8c3a04a4093978d864e0a52bc5d5c127095e262eb85d50c120bec159810b04d95e1e497893706ca24f2bc2c2fd04dd5e0e0ec88eea37f07c40fb91beaf03247c470855512455dfe0b380a8aefb01c4747475d81e61d72bbdc54922f15de61bf81ad27c956ce3b1878b2b6558d607a9634abb70c4caed4b4b8a1e2d2a9acc50926b15d6e07a975aa65f03dc99752bd80ce4af2b59c0712d651cee07a873aac1313dcb04539983024e629d8c69927614f4634c93d0a6f31a4c9bc5777869a4cb2bbac0f52d4558c62dd9630a67f1a5499f56b18a925ac2b4bc0212d2d58562039614aee707c47965413869a01cca0945778d321a4c2bb57718da60322bb7d2dd2e115dae14b890ea6c707c40329422a5bb4b7407c9362aec30d2c95b52ddaed65d8401380211d4a)))) (q (q (ReplayFast.packedGroup 6 0x37544ab81031bb537862de800f0692107c212856503c602540b28e2f314a37544a9881712ca21dc4b095ef01fa154c99f4dd59baa0a146f08e189bab38141288dd4b14b2c1c49358a38a620dd4448986d0c320af415d82b731464db4c529897117a2034c53c045160d378612882851bc1629649388b92e6a6286c4f98a11c41625eb9a989f2cf759ec708536db0da0af415d82b7129e2314497973526da625c4b458a3912261b430c861d057a0aec15b829d06820d1c19e8c9506914ba616988c0992b044422e80fb0a620dd42de8401092e04a464a81e303c253ac169930909c64ba4c3e98811bc65cd446688c506ca234ab9ac043009220726f1cdf91bde607c6f14c95992a628c49797872e69628ec4d894f11de262c40e8189023a010c6f2589b8966012409d86e10e825cd4c42818905ca099ab9ac0490dd13256298837531452246c3686190c3a0af415d82b706820d1c19e8891022211742e69735192a0d2421484233135628e45c88c53116620c83d589b8a620dd42b281e31c5214d4648800f30cf0e8c2714c959096211c007853106ea32544294891b0da1874007853105760adc1a0833d30d60dd444888531096211c64ad89f046e3252448c61d30ce14d41a083471122078c0f094eb011a628cc4d85cd09ce1102c51c65d31371594214834891230d0419e82d3112138a616a989b124e22e4495892f009238bc71498a1850a397a714c2cb1c51626ec4d88bd118a230411b989faad238bac4dd89b11da25344b48189009262767038e19050a3812c4dd89b30ea012411b88ef031244bac4dd6e7031223a4c4bc2371c5d5b9eb738e0691231874c36986b057a0aec15b834102c2224443e887310d621dc43c886f009208dc0c48e06912305fc30e986d30d60af415d82b7053a618c44880fd01fe249c45c8937125624bc4728939042a0c2425984050b9a252434a84fd0ead22467db8891117224ac49780491ba20b246eb4891b12e62549b780ad024a22440c488bd1182626c447489191d223b4448989b846e0464c4cc13d202d625ec4b818911d223b44778199046e012470e5897916607044605895916e062447058678c3a619cc49c423069161e614182851f2d61d645e8049129d619ec3686190c3a16f429882bd05760adc14e834130ea0dd42318497025261e4425884710a6215c42d885f10b20d441b2986720d20a0c8eb58798a620dd40949879311e62466e7892eb11f41ecc45988d8092391ac3cc53106ea5e1c6e7987930ee05940449883310a6224c45c8bd023a234ac44c049310f0624708588591ee0d9447e4dcf929e23144c58987023a61bc0818dcf1f6d620ec428365119a620c47b588591a623f4c41c04903123792c40c49f20f661f6c3e895902322292c3fc1250a620dd4425885310ae216c42f885910720d441b2811f20d161f608d811d112d373e0d68dceb0f708dc7c45879b0f60d94466899930f226aac3dc8d31372267cc3cc04906a25822c3bc87d110e0d944404ff5820603f44414fa19fca3fd47c68fd525ba3e82c3ad86d0c3a5cd2c39c07703c2059441f8081106d61c6058936eb0df4114829846f209161b630e82bd00aa013cc35c427069161a641d81991085619e8898fc504a24642c32c8e9011221dac31c2e105d60b9c61b5861982a13cc60242c5858a1444c305853856a614ac30c2c90596617e0b586bf0cf9617628585111395616e2e182ab0c2158beb17858cb09314d4c2458598a6a116c21f58578a620ddc24596bcb0ab5844bde8202b0a70ca414a5851890e05dac27c95906ca253ac26c2230401612e31d8564b09312f425c843eb08f14c41a493750b42159431d858cb08b530cc21c3e90691610626982c92add60fe2a0909cafbb06b400c97dcb07b074400f92fd29cd60de01e8043306d1b3620784f9019219643f586ccb07707c40f99622b07310bc6c8933ab06f06ec45c5835820e040c41b58339f5a3ebc7c2976f1f6960c60288853107638440238804b05f26cc1b28992af775eec0bc582d92fe15d4488582bac520cbc2498176b05314fc893582784aa44c2c12cfb903ae39d2c11d7c130453ef67de913f22da11447da5823a2720b2485b581b801e0794179981ab043152c0ec83b32b69607e26b981d859e25d2c0dc0930456078a7d3cfa704a2435ac0cc7270de20532c0bc2bd03711fe625782b10b7e1fe2904c2f303c14026804825104be4822804d00904a63f623d2c4b10f4935a6081813a8f4b0aac3d285c11ad160561a19693868206e2907c3010abe3ffe11681e29fdb3fb4b498ffea01b4034128920ea01b3f6c129900cb027100c1ca83deb02308841015211867e07828fcc2531255477e07c8242a20f441c90882cf21a5441e16582c9220d3b168ef83b123f13a467488ec505923a5a748c2cf05963a42c07c1d31d3a0ebc7505809b01260361648ebeb0170ce437e8156b0135bc4857580792fa25ec2df8970b00b220c1a8887eade307440e98e92ad4723e4040899aabdf01e403d88f2ab3f5afc0f054b7a96e079295cc4ff085e128c95c87a6a96f159411681e0a2c300f409c4d618a8646ca64ac2d32f693246169864c89bb140420184dc9903003c04996f1012d31be8a183b122c131862a18ea697070c849b44b819f2a3f3c1418fde96f714d414b829306525fba593c5e5023a) (q (ReplayFast.packedGroup 6 0x38941298e048a2f023c71385170c3d375670a92e91c61145e28b82bb057a22e404782b70976130402a8dd4a6db14a430f4e278c360af4713936d30d601529b6c51705760af445c933d811e600a974c2531cc5389e15e8517057622e4047804f300537d6406804f119a20ec45e800f024a223c05c8119013e36da6eac83b0252622c6f28de904a637d228bc2bd107605fc15d88b9056e22f4047829d06820d1c19e8dd50dd2145c2ef8e27084e109440688d9043e1a6497485f331160b4c460823706120b74af152e991b22034466800f11be4e2c2b78203116e02ec050963f1e5d389e41d86e9117a14c41ba88c52ad208dc97445178a2e023c30f4de1a0b211bc82e4dd58692145e01e82bd107614c415b84bb098204a4c4588c506ee623c1bf906e835f419c81e82532139023e15e861d011e06bc41d851706921ba620e84190cb7203430cc0451189145e15e81af1076023c30e83490802107428b84190966231228bc1af057a203415d88b91076023cc36829d06820d1c20d841711b2087c1e981e303c2159403b85cd277a040c46743d391922364406800f012a22cc2b4807d0aae36c20d7c1af011e61b430c861d05760adc14e8341068e0cf41e983490802107420c865b2e6a145c3748df1024a35646ea811108ba125cb5e81789ab35cd47178817129e086c2598e110312094447493bd00ee0782374ce2f022e325424e894f06c61ba41288e108a2f107420c97351c5e106c0948e111be20944c3e8173016a32544ac8961121e12a42b88516992b0a1c1418e268fdf2c1c28dc39120960f0e0d683c287a7249c4238349083a10641e941af811e61b430c861d057a0aec15b81af0692107420c865b0a365cd4c52451b867a0adc15e861d0c3261b404781af083a106432d97350a36611434887ee8a3761b415b82bd0c3a186404781af083a106432d97350a361fbe58389668cb7023c20b841d0802196c42b451b8c320cf4348856d011e106420d841d30da0adc14e97350a36145c07d8dd5312e253a28dc08f08321074259936c8a2f5cd409d86e50f860f4c4a7869b12c10f4eb9a8b06835f22f441d88df270a107420c880d314e2312047d86d0c3218742de8535057a0aec15b829d067a023c2898515035e0f4c45c88cd0a1a141c28088df11a6235c346957b0c7618a446085db11ba0b7421b953d0cae045c3f786e308c603ec09b43d38c3a023c1a4851b0a32144c30c85bd0a6a14c415d82b7053a0cf41e98927126e14342838501129624f44a0868d2af618ec314892b0bb6252418482e3086e195c24b87f506ea50fc213821b10290f4e19e829d056e0aec15e85bd0c3261b404781af0c3a0d241a0933d0a2e14341e945179c5e255411b82d312dd0f4ec3682b7057a1864047861d06920cf414e82bb0b7a06bc99e8e2f0a2e14540078341068e140464a8427083e35646f083a3043603ec9de813b00ee1b940f086bb0196026c1e980a126de62547064c95811e140428382b7057a186430e8349067a0a7415d85bd30da06bc99e853106820d1c1ba967b313a32546ea589d8a6a25744b389590d1a125c31d989b886e176ab3dd86d056e0af430c808f0c3a0d2419e829d057616f40d7933d1c5e59ec30e808f0692108c214853106ea0cf414e82b705760af42de861930da06bc28b8341068e03ec08885cd08ba159424b81e33136262a99ec04900860e44448850d0a0235642139875132e263c11b957b12d1356640b8835105a08dcabd881891232614213882487870a148bc4391a25e06b48cb41af8a361464289800f1096211c41d88590a1a140443488610d1a55ec31d86292f6a219c11b830905ba38bc32b912f0fea06bca1f408fb0da186430e82bd05760adc1a083471122356442588471076201442c84090cb6215c99e883f03c6078404783c3021a0e446ea9873808e214a99ecd591122216440284090cb6215c15e883b0576211c15b884b30da186430e8189267a214c023989c9bab3754717465b900a0af441d82bb108e0adc42585bd001e0a741a08347067a0ea432d85cd0222216cc3998a3107e02540c48165306a39d2c51c00f03c6483c2a5865d10c60b54bda830905ba4f4232dc8050436060414e8341068e219c34a82e909f2519c41f81e303c2152c03b865b0fe21fd435d943f01920c4404d936f1085519e1d4800f0396062403e855b012a15ac7534d59912261b430c861d057a0aec15b8341068e628cc5488bd11722334406840928ce078445982e5267a232403e8d590b9a2374c55855b1d6a3afc1428ee69ab322e408888cf02ca12bc08184f310d635649be5467857a62a44668891101a1024c51986d0c3a519c99e88c8a8cf0af440682bb11720adc45e817f30da1874007829d06820d1c19e83a9012a078cc5585cd0cba483c46782d511b212bc27988c10d32087ca3358ab875262bac54d8a931462244c36861d001e0aec15b829d06820d1c19e8043102e2094c55933d1042025420181e3315a1734c57c565084a0e42c56c81502fe14d42ed88270cba483c25784f305aa20bc40c8699043a519e1849466b15720540f08811031244bc11b82d3103162a6c51889130da187400782bb06820d1c6f081110b9a0e4420f84250aca078c04a8b88a67f25744a0823712e93786c3686190c3a0aec15b8341068e37842e68e2f314a) (ReplayFast.packedGroup 6 0x147462384b10d860c0c58c817d11ca239c1a1833b0b5a16bc2b686610aba4c8461d85b908164dec288850d0a0614245be8c3d18863104270848d07e605ca28ec6c306020bf40438c3906062c640be88e511ce0d041a185ad0b5e1474331855d1892189c3108c3b094212fc25d8a97215e4c842f7840b188230d428482a3023a1b42361c2fd0602239447386990d261a5c6228c49188e14761a183410b5a16bc2be86630a7217ac31043858b9a189a043c34905fa0c041c28a1f06062c6417b8c3705b60d0c19d84a1098212e40438c4718822a5c15886c3013614749d5813b00f61b9461d86bb18e2311437ec55d0b5d1b0ec5c81570df21b8c09b87b1022e05cc5be451d85fa0c041a08343152e010caf38bb0870b0c0c18082fd163205f417b8c3705b60d0c19d8a970692128426084b9010e311c620869705620e1401e80e501c601dc0ad86f90dfa1bfc37187b116fa02b40578c29187a28b42838c450a4e100cb78438585621a5c9e593ab027a01dcc5c8b7d01ca02b40bb804d1852045c5d8830b041e4f0a062c30d02d9021e25e90ae81070c0417e800d05ee30dc1868303163204f447288e70686147427b84fb187e30ecaa88349188212f454b8c3902360ac40b587050dc6540401e8045143e03940438012801b0c0417b82fd186e0c341818b19027a0cec00684fb09e230ec62184230842105c50f8c45187a027c0b687070f8656642b6856f189218ec347400d88020c0417b82fd06062c6434b817d001a1c043a9805b896a2a5a006c401186e0c3409e869702fa05b400693150eaa12c42538c3918823e742138c3d013e287a006cc37061a04f40b6816b0062100434b817d05b605640ab805b003a039c0068a970d86517c25a812f018a1ea450f80830ece109c61c8353070912b661b813d0d2e05f416d8c3f095a1d5498a90af02ad62f62ae85aaade35bc461d58bb8b9a188ac5cc13d02f22df2c5bc55d079562d662296f18aba52e2857d0af152e03fc61f50af820e03f45504d3fade23a3c0eb90ae96cb02745aec21101952d6e69f8b6516b613ac5ae4b6589da13cc5b24d3f89ee13ec2788d3eb16704641518138b0b712b4c2d58b182f6102404f97f2b15f10bc27f95deafe7143c3a745dd848e183422285c30bba0d440838ff096f3108cbf94b738bce19f2538ca7116e62a4408f8a8696e7046408d8bea94e32de4538811d16e51036206859a87c3141c1f058ad82fe12d43d758ab886e1392c54c365023a1202c39c5f3289949562f9953ea2a70c8c92a4c71882a31c276aced522a6075c74f4ed583a6074476a4d69855235a2b81c103237d540608d8138a37f104c15495009e7b46fc79e50cd81f203dc866546f879e07cc982545380da514a9d4c0f727194e1e07a80e91f594db600d80211b4938969d494ca9b9f18dc9f881c89ab3151c9c343c389a203e4165946f08661e1439187e12e060722047cdcf057a0adc1e1884b0a2e61d40474517898210641a4408f85760adc1e189271096373c28b808f057a0a741a0834700aa377cbe38349080210746ac43c39b9e145c04782bd05760adc1e183490802107420c841b26da38c4a448e25102a251410d8e212a1a06644864e259c5e38946ef8283022237c4230849302515226b9a987310090f0e28b808f0a6a0af415d82b70c3612ec26084bf2f8e04a402a843f0fde4cf41c883c3025e3f461438fd0a67b32547174dcf856e09fc6e7933d291238bc1a4861b097632540948df0a91309fc15e9488b14f4a441299206a67b09fc15e933d2913578c02a533d856e0aec4938dcf267938d671a94891bed629610e82151209628e48b89b10ae226dac4ec00f074e26bc99f8f48908b003c4224e35992a0a2471a586992aa066448b5837b0d2212a6e7c27f069260dc01e8517011e14d429882bd05760adc30d84bb098212fcbe38379025210fc1e180491b9d0f0e1c8884b10b60f0c8e0589785ba0ba44be588f8b0a080ac1bc27f0a2e0aec4238049125e578e260834885ab4eb40b7427f8a2e0aec13f82d5108e60dc0248815084e24ba13fc2bd1c6214a4047800f0a620aec99e8937311e0dd4497827f08460e8c4998e3d1c8e39341a89787072a24e4a7d894084ff0aec15e8e31267a211cc47892f096624dc15b89270a52100428b808f053a0d1c19e88152bc6086c9b78203013615b4065861f1c5e1b2c36786d30bbe1fdc37187c702721a6c13f8945263216144a5588f85760af4718933d108e0adc49385290a2e023c2988347067a109c21295e30406163430f85f3025224f4c14c11d1be1578e40a8937001e243405d8199014236f2a86c347067a4dbc101809b0ada5432718c04f084e015216ace3105aa578a974d82922690b5621382b7057a145c9748529011e003c1a0833d0c3e0e44bcb823705aa206402197b4abc738c415b82bd0a2e4ba4294808f06820cf430f8391046e578c024973512d210a4ad682d4abc7003c42997b5008e0b5440284292b5938c615b82bd0a2e4ba40478347067a080c71891c72bc659ecc36884310a615cc023886308522012c36c0492e6a244c2148573132159ee42c80491309578e8e3800f084e02ecaf1963f9086010c40955e383ee4e2e79085411e854ba642598750086109c40b4e31b0d2066402480431226109c4094e2792c253c440b4e259c3a))) (q (ReplayFast.packedGroup 6 0x2c640a084f10d3214a4200817d0676021c3d180fb0262311c25887af0ea61f1c3cf95990ada15bc624868f0c52197c23c84da82630c0417b82fd186e0c0c58c82071886021c3d18083001a105c61e85010846287c27886990a5210040be834105b662ec92a85df18920c3c2b7935726f604c454b408786020bf41038c430106003420b8c3d0a02107c61c8303163213c434c8529080205f417b8c3706821bd498a87f70eaa12c462398bb24aa177caff8c48801b0c0417b82fd186e0c0c58c820718860504278808308020b6c61d800d0a0230f420e8419143e30e403d821f02b21bec35d80cd00b7011454b400d86020bf461d82f7186e0c0c58c820718860504278808308020b6c0438c47001a016c50f400d86760bf418082f7186e0c0c58c8083080214a434c820718860dc40068c49028213c40be88e511ce109c20e8c39187a12c41ca875309ba1e7c31484d90d1e1a3421685450b96119202dc69902fa01ec02d815886e313c40be80fb06e1003618082f705fa30dc1818b19040e310c0a084f1010614a41a0830f0c62140c0068c470b9a62ec2ef867d0ff64c543d087a309b603ec23cc42d08c90036281830105ee0bf461b8631061e0c0c58c84f10d32020c200800d16fa11e440098ad152d11e633e867f0bc2178c2b78571188230d461e8c29016a048a1b8c7a300b74c5402d8754840f020c294830306020bf458c82f7186e021c62382070c52198432f863b18920c3c23c8c3b09f60dc4a7d8c4088f310042118417143e30f410f850d29d9081e18082fd010e311c04184010676081c211841f082e287c61c8c3d043e12c425686650a960ef42cf84e10f7e10b421b879518820d9428384790bbe17843468c48895b0c0417e8087188e020c1038423143e087c20b8c3d08020c0c58c817d11ca0bdc61b88e705b60cecb018c49061e15bc98982b1152d081e18082fd010e0c0c58c8c3b09f6081cc55866306020bf462388e511ce0cec62083712c0631221b8c4a70d32020c200830306020bf458c817d05ee30dc187860e840f0c042cb85690cc9021e041852906820e12041c2fd06020c0c58c8341010e13dc61f8083188e12fc1c2408386020bdc17e820718920c0c58c808709ee30fcaa884fb1876148428982db06860cec0418b7d152e62d462085e1186e0c3c9c0821f0426287c61480ad02f1081e18082fd06062c6404384fb187613dc61f8343069212f425f8c39188e2a5cc5a82b106760c0417e8303163213c4621863b0d1e1a342a285df0ada13dc61f851f11ca239cb1087d70f8616642a585cb0cc9021e1a4830105fa081c624808718720dc4622841106062c6417b834105b60d0c19d84a1095a147425d8c41152e42bc511863b0d1e1a342b685f5186a047415181370dca1f0c0dc869b1761147618082fd095a12841038c49010e30e41b88c4508221b0c1818b1902fa311c2fe85270dfe0c0c18082fd16320bdc61b82db06762a5c85781150f46147431d8c428bfb0c0417e820718922394473833b0bfa15b434786910c7218ec62184ff1882180429c45fd86020bf40438371188e12b41038c490d860c0c58c82f7186e0b6c1a1833b152e42bc08a851d0c76310c28085fc8a3b1a3480585df2bea1f447ec9315059a055a256c30105fa081c624808718720dc462284110676554425f851d1882311c31d8a970d1e1a342b685df2a2e541c10985071852162c61e420786020bf41a48207097e1b4462342078692128418082fd010e30e41b88c4508221b0c1818b1905ee30dc16d8343067628c462387d50a9619841038a97215e045480586730cea57d4a898598840f152c0be834306761ebc25693990f8e287c2cc87690ada15bc6148a2f040d28c6250817d0976310454b90af0a121e9c293937d0dc61bfc03b8157027a2df40bb8117026a00f402280e5143d1f5618082fd0da20bdc61b830f010e30e42588371188a10443618303163205f416d83430676183c6208a97215e1f542868511187a2df4a998c350bc64e04afa821f04261f4450f8c29262a02c4c5c81568fab0ac40be87a728be4df4371821f00ee04ec50f803d01c9183e28485e10f5e20043ec867d0c1e18a437ec5bd0cc91b4618082fd010e30e41b88c450822554462085090bc2541c54b45fd987e128461b8b191886050461c8c45082205f454b90af14461e8c62086fb262a12ec3e18755188e5664b0c85050faa287c01e8a308a3b0c0417e808718720dc4622841106062c6417b82db06860cecaa88c4114462a5a1b8c30105fa021c1a186d118921bf42be85830a3a16bc18082fd187e30f461c88e505ee30dc473833b0cc215743468c3b0a720d442fe8c4106e20d948eb85ff8596488228ec30105fa021c61c86d118921bf42c18c3d080a15f428e8c4709621b0c1818b1902fa23944738343067655446208a970b5e141c33087a70d1a14e43cc85df0bfe62a461a46fd86860cec34786610b551b4618082fd06861b4437e8c3a8da31b4418082fd0a3a311c0438c3906062c649e985110a122df46209551187e42bc08a83512a6630d42f18ff2a7a70c0417e80871872102c17b8c37061e147462384b10d860c0c58c817d0ea61fdc9e5856d262e17842f18c41186a5544256953316f94f2e1a185ac945b140c9e946d18692177c18082f705fa30dc18780871872) (q (ReplayFast.packedGroup 6 0x584459c56058a5a1762b01c4af2c0d57fe20c8427017157561f383a2a7c7121c094414b82fa05ec0a54d53883a354a218c46f08611c76258805b0e3a4f8aa50c00500060a0ca5055a789060d22ac8c2c926090d7e1ae835f265d556e61a8e2f25ba37c26e2cdb71b8a36fc96e8db8aa370014001949185965242a8cc0991c2e15aaa76c38f01c6539e2118568a8f301bca3c4e51851239426ecc0250036376a6d1cdd9004a008400d8da29bb3539c6ec80151cf1539e00e80171b51503ea0794aea9af14a41fc54af80ce556aa3bc16708d604b29eac07327a9517e2a4848f283b10fc9f7d5c52b0e0d223a4c2dd046e54e4168c74905a14f7e8e081ad1f794f4e10a82e506714e66151811d026d4e5632b939508a94df610b84fd0df50fee34883fd07f61224b2e4b3985e22ce29abc63b26c14c3e20b8348a59f1304311525580e2552a90dc4bf2d4943e619d8343040143962a286f8a1670194b85507787a2549a805c34d2f5918762d9861d08be51da7d3c5b9087e12141a44f9f88b658da7aad41d2a4d354e0588f54988f07cca734c4585660a5419d826e8097012c0d04c43811e0a3c3044c3784ee5d2261ad4af21dd2e9e02a804f084e0e2a5bed65502212dce2c885cb277d2d961a1834704dd28c60698092945f28bc842849124a528be247849320ed288ea71810e91535e44220404b8142012a444d21b1eb51f56ae293848f43137c22046f78dee056a3b4c32f02ed1d962848b728ea71ec4186850b02361b7c380816a8e6b0bdc0b146ff84620ad416c46fd85c204f408d95a68df74fb403c95188df31a0c2c746f58d2a0c34a6b439f82c602541cf806f07f50a36150819905191b462098b648d8710141f0469b8d260b7431894a8836706cc3094673a62e1cd40fd42d5ac2a028c18b82d48ccb101c987460f8626143c0b74601808a0a8c25981388bfb61e47e88f868b970cb4346454f8aca51ac2b44521850a510228fc34f01f6119c28f90dd21ca113449d82552191147e07d851f069e119c2908451127609548514521a166147e1a780fb08ce147428f90f908963e9c49d451f84be114449d451d869e119c7cf90dd21ca097c226893a8a330d3c1a6914712ee22a4444813d2f7e42da278c4130966011415480fd27790cde03d80fd1b450cd6acc93df18e10cce1998335066e1366ac8813a895b1b3c35d86e30f520cd409c4479857a0b62229d4ef00da4b3a1b8d5a10f8e1b9c09b813b008a2e9a155c0fd01fe24ea0acc5b508ba10fa0abc2ef2c09055628684050f5d04c60be84fd29e61eaa091c2312ad9021e255835126b5020e1818d8e80b70aac30a400d86020bf41818b19001a42bc18082fd0106016c50f84271872003461f842318760d442148c450d32107419d82db05ee30dc1818b19026213dc200817d010e149c3d386ff0f22055c3d18453027a62e4621842d16fa02acc33408786020bf4041805b143e107461e8427187210a462283031632003461f84f7080205f417b8c3706820b6c19d850d0a0e14042878c491882310c5be863b24aa54c4347868d188e30d42b685df054a0c24b1093130fa2084c98a8c2902ae02b4c5c405b801a020c17e830106062c6417b8c3706820b6c19d815900b614640438c39083e10642128c3b187a311403d93ef0a1a141c280821f0df631246208c430d7618ec92a935f2a62311c04d8c35054a62e41848154810f0cec16d830305fa0c0417b8c37010600340ac805b163230fc27b80873172055c37c86fb0d721de41b88c45024630f420b8c3b00f6153c3d6412385fa0c041a0833b0a1a141c280850f189231046218b7d0c764954091868d188e30d42ef82a52c410dc616d830306020bf458c800d187e13dc17b808302b20cec61b80873172055c37d87790df21e4402d81310836108461e8c3b0a1a140403d83511892310c3d684570c76152c37e408786760b6c1a0830305fa0c0417b8c37010600340ac805b08022c640be809b010e30f428685070a0231246208c430c764954a98868f188e30d42b682a50612081c622842123f6139a103c21f2625021e20b841b1876311403d951b27dd016e08a8b19026230fc27b8087152e016c34c8d53188a01142128c3880b710040be937d0a4e01ec37f8c3b02ae107cc5c8c390136016c1994087963230fc27b840102fa00f41038c450d321ea429386bb0dfe31c40438156840f030461f8b19084a108461c8c3b01320d4403d8e7882b342bc58c4131987e12bc54b400d81060c0417e800d188a109461c813109662a5a098c30306020bf458c8083001a31142108c3b09f6106c61e8429143e109461c840102fa0b6c09880fb27de1bec37f86bb02b2149caea850d0a0231046248c430c7662aa0acc30306020bf458c8083001a31142108c3b0852287c03d84251872100434b8337188e03342e6960b008e2ec2098c33b05b60bf418082f7186e0c0c58c8083080200346228429143e108461d807b09f614a42128c3900b604c420d8c3d02fa592423185cd188e1a5c29395d50a02310421b8c4282631bfc9d08159018e021e04d98b8801b020c200830306020bf458c817d0d32081c62184f1001a108c20f8417143e30e461e8501010e310425283650f4e1d9402d8382810f0c0417e82071886020c0068417187a140420f8c390846287c17b8c370606) (ReplayFast.packedGroup 6 0x14245924261a522401c226928482ab39046ee84511cc50036130934304c2177cb0d85390b6216e42f685eb0bde17242a5855d0abe187c2d6856d0cd20b6c1a082f70606189c25084bf098204545698a73001a05543408107020629b2340c15b0d0208dc68c86511a391a0668586511a01056e7eb8fdf08923f4a0aacd6314d2041c0aa815b0ca30d447e98ff11fd2094ca22415b89ee056c6398aef1a0a020437b939882b713dc2848681189633cc040830f0ca2056a340c4f70c821fec3fe93150dc6056c59480811535055608386fd02aa2b843408cfc8dfb2bd46868d1f05524e6408e8309046e578436f415589ee041c349850902aa31345658cf505520c3c9b9931726f61bf452587fb080a2e5498a8d07015e056c03b8d6482ab1a4c27b81070c824d643fd87fd10024c54371815516522bc454e8ad90b0e139410687a3196129a65518a6f16be29a45a081030d012a8e5ac8b3f168e2b6c5334a6f89e6102c1a88aa314de2d145a68103046e3f4a551c6930a124dec1878315167900366b1830305ee0b6c0068aa3158e2dfc6708ac5198233640408b292d8e1eb2551ccdf166e2b0c66b84f3010203fc3d6931b02b529ce08a856d14e62a8c6734a738ada29cc5a18b6316d229ac5a48adb853e190418a811d046e1ff43a3828a94e715b456e8adb01fa2ba45394adb82fa2b945808af315b6102c349850909f60c3c9bd4ae98ada03f45748d410d023422574c0fd055213ec04095e727552b7657d8d0f1a4203f411b8fd895a70c0c08a8ad315ba32146738c1516c62bec0c48ae895bb2b7c18182db001a337c5ee8cbf166e2b0c5ef8cd695a70c0c08a82f705b62b4c0068aa31ac62f8c563cb3b16622cbc349850915ba2b1a5f1cb7f19c22f845628cc119b22f7e04082a100921f7a5bfc4f70d26142456e93170ff61ff498a86e316fe03fc594815b010232ea5bfcabd157602045924b2981fe4e62551cac119ba2cd465e8ceb19aa05fc27d83150d2614245514ad3822a2b4c56f8b4316d22c4c5358b490c820c54349817f0fee2c8c10a979c95a704545698adf1652300c60d8a8f17ea13ec04086930a1203f4ba94b2982fa08540c48ae916024d645674ae981fa3eda569c17d022a42bc5698a7315bf40247de4ad395322a9454e8aa115361a4c2848315158f13cc551c40b26f529ce6278c8b0d031904b7493988ccf3ed480182531fad190618a86808c7f062475246399d565a34760461f868619a22e4c5af0686199a292c07914e5148e76c81d31d41098613086210b9214e2130c34706820a7415d82bd056e16bc2d6854b0aba157c2b685390b925e5430f84a1097612fc33486410c5218e42dd863f1546148c2928261199e2f8466c8ce119e233046758cef05be0c2410a840b09da0d4427f842f1b221d5a130cac704c234146868d171a222b5c34d8d14958f30246128c1b17fe308c549869b88160d44081983884c308540c4869b04c2348c68d8d291a4e347c2178351227d098611b8d75224e44d4130845101f603f470b8b688d372bbc57a8adf160208dc1a891268a4b05fc56b8ac515262b7c0c482371ae5148e574869b0a46149456385e72bae3682563c17f150e2b3c5698189085e35ea292c2e50a121a4c292821526b228b467d8cf519ee2b1c205835102064cea516c693061e2dfcbce45258d26149433f8801100650fc1068a2d15732ae427684f3182d2ae660384eb180528b634987af02aa102c6008587178d1496187831517c5148e284869315ba19fc4008523145a2f7c5eb84ed08161eba291c17f0a46149455b8abd15820d446cd4a2d842a142456e867f10061a4ca1f82df157201245164add861e0c5465b4a2d8a121a4c33f87fd10061b8ca1f813905be047465b469b8d2628b410a869b19da337c5618ccb0a0613b4205817f061e0b7c3ab4a2d8d262fac60298611522307418a840b02fe28b234dc2e5042a062456e8cf91a262b44187850302fe1a6a56ec693062a2c6c6928d1d15ba140c276840b02fe1d5a58dc237225d2ba63498ae91a02335c6998ae71a322fdc0bf8103042a06241304ae98d2614245748cb919862f5455d831505be08540bf94a895d32ba45f78be517ea5a9c5fc4ae985ca08540c48ae9163633fc5948ae495d3340c5748b2982fe4d6258dc509085e45bc6bd85e719e60c3c34d4aa398a62ca45ad8b1b188242bcc31817d18a22a8c5de8c8d18ba012462f4c518d26142463d840b18a21e9c5508bbb0dc63156024813a98a7314c6248c93191e31f46318c73191608dc217835123b52ca65948c41989631a461c8c6b18aa5a9c6364b298d262ca45518c85177a31e46468c4102fe0124279840b0a064ebc6b44b298d26142463d840b190e03ec5948c5188161a4c1a884f31b362a64628817f2675366e2848693062a179c6cd937a990f059403b8c8698f731dc63d8c4d18ae30ecb53c42f0bce08dc9014c878a121a4c2058b251653313c5508c87062a179c0bf84ed26f52c962058d630f5a13ccb534b1b96362c8458f811516522d6c5928b23062a102c6b186930a12179c9bd57498c8619aab85c2bb0b9e09bab78c31b0cf929868578a60ad4b145c1d1565d8a521262b2ac421069158de2d99762aaaf03ccaab561980e6552a37dc2170df54bfe02e92feaa87024caa18094ac1716d4321989aac0f))))) (q (q (q (ReplayFast.packedGroup 6 0x290c51a8a450a120c644f380fb01fe385c4ff49e78d2604ec04386df14821fdc3c849e59452287c50e8a2b1466040c6b486930a120c6436f87f7010e289c3c8c55d0b5219ac2b68a20810f102c27980868f031a4c18c93c08c3f0ab417281890c025d2c07d80fd1c2e280a300c103273e35a21f0c233044e08b41a1820b067e27dc4f589f513ce27a415382e507c215b42be85a313f619ac28483190c521afa1f0c5a90d2215744fd89f10d26142418c840b09e61d5a12cc18102fe27ac4f381891af9095e5248a3d04ea28e42e789ed04ae0d1c119953f0c4209640c0817f13c909662de8233044e08b41a3834304160cfc525861f07c20ea420586d104b2152c2d186910c021e045f08bb10d26142403e828c8f031d143c0460193ca18042848a1a8e8b01f43a2478189e6102c5df8a810d26142408180868e8b13cc20597030f5a2a4c3bb86930a121d52368cbbd15222f743688a1687c3082c1a1822d044e08cc30f8a4b07c22a446028bdd142e1574af4970287c308cc113822d068e0d0c105833f149609642ae8bd715162edc50882a902065c0c9b9807702c62c3a12cc5a90cd615b42be857f0a8e18a412c874517822f645f083e114191d16314878104b2292c3a28bbf175e282418c80450cfe5ba46b4478184b22a345498a8313ca0f8620280a106320f84a74867e8e8b0b9402b8a4b05521d146098a1b06ca0114b818e4903b2382a3a2c2590c521afc14a87448d7f1a4ca54461f94962a3c5e58bdb1776305415482e50c3e300c2ae85a90cd615b42be857f0c52306c12c86932955187e50a804508262f6c1548bbb00fa4ef427880fb1c2e2c4a12bc275147228f452489ed1496173c2d785ad2b7a15742af856d0afa16042a383490976293412b8c0318362a3c5e58bdb18162eec60a840b0d260c64284820d05520d94172943f0c3e200c3c08ab90cfe0f6c314839309cd095e51c8a4d1496173c12b8bd7178e2a2c6008bb7181230141548103041a101417286930632187c9ac93c109ee2f9c3718b0f056e1ec41818b75064e0b6212bc40b09e6095c3c88c23177a2f345ee8c0d0d260c6428686be8f2313cc205879106ca2ee46098bc917b20b9410682a90c3d1e461a8921c84b3141c2848c1284af13cc1a8840b150a2a345408a9315062a44286820d05ca1a4c18c83650f4e1d5c89d879104ae096422b4a4d82fe2a345478a8b15220d441b28d8c949712ac2598a8e949309d4260869f068e16b42a3838a947b08c4c0b49ed84ea173c5448bd502fe0aa44f68bf10aba52e4aba85a904160d0c1168bc50ada15f42bf8bb517fe2fcc172869306321d343fb866b0a1a2886314867e93db09d45448a3917ea12bc0bf85cf09e627b42d785ad2b7a157c2be8581144128e62e696388b9f0aec2e7862094432ed45f98bff178a2f54544850d08061a4c18c86bf841a0aa435f49ed867e082c1a3822d044e08cc118953f0c4a1a7c5e28bb517ee12845ea8a0f15120aa41728181081e187c5ff87938afa1a4230fc693063214243ab42758a8a16b413a861f0e8f185c1a4474597860c541888bd084b7102c25584f3010e096c3ab45f985ca06246bb428d89e612ac3d487790f590a2e02b828b051a28ec2fc8c4f310e32f22fcce111c420664618818919390a362fc8745051a010c3a38e111c4238f40cc8351185a062464c4747808612bc3a38c97185632bc08182e50d260c54af247478332387c2a18e04851b0ab40bf8793144a28dc51f8a5914aa0b94188811d2fea1d1c14647938092388471e819906a228e23a2c745144228f4c448a488e8b12bc02187451972312c6518d0502060b9418c86932bc91d167088e3d06a232ec0c48c4c8bf317e45548ab7159627b454c8ad115922b5c18c82a709e6102c0c082e509465f7a2fcc5f913ce27ac4f489ef13e206240cc8351222517e615081810bf22aec5568ae715de2a6c570831109461a4c17284f3081e1d5a2fcc0471c4238f40cc8351155d0a2e02b85f905162a045498a87150a2a445458a8913ca0b943498315053e128c279840b03021d5a145c4af0c020a2c5d98be717a62f94368c07d2e051806257817f141a284450d8a0f020613cc20583510d264d6a145c2a3095e05fc3008413051604746118bbd30c22f7434983150d7f0b943ab4601854612bc0bf8bb517aa2fc45ff82e509e6103c349956a8517104c02286011c221b7c37286e30e8a1aec066828b177e01f4604428b854612bc0bf8693062a5fd4ac5828b04962f5a2fccbbb182a2fa460d8a8f17ea28545ed811d02fe0a8c30082e50dc65fd213ac5450b5216b41188233044e0d1c2fc85f70be2177c32e8627094212fc26082750d7e0cfc98446bf80ae18a409586fd0da22ddc5388c1b142a1444b7886bf2b191b4651d8e2103322b3c6878cff149a2e6415695010f261b4251dca3b2f9a294a51dc04700862b9237ec05719562f2c5598ca5170e28ec02381191be11bde07796ce8d033c940d68dc08bdf04ac53885ef03e652cc79e45ef80ae282c5e48bcf178e0e546f745eda38e17ae0d68e5a8b930cfc16942758a8a16a42ae85ad068e197431384bf09821284113822d0bee17c413a85a90cba16b41a38627097e0d0cb85811084eb14b432e854b068e0d0c2a28275087e470456f826103e63ef464c8c9f194230a464b81d10d26) (ReplayFast.packedGroup 6 0xce404386e712a609642ae94b9046261d20eac17f052e61bc0ea88e9121e249c4b382e5041a0c6415481030d2656920eac1d50206252c0edc5e721290756c3c8f88822b0a5c4cb8987125e253c429898b020604742f38f9681330a5c29a800f0a6204542ae865d0746138404c898f1306261c4a7898510a6262c1ca842f023a41fa04cc00f022a15741d1853106ee026442d885f10c2215c42c839506a20d9490c41158a6255dc2d44099852e14c41bb920f0cc6197404c833f046608c402b8e2881330a5c29883770b5a06e416c859500aa0cacc40987d31065e1a006c00d04ea173c51c8a3d1492095c04c85af0b5a56f42a5855d0abe15b42be85810a8e076c12d817f055a12cc02483e103aa045461d8c49187e30f420584f3051a099c03b93930ed604ec2fc8b18822b173c51c8525009212cc156817f022a0e04349831904ba31dc63f840b0a1a115c3ab82e705ba2c8cb278c5a88af13ec70b8b2284bb1a4c0bf82590dce0ce417382dd04ba2c84b278c5684bb040c1a884f32c0609747d7438198fa322c1a881031fd50456259817f1472173c07d811502761b7c37086e50dc64e4c3fb87770f1e1d9c2958c7d1906322c1a884f30702115c1b285bd23de323a295c3190f020b74295857f18ae316420584f304cd15fe2a586a318ea1eb403b87348a5731fc3518c5a83ab152c1f085cf14721494024852b009212cc156817f1472173c0ea8cdd19d6338c2058693063214342bf86010eae0bac70b8b348c0313ec59a9377038233222bfc69302fe03ec09d86df0dce1fdc19c867f05be18a41398cc883ab012425982ad02fe152c51c85cf0afe1b7c37086e50dc64e4c3fb87770f1e1d9c0ea80fb022a180418c878105be187c66d8cc50d47143433f862904e5187e20584f30f5a099c03b8735198d18066708ce506a213cc1c0845706ca16f48f78cee83ab180467087ad01020752300c78105d60b7c0ea87ad1662593c662457f809212cc156817f0b9e1dac09d80fb03aa15fc70b8b328aff12cc09d80fb02fe173c70b857e851b1014146457f880a2cc459d828d8d26143414641d580ee50345998b3b16620c6434984f3081614340ea875687c3173c51c804909660ab40bf83e10afe328464e8c9919361a4c20584f30a1a1e9c14686e300ee020409d8b2b0bf303eca06457f809214ae0c480551c210f86259817f07c1149602484b302fe085410783e1986230b46178c291866096420584f32726099a12dc25b042a083c54a425b9472173c12d8ab3154e2ad45578a95156212ac153869308160d44279850d0bf2364c1468315061e02045548aab14c60adc295425b9472173c02a844f1aae0f840c48a9d04b62a821f0cac107c22af2227d1411c220dfc8a843e188160d448a08d9304b606245628abf0d261434146807700fa03944f5425b89e6102c2558a97154a2a7c15386930632143412d825d0ead076e51e82750b9e02642d7855f149228e42ae85ad0b0215f4ade825700aa076a14cc215041e30aa133c6930a1a149a12cc4af1ad1076e2a581db19aa2aec64b8cd919a63344257817f0d26100c28684f30eaa149c3bb93a104b228fca96807704cd0966107804329a1076e2a5825903b60f8410a829887c331a45128c731856319c63284af0206010c05084030a1a13cc199429985ca06248a08e1102fe0a9c51d80430c3e12bc52c8a3714a2293c22786930632100c286875683b7152ca968077053208540ed429982fe31a46398c6718ca12bc34984030a1a13cc3aa877704cf0d6c1dd41db854e0b940c481db0e621cb4397877b0e860a6469c8d311a56040c20184f304ce14fc1dd429982fe1a4c35183191956329c65484af09e6100c28687ae84b30a9c5568a9b15de2b8c570820f06320b940c4869304b227bca96807703b61cac6be8ba284b3100c10782a70302028403e977127a5026612b8a49147a09d451c85cf067e082c1a18347045a089c119953f0c4a188402b84a10b7a09643c9809907c214941538299155a2a6c57782e503121e043a189ed04cd0a6614c861f14750a6614c857f0c02289214cc2a71a7232ac6348d330d260c64b0793d319fe1b9c14c81388c0335a436f86e30fee15fc6358c731856142434983192b161e44632457f854e0b940c486008a4b1e4c66a8abb192e335c51f8cd918720c64284869313da010c156813b2bca1b8c16f958b198633442ae85a9078a0f2cba4857f00e20e9a1f0c5bd07c228ec2928b8b15751496153861f153627bc5338189020e13dc292461f854e010c0818a59146e2894349831905ca06249a843e18b7a0f844f78a3f0c3e28921f0c11507c227c466a8abb165e0ab417580790fbd27c60c48dd313e22d440818a6693e3041cbf143e1953630e46398c2b14c22c7c349831905ce579204cc275068e189431085bd0942292451e823300ae173c116953f04ae28e41f08047013227c408a8ddb310e29824f8c2750b9e28e44f249e78686058a04cc25704ea173c51c8a49068e54fc51e823300ae189425086210b7a0f844f389e5013127b607d8e16813304540238233045a27b46d780990aba384472c8ddb03a629824f6c077316e30ec03c8b3093cf011c116823300ae0ea44f280991b5e01f403d8b1893cb044470b43e1867e1e4c116823304b2089c1a183e1055a01244f2861f148e)) (q (ReplayFast.packedGroup 6 0x94c73a473580e65492398d0b303ee5044390472f8b72110a396c4d5269250ca395d3cf059e6062368c02f06fe0f3ca6e46a3acfe5204889469b80de033cbd1465180761942334c1f11b0e00cc985466384460c94101465b8cb603d407890248cb7418c07790d48ca34d3c9548c468c830a140d1427f8b660f241e3865d0a52105c2ea827f0c49188605c94a70175187e1a785b92641186e23792ee8c030064a2145f9835a3f2a2f7d16d04aa44b22e7cad7023e29fa278cf8d09e23e5a224c4491f2a41c4225908a889311247c7845120d9113681d902d04aa3e12224c44d08923e2a2bfc7950dbd157e08b81768a57179c32045258a4a32241728ce88a4b0bb41748c3e8a3f104c3aa43db86ca10141ed451986ca41ea278c46f1f1d138627283a087c305ec0bf8a7a8703104c19bc50904c90af6205840f14a50aae0228336851702b4a6f400d947a045400683492f8e13041a6809907c2004402a828b0466039470b809685170d24260800d00aa0454be384bf05160d3404c83e10022025415e940d0a321384155851f0c2e13c42a594c8855701541a7852505560e042de88bb11963ef412886508a3f0adc31085bd070222ec407883d10da0aa428f44f1898212fcbe38011012a50342708519057a015425d84a105ee0d3c299852f0c2e186c3348d630c7a182c18e82d90702082c45d88cb09e222d2292c3811176203c45f883d10da0a7c28fc0452c1113c640787450da10e0671e80470092201a15ec011012a014c088940d0a32138415e838106a23844023882289c30444029893111e2231c40f89f10086215222bc1810f5d0a2e145834887c308b42af85ae87030af41c0818912760d4449a438191f60d4447a42bd91a20d4446542ab8696627a145c00d022a12ec25f84c12f8e0a2c15582bd07c2262442a896b02060e0442a898d025213c44a843e1857a0aac1458115001a5f1c26084bf09760d3c1a68a3d00aa0e0422b85250b5e15742af865d07c2138428f8d570312210447f88f50d36240a292c457025208b411383e10a3e0624475884111c623fc08e810303323e1a28fc12911aa230c41e88bf020613c608e987a88af0d2c22743e1869623ec13a88d0857b0aac14584c1097e003408a834f069a24c449d82bd046216bc2ae865d126a13841a890db12850af60068115098224c425d8055057a0e0625d978f052d0af642488bb009224fc094982912510aae1458115001a5f1c26084bf09760d3c31094c9057a0adc2ae805502520aac498893f1276212449a892911760d4408e93df1bd50aae02a834b1bbe0e04ab482ab109a08dc4284381869e2b7c4c442ab869655a402488c3046e22fa145c115001a5f1c26084bf0976004430b861b299215741c085f502520f841458931127e24ec424893510ea24a41558351023a3e2a1f0c55f0aba0c0ca0686692a32596c341979e851704a41c09597002253242af855d069e0d3404b83e10cd20a2c34286830c76015416c952d1bbe089c98480b70a324f7c2f7826087c30d3c1a6833b0cc2138422b4381802253242af855d069e0f843348303012e095c02a83812a5a14647de81d1039a3a4443d896b10a224b4278881a8a330154442898910ba267449d88d11052012419b445782ee146422b900916111476128825f20c9115e28f954d0a390f861a7834d0a6659ba1c0c34f11f6239c45a93df1bbd0a2e1a78533069a08c42d682d90d064c7c18e966e84cb1a4c9bd400d801a045617e970a801b0034be38348813315741e2400d801a023c12b920f0a62026408a834909761304423883f10760ddc429805504e904561a4808f04ae483c25d84bf0982045445c88cf04ca040c30b978f22a60a5c460988b30f622f208ac4c100aa12fc25d853106ee04544c388f9127209d60c4844e822b130402a84bf097614c41bb8535087e023c08a86212f1e0a5c13a8049312109d614b8ddb1c5e37c40818c95124d04562608055097e14d425d843f0bea185c0948adf04ce47046f88927050638ba04cc00d011e095c29a8099022a09741a484bf0982185c21f805504ca099c6ef89391c7a5a4472a426780924f7c4c342658a6a10fc90788b31172233c4628fbd0206074c3288fed0aba232212ec4bb0691096e07e80ff1271075632d8df4822b00340478257108e20ec08a8233009e07543138ddf0982522208ac00d011e026490785350a62096c12e88690bbe17ec08a850910bd096e2d7800d241e20fc423808f04ae20ec0c48099001e09942fd829104b6075409382d90402189c33082f7015a1304bda804f29125b9a132c08f0a6a14c412ec7472ac9096e04c920f011e0a4416c82f71089095e11881b883ab1d1c04c4115811e0a4cb12884710d220fc1838325064e16b40dc869305ca210c41c856d107608340bd9317054e4d5204cd20f011e14d451c953f0c4a188434f97c509425e3c2de82970132161c08a81d510be211c4258869107e210c28485e705ca083412b93591b06362c1288d6a84af483c2b685ad0b5208cc118855d0515075614b853106ee483c0bf81d512ae23e44dc89391382246408e82e5041a61bc0f9935883ab05fc14b853106ee483c0ea89cb11fa256449e891b05ca0a8c081820d0f0217f43a1826483ab05fc14b920f03aa0474474890f124e259c172820d06320aa408186930a12) (q (ReplayFast.packedGroup 6 0xe0a146c53903c2232446688cf118a237c03b828c8b3f19742d988228b130cb418f864a817b04ac3e582f90b6619742ea82bb02ae08b416c80bd0d0e16542a2963707af5b4c1c140bd817a069c2d9865d0baa04ac0ab856107ae14c41ba8053291204942c484bb093a049409581570f960be42d9865d0baa0aec11682d90d0a37c432582c110e9162609281a700a661fc26cd87d11090f5e09581570f960be42d9865d0baa0aec11682d9100e14e42d685290c4a1a142fb963707070be421f81e129d6138a1b8c08d2f610cce203859e84ff05ec0c08a0482af19742b287cb02560be42d985d50576152c2de8629109a1894b6997930a521284424882904fe0dc41e0955f0ea222ec199934702ae15b4908869086671d440d3805709b20e0c0bf8049099a0f5c3a585890a0e10143aa833314b916265b085891a890cce0bf85070eaa2dbc65a84f701fe0284199474b96d6353c2c4c76b2d1e1eaa1ebca5b16ce35346a38d4308261a541eb44cd80920ab49a68e551c0638bc71e87c725ba1b9c09c4383834e015c2c48413070629ac57e8aff15f62bdc34c83d78a0e04c21c1c41303020e0c5828b030eb22be21c1c0470826086c0c08699269a397c72a8e031c7a1f1c22386d30e961ebc0658383099a00d41eb92ea89b31d4426c858915ca2bb45738aeb15c6060440d48bb8456038416c807310db0cbc05f43718f9616cc32e85d5057604ac2948371078e0c8c0ef44d982fe1d4443684d9065e0a5498444d989b234d45298d331a5a34dc6558ba50d3213f445d44d989ee03fc26c8a571a7634f46978cad17521a5445dc317023662c226cc69909b228dc5288a07080e0c5c0518a5502fe141c08d874e89b308741568043170a105426c486d94022d545a78b5316ae2d4440dc4150eb3141c43645819b5e054c70141579176055c5078bfd17ee2fec5f984fd0eb1055e2c0881b08261a540ab81310fe21f0cad08c1f0a0e303a2c0ca171426160450c48bb96222c344fe8b13162a2c5c283840503021d5240dcc191842304461384f70eb3141c9d8458993ee27844f989ef0b0227e213fc65d109a1f2c2d985d52da6159413f864d073a0dc62d9865d087e206a13fc8490b6619742ea87cb0576213431284a12f265b4c2b2880702560be42a583230eb2077c16c8691045615b42c4853900ae09b413f80fb052a5e3c1f9933106e222d6a448885267a61f44254371917a203446c883b05460dc2442d4891be10a6e07a829a909319742d9864b0baa1f2c42696d30aca04ac42485b32c6e1f2c09582f903c20f0421f84e2909b19742b287cb02560be42d985d50c2e21ec426959e90f70ef41a448759c8e396c701967d1b8d17e66ed85f91f6d21362d9865d0baa201c426864d0c9617cc9b8486d89461d5242ec09d1eed21560b3846b30fa047c425485189ea194a3aac69509ea1d52426c8490255201e3e5812b05f216cc32e85d5069a0d3c40d880710930cfcbb2480785760b64191880690830c84bb2483d8a225b8433d47558eaa1fac329451f8302129428f4829865a3602411c64b0d0e1a1440fc5ad0a52189240dc4e30c99203e05d8178900f138cb1b45c9897612622d1c4c1071504ae095834f069a138cba8865d0ace10842d985d50f960aecb1b95bf05e20c8c16c85a30b911fce30586248f8b11cc14489588b9f1f144f989e3014627a21f0c5431c2104ae2d9865d0baa5d441f096370f96192c09582f1085a0aec13684e30782288a1f0c12b2ea219742b384210b6617543e582bb07c20d2426084bb0c2e203c2e785390b061a1c2d18379052a06e416c978f00aa0bec13587f311a6256442f898b1372221cc4f87ef01fe3f423f9c7f308e211cc93347f3a12a11bc9fc85f18a8641a21f0d7510cba159c21082bb0b6656fc19182f105b2168c1a486172db104ae09585f107c11e4e23b925923d643b495691ac8be311ac2d9843f2ea219742b384210baa0d24260861706ee5e3c844925708ee4a222e7d7390b5904ae32e85b30baa04ac326864b0be2203a095c3e108d616cc21f87cb05e219742ea85670a625d4421082bb0a9618a43c9833f06460c84b0095bd2c6e189427183c102c60c74235812b0b9e42223c9d3690f95173e25084c10b9d1af683e908507a23c222e7c5cf023e047453c8a7714be160453e45cf94ca1af4285811b0b9e2b245668ad50d26101409846bd972e2e4c5ce85818a0e101434a813087c35d4432e856708420f841a4457d85e209b21f0d7510cba159c21085b30baa1f2c2de8629094212ec1f0834305f60bc42d6864b0afa14e44dc879310be03fc44343e18f9616cc32e85d507c20aec13643e187c21284ba8865d2caa159a1f0c7cb04d603ecba8865d0ace10842d985d50576152c2de8629100e0d2425d8617087e1e4c29c880f0c96138c2e483c10ada168c2c0816304ae0b64183832107c21af427b84f516d91af635e845487c332cc1f08d491756352c60a8afb190a083c1768511055a1afa35ec78d0d7a1fdc3f98653175a2c2c6a845c98b9216b2407c65d0ace55ec2be973a900f1f2c13580fb0cba159c2d985d5057616f431496372b7e0c8c16c85a30d2217cc2f885390f2726e44e488fd05da13d49ca4791809238f23c0d0290d0640923bdd5f5096a1d5e9dd81368e8b07e493f474389be0e8231cc63904aa) (ReplayFast.packedGroup 6 0x340938297112e179c12c84568ab714c4ae2834888af003c44d9067070b0b24813430fa3860a0c8464265a0ce0966c3e8838849300340aac127052d003629a800f0a6218a42ef860b26c2023c2ad81150492003445288b1112a14243498155087e228c25182650c86226c187867d0ffa200437183850c2e5f1c09388391f7a4704b128259035a06e44474385a61e0d2444f8401083a13cc22b880a84cb14d42fb4155801a22c445285090492156c29893610a6a182c2ef85f7097e1a4c08a8895001e18a4321889b06920c3c16e841b083a19f4455880b1006087c0c0943f055220e2006c53126c2023c29a860b001a0c941c0412b87ca0f9c102400d8a624d8404785350c16003419d8380801b14c429a860b266e04ac29893610ab60924403985d0a6a193c00682490a6a0d24987853126c2145c2ad808f0c16189c32e8127083a106c04796250b3e06e40f1805307a50036298851706ee045404785350c1614a425084bf0c2e5f1c1fb8127001a10fc336839d2c4a152c2b481b903c2237c46288cf119201dc3498b24825709242ad853126c21d2c298824926c214d4305808f0256045c149831d0a2e0ddc1839625034e156c403985d02f604542ef862902aa14a420b841d0c4e0e14029865d04ca1dac0f186932de209d43fb85710df9055629893610a6a193c28b8377034e61740bd81150bbe18a41fb83492abe0e7425f86172f8e01543b586932de21fdc37e820f0e8e4f7c8e081f302a91d1e4b8979d127104ae29893610ab60924403800f0f9604ac05b841d0e8e092400787cb0a624d842ad8807025602dc20e81a7022a145c1fb83492abe12fcbe3812700aa11246f889870092216a403c5310e961be23e5c2490a624d843aac51706ed04ae29893610ab609243a581a730ba05ec08a808f0bbe003c31483ff0eaa0e941fe86432d4a14a420e80530c4e0e143b5869306365bc409588010fee1c2437e958d0ae220ba3b5c9a9132e27043acc35105751d5612485310a6a182c1ce93370c9d1d2e20d800c849314c42ad85350c1609242fbc64f05ee4cda124c53126c2156c08a85350c16177c00786290c8617dc183833f064a165405f82491136229445888a1112a224c28485750e96223c1078a2d1abe07c46c4474b811e06e2124c08f037261740bd85310b2a045412489cb12fe26dc4a588df124a083c051874b2f3a1c040b7811b10d11d2e0c68d5c849305ec34996f110021fdc384874b0dfa028c2ba87551e5e3d047a9892b1182092c0d482490e991bf648688b70dfa087410a891f241e23823aac0a30aea03141648f528e9725bc49b88cd122e083cbce46fd92225e7445b45f78a6214d430593610b47023c1c0455b8a624d8404785350c16192c18e838089b3107c2d14447b0ba0c6cc2f440f8aae156c4eb43dba01a3ee4c13917e875b0eb448a427591b22644482827512890ed6c5194f50aea15cc4ec43ad916e2434470881328ce248a19bc3ed06910af627c84fb1119055e02388108257177c132868302ae553c30b808f025614c41bb80bd0c52197cb85840f075a1be41118053057a190c19b82bb076a266c44f882113522684255841309d64de219bc8c9119e09fc55c88d311be102c19b42bd8a620eb437c822304161a0c2ef862907b60af415d840b119e09fc46988df09e60cde2558336881f1a0c29882d9064a533437c43db8d06177c298862904160eb437c83b504460af21d6c5a506910af644f899f135225b4464893302f6142c51642658bbe04ac2d9843f017a18a413282bd0d0a17d42ec82b30703049c14942bd82ae4a141c089b91146266c15e89c1094a142cb7883b526f21ffc2d4841b075a1dfc1ed89aa87030d442558447113e267c41089a902f60e021dac40b06a226e441388a31376270425281810a165bc419b87ff076a1f0cad04265a7ce49020abc981130e207444e898b132e13cc0c0840f0a16128c132412b8a620ddc2d9843f025a055c98f860b0c121a1430b8349025613644a7889d1316047c848412b811e095c20d812a89b3023c00780bd0856167c26c81e501260bfc16c822900a63904aad8e568b3f00f40dd94890dd220ea26cc051037638442f683d282af055c1ebc05103750e0e34c869713a90aee2278e3d035a468a0abc053025a055c46288c9119e2034538883b06a201146f54157825a22d2095c053025a61fc26c81d4817b16cc2de86290a9619743e585d5057604ac17c880702ae158411682d9060e16242cf832306422ce405e841b2b7a14e413681e100ee16b41a485170ada12ec30b978f0372043c02a837701120e0c4a788c51316214c08e87ee870717dc1eb87fb0706233c37e89b912ae216c51d960e8bef237c4b3948931410f5e33f8b0b0a1222921c1c7eb0eee21443d689a6817b1f2c0958157045a16cc32e85d50576201c17c82d90b3e2ce419083232c6e0e0c05e84290bee14c4b0083d68bef055c3e5812b045a16cc32e85d505760be416c859f16720c841c180bd064616242ca979e87071f2c09582f90b6619742ea82bb02ae08b416c859f06461624bc9956d0a8a165205ec12b02ae1f2c17c85b30cba175415d822d05b2167c19196370b1202f42ca854507ad02f62d9865d0f9604ac17c85d50576055c11682d90b1202f4403859f064658dc2b0854b103e06e413f828d0bee)))) (q (q (ReplayFast.packedGroup 6 0x4da449e82e9053e07b22a6c0c5114a00342a68265b0fa217a0f6c69502f6195c3f487f50e0250fc0b6820b013607b4132454d8c7a272434a832302f60a5cb128293056a177c3418b3904060a74469893d1236217c1748317041e4dfcac441af852e58942fa8b39138e170449e40c5914a003419186471386171431e89c9035e03144ac85bd0a99171609f82d305ea221a2a6c3130a0a13bc314816b0e061fac9f38652818b003445281af12b20314816854120c906be32389c30c7a2724277832302f614d431482972c4a0a4c2fa86831672080c14e89c7127a175c48d85c105d20c5c3119050818b0c4c32389c30c7a2724277832302f618a4062904b04f215342e8893d035e0ba434185c50c471a5432b90990fea07cca1f891b0416080a2e8cb8f04e2023c07d89c70ef6217a2a6c505139213bc2a69369127915362de89c90d2a05ec29a824705d2175c32b808f0fd21fd4380943f02de082c0f5809b04cb0b6487c891a818b0c4c29a8647088618f44e482c1050a40ac82480f9018a414412992d5127a1cf45c78789011e50dc2df89c6818b14d43238443209240ac4e185050c7a272427782c1001e14c431485bd018a091c17485db0bae195c22284bf0fd250dc3ea978b0e021e0c822904702de4ac49da40c5a3be1cf43c494370a7a111405e904c801b0034062874704ca049c14b8959050e0a1482544f1924a178449044db92fe17844bd42658e8e0314132985d001a14d409382971052208c278883d0636179c2e882470c4616f42a686430cba1734221895d12ae128c21784eb09b61e3422a81031095136e31487f70f3e19fc26d942527ce46f22a6c2971052208c41e85e70ba2091c31185bd06360b04c2e862912ca156c174854d0f264ddc42a884b10ee06f4b47953a8f2705643c9454d8e061c243f58801037a195432b867f10ee152c2a684f90ada365c4b08953067e51ca3c9c5e706360a5c42a986f2fa205ba2e8c5e706360b044148823011e617429a8629124e08fc5c781150ba20bc439c85bd12ca10fc4ab826d0e46156c07d88490ff61c0c33f856d216605bc23987929093128c27a87eb0f1e194c22a853d27f120f614b88291046023c29a8967050a0a1c41e894b171e174421f855b30dd20f6815808f048e09442fe97c70c4913c6062800d024e0a5c41488230e8e14d4325811509e2259c4bf8237129513c6062800d024e0a5c41488230a6a156c3258115011e09942f386230b9a10fc4ab8625052e249cbe388551096040c2784623811e0a5c29a862310aa5f1c25f843f0892255a3e5c97b03822482333c66704a2094c7fc4667ad9a3ec22f7c6670bde09443334747818a099400687470f96049c23784770a6a003c14b902d20824174414803b2abe51ec21f8823202e416c26284bf011e01a41a48623317605643258f8926ee415c160802325fe03a429d97eb1d0e418477e96bf14611f2e3a380c504ca003409382970f9620a42ad8822905317842f28966904727742f389628f970a5c42a90588ab714c41bb84c10ab51d1e132800d024e0a5c4ac885f0232417a22bc4c5257d111e00780bf016e10741a4424985722e3a0e1c00f2bfe262c00089ad06d6105c20e8763133e02dc97c835503d2049c82b946323210316132800d018a0924096906730fa070c08f885e861f10a42c642f3a26e009c8f241c3801a09940628249025a1d1c83340c584ca003406281c3024e18a414b874705e5070e29a81c3087e003413b812d061e42541418457001a09dc09696d0818b14d40e1843f04ca61740068629088e031413b8313025a5b443e5903d20a6208c164806903d225cc4bf897109465bc43fe8799090200ec959802720e51f2e08f82c912e5111e07a80f921f503160e185350c9e031429b9370818b003406287cb216a009c87340c5801a1f2c86280c526c6049c81340c58a6a193c00681c3087e43ec86284c504ca617429886291e3a060c8788447018a1c2440096f102aa259a223c97f030e111a3e5c2c902aa25320e1c26503861f2c124896712b2253442a82c490470b244bf891103e607c441e481ba2460b242a091d50cba473c0f181d311d91f2e09381c304ca003431487cb05e5201e03297688f97070c006829704ca1d1e42a895888af4b748d442f3b0ba0a5c4b396f110021c2418d905302de026c0f8857d121d070e132985d02f6003413b8313025a070c4e5811f20a635c481e82790e8e0bcc48581cd0f96073c0d7874d0672252c38086e708ae07c40b747cba07a074c0e68d710c5216f43e589df05da535432a42f3a0a6003c1799765067a0cfc18f81e1124a06640f888df1e1250e40db47cba07a0bdc32e82d3212e0cfc0e994468e9760fc81e4747870a25fa37ec10b04e1070ec2e85350c525bc43fe86b90bee414c81e81c304f20b1432589730a8242742e6897b094e18422fbc2830b3f448c2a191a883870b04c2e96f110021c243fe86e310061a4c189817b20a640f4223816f04f201a407a809b03e200cc22b857d121a092ca1f81cd20e6070c01392fc8afb0c7c87c82d288af0bc4169833d063e09b448d884301f61ec2132c00d0c5222944588127052e225c18a85e70eca1ff4371845704ca20e4c3e84a905464e6409c9053207a03ec0d68251111e225415c857c84cb229414b88970bce099222bc8a51162) (q (ReplayFast.packedGroup 6 0x1134007800d0c8e570429a8323024e04c429895c509da4254341860907fe0a4c15a8e310a36223c4668b4b116d0b560068647064618f4098844d0802031445389cf13a205ec2858697094e0b544d084f90f4e1ae4a9b936912810b56062800d0c8e229c285844d001e57041918127026214c4ae284170842108c4d782d501720894aa786bc89eb129c252899285ab229c4d789cd05aa247223dc8af136a275c16a892288eb13d427c899a88db175c2304131824e177c298844d2b8a031400682970f1a10b4aaf947b098a18ec32382590bbe1004314847b0f3e411482390151ada4104815846d08ea01b49f380f523a60b24378897d026205323cfc28520bd1e6620b841b0ac911ee14b800f112e253423d895529ca10744878817016e1e4e04e964488f7225c186847b2c8a028c3dc447b912e142c007809b2bfe05bc4a78705094a0d943cc847a8f1b177c14b8531089a5714062800d001e1d1c35588970f261e34237879f12aa1fa405c80bf084610a4069854f1daa079447447e99e0207c43dcc09f121e205c1968d988f3f0a5c00794e5083a243c05b81f11e011e363a38297001e41e43c6894f06ca2554a72841d121e02dc0f88f048f1b225c00795ff084e10643c68f048f2714c422695c50f0203123c6c817013e25523c0c7c508ee495a3a3d86f0e8e46c423891c28e8f11cc23b91ac8d570a141448de08d3f01940f886aa8ca716fca024623a11a0a1482e45d183e63c1a112c00f0406081411280b8889b03142268259025a14d429885d1011e188c1a486172436130421f8b7d2e5611240dd851b119d188e0478259025a14d4298869f2f8a0ddcc37972b0376146c31188c52ad237a2311c1bb0a3622f441d88c51c6a0a14c40837f20e51746062844d04b204b429a85310c12174431181bb117a223c46d883b0626129c2f282a51bee419c829903d0ca61b7c3e781370c2203ec12885bd04e222e2329c50b0e021e540b7816b090201940f880f52fb9188e22680c504b204b482585310a6a1134304812d018a096484a803d0ba214c429a844d0c12031412c812d001a194c37a87471bc20a1444b884b12c622f428584a90562540402693f50c451d1e29883890fa91bd6c2483488ca7113432980c504b204b402a8051045e06e415c905f050a212c4b1892704a2094c3dc4653818a096409690368c47225c00788172b1a243c19694e5044602e410045d1889a031400681a7025a096428d80550a6214d430490950c460e24c2485d120f5188e28d81a70a621f545d345d188de422228dcdf10ca640da12cc85504b11136062800d0652146c1a3829d011e0ad41598127052e177c341834904061284226984900aa16b40fa85d0889b128429a85ad0ba207d402a84bd0222176422686430c4609868e081f304c1188e451811b10b5113629a85d9089224e4804844c83eb188c2f681f51be2194e0d6904a83eb355c1c18643041e07cc0fa8653023622b444a919704964e02329c383108e219430991970fb6092ca1f46439126046c4214623a06e190c08d86231125190e4218623a2ea183e0f9911a8ba3223c41d88b70236174481c81f32055174641d88b911b6417c128877a8a370034194838088a314d42ec84511f7a113c4c344518bf214d42ec8451201224ba228c5350bb2627c15d8251127209ee228844b250d031609380c484cb07c40fb91c683db3cb40d68f3e838707cc71041af835e070c79a41af83e207dc8cc40c5914a003413281af0d0a0a4c4ac85d10189070e0f98f52818b099400681af0d0a0a4c4ac8683114a03144b9830d038640b4820906303e6246c10198110446089411388fd11a620ac4e281d3039e0a849e841c3818a25cc16480c512e614c429a81af04ca003434282930c12256411b893d022a272417186950d062294186817b0c52405413c81c3110e1e0427e81f31236080cc2a820b01f6602a0e1c17b05f609b413782d9021616f410589b909ea1bd20d7c0c512e60a5c4ac8623035e0b2417041af818a07b44e3800d035e18ec311897313920b8c34a855b098a0a5c4ac8265114a0c340bd9067205a410482c827b202e050c28d81c30e021d3410581a90372234a28dc09b03e2246c19694e5040208944d6809f1055070e03490410076419c14b8959114a14d477e860f282e4bac0e193852f8641720d7c29712b225cc45289c3035e190c28d41ed8c4607b2321c1472dd5188e452829712b2174608c885e83db183413280c512e62294006851b0c7617440f685c53132221a0f6c9c90c1a14d40f6893c8ba30a5c4ac8973114a08dc49e85c5110e04f417045c58a6a0bec13693a304dd146e14b895912e622944e181af028e0b8680a8285204d099645280c512e60c3400685350a620cf41a38341011e271c42f8265127a0acc15c895930fa1824469854d0a360b8416f888711fa0784044804f0fdd1536107821d1236623c4e2451b8d2e146c9e1426590be023c4e38697068e0cf445280c512e60c3400682dd04ca0a5c15a85df0d06234c101891b041e4e02132c24710be023c4e380c512e6003429a853112b261f43048237035e18ec4e481ed8bae3d2a0d7c973114a270c0a390d9202e0a2485c40c5801a18f44e480c503da06bc13241ed914a0034191864713861714282863d139213bc314854d138e023c14989590626) (ReplayFast.packedGroup 6 0x20c41c18401315a20122dfc08f106220bc1a0856d080214c40e582190b7e20cc336854b0ad2166c20b841f0f7e1644412881d0efa4dbc04d86c28b7f155417695350f821fac32a87ab0b8216fc40488150dfa209a3d3c4290f4d016e006800f00b6212620d9595107b02ecabf47f580fa0284c078e6e8a3301f4c0785188fd320ac4088825103a1e061b28ed480b716f411d808f053a0d041a3800d2e5e15b420087810cba078c02d882b105e20c440884a70432173ea8a861480b71e0432e863b001a493c2de823b06820d1c0f185350886023c006972f0ada0cbc29895c50fd2016c15982b9025238c4b13809b0b9d016e2b68341068e078c3f4800d00b64c22131c2630aae25b420f896880b70d041a381e3056a38c402d88d9120a2514431818900861fd202dc297022e0ad41a0834703c6023c14e856d043e20f43fd8947120e062402d47fb894e1fec30a483d9c62023c1a384010a62236c46b883b094e13fc41e83d32b26105c04d9572907b060404783830ada1004298883c80b70ad47188181011e0e0c2b684010a62016c46d88d71076129c27f87f5107b1ba40228591119a23149b7841f013613bc46447f5a7ce384a02dc05b0fea219202dc4a700b61feea8995988fd306040478383053a10044e2897311fa087c16f87e9127a098c4ac82b511a638c442f81890feb010c708426385be087c0c082372c2e54e43e187412b42074c13147e9853a0acc4ac830926251e0611d808f001a0cbc29a85d705664c222e7c1290b9e236c45e8b271075173e3a3851b0f0204042e789608f1b254c4d1896d0f1a24ca3d3c531083a113405685908a9b15a44eb8833134e1534484479392aa26c44b789370f1b1a6418487488477003411d957e8a9b01f42ab8ed50a333b9c2378eda889b14c420e8d990b2108ee29486250476003419782952e5e15b429895c50802026c1f681d503720b6416d82d52b2a02b42268959138e234c4e2882b054a15343c6444d87061004226851912c6275441882a1043a1e360c085cf26260cd4140839087671aec3bf87c301920f7c1d995a08a3310043c9851912aa1e344d84793855e205c41785e5043a367c8e5939d241514662008519083e1e4c4a7878d13211e4e10d83650da9146600783a30a32254c3c689a28a33060428384a7080218a427787930c76138c21687a70bca258428c89648f4f129c23e87950f9e184a3c9c95d139a1e362f285cfa39645e40d68334889b0e0c2008629117a236c46688d9101a129c2f285070302113420f88c90a322374277863b11ad13bec0984ed289d1136462836524cd0b561f6800f0a6202ec214859083ab0fb400781d484770034197855e83ab07f406c80ba82030a0c90540c590f221cc43b9877046e47ca006c44d0a52040404786250202023c0938531089a5714062800d0d0a1a0c2fa823b03aa0b5427785cf0ba3088c10145cf883a106420b8401001e18a435e83ff2b8218ec32385650b9e22ac44f88af1136154c83082c92045173e2e8878d0f26173c48847938a1605ecb22809d1226245449184a505c614623c6c9790f26247a2e8c50b02f6208440e883310321294171882f0a3313e434c855329e61962277c2250d7a13bc450891713621a641098519104a173e04e857d8ba23bea28cc955122e0c440bd80c1045e22440df82d9094a00f416d885931660a8cad144ef844a1af4277972908f711ec44980a1101513be0078f011df63c1c1b283cf03e63c0c489841f074511ee051809f10250b560938101089a031429895c5001a1a0c2fa823b0d0a075471882d5084e107428d88c50a32233216ac00f05aa57fc20c841f040a0e8c277857d0b9e11ec021963f104a15cc417447b9bce37b423d8dee8b9f60dc2e78efa8afb413c81c81ad1be513be102888f101a236446688b70ae6027c78342d5910a20ec40688c5008a37c20eac00f083610842148425044a0e8c16a838503aa52246f38ded1bde37cc23dc3cf30d107560ea883a870b023c12b42d5811e095c098423b801a04042fa8259018907d644b88930332099479f4131885210940294101824e04c4298844d2b8a0314006853502020b5411d86850d0618241028293056a0a7415986431c620e1408d84a9111e07d420d8429084a2284a44880b113a0d940508dc2870b38c441d8865094e07d420d8429084a2164a44885306ca391a11dc101024e08ec06242d58202049c22680c5001a1af4196878d2a9e08ee14b82588203049c098844d001a040435e832d08f50406093813109de0b5409381310202419c3dc83851221040616a8127089a031400685350a621a14341860905260ad414e82b31c62146c447883b118222e445b81af038208ec164875304a2040481596791df10b560938131089a003429a853106461e9c16a857d12421ee43048293056a236c718851a8f73414c0f88f088afb15f43d3c44d001a0c8c09381310d7a11ee23d878d8a6a14c434882032c4a182235ec00f016e107405f42d5824e04c416a84ef840a11eeaa7909485ab031425382d509fe1134007800d0c8e570429a83230c7a049c09885312b8a100435e878d082e10842c8847b0d2213bc304962505260ad459c829d1c6207d4a83883a8f1b129c34b84ff134e227c84a891509de05ec341831707fe1d3c05189988d7b0314253869705aa))) (q (ReplayFast.packedGroup 6 0x22ca15ece930f82603446041bd9022016c37e8683001a14c4ae2800f037a10641c68e310cc620f2135c40f0f7e21ba0dec84d1022016c37e85f50daa1a0c2ef800d065e14d431481bd2abe51ec3b4957f0c76191c369809b00a206ec13585bd02b2175cae198550ace0f2415e89a5119221fc4c089a7055e12c49b2426b80a206ec29895c50a5214d4b21810d26822d942b3820307920af441088c9076e26020dec81100b61bf42fa85312b8a14a40de846104d60acc5be827084d7044c02881bb08a2203446288b9107601146ef41bd80b61bf42fa85290a6a06f408696dc837b16f442688110daa016c37e85f507061a0c006832f0a62571429484010c520acc02881bb10aa09ac16c826d046a03ec0878205016a174c2b387a70fd21ea4177948926fa13f40de87eb0a3d09ae29a865f04d6506242ac811001a0cbc426805b0d06003cc0881e50cba1e6441e484d9022016c341800d065e003c04880933022105c965957e9023003440880d32afd204629a805b0dfa17d4426863b001a177c36a88550bae108c2b28647084e107429481e5060a20445c4964290ab003c211841d0746159429895c5084e0e0c19784010566320414982ef03ca045c3d4972b02fa13f40dd851909c610b442a885190a20aea42ac98b13262614253969e90a3150c227484d8daa016c37e85f5084e108c20e800d065e14d40078443109a1594326981b012e4da4408c5312b8a14a429a85d708c2044c4088e31056a5caa408c1bb1021213629a844300b61bf42fa8531084e1074006832f2b8a14a43b4957f0da6034c06c80d705b206e432f866106020bf42308b7d1023114428c4749920a23a443788ed102223944808699043e0c240be81410e9121262b4800f012234fc20785231012134c76d81d31d4520264d08975139a155cc06440f901201e42074809901201f443f4833b04a07440e98e7e903b205c11b88188f1b14040c080cd0f1a1b2c1ca84ed2d151e4e41281810f251fd61ff89b112c225e44a282371e911fc646c88bd118222e434c96168eb3208440e8759104d1f1e930837f1cb1103e3df88208777103c1dd47c19d6a3a9c0d68db08f7f57bc04088108dfb003419793088a3f23f428f88f685df079437e89b4857b003c04981e50f820af44378b1d111a01f43e342bd83ca57bc15e890912fa103cc0442bd83ca57bc15e82ef0f8e241447687bf0aa660323e3c217081e1b323e0c1e5102620640e088108f7f241443795ef2a391eae29895c501b2035c06981b703ca146228fc8ef0a0e147a3d4c86f30ee3b523d3c203040a604411194790ace146237ec9c912121e044ca46d580b61a0c006832f001e106c214823b10791b4e29a8531188516fe0078429083602ec2108425074614c4ae285352cb608b42d382310fd204c428c83b711de260c4c287f512250ede02382bb089e36bc2f68e471cb2388472681d9076e5f2a2ccc44f0a9b074c72c451991a622cc4668781118908ee113820280b70034197800f2e5e1e9c424800d0dfa08ec047805b13aa16641a08347001a5cbc2b68519120e078c0f0854b00ee588a28cc23b011e016c4ea8599001a5cbc2b683b90a3256621dcc07d0aae588a02dc599030208ec0478383001a0cbcb9787a706820d1c2948401001e0ee43e387c30da61b541d487ab01360fb421587c100b6129ca3d98470c76078c04a8163057a1ea202dc23b0b320ee43e386d30daa1eac04d87c1001a5cbc16a83ed07521f0c0c0808f07060cbc3d3805b06820d1c2b685312b8a100400787bf0a9a01dc04a935f039626c42df850709dd15361d481810a9e0784336854d09f21ea63d4850711ee26c403e935e8f830d041a389c526be01dc03e81e111f91efe25384b510bd1eaeabf800c8ef304a415981108dab0ee42cc823b001a0cbcb9787a706820d1c2b685190daa23cc4d181e303c2152c03b96230dfb026cabf46d58f8e1b4c3df877d0ada10042988417083e16449b7809b0daa0f5c32c88d28dab0d041a3821b0192032c03b804703c223ba28cc7c10fd61f1c3698599001a0cbcb9787a700b608ec1a08531080218a410b8519082e107c2c8936f01360324065807700f200f40dd816310d6011c43e4659919a1b0c46245198396003c4d180950ad219b44d385550f56058c43f43b98b320034b97856d077256644e243b98b320034197972f0f4e08ec1a083470ada14a425383b90a3219640f181e10a965afcad089a28cb3566448245198ada085cacc84010a62268c20b841f0b2226c44c8936f06ca026c36a83d711b10ee62cc823b011e0e0c006832f2e5e1e9c02d8341068e15b4200800f0c520ea41dc86590396085c03e8519012a15a43f8866d0d76103c06495a11d6a026c0f88201123d19661d48341068e16fcad085530a96078c33689088b7f0d041a38905139a612c0f145198752003c0e5807d012a15a4336840f2b423a9c4eb81cf09f219621dcc3a9030214c4ae284010a6a003c26284ff09da110cae087a90ef20ee40e580950ad2146476a43b98772152c0f1866d077724142a98908877313b429484012b4224140f0807707760ee41ca8461136226ec20c83511321166611d800d065e5cbc3d3805b06820d1c2b68529080218a4415882f0b7e20440f181e10a965afc2b288210c7620b427f84ed0dfa1f1c2cc46fd811e) (q (ReplayFast.packedGroup 6 0x36946d981d3075e5f2a3d3c0a10b7e10a42128051036e030c210800f0836016c29895c5001a14d432583211b2e5d94049826b0f03037428c97350f8214f46d24665814216fc214842500a206dc0618421001e106c1d1805b0a52003429b85350cca192c3248321171e365c9b8810d08d11996214842500a2108420d85312b8a003c907866d292a025416d830301ba1464086826b0f520ab4b9a87df2c92377c49c45bf8b4a089c2df43bf86820cf496f40c3801a016c050841b0852168406181a98a6a192c19086648187028421485a10b4e106c006800f01860cf410187f281870284210800f0852483c330865d084a01442d3841b0746016c2988529001a14d431382d90c0a0c9c19583b30176030a06ec78110b102863d3805b001a06a437e80a10b3210741da8427011e14c4ae285290a6a1894313860b077e197c19382d92e5608ac06e822f09ea14623d3c05b001a06a437e80a10b3210741da8423084e023c29a864b0aca1a843d580d709e9199629a800f0c961a84a6780bb0686080a1dfd743077e51a2050c00d00b606a404785290f4e02841df88110acd0efe29a85631082192a050c7a7082e0ea4006805b0dfa14c4ae2800f01420efc33280910396208cc0883b501763ddc93c926307a20994a30482386765aea332c417001a003c33287f381765eea332c00d00b606a437e808f0a5214d4195820306860584a67862702b259ba050c7a7083e105c006805b03521bf404785312b8a14a40f287e90fe602840de80530a32189c40787a900f25224485890511ee15bc72d40a1801a14c4ae2805b0dfa1e9c20b841f0fe607943f4800f0176028403c87a902c60cec0bc40a1876a242c47e890511ee23bc4708509043e621405086648fe707943f981bd076a3b5c207851e8fe7079402985191d4a36bc0d68eb28f4f016c0d4808f0a5214d429887a70fe5103e75481d31dc509ae207826b11e5203e29a81630cbe0bd432547a78352023c02d8529001a14d400783270f4e203c313974303ca024c17f933702c205e4327815907ce138a407c00d00b61bf419387a73022003c40748118cba189a3dfc881104a01ec4cc47a783520034193805b0dfa14dc29a800f0ad21e9c1d187bf0176080c1a193370c96193c33685cd26e11efe00787a7074615a404a800d00b61bf410283b524f24a3c8ba98211dbd1e9e006832702f20f9c1e9c41900a215a4007809503760f4a37ec531001e163c2c683ed07ca0cac20b8419083a0804b0e80950ad2088c02983d387a652247268e111b5e608472c43d38832107402983d31075030e007809522f2397c770927d1ef6030c91e46e9a4ce472c8bc8e5f1dc206b40e886508dab02d410246cfa30e150c92443b38766208c4e34679a42a461c936901104a25e1a2f6c5432471070e29885350c0a17b20d4c5310a6a016c302800d035210742c681c31c6216641da84f50bdb237c46d88d30bc24a4a2ccc32b28c913d62f6917483875ebc11781bb025206e406b9650835314c429a805b0c0a00340d497af025206ec02884190b1a06f40e1817309e30cf419f81b8876720a44e585e312b106f619585d0835314c429a805b0c0a5714200800f0c5238c40d48419083e16341d184f5037a237c40688d911a623344648509043e17842b7867924da4a0c3ff83d1076506f602d8e310352106427a85310a6a1814278882f10c6086c0de44f180b638c40d4841909ea14c42c6837b0a6a181410e86cf037a21a4278859910b106f602181bc8d9f20d441588910bc216662b7929289eb14c42c689dd13aa20c443288db1366010c2b786e88353016c71881b3291214c429a86051cbe06a4278c85f10d2178443241a99c2238840d485312b8a391c29a805b0c0a397c5838401001a06f44ea89c71062258c23b8327052a13d4a8681f109e106f672f805b037a20d42f0882a837b388472f8b07080200340de89c512b20c9c14b8295022e5434ac981f1123506f629895c51c8e016c200800d105211dc1939593013605e20d9c5310a6a181446f88db101a234c41d88c50bc2011472f405b8a625714006800f065e016c2ef86830daa1bf42fa81bd0ed255fc08b86d30b3238c40d983cd0d9e02ec10198110686058c0b0809501f6107c1df87a711b620ec3bdc2b10ef51e9ea4486e91c9a0f3c72346e99c2a17ac71146cf879a38c429895c5080214d400784270846034c06c80ad0746058c6ce82fb060615a413a85d70f561e0410e8811079a38bc3d38e4701ea5e1c70083cf1ba9166633197290387003c05d841907ad06ce0d9809b0a625714200800f1c62166436780bb0386236c40688d90dd2087cac946cf840602d41a187bf01f605820e1c09b0802003c05d84192e6a13d4418882f043a070ca8b459981a603646ce85988387026c200800f01761064b9a84f50386204a27ac2ad0436032cac986cf138e1b8c27a81388367217c432886310b2129c20c841d016a014440288430376087c41d983129120abc2f681f303650f4e20b86e907a516660608423083a22442b488cd11ee01242cc4811809261b4a8b89928f03217c4298781107d1efe4d98859119a0abc3bd47a79a7e37fc28fd88511dd0ede021959285df06ec2b4826b057a0bbc2fc83b7079321bc47280fd107d0ede00783a31a7e20242918557072a26c2177c8d90aae) (ReplayFast.packedGroup 6 0x3a346da812f1d0521562e18b808d57217c42586ab0e8d21360c0817f10092106007822b044202ea41ec96312aa259c43b88e912a61a5c286840317d91aae35588359d1a0a0c761482b841a602a414c00f0a6207f4a5247fb80b60d242d685a92c22117c05e47d787b20f3c77a8f288ef313acc5746f584665e7a369c8b92a460f6a12dc78104b6211a30cc5310b1a08141da8fcd1de63f7414297d0877f173c1d5d489101a186441d40a1811e003419e8341299e4c2415a8531077e01541bb80a10566070c02d8349075661640b085cf0cb220ec45c886b01fa40247db46598bf21874429892f01fa21f230ec049089e402442345cf9bbe24ac71782c91c050eae047805b001a0d04a678349077e130c19e9309056a028415981c302ee1b4c08b8179013612840b3853508ce03ec0868b890b9e138c327864d0d2218741d54653aad20e44462461d8ada0a741a3861d0ca620ec46988c5026e011436f880d0efa1fcc32c4653811e14c402a8377068e52243f98089010659ec32986970dea01242278189107d1bd629a85311316214c4c1898f0a0e05fc20184ee8c3b0154c0143ab811e14c402a8377053a24f44a38847117224bc49589410d2e05fc09b8049313e0aec61a84ff02921b8c7268e55075661022e7c00d067a0d0498482b3011e02840e1805b06920efc261846717120ad402a834729d61fcc2e743bf811e0284006833d0682533c98482b303860ad40bc805b06920d1c29a85310dea12f408881610ef20efc32784e30fae4d4c2ae858d040609841da861d0f021fe62a08fba8faf12f4088800f074647ec05780b5009e098456f871d1bbd1de61a0800d067a533c98482b300b60d2425e811102c21bd404780a1038605dc36982b5094205e414e83470d2250f43bc863b2bf20e3401e804f015a033c0f083c716b61f5c7de9009125623940e0890c8faf24e442d88830f020b9cb5193aa8ef3003419e8341299e0284984808f0566016c1a484bd0222058437a81c30a9618a43bc47aba38225c447c81c112311de625e81110942023c3bc989715be13f23bcc947108e252449c87f910e51d9e275841525711c7642d88cf0086209a30ed00f242609448c24261897a243413089388c2b2b7c48c90092ee6446a2e7c21729120f8670885411cb9085e02a883b1172231440680453005070e29a97d881430d1c02d85af01420d041a381e3067a016c006853507c219b41df94cf02c2058c0bc876906924c2432680fb30b201dc3698779094212f4c2982b309c61a448fd808b0386203441d88b31172231410b91be87c30cf400683e1056a4c221f0c0a106820f84134816087c3023c2de8341068e078c29a85310bb20f841bc861d00aa1464c52808f053a194c38e85cf0c2a27144c889b110c61f5c02484050ece5ee238ec4a70962262a329c53106f2271c4c98865305e62322e7c5cf130a24dc47b967b03121c722e7c29d0c2a1f5c3e18767068e0cf420396150b9e15b410189131236210c02497b88a33023c14e883b119a22cc46d88d9080e086425a85190b9d187602d94828a330d1c19e856d0ae6080c45b43e18a6a023c2ec80a106820d1c0f1805b001a14c41a484a10c3a561c25e816500aa1fcc03b8275038620ec45988b9118a203410c8045237e0bae70882511c5d070e02a948903670f8471e40a186820d1c0f1808f00b6003429a800f0142146415981c306920bac1df866d0bb212f402a87f3012206cca4483cb04d636ba175c1c30a320acc050834700b6003431487ab05d6160ca3842eb86921fec25e83410cda1284086834703c6023c14e882911ca251c439894912720bac3294829868219b41a381e307b6548c3c085f9009e02bcabf481190c620fc2aa88668ff70d043368349094204341a381e300aa16bc3ef87f30dd252246ef47f3815e574a3efc08f053a236c45c886b11ba548cbd047ab80b600340e183490a320acc0508341068e078c047833d0a6a003c2eb85d90c7a12f40bc8055015e02441e5826b0f4f4f9c15e41c38a320acc08680a106820d1c0f1808f053a0cf402d800d0a6a003c2988379299e1e9c2de85d70bb20d240bb8179097a1b4c02a85af04ea070c31d8691074e15b42c883c5015a025417787e9134a1fec4cf41c3868e023c29885af067a55dc10183b509ea070a3d3c00d0682533c28c82b301420d1c0f1805b0a6a19b41df87692afe0d2436994990b5e1e9a329c4f70ca513f6047829d110626fc4de84fd0b8250123d3c10d0a621644056804f0dd20f6c6ef9523291217e425e8781b06a3fd442d46e9801e02444728873117225144a4881500f215543e04519867a4c2400641738dd24a4a050c00d00b60ae408680a10a320ad4094833d02e61bfe06781ba8ccb24f449386ab0e8d14662988535011e0ad430482b9068e0cf407280e1009a02b405785af0b221a44061c5310b220ddc29a860907660ed433c40a1856a04a42988535011e18241a0834703c6016c006800f01220f2c135876907663b9c29e8eac80b70034007805b0142106c2108429084a030c28c833d06820efc7ff866d012a203c13585bf0dfe4c222dfc0510a6257143c04519814210a421280510b7e030c210800f08360e8c02d85312b8a00340db86650f4e483c32f809505b20374407851906565cd413587c10b2a36b46d48dab1b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251cc17817d8cce05f48f8412384e2048c4e4893d12e654dc17185c10fa21fac32a86570a9613e41e2899e82470ac4138812304c224bc2669787027215fc23f42618b8226544da83650cce05f69f59128824756243e787d10f2a1fac23f847d2f0e144c28398970cae26d207ec27110be2194423885310ce21642e083650cce47c2026c00d0142016c1a480c3018a14d4298812306ee0de4ac384c12f7618140c180af09c621340be8697009a03ec5be811105d616f43fd885f10b62014430876710c501362988535001a028402d8349018603140918377098218141bc86d52b0e21d42ec8261009a03f20bec5310a6a0034050805b0692030c062812306ee1304302958710ca0bac43a804d128d048e00680a100b60d2406180c50bbe045c250839f065e55fc332812301f605f417584bd08be0aa43bd845513250aa6006839f065e14d4050805b0692030c06286650246119c0be82eb08be12f407d957f0bbe045c250864d09c60e4c3bd80fb0136271c4c982a9026e1b7c372877d0d760ab436a80af124220c4209804516b90ab64c989b3305e101428383dc85530aa4156894711b62d940dc446785a60bd4178810c88ab1154bc2810c88ab03ec181810b05b2058c4a3820b01a201dc8df883085d703ec00685350142016c1a480c3018a19942ef811709422df42de85d50c760c2c4e789bd09d6271c27f842f05d50c2e15887572b1105f607d800d0a6a028402d83490186031433285df022e128442f817d097a2df442d85bd0baa18ec43084ff085e13ac175c47d08aa1e3c3cb417d865e0d24261845f071a214c02a883b313e0aec22782eb108e09bc5c7810b26822d9416d82fd040616b40be42ebb006094c1bf9264824700341cf80a100b60d2406180c50cca0c2c02680fd10a65cac0dd883b0bf20bac1c88251089d03f625e885b048e14d42ec8ade809b091c00685350142016c1a480c3018a1994abf809b0bbe045c25082a901fa130c2ec804d024600f409c86e715be1f644de8613119d048e050805b0692030c08b800d018a177cabf809b0cca14d407e84c3009a091c2ec800f1bbe048c3c0810302c2057c70b82f50e3a022c32680af30cd048e15484a1026e1b9c3ec812330b617e446741238bf2236a026c12303760aa4250803d009a04e40dc86e10dca1b9c1a18229262a1aec3ec81610f02119cc2d89bb18e2209a233c9bd111620c448384f727d903f61a480c50cca55fc08b84a1097a03f41c6d72b037503f62ef85350a6201541c688c50bf203f443e8e172f12119a1c6c2470a6a166402485f91bbe0e3407e85d71c2e222a2ccc8db11a60e34022880d015e23341b2850709021e743ca93930f9e54eca9b886b1c2e23721c6c2a91bbe04e42de86e70fb25622185c00d073e028402d83490186031433285df022e12841c68599097a0c2c4a38847125e0ac4a0084cd807a012402288b9102a08bc0db430b80b60d2425e800d0a6214d431480a10186031433286090bbe045c25095c304da581c138961130aa0b6c17d82fd0b7a06e402a87fb070605f41858993120e236c4ea89db0aaa1332185c17f2b120ac43e887d90fb61fac37381390cf2548cbc08049053225a4185943e8cf319544ca89d7099a23720bec8651086214c41b883b10c6213c408817d08220c2c9cb459990ea24e21c6c00d073e14c429a80a1018603143328609088a21d41c68663121a06e41a18229299e23940e0892a871b0284006805b0692030c062839f0cca21d429a84c30bb20e34027859904c1199619785f526110e7e00680a100b60d2406180c50a624d8426084bf04f7185c5be972b04e206ec0a9892f127222e442385f904f61e420a9c1bb04e2377c56f89870c3a233a062d78d0251030e02d8349001a14d4298876902ee5524325833b067e0c9c195864f0c16131444180c32abe19e4bcd9353018a054c1cf9203233647cc83381f308e2246a1cfc00d00b60d24aa485350ed2192c0bb833b067e0c9c32788830186557c26286792f364d4c0a980c5079a14c43058665073e072c411920f2e861aac81390f121f603c4af846ab8a6200343b4853502ee0c9c30586ab22461cec8ea46ab801a05dc29a87690a620c9c30592ad0e951996007809303c209ac74a8e8d255a3ae20a9c5310ed214d4305800f0766130425f811502220584aa181e104d61aaa062c0c32abe220c29a800d0ed2552432784c50a6205dc193860b0c96016c1a480c50cca0ecc0a984bf022a279233cc5310ed214d40bb83270c160cac19f81750692003c31083a3010662f41da80c502a61996332910882a70ecc25f8115021e054a332d1d124da426c94682c9030d054e29885350c1603141d98665097e1e048008fef2ede3e4a062d21520c648043e291988187220c298800d0ed214d40bb83270c165524327832b067e0cec325805b069212840508537001e138c1fb937130921164c2c84bf04de19b40b083b3018619e4062920f0aba025c41e857502a6206e89b854323c9054e0a9881a8aeb2554487857512cd054e2fe8153106920f681390d92dd620f2441c535001a1da4aa4864f02ea016c1a485370a62561c0c1937091031a0c14a48758a6a09c4136865f0ba91aae028800f01221aac43a88810cca1e042fe8e76910321dc474894f12ae205c20980ff09ee011437d48758d56) (ReplayFast.packedGroup 6 0x6a40ad88f884671fe48074173818a02bc05685310b2a003405085290976030c06c82330b59036629a85310c0e16541da81bb09ea22f446d88df0bc64a4a050c0c5015a02bc061800d0a6a003c1a48427084610a406c80d301ae028416a83a308c60ed40b9808f05d6203c23682d9064205c432581150b9a043412d8da32cbe3f747e68f930bf2551a236c00d0a6a197c325864905e2582c27141738a6a14c430381bb09ea237c45e88db0bc605ca231c00f018a02bc006834908460e8c21380ad05aa028406b80d301b210a429a832f04f65cbc0dd87690926138c23684631706193417e82d92f6215a433685bd0a3206cc27a967b30da2112231c1bb0a6a0434b6e8463009911b629a816305f6538c181846c85771f1c15d44af9d4e3afc1298ee488ff1ddc3d6445f902a53c44a240c5818a115602881bb075606ca215c5431c79103e007920f0aba02521e9c3d308550fae1908d9687bb12dca7d43c9aca600321cfc0510a6a04442ed816126ee0d0c1a081b7077d0cce29a810f0baa09c2177c1bb057d0bae0479562855b014410bc1bb0bf2085a154c349082e048a131cdd11bae17e416488c083bb003432e80bd2ea2159c25b9654835339dc0e88fac830b0a0c1429400828301440dd81e50282231441d88b3101a21ac02280791b5d050602894891cb214f4708412380a206ec00685652e8615a433081e116ca043410b85f9018f594c12d40c5835203140ee800d09720d2421281850706031c091800f1f3a107c1d1840106f6030c29a86290282533c326864f065e55fc04d80bb0a9e51ac336826b0e9216f469f85231092202424983332e5e15b4414839f081e0b64c07829d12a6098c4994141821a12e41a4841f084a3e7429a800f06760d0c1a081792ff602ec0db854f03ca09ac15483c902820bdc2eb86e90c7e1b4a0a0cd3f03ca09ac08682ef101221fc0a0896c835303140ee853502c65384a3640c583ba0614063800d001e3e7425c8349083e0e8c2128535018a18ec2b285d703525484a7141a983ca003c7ce83a304d604340d4825b106639ec73c8e7f075e23ca0d4c43726cd03160ee8185018e003425c8349083e10947ce85350a6216340d482ad0ad203141a1866d02c6176408684372db90ab60068f9d0a6212e41a484250b1a06a40ee830103c20cfc1ee41dd818e00340078f9d09720d2420f83a3084a14d4049809505fe0ab42b281dd1c2e533c08895210c9d0776007800d09720d2420f8095055a077421285650a96024c17f8077030a0e0c063884d08023e74061832f0c760b6415f8179013602ec0de856d05d6103cb1189d510c626c41f589a2881f21344188805104a20841f5c4b50a0213ba1cfc3332c4620941ca8820866726c41ca89a285d720b4b1189cc857b084c10f8812855b003c00684b90692107c04a809305fe3e7415641858246003c0068f9d09720d2420f83a3084a0614049809505fe0984156c82307ba078a130c08f001a14d4ba181df289a61cc19084932cdd0616047800d09720d2420f8425030a5d0c3134185811e0034091800f1f3a12e41a4841f074614d40c2834304c2533c32784e309261892130c08f001a12e4af54185811e003425c95eb018b079400684b90692107c2128f9d001e14c42c680c5035202ec1da80fd04d604ce181816281fb0794738840f2fce3ada063c00d001e3e7425c8349083e0e8c21280c7011e04542b283eb012a04ccb0897ab04da09ac17897fb036e061413082bd2a460eec07e4185a7ce36c2099c00f001a12e41a4841f1f3a031c21281150aca0fac04a83a30a620ab417586870b19031e0068123022e12e41a4841f084a10047ce80c3001e0e7c2a585652e8615a417e827116ca4d040c280fb03c20cf414e959b00ee024c0bc810b013602ec062856d2b5a115419981330dca1aec0638b07102d0cce199871c88ab218ca788804866712bc09b86e50f860ccc40695a111b10cce021882f104a0874199439f801a12e41a4841f1f3a003c1cf809507d7208cb2b83dd908205e21cfc00d001e3e7425c8349083e0e8c21285350a620ab42c6832f05d609c41cf85d52a424da4a5f439f83ca003425c8349083e003c7ce83a30a621094156858d065e0bac0af826b04e256b429a85d322a618ec2208875092e0ae41c387a685d7003429a8a2308ce5484a5f94950c990ab60068123001e3e7425c8349083e0e8c29a82ad017605c4062985516ca288c233952129790ab60068f9d02f255fc19d833d035209bc0b1826d0ba6043a130c1e5107e20ec42b82611009096e3c0825b10e50aa62fc8833116509ee2f9869084c301f4c0787c0824700347ce800f0c4205d207ec043104103161958202818754cc00640a18a620fac1ba405b8a6a12dc24484850bb20136228815311710036298800d00b602841a480c3009a130425f80c506ee0c9c13d8294809b0134050800d2a9e5e34062c0c3009a003429a97bb02521da4aa480c507e659ba062c5310ed23c540bb40c3809a016c1a480a1001a14d40078531087e1164c2c84bf2a9e5e3409493090ed2552419d832b0b1e0ecc32581610cda1654907855d012e5e6c1358ead0a823ba2026c05b06921284050800d0a6a14c431480c3022e03142ef804d085a557ca3d843f30921164c2c84bf2b0e09c4302935707ee191c07e8123138e)) (q (ReplayFast.packedGroup 6 0x223c40688b711ba232446c88b9013a08b617485530d9907d6b5f85648247013429a800f0a62079409185610ac608b40fa826306921e6405c85910b125872131c1f5024607942b18463001a12dc25d80bd042e0ccc5b28d9c842f003402884bb042d07d611597b104c6367417c81f4845b048c231822d08da01545bc446d845a048c0f28563009a003429a800f08da105c1e3839d0c9219341918691302202dc1f0422da68e08b2236c00f009a02e4102812303ca118c2b083ea88c7557400643eb85ba02821f0c41707fa0bae244834885bb014c00780b7060a030c45b88d90ae62332116c22d0ea2048a131d893024508b609181f526ea08b4c498050845b048c0f2856326ea013400685350a622de410b808f0c4e189498780bd0bf617cc1ba81250c9210dc24c4217838606ec1d583e083eb07940068529096e12e405e811304b607d4ae8821683eb5cac02883412f61048e0f2800d0a6a048c907822d296e48246ce833b06820be4325826303ea10a4a96834909725caa154c6511f85098e2c2981083eb14d4325864d009a003400780b703ea0e8c3cc858306920ff4244869083eb013400780b7001a138ca9080bd022607d434885a1069206e425c9695077d07d6089848506921094028825b03760eac13141e188f62284412809d122d048e0f28565060207841a384632e8600340fa83492aa212e4091826196fa05920fac1e52e86159418081e116ca08a4105833f009a153c0078463016e152c20085292eca058c0fa826105d60c84154880b102620bc40a817b061a07dc34c82dc8553013423d854b05520c3404e8871121a247c17382a727a10aa6026800d11423e7415442dd854e0b74988859a8643226440c809d12210bae0f285650602058c19f976508c609a41758e651e460b2443c881900f625b2175cb6503da36fc6e482c923f109a67878db9035a3c32130c88f101a22dc46488d911722304435809d05ba04f427d807b2a3907d6026800f016e00342988053070e3e741d1859103ea223c40688cd118221ac04f813d171907d62988591001e0e8c02680b7001a09a431d86910c0607d43fa989d04c20bac182c47b03ee245a175c5310b22003c1d182eb0f7e39b2175c573171a04fc43842618a62164400780b704c10a667c085411e5d09a62988591009a003c05b83b504c3037c23d81159ebe150c79740df926e629c8ba40c5801e02dc02980a129ee030c0fb890d1226204c0239802818707b46e340a180a613d400780b7111e203442e88b6809b09a4062800d009a030c050800f01aa108c1d185311aca05d414581792afe138ca90859106760cf41da849329c6288c136825b1f4a3f7416480de818709a402680a10d420314061800d0a6a003c14c8349084610a406d83a304c2025c14581792afe548419d864b01b2058408a811084c3003c13480c505320d2421183a301b610a402680c302ea0a2c0bc957f1046098406c4299801a12e4294804d018a05e419e833f2e56038a134d7fd018904d629284fd1271037e30c901081ab038406f822f2b350286026853502f255fc190864e809b0314006800f0a6202bc05680a10a520354026863b074e04d404c85910ed21234b9741738506112449c823712e104d606280af001e0354026863b074e18f400680a1097204d4a8f84bb096e128431481bb02e6236c46288cd1076233c46088c911ae1a5c0bf8351072a137416491d882e7003405084b9026a547c06180c5015e02b406a80d1009a18f431d8173065e61442988375097612dc228827105fa56fc0b08c8082e701dc19784b9097612dc25080fb021e04440ae808b01120b643b481bb053a09a408b848d292a152c0b98845026e0a643708993137a11fc4d242998d2e05fc09b86e10dce1ddc14c804905d62c1c4a94299929e25a4477829906120b7c19c42eb8f5a0124583895682e7236c46288cd1076232446b8ab9081614049a2404d826a003405080d5065e614425b80c5015e14d4007804d021e0fac04598670c99013600680a1096e14d425d85d5097204d4a8f80d5065e614406280af0a620dd413881bb009904d600680a10a52031409a95d12f6208acb49959a826b003405084b70a6a12ec0b985d501aa12e406280af001e04d41a08b7d04e2538c12d83050c8e0e9cbd9856b106656d447788f9120e21bc2ee88e4826b003405084b70a6a12ec0b985d501aa0cbcc2884a1018618a40b1810f066611b409a883f11d2242447c890710de239415185c123820a149b24135801a028425b80d5065e614425d817302c6043c199825b0942031405680af001e20cc2b3856b2a5a5ecc01e83a70c8e1da408b833304b6043c29a85d5108a04d437087410f9639f417581d112721ecc4df446d8a6a1754087833304b6056a231c3012f6105ce0b980c5015e035400680a1065e12e405685310ed2123434885912e5654b20b9c0c5001a028429480af001e035431d83a70c7a0cbcc2884bb096e128405680c30a6a0d1c1a080e52f6200f4acd82b902221764a7187ab04b6056c3b4933f022e123442281350dc24c540b982851f523fec269900482e721dc3d1894c81ab03140578531001a028425c84b7015a16540b9959b019e03541da972b06820ae4088816504b6401a06ac0c502e6035405080af015a14c42ca85290b590bae0e88fbc82b7) (q (ReplayFast.packedGroup 6 0x2fc1d181df05a60cf45c783230582003429a86492a42044c088937683bf0b04044804d001e0cec1a182f705e20bd42b5809701fa09ac07081df0227049408941c3a52244048ba9775251d044e08981c283bf14a423384688247022402681df06860bd4231812283bf003425c804d01120b4c19e833f06462e3c0ef811126ea0034007804d011214d41d181232a42058c32480950cda109cbeb41df897205849ba81228387096c32d80928247003c05f80972706038e0f0826b1ce1024e7ee8fcd1f2654447794089801a024c04480d3897261aa061c89712aa028c48740898246024c044822b001a030c06d80d32e5601541a082b903c6038c08681c32ca5038e02680c300aa5cac15a8125012608ac1a081e305720a740918089011a036c069803d039614d4298810f04b60d2425080e30366181c0ef86832f3e15920efc5350a62030c02a972b056a048c0498089011a036c069800d009a049408782b904b6072c01e829d0692128407185d90366181c244848504560d040f180cf26de483c37c863b0c7a0ff4af98fa1019205cc3518fc91f0e3f1c7cd94a30f0d06ce2fe8fd881c701dcc3289531096249c27d82e72755034e12e800c81933d240d78916818706ec09180930186354c06480d30a620dd404680890456003429b853501c6604419d833d10460c7c19685890a9619749a095510226173c12d86591ace0a32071c1230126030c6a980c901a60234044800d01c621ac46288c9069212dc08788cf036620ea071c0931aa603240ff812301a60224115800d01c6483c2d781df011e5544087833304b617e2071c1230126034c044808d001a0d2425b810f0bf2096c13897431901032606482048187024c115804d0a62098c1c780e3018606ec20e83750b2209ec4898851116d09ee0fb84f5119a028c44742638246024c044808d009a003435e8349096e12ec08781bb04c617e412d833304e23204907974284c7043c43588cf1076231446481b381fe0d447f541159f8a07cc7f740c3845614c41c780e3083a164408a81b30376030c45b41b38a620dd40d9826304f60dfc0f98f3684f707cc79c4263932215cc4c241ed8a863d7a0d9c1f31b79037e0f88dc68127003404984b908a9032629a85312c3a1624343920f0b1903160f98f42813b00ecbfc409381260c04907812300ee01340068535001e14c4314809d045206ec0dc82b503c600f419e808f07ae0ae42a5856306f63e7405c94eb2c3a16440f080c50c0e18f431d834908020e1c3fa81ed313a0af4b1180c90ae61e34449814712210326450896f028e1e4a062c5310b223ddc34883b4813b024c907812300ee003429a8531013a032406f833d1046152c32e85632682098c7ce8053018a0c7c1928205065a193cab2809b2d7a117c7138497300610dc1c88759046e53c44bc40c580a613d4026800f016e031406181b30c7a0ca40fb83210722243c11b890c81bf0324c08809d01be098e026804f04d107b640a8891103a3d2206fc04d001e02dc0068f9d00a613d40d981ed03ee204c023891281930274049920f03960134006800f0a620324066961d0b221be47ce805301860eac58397d31c41033619b80b8819315b404e8093241e048c03b804d001a14d42988629060e0cf434388230b1e16342a5865d0ac60c7c1928f9d0c4e193c3038053308a0d2424b8401086e1d643b5821b01921ffc35d87c3019a500c023899081932c2c33d88ad0bc6225a04ec0930602483c0918077009a09fc40688d9043e027411081e30a9619742b180df119215b420696230f86026cb0e936f2c260c7c9a087f0813b236420a821f009a223c31488b7013a032436587f70e02098c31e863b1182235c28281472f51098ea7b8b0b11bd07d679f81f31eed037e049920f11b22034026888f024601dc2a580df116e081404d94f081bf2364406809d29e1024e0918077009a003c314834901be1084b2d841b084a024c05c82ff03c6152c2d0820503ea0cf41eb958104d20b4c1314269801e02e410284f5060a030a131c88f101a22dc46e88c91182084404e82e30d9907d606f8123001e0d24210809305fe07d4026841b0172596c0f185a1040a152c21280770c52077c2e281b92b02098c3428269111e203445b88dd119222e4108809d05d21b32134c00f0172081413442638246003cb2d81b92b02024c17f81e303be013405c82050746003429a85310c92192c18e95210c0e098c134c4f5060a07b41348dbf1b9650946de42638246003c04982ff03c6152c02685370a6a14c413f828c83eb0d24091800f0842596c0f185a108360e8c0068535011e207c31385f3017a548432440df8692048c026800f03ea208c06f8463082e02e4b0e84170a6216441eb83ea81bf048c0fa88230692100403b804d001a003c314809305fe078c10583470452088417c822d04f6171406f422d8a6a365c32540df84c6003c05b85350bae037c116847b08da0fa4499447b870622ac4ea882f128a275c0bd8317055e032417495dc88db14d42eb83e91292154c7ba43e99e9e3cb41298f78845b243448f8923102608b448a40df8a6a175c23d80df060a07dc7ce890d123e248c48a8921122613e42a987a481bf02847ce80de85f30134007812303ea024c17f81e304420d1c4118349001a14c42c886f907d20a54092849c84c7) (ReplayFast.packedGroup 6 0xab204ec00d0a6a2d941598c45167209bc30182fd0c95020e044800d001e020c7ce809d0142025404b841d069212dc06880fd02222df45b282b92ba503f600681611c2e0cec1fd822c81a300340418089001e02740508095083a0d2425d80971f3a547c068833b05f60c0ca9481bb045a016c34840d1814200340418f9d0112003c04e8095083a0d24a8f80d10162013409284bb0a6a03f416c814104e20ae407d95bb08ce15a442294c10d22177c24484850382146c0b2889d0232253a0e0c8bd111e236c08c877a82cb01243c8955b1ca905060418089001e02740508095001a10741a484bb05dd04560928895124e24e44238119089103f6050800d01060224007809d012a10741a484b7012e0cf4063cb7d02c102c60588204814303f40508b650399028600680890106027405080fd021a079c13880c7022709ac0a040fd814200340418f9d013a02240268113007a03f41a484b70976043c092827104b605040b2811503825a8c0ef8351010223ba0efc2711266254c42a89a48383601443e416591c221c4040891482833a042a08e7481fb100420e841b0d7a09ac2b480fd02822384438891f1026245427d86fb0aae03ec1ed8271121905060fb81f31ccd044e050809d001a020c7ce8089009a06ec08980870692107420d8234810f04940434113ab763e742b48113083a09ac766853b1db9044e07281408143028408981ba82c7088c0db833d0405044e050800d01063e74089841d00a1044e7ce8349096e014411781b906820ae4088816481430034acd800d0106044c0e0809d1f3a0224026800f13ce073405b816305f60c0c1d680a103ee07d20e6c09d0106022429a8587040615a419d866d0b11070e1a4848907ed070620e834901ca12dc1a1826082270d040b1409d801a020c20b8349096e0274a71809d009a003404184170692049425d84b71f3a022c028811316fa21d40dd83ab00b6377c44a89271172211c0adc1190fdd044e026800f067a0d1cad78112813b00340418f9d082e0d240268125010e069c25b810f04e2096c25d83cd011211ac29a800f0a62070c1e3954b02b606ec028822f01aa079c0c1849f1f42181c342809d02e75a4c169409d84e21eac0b9809d11d207044a641c38112003c0489729067a1bfc089c00d0a6a559c1f0839d07821a44a4b4087896e043c138825b0976566c02d85f9036622f2041c089009a003429a800f0a62020c102822501720cec19e833f065a1624137866d01b60d24aa8812316fa552c0b0825b010e5ecc06781bb01c717e47db90091171021e1a4825b024a14d429884bb0c0e034c1ba800f012e0394119959b034e038c2fe889712aa249c4b3894f12ae258c4a9817b0a1e1a4c2e1808681c73f5473b81a90551036e21494e6819307cc7af40c5835e094c0628f8081273c8c0d798951219020e026808301261bd40f040938106038c007804d017e0224006853101263c8c0d78f1111c2224c488814703a6074448e8f511cd253ac064952109c60dd421293f28127038c007804d017e022414c809301b623844498917121e143c189817b05be0b247878f0d1ab605b413c81cd28b1036e16481f31e1d024e48881f32715020e071800f009a02fc044808301260a6406d811311ee070448b41138706044c48281c1123d044e2b988e11126243c16f82190a1e576c42140db92f224442b9896e8127003c02680bf001a023cc3983b50531020e1158531001a038c02681e101a60dd4061800f017e0224089822f03720ae409281df01b619b42b4808308460434070955129d61e0406482370472199c4b787d70125036e026800d0112038c0f080d30456044c11781b90572077c0dd8125067a003c05f85350ace192c348853101a60dd406d83492aa21214088816120121e04c1940db8846036c0b181c2822714c41ba80c303c2003c05f811303be2d9402a94ed04f6525448988b72f020aea115c531001a01340f080d306ea003c05f808906860d0411582fd05f6159c0dc81c30846574a0e1c00f0746025c06481c303ee238448b83d91da908ae071804d018602240ef8341068606e4089c2651222625458d40e3801e013405f8089001a038c089822b076a15a4191863d05a60d0c1a082f1037207d40ef81f72f0262548b941f587d207d4486422b801e02fc11580971aca07841358e730a823992115c00f05ea4ddc1698163067a02545c7825c8227038c089800f009a02fc00685350a6208ac1a484b7097612e40928375078e0f1406482630aea181c15e82d3067a2e3c5be816105190af617882f52a520a3612d85fc84c70224191863d05a64f2c2b3422b8846107c21083b506460b4cc0a82dc822701340068535001e14c4aa583a3074e191c09196550769038e007804d017e003429a853101c6044caa583a70c8e048c1a48423077a07847bf8f1b1ea63cbcbba8f80824712ec30381250935044e07183a902460b04007804d017e0034235829901860784211822b06920f1c25b808b09760ccc089422b801e02fc298837501920a6413182f705a60cf45c781df047208aa131d1552576458a115c253248e49ac94080272b39077e486893701462252071c00f009a02fc044800d03be08ac336856904c6025c6b280e284c719b42b482d3067a2e3c007937702c6025412ec4292aa20442115c00f009a)))) (q (q (ReplayFast.packedGroup 6 0x24e1a082710d360fccbd985690cda024c09a413b808e0034026808901061a1c341809d069212ec25c8531026206ec25b810f018e09c4b9882ad024a036c250800f0a6a18a424d85912a961104100863b2a3e159c09a97b30127077c1dd80931f462254439813d125504c6006804d0106011c3438683013a0d2425b9731024a043c00785830b0a02fc77881b30185036e0dc8046818f09c411782ac813b14c40438347012b1694111859103763e74b9540878a52014eb98800f024a0254c22849c808f020c026800d0a6a011c138809d00a609bc5c782fd0c9a192c341808681431a5434b89da810f0494a9e8b7c80a7011c13880fb013a2d940418089009a0034007833d053a023c06281252b36014c04a8087014223a445e884b30ea062c70840a182f6022418980a1118a22cc46d883b09621a5c08c81370dce031c19c82ed05be237431e88c0818f086410688d90b0a22da050c51b267a0e4414385f6810f04944478087112d02567ce84b901a60d2424e80b9084a0804ab840879072227428d80492679014e023800d2b36013404e81250106023c062829d04e203ec2b6862900a61454043888f115a22c444b88390bc6143418a867b11421ff47ce86e318aa2272043c51111be259c0ad886880a7011c006959b009a0274041833d16ca14c4029809b0402163c2ca838f1f3a106c1a485af096e021c116840f29c5014e31480830ada011c04e827101f60a74047809500a60034acd804d024a0d0419e808905a6044c1a484a10972028446f896710d2046428d40a182f60c6c585816f0ffa1b8c050811930ea04ea050c83b107e213c10a82df0d7d0256023804d013a020c047856d111e22b445888971072178c18a84b5262e1ff435c861280a71c1438486e310022c2c4ee896710d2046425a8136808f003402384b91f3a020c2b68089009a003c298834901a6100420f95ff084a5e5c1d18569012a16342c8868721f24dbc3368295289a014c049889f11e6254c4d289a3134e23240bd831305ca15549cb4093877612bc7628c6f1c66094c1d8924280a722544728815128a24dc499809f0771011e0238093068e0d0c0508349009a003425b80c7010d011e0498347067e0284041856d01120134006846b080214a402985a503aa6114313844d018a08d40f480db0262055c493892f102a011c583415785ca600c0ab88ee826322e417288b281b709d406d88bd1172223c406827f053e0c4c10340db8706036c15082af12c5036e13a98a50b3a1f24098931301b60594583865304fa0a048e5416591d2062449340dba25e06c406d41319aae35f2029c0530262035c22641418b1e04be20d85948227020c04485350a62192c33685a10b1a105c2b440c58a6a14c4b1e4093814201340068125018a024c5be84b70225024e05080c500aa01340928083001a024c1e482d9022612ec043805b01c604bca61848307ea539430a8114825f024c05080c505b2003402681250226021c17a830300aa14a41e48089073e173c1a2856b0b5e1b4c2fc851b0c3a04bc42941138106003429a8531308a576424e40e3860608b2062c08f057d024e00696530676024a050c083001a14c4050833b067a1a1c192858f0b2a106c08995510127058404940a181420154088800d096e0284298808301120134007810d08c2552c21b80c5052a0d041a480d102821644071936f084602e20a0c08901a2020c026800f08520eac066936f03c2371a071c0890a6a15a43368c9081b7113c8a887192235034620e841708360f4a062c0832c8e5a6418182d281430034b29800d00aa020c050949304ee11ac06288b911b620ec4678ddf0206170c7db8fcf1ff25de47f840c58bf2096c70b8161045a0d0444040a1b08a122424582968127015412d80e2810702240068083013a5614050833d068e0ad40628093045a566c1a4810d2aa2128412d85f90b5a1f7a049c0c501420d1c19e8083056a0d04006809d2926022433680932fae080c044804d001a003c06880bf2b3653b2068cf9d00aa574c1a4955101ca04441e0805b07ee615c14b409381420d0433680c5068e0cf41018083056a0034ac2809d0112013402780d10aba024c7ce82170691024e00780b703c20ed413480931e5e3e0412988b881a302841a380c501125f5a062c0a1068e0cf41018083056a0d0404e8089009a38c435e80d10cda036c0a08569084a106c1d581e104d236ec45c80c5116d05062ae841f082e0faa068c0a1067a003404183412b0a4b7a050c00d01065614050833f06860b4c041800d2b0a028419f82952c4a12341a483430112013429a864b0cda169c06d81c10ad2014420b81bb044a0faa050c0830112003429a853101420b6418e864b0c9e19b4068811302ca05040e08375082e106c2b441c1aaba10942b44165801a10dc5be41418a5259741488496822755445be40d1814214d404182d9063a192c336864f013a0034044816107ba096c068955d03725cac07140d18ad2096c06885ac81fb14440b740d1801e025c06d81128143020c04e800d0a6a003c19d8293052a1234249834901a20bdc181864f021a138c232825b01fa0282068c08306760a540068293091a0d24249809d0a6a08b4324810d08ca138c12d80d101fb108c20f82ac81a3020c14a800d052612341a4809d001e02861d18f9d083a) (q (ReplayFast.packedGroup 6 0x3dc03492b2863b0fbc2a382f107420dd497a84b910f6151c1f782f1063a0e82178c1d7085a0bc2177c0f901e6405a0ebc1d7065a5c3a174c68d040216520ebc1d705d20fbc6ac906e85d30ba41f784e103ae0fbc2a3906d06f2122c17741d7a5ea075c19b887b07de12e4a614337865a0ba41f785470e6a0e8c1d08059098a43747ad923501de05a4167814f0dde1bc439287e51b9d075e0eb832d85d20fbc2a3837525ea12e42478349084a2dca187c30f2aed0c8eb3a831f859e0b2c86441d787de151c0eb82f1074e01c418ec375083e0f2a187c5cb0d1a164419f94b8860b0b2c078951085e30ba427241d7a4620ba41f7873507460e8402c8071098a43747ad92351d9603bc0b482cf03ae4ce2174c00d07de151c1a682f107420dd497a84b90692109417493be802b0c1400f80151c110c1674e80191b510c0e03280691e250c0603280691e310bfe03280691e190bee013801b1c1d0be60d6914085ef36fc0f88e1c85eb37ac6fe80d51b810bc61f7854706ea557497a42efa6ea0dd215bd493056e4b3c1bb42ed856204e2174c6450a7108a6114847885cf1ae4afa42e589ca57e2171d12b2152457496e903285c312f41a442dd88d6557a169c0670d650afe0288055045e02ac0dc833d02f10af614282c9100d0aee01a83d9285642ca157c28505965f42156c1691ca10aa623795b284d307e4b57932504d10a9e7cf8ba6853f0034a4d42998976624a046c08d27350a461e091fa851b01940f892c90d490a061ea81f7260909fe8a4853b230109ee167873084d3018c01894fe805709a401b802a84d309a477d802d1b6d09a6019803104d109d601b80331e0509ae0fb826484d300a46f3402b806200ac6de426580625b02131c01f1cd50986b7d93ce81330a0c04c425d8e4642ca12bc06d2d41092650597cf146e010c55640c98492032479b424983e207dc8d2423d801a151c1a5936a8473125411ad7bb024d08ce18c8672845b01b41e1422b80be60f2111c17f095908662518778842f0a8cb06420781ea46ea0fac0f12845079e077957c81a3106406841b183620b820efc0690e550776031874483ab0a9c9e941cd80ce1b120e2c3d5281d07060338e4e83670fc4bfb41b1822e5baa0d4c0ef0db505ce07b92d082cb03dcb16409d81ea02720a5c06b0295056e03596de82af0184bf24141869a57f209ec0f12d5903ee07c8240808f03ec02340fd863603f209dc5bb0f4104d6032945c8263009c9b64123862a1d92089c06d0389038e25e937481b703d4b4340d581de5d9a063c06d28510276164823c81330a1c8d4409580d25bd2049c60b0b92181a048c32b064a0492024c03d008a01246a981bb101902262a68e10801b022400681dd0105021e03480f50592606495a4083a7ce5c5491b40538ade13d2026c0f505924aca023c023004a5a6a006c00d0106011c043804d00a60d1c049404d810e011c041804d0131014e04380470106013400686870d06014a043c08701f609c40238083001a12dc25c825b01221a1c04e8051045e025410080cf02bd0256044808701f609c400684b7018e0134050809d007a096c04a82db02c1031e472883f020623e2050c17b02fe20e204ec1bb008d025604180910d06011c3439731001a12ec04380fb04e2013404a8895124e251c423890d0626046434b820d27850256026800d0106024434180470d0e5cc4092808701f609c425b825b097212ec25085290112003c6ef8051012a552c241815f1c2e1a6c04580a129ae0274425886710b6215c2e38842813b040c4518957130e26ac48c89bf0626046420280a308ea5fca04ac22f01f609c412d85310936127c2c183f501c206e404583410ad219b41ed88110776040c4cd4091810e03ec138800d096e096c04e8160810f0244043809d008e020c02680950133035404c409d8676038a04ac00d0972021c02380830a6206ec04a858d2e560144c38858e812b011c00684b7012208c40dc82b90139021e04880470106013400686870d0602541a383410572021c1a484b7013b04440b04095801a020c023809309720e32049c531069202540dc4091808e020c0068091013a031c34380930972036a063c083001a01340238091013a035425c80c702260cf40dc4113808e003402680830122035425c809d01b7031c0b940d5801e14c41a480cd01aa0502066c3ed061e033206ac31f30990276023809104920432049c0470106013400686870d0602741a44091801a024c04c8091012f12dc0874091801a024c04c84b9097614d4327864b009a011c041808907ba031c04b80c5024a04c406a809109c50356026800d0a6a003c298954b073a048a062c2b50371025e00684b9097614a402380830112003c298966b090a03143f684e3056a16541f9839d036e025c06a80508133011c1a498150225024600785310a5212ec2418485090e036c09883c7013255040484131852e09c40078097026a04c44b84135801e025c14b827103be04d4474890710aa239209ac29704e206a42fe892710ee020431c413191f224e44ab82370351036e294853107f216542c6936f04ad024e007804d008e069c0418089001a18a434386832e6202741a484a1096e12ec25c8125021e09c406380db02620ab40dd80c102760f342c580931de204d4aa5848307f104d63d580330d3d) (ReplayFast.packedGroup 6 0xa4c15a80552ba60eac6ef40d9b09e2552045c271001e0e9c1f48103309214a41d1800d0a6210dc24284bb052e0c8c0d7825b29c605841e0808b06760d0c87c80510d1a0ba42d580d8835f0a5c03d85fd129e0d5c4ab41038a6261241ba800f074e01ec006827312d25ed44b781af04e205f4495836512e610dc2428971052e040c2fe894c835f14a403d800d04e614d422c843f1f4e25c425d82970baa253470b85fd02bf03fc43c407b801a09cc29a800f0a620b5c1be82f303d20a6403d81af02be0e8c2c88595084255fc1a484e503b261641f4843f08b20fba0afc2f300f606bc14c837d05ae00341398535001e5e9c27283bb087e616422c83e92f7609c41f7825f127a211c44a811b208207c477e407b85320df400684e505ae0bdc1e298590a6a10fc22c827105c25e9c139800f06f20e7c05783c902be01ec4b689692f6a206449582ab10f101ee14c837d001a139416b82f7078a6164bd383c902be14d421f845904e2097c748893310e601ec40a437985320df400684e505ae0bdc1e298590a6a10fc22c8271097e14c41f996ab0d1609cc093829707de0ecc12f8a7520cd0bde14c853506fa003417981e909ca10fc16b941304e6003c1d180bb03b2038c211896912de25cc1a4836530b211640be429985e607a41be82d7001a003c29884e5086e0bdc1ce8299017e02ecc1598930b2a121c0bb833b067a363c04b826d08190a6616b837d05ee0e74179800d09ca0a6421b81e90a6a14c40d785910b2a10841a48fa70d1a0cec19e837904de09b42ea80970aba1a721bcc45f05e50bde1be800d09ca10dc17982d7001e0e8c7ce83790692120c1ee91fb05ee06ecb9583410572117e088816108bd0bdeacd865305ed117e12d8fc303e23bb2206c25b1f8607cc7ee43dd85ae0df400684e5086e0bcc1bc8fa70d160f740068273081a482c903867112fd0de600783a3068a0f940d74299801e12ec1a4829907760d140d7429989760d240f4800f0a620e7414c8421017616440d742f385ae0034139800f081a0de422f83a305e612ec23042f3881a0034139800f05ae117c1d1897b05e6118643d8b2d08c10bce298845f06fa0de400782d7074655741ba800d09ca09cc2068911090a121c2e5829712fe25342f190d9233647cc179906700d200ec07792b288bf0034139840d06fa0de4272843712e211ac48882d7079a5e9cb648f9d025625b44bf896906923e9c1a88483097646448eb91e52bee25ea1bcc00d04e61034488837d05ae14d41bc845f02561394be1834888bf0de42ad82d7001e0e8c26c845e88c30794476846128ea44c2230c1d303a23afa22fc40d001a09cc4b7897306f2156c22f43fb8a86475a1bcc00d04e610344b9891106fa0b5c29a800f0a620fecb6484e507460de44b7843f01c6117e4b4836523d90fee0068273081a25cc29a85310c0a136c90542e188320b820ecc00d0a620df42728535087e4fbc1da83fb05ae0e74071845f10f62cb422691071d2207940ec988488bf00342988535087e4fbc1da985908b209c412f9786889b003443d8b2d220e3a440f2978286fb0f74006827306fa25d4167800d04e60df44ba83fb05ae003c1d283a707ba42e423189012a5e274431689d32f165b24230891d07e607c4788437d801a09cc1ee82d706fa113422f844f001e0e941d3846508ce07a4b64897f0c5625f4a9788ed21a21354a87912d232a1c84953818b2c55119e23282d7089e003c1d383dd001a09cc488846709aa46540f981f124020fcc7a6446788ca0034139891105ae113c85c81f103e63c4417290d488cb0b5c00783a5074e0f7400683fb0c6218bc16790b908c61194bc596c908c20fcc78881f1124654bc4704465801a277ca97890a88c700340e881d31d2257cc883446186fa0b5c227800d0a6a14c4345868f2d560cec19e8329065e12fc30b826f16fa097c08a444d801e0e9c00685350a62504c97a8377035e081428b891d12225aac318868b12490df616b800f2b820f74006827306fa117ca09952505d611321bec00f05ae592c25d83a71f3a11ac22783cd07ba003413990d1303a003c26a84cb099e476c8969195004e0b3c034803b12d225ecbda941706fa03bc074934488bf0b5c22783dd001a09cc86583b523d6115626a8974889f14d400788a90885113634581af040a249448e8631122110f600684e6881f150c8ec440d87ba0b3c86842d7ae6e0f74006827321924764273981e84bf0fec1ee82cf04be0b5a1fdc00d30450fbe138800f1256226c4b997b502363e2428e902c84bf097c86b417d84e2003413983b502fa24aa1f4c48704690f76006920c87b707dc959430186024aca110c06d0391080e30296a90c15078e11082030676078a1e9c49502590f260389542878f0b3412143c587ce0d221e1c1f703e63cea1dec1690506036a1ddc3a307ca0d221d6c52d2c0a0eb42ea43b9869212ec25f843c876b0ed416482cf23e90ed686582cb21e50eb617e866a873f02bc028438fa92e0e36b6b947e81cb188407294db067e531a1c1c2cf2a1e4cd48db434580e6575219cc48b06910c36a8484910a5a0de2168c03300ce07c4a2994552fa250bc16f8717061a4b0c35996f929de1414276816b0e161c0c07c82d0866f03e4973431d8a7e472217cce3d05f2468a178c3ef063a01c417883a6865b))) (q (ReplayFast.packedGroup 6 0x14c41a487f307fa0fa425b84bb0b1e139404f40a3811a04942788178811b01e47ce846b01160f34046841d07c60804028849301460ad40db833f2e61028e02882770756388472380df2815023603c8f9d0122079400682730a6a14c41a483e90916123425b84bb07fa163c046834705660ad408885d92ba6013c1df408d8116003c03c800d09ca0e941a484bb096e3e7413b846b079a09cc29a829506760cfc04f808d1b1e574c04b81a704da17640be87ab00764bdc971409f8116003c1d28051036e0eac2d795f30aba538c511833304b6376a048c08b00f24dbc095809102f20d240938125091a0a52045c079013e022c0688079087a022c20c841d00a2028a068c0912c3a0342045c09f00f20034b64936f087a01ec07080d90116537c7ce810b02c20764b9581bb1aa60eac1558e3505ea3714bae8e028117038406c800d00f2027cb64807b0a620fe40b097bb06ee049c14b851701160ecc84a409f80f2027c07080d901ba08d4085c33907f1038603c800d0a6a6004ad383f881bb038404f807900f60034139810b0506089c13083f90692120c06e4261801a09cc03c809f01c2042c03d8283044e14d4c0080dc844f25340b08296823725cc08d889a82c314d429883f905d61d54bf7410b887a003413981e1122225d40f88f031dee135c78540e1813e01e421e800d04e614d40078531270a55fc0f294d72b0e110406c816103c2226c488897501c2042c0f8822682c314d403c843d013e4e1429894d72b0e110406c81e500f60034139828302c254c406e894c82c314d422081e500f255fc03d800d04e614c41bb808b0a2e2dec1a0829d056604442ec81610c2a2c2412d8847125624f43a98894813f027c0f28260855701440068273001e07846f197b512d2011440c426180f2107420c8051087a028e03d800d04e606ec1d58de31c42371c1828e60813f098403c84170836107421e807b001a09cc29a85310b1e0ffc05195092bf60a5c04f81b1129a243c13ac27504dd028e06c843d001a09cc14c891103e6028a04fc43d00f6003413982c912f225d404f896c84c301e420e841900a2106c21e800d0a6a14c4abf817502f2163c19e833f07fe06dca8483ab01a2072c7268e551cc209847014299801a0c8c2a1982284eb0b2c0f88f1e84df01ec00696da813f2064006820512220c84064809f07620ebc26b983b1e89097e2a183228403003400784e52b8106be16490ce813f0f0c7b54079801a09cc2988079013e07941008595035e25bc488982d087a25d485e80a3801a09cc0f880a2840314c410280912c5d06be04f81e500f214c40d7859502b90796006957f024e54c409241af80f6003416482cb21ee431c78f81f307aa245a0aec07b001a0b24165910a81473c6c7b5981f1f05027e03c800d04e6003c0ae809f2f6a028c061c4e712e9028e006827312de003c0ba889b018624440518535098a110c0f28201129a04640d78227b03e3c0a100c00d04e625bc0078175113624440518535088614c414b95312bf61654c168b8d303e3daa0f2c96f1222028c00685311e163d1408c81f3129a4c9c7c140c3898a003c006827302ea226c03d81e903b2253408c81af00d2030c81f90551e1600cc026802720e906be03d901d03623bdc1e895fb2035030e03d800d04e601a4c0f904704ea40cc026802720d5027e0ae817500f206bc0f080c303b214d42628443088212dc03d800d05920b2c87b8f1f218e0a0c4aa8897072a027c4a99893102d030e0f084c502ea01ec00682c9059643dc78f90c7050607c40618917052e57ec1e883b483c301ec164807b001a0b2c81441af82ba05d403c81af2c8a10f44d788a7013e20b40f080a312390786298820503c24fec6cc41e1a6de43e403d800d04e6089c6bf8201267e5ef49f4826e835f01e400684e7035d077e321891a83b35894b0941af82ba05d403c807b001a14d42988443135e2184453811912ba0a5cb1295312bf6584c2ca891d01460b245c6415d80f205d406c800d09d201ec139800f01ba25d444d80e10216135c26a907f060a3d9a085c10b09a63dcc0b4908e82173db40b4908681c3003413984e912ea036403d80e121fa40a478f80f92a2103860708f19060a407a070c4d1219a4074a888f1681bb036403d800d05920b2cc1190cf20523c7c07c9363004e0c8a06cc00d09d201ec13986d712ea0b24b6d4079801a003c03c9658811761f4141825915a1022603d8f711ec65dbc7844079801e0e9c26283a3001a09cc298808b06924dd443d8b2d08460dd4028807907ae0eac6ed80d901120c8c17c88c081b300341398969089a5b9a044c07b01d6003461a8e610b0202240ef4079801e0e9c1d1808b26ea0d242118051165a21ec0f2853106ea288c21b97bb01ba049c03c8b8906760d0c1a090f9052606dc0f0987d075636da03cc1e50a620dd408587a903ca108c29883750fd201440dd85bf075601e428f8e468117003c1d1800d0a6214a4c2483e902ea022cc2c809708b6288c0888485097605746c783c100a219ac2e2830f037616a49b783ea8117003c1f48175309214a41d1800d0a6a14c40458459087e12ec2ec85d52c220bf4335826d29d6157415c936f01c216441f5408b8a6261241ba800d07d2040c1da852900f614d4138808b087e5e1c25f823701b20a5cb1286050652) (q (ReplayFast.packedGroup 6 0x12403d800f011602d4057832712222064347821112fe5ed43498319008a0a54b98808f05662304027897b09b624ac02193c304963862022c00d04e6014c4b9800f01165ed42548049016a2444193868f12fe0c6428480af1032084402d809b0a6a14c42ef96ab0a2e25a4209804501961b2c11187f70f2a19f423e842d098e13944ba408b801a014c29a8531011605542d196aa81170034139805312e6003c44d850b00b6012404d8307067e0ca4192816f12221c24400815512fe25cc28585df262e15c4add897880fb0a5c29a85310ed20c9c302808f052501e600780bf064a089202dc117001a09cc03d805b0506253414b80530a6a14c4b55808f05260c9c06f405b822e014c024800f00b601e403e83a30c42108c1a49859020501f60298535022e016c03c843f001a09cc4b98049001e14c41e284bf2f6a5aac08e8297129901e60248053001a09cc4b994130a6a14c43a3820106925aac04784bf0c2e25c45be91c080b70034029853530020362029c00d04e601e448880492c8225fc02d834900fa25bc029842901ae25e40b1856f09ea2302029c00d04e601f44b78079122259044bf8049001e188405c8171037a08ecacd88c100a625e203ec05b06921004006827300f22444b20897f0d26012404d800f078a3e7420e841b082e1b542738969103225e44b6889b12ea13b4288808b109d01de4b6807700fa153c0f188ec8117060425980450a4e4e84638405b801a09cc03c89112c8225fc03d800f094212ec25c97b512f625a4158805b129a0c54044808b01621b5440c80511136011408c81851bcd022e0068273001e5ed403c89112c8225fc02d894d062a022429a84bb0a62181c25b80490c42126c1458441044a139c19d81030746363c04b405b801a09cc03c8911064a54cc02d822480f3012404d800d04e6003c0f480792a6254cc4bf80bf0d7a02dc44d84471f3a128425b84bb2f6a25c44bd82b100b60cec0458297022e615c24380fd07ee139438283a50dc6363c0af8136811701e402481e9001e54cc05f844700b60cf419d800d04e65ed425d897b056212dc4b8889b02f654c44bf83190d2602dc35e8485038613941d289751b1e0dc4275810f10f223b4136813f01fe618c415405b897612dc7ce808b052e0a4c15982b50222566c02d408b897612dc7ce8049001a09ccc2b848d090e0a54b9882b32b362304088845080f30034139884f001a09cc4a6831103d2012403d85350a6205fc1518079024a05c4347897f0d2602241a4808b011a139c142819912ea230428180910926181c8a381f303d64c5c401943f05b6073c11488ec8123003404881f32536135c884409183e64a0a044c11700f6003413984a10916123424384bb097213944bd896912ea178c044809f0122439c92684d52465027e878927309aa4972048c2a306fe0612044c21723520dfc8d84079801a09cc4a6807b001e01e408c8283050e226c3b48089011a0d24242859e811b0034139897f03d2012404584e712ea42f4c16857112de106c4bc408b801e0d141f38423017502263b480490a6a14c406c94130126127a03cd04b03e64242024c00d04e6003c046817501225ed444d809f129a04640248205122215f40fb81f12f4901260068273001e0244bda808d011205d444d809f129a046403c8f9d12d2022c29a853107ca0d2425d80a112224dbcb64972b0092181c71a8de6814300341398091011201e404583e5069212dc4b884bb1f3a003ca9297b5011a05d444d809f129a04644b4807b0142127c3dc844f050a5e9c821835112d902864bd856d0a6a14c42ef86070b0625e410980dc813f0034139800f01225ed403c80891f3a25a4259808d02ea226c045953103b20a5c2fd897f1222177c4bd83190a220ac404f856d07ca4c5c1a487fd096e1ae44b8861130b616f4c03961f1255027e048800d04e602340ec8911052e01e40448f9d12d2022c00783e1074a25b4272843701920d444b84091811211ac046808b00f20f3403d800d001e0784164809f04de0a0ca0583b52a4a0f8c17582052ed50226046808b00f201ec00682730a6a003cbdd80a1011210b4227843f098a5e9c17080912f6a25cc44d896d01be25a4254850b08160d4c80c90431dfe35bc07a81f1010e0af427d95de81235eec04681e1012207640ef809f80f60034164827481130224bdd808d011601e403d800d04e608042728349013e028c0ec80d103be037c1da80e108e2270c452814704e9038603d800d035d037e007811b2f69034604680792f76022404582010692027c05181d9001a0ff413981e11222003cbda85df0ada14d429880d10c0a25ec2c1868912f20a4c10982b301ba25a4170811112e2176422440dd8822545a068c08f097e185c4b88b7d0891028e29a85312436182404785170c2e5cac5be827102a6045204fc00d09ca0224bdd808d00f609cc14b809103c225d44a6897303621d1c311828509aa427a048d87d04b2217a044d7bb011a022c03c800d04e614d4007853125ea0f8c1bb8205217e145c21f97070d160a5c1d9808901225ed4488987d0f710246102808d03c205740fb81de811b08d40458079011a0f8c19c408d80f2028cacd8f9d08d6022c1e6808d083a08041d584931c42391c06f8b07281502360518079011a04940bc833f067a3e7404881e5001a) (ReplayFast.packedGroup 6 0x25ec03e95312a6625fc44d8511262e1ff417397b480f3010c00682730bea01e44bf407d8112010c022800d04e614d4298860d0c0a01f4b6485831222084c4bc407d8086011429885350c1a1814344808900920034139800f012201f414980bf056a1614460821d12f102460068273008614c429a860d0c0a02241478091011a049a048c20b1222083c0dc88c0811b0114024800d04e616140568979043e2062044c0430bbe01142b6800d04e6003c044897f2a6217d44b9897b011a1da4bda828f01220ac40bf8769022e1a5c2538043008a1a242ef856d0092026c006827312220b541a4809f12de20a428382d905b602844b49849097a1394172897112ea0364217847d03de50fc3ce40a18a0e0d94361879b0901027e0bf8769022e1a5c02185df008a15b4024800d04e60fcc2c180af087a25e440c8975082a037410c8969097a25c2046c00d04e6010c044897f2a6201143448381001e0034139889b008602244bf85f512f61a5ca9889730bbe01142b68049013601ec14e82b32f6a037c495808d062e2444048c58b0b0a25bc4bc84072a2d0236285817b02de1c1438086e30e9a09343d840898086177c022856d0092026c03d800d04e614d400785310cde1a4c029891103fe01e44bd86052a66226c0bd851106364c5c3fe88010fee1ae438480fd022e0a4c14e82b30e9a5ed4495824f2b1101e613b80430bf619bc0228049001a14d4007853100f2110c21f84e7097e0f141d183490842163203cc049008a50f4006827312e6014c337800f0a6213944ba95f921d61b5c94f871525a601e41a483ed019a1bf44b7842506ca25a203cc08f008601ec0068273097e185c4b88b7d085e17bc11f40538cde010c2ef80450ada01240068273001e14c40f4831905aa16542c783f3087a0d244ba8503262e1ff435c80530976023c28b8385077212fc30b897311820154bda897116fa099c2178e5480a7003413980430bbe003c4bd95f52f69010e022804900f6003413985350a62010cb14897f00a6244416a859506320d241f980af094210f440c89750302084403c894d2a665e344b99801053a023c159914712f6136c046892a80f3003413980432c5225fc022853100a6165402483f3087a25d42818911015e2064108818105aa0d2425083190b1e1a4c2b6807b00f20a1413c8199262e23043fe8803070a08c435c943f12f6184412781b9057224aa03cc00d04e6010cb14897f008a14c4029859500920fcc21e89750a062444057881904220b542b6809b046603642f183b912f5014e021832b0abe00341398043009202d44b780ad1032102404d800f00a65e34bd797b5011e23044bd821b076d014e00682730086012405a896f015a58a44bf80450ada026c007894d0c42014c1a4952b12d201e44b9852b29d21b0a03cc00d04e6010cb14897f062a003c04497b480a7003413980432c5225fc02480b512de02b440c84090302143402285310b1a1a4c2b6809b001e10942108969074625b421e897509de12cc4274043801a09cc021897f0b960034139804312fe003c44d80450092244405f86bd07e6160c9c2843d2af21a344bc84a112ea253419e833f04261414029805b801a09cc4a68911062e01142b68049013601ec007816f0e0a1c1c371873303f609e40cc88c1037e4584bda4043801e0034139889b008a15b4024809b0a6219bc288831b00b601e44a68297022e03f438287070e121b8c39988010cfe010c48880bf0d7a163c1f9843d12ea18ac4be920f11da08340fd8127008a01241a484a1001a09cc1f9843d12ea0fd408b800f08d612ec24397b512f6451c87582b102725de486d4043801e0034139889b0092026c02d8079129a0a5c08b80fd0e0a1b8c384831b0d2605ec022832503fa0a54b988341011e0acc46097b512f624ac25a82ed03aa4f1402188ed10f25e6440c4079801e0034139866f008a012429885e70bc625cc4bd84bb00ef03341a4405b801e0034139889b06361444022856d0092026c98b88010e1203f408b8297129a014e08c884e808b0124006827300a625cc02d804500ee1a2c4bf809100f2253409681da8123003413980770d1625fc02989730122136c2f3808f2f1a2532048c077001a1a2c022827312de012404881710d9e25fcc16856f047625e2048c077001a1a2c139804512de016c84d8177065660b2045c193032a546a03bc5df001a09cc022896f00a6012404d8535001e14c403b897f0c16181403c83272f6a022c1458663047620644608979008615bc19a408b801a09cc024804500ee25fc029897312de141c04d800f122202ecc168319262e1ffc3bf86c312d2109caf14077801a003c347964110d901160298049001a14d4298804500ee5aac30596c90d1e145c19783770d7a0d2425f843f014501de006827300a625cc022894d0d1625fc2f385090d26022c024809b0a2e25a4252809f078a0d2421e80910802107420d841712ea244440c897912da01dc0c0821f09da4eca04fc00d04e6253402d805300f614d425f8129087e06c484f908d09ca1152045c00d04e601144bd808b109d0246029800d04e614d421e980101b202444ba408d8d2e094c12596ee81170034139805312e625342f284a700b601ec09481b1207a414c84d909f01ea58ec392854125a656a4185404580b60034139805312e6))))) (q (q (q (ReplayFast.packedGroup 6 0x504074402b805603fa044d67907b2074c0f9803300ca59e40f19555051a1a9404481cf06261ef40d592f30af24f44a8240f381f203cc81641b18362078485641e380ca00cc0f886c683c306c407f41df80ca0f6a0edd70d228107661039425005a38520e0d13b25ba40c20d8c0cd036106e61ec82bb28ee5ffa0d8c077037206c407a802b069a0b240e081d5057a070c0ec81db053e45120edc021053e3aa20ecd2a307b21c84958952706b245020eacf25004239920e0c1b1059200ac02e81b91e5a00ecb8881c0838745240108eac837301dc0dc41bd81ea01a416497f0837306c407a802b03723c9489d81bd205e08e415e9148837b0bc49569144837306c4015834d25ba06e40108e9f1d0a06f4009807d284a3ab20e0c727260106e601581b101ea06e40de81bf2d121c9cbaf41bf9e4e0bc479741bd9d3e0bc475441b9805601740d880f5069a0b240f99425256600cc0db85b71e61017602e80631cc906de05a81b3aef645420d8c02b225d06be29f9156834f11ac0d0c167024d06162a18f5c8303009cb31417f804e006471e402b80ee00aa0bec5430a7a49120bcc54323b905de29d8fda82df03bc82e402b8056150c766402b82ee00ac01d816f0a8605e407a961923b505e60e8805d003e1acc3938c472cda476c8f084df2bf105be0bb8073005600ec00f805d01ee571c0b797110e4e0d342a1923d03a2311c14f923882ef150c7ae854302f201a40bb8ebb1d9603d415e82c909be3b3c403872f0506124c744417782ee03d48ee41798a8603dc0348ecd02ef07c400f81d12d12477439397e08097009c01d81ad2cca0dfc02540e18a8a03820b7c46f254103162a480c482bf14f491b415580d25c4438b934e805701dc01540bb8a8615047b0402b827200ac05d815f05e205540b6c02d0855055603497110e2e1c9c0aa934f0bd9057e013801482ab06b42f581551b5d02ee09c82f10056057c039958307e24f5426280bb06920e241b981b308d6122c1e580bd02de01a40b6416f804e007c766416da75200dc0b1d6f720dd058629e8f7482bf00ac07b85431d9a3d7400f815e826f007c09b415f83a259e20aec03720d105560e88c4682a71c9c9a7818b25c104fe019967903160a32015c02b023902ee1f88387084656ac31080bb02e2174402b412ba50a5094944411d8a8648ba015c11d027200ac3a1836f2abd00ae01585472abe04ac241887a81d3137cb1895f3071900ae26f852d2a124f542a393e9027e5acc0a080592abe0db41a480e906de0e8421180510056368c0a940e981ea03a40778f8882a71a94953854301920be40d041418a5a137cb25813f890610ea09cc543243904de2a18ec6825b06b43009744825716ec26f95fb071d047608e80cb24ae060c7b780c5069a02d42d9928923fe4a1c142971d01ea4b5ca24411d869a0234065811d05e21504945411d869a02342a0925a823707e40e0411988ba02f2085d3e90216056208ac28505a10446036810f83e607d2086c0f901e2407a085c46b08ad028e2dd80a282071344a1440ff8a86437a07ed417290e50a2070d2a725621a0c01d92e32c5609dc0f4931f2812165206fc1f300da3652006c00d26590376006932881b3003430f40d7801a0502069c00d2ec1034600693d8819b00349db40cb801a5dda062c00d2ed9030e00695fc817f003495b40b9801a4f5a009c00d002502d60068538810b021415f812481670634a2040b1a83e1c4a056d70921bd02ae235812881471244a0e40a180660b4a04fc53b21a5024622280bc811f537c092408d801a4daa042c05100aa08bc062404f801a049c0098129064e013c6228295015604341a380852d29022601992da80fb1254a6282390166049a03dd2a5079e1f3203cc34930860e1ca614077801a402a02dc5450d06553c25f820280a74f849c64049897a0142022c2cb25b1010e2a191e2801f13141658208801b0a64024800d04e614d40078045008601e4029868900ee0b541a4805b12f2160c05f8769091a022202dc00d04e6010c298853500f20114024807705aa0d2490d89710942253448883110bbe026c03d800f0b2e084c2c883f3087a25d422080d905060664460807d103202bc117889b0a0a05bc02d8705011e0ae435c897b30b624aa03ec00d04e601e44a6807b008a012429880770b2e16441f985350086014c16a8349243610f422080d9050625d434c89710d12177c00780c103021054bd18219091a25ca03bc00d00fa010c02280530a6a01e434480770113199492f407d801a09cc02280530b1625bc03b89730a0e010c29a80790d12497c4a6856d0092026c007889b0626047c0b787070efe1b0c4b484c12bfe0d2203bc00d04e60114029858b12de16144bc84070d32010c03c894d0bbe15b4024809b001e17cc4bd82a500ee226c05c817b0a1e0c4c06989692c4212c43e787d90efa1c043d783df02da0e4c26480c280ef0034139804300a617cc4bd80450b1625bc2c28979080e177c2b6800f011a545cbda4053801a09cc03c894d0086177c022856d009214d4007853112fe181c3498053062a023c48881fd03fe0b6416d8077015a02d440c97b512de163498c8385118221341518803043650fa03bc0790a6a010c29886070c1612ec0228049001e01da03cc0430bbe01142b6800d04e6003c044833100f2) (ReplayFast.packedGroup 6 0x3ff20afc0bf1cf9055e2a18153817e3b3207dc4d300d60b24bad93c928ae036a030c06102f202a606280ac80c30784030817901f2012c2a18ecd00da034c90e803b2b8e02cc0a9878b0a82057c91e9239247602f432e84452876591a030c1e100c205e407c80fb00761acc39395c70eea150c0e88157188e071c05981e924720b04054923c81f707840bc806101f2150c0e8921d0a820d2c91d808d047a152491c923d03e64b840a9872101f64a9c0c694ba81a3134c056407d80fa03420a9c6a50d664a9c0a941b1835a0064aa341a3aa8e0634b614197805a01b435987270e2e06b40e881b1038e08dc0d140fb8e3e1c9438692d301f6065a0d8c1d1033103ee0ce80fa83331acca20870f045606640cb41ab807604b20bfc03b29b20e5c353876d06f611ac953805482c301ac0a2c0f5025b1acc8e941138396044a063c1f1050a064cbe4405580aa30dc09440a98a8a1a0c9e3969881475d44a3483a90b2e4ffa048d5bf29165d42025c04b0159010e2a08042811f165c2bc4089879e5cf203cc6b50eea5cf2025c04b0309016e1e780fc8097012c02d817e809701e402583d1028d012e015804b01ea103a042c5410a8648a203cc04b01ea016c048834f005602240d691f7010a04e404780790cb5023e0518547240d022607a8e2e810b018c01981f907aa53e438b86c9258602a40a294ae8097032c02d80910056021403180330d4a4a9c36086b50ec60224025808f23b102260318033011e3932042c091069e02241fd80790109022602d8e2e810b018c096920680f3151c006405b80c602440bc807903f606ac013808907a2021406383d101ea16ec83781690506080436e846b087e056491e805b247104be3418545025e4392063c3d1018e41ba042c5bb069e074c042816102ce0dec064932a811302440bc80790356009c0d897d50b760794100921d01a20224a2f924883cb41a4a2f9072836303d40dc823509260af490f41ab80f205e407a806300660244047809102f201e40fd806301ea00cc35292a70d5a4b4c105820d0356150c0d880d1011248e20d8c1e524cd06ae07a8063036206aa106c1b90271082e142971d0a7a512410580d101124a4408c928e8417498408c926481671a949538285016619020fdc1fb0046009c7f540c781ea031a100c3d504d107ee065817883eb0944b6141e5869e0a7c93141b180c603d401986a5254e573c3ba96af295e41ec26295fa835700cc35292a72d5e4252065c0f500c600cc0d5408f87a203f2044c5bb260d01e60bc802b00f2009c04480f5011d022603c802702f203d404885bb005648640dc82c9057a201c1418a2f210a1524a0e407983f605e407a8063012200ac03c808924f207d4042c5bb069e3e7c00981d3010a0d24abf8419084a537c2c9407980c603d401986a5254e16ec92881b903ca50742358483091e06c403c80cb210507ee0bc8091005607ec0fe80f5011249e4105820083eb42040f881f484170d3c14f420181ea0af493e41fb805607ec0fec02700463f9a0fdc17901ea018c04885bb005649440f2941d057a079c51741e580661a9495385490196151c93c41d386c60d3c0938013024a0a9c235808504ee4f920a3c0630066051a0dcc4912f7605462488126828f07c40a481e32566051ca1440c58326065414d4091818a02440138f5c818f05a4b4240c5818e03140488027005600140018001244651f415e82c9294248cc403822120da09dc3908239024a4bcc444977e818f0314048802723b50316048802b018e031206ac193031e19a2063c1d3018e0f4426981f12b21031e0e98027000a023e1b180c70592201c13b828320d606e4092808f244e55fc872854503c9031606a80c5012205440fd834b053d07ee0e98027000a0af491e41d3804e47720a8c023004e134c7f291d703e20b24043930102a21c8cadb40d5805602440e98005004e4764063823901aa41aa0e9c0272431031604880270056074c062802723b2489c90c92ad047241aa0e9c091004e074c062c0c52471074e01380050056031e8ec82bd24550316bed876d254e063ca7c409181223dbc04881d3018a00ac048927507a200ec06341eba63e09dc94f81e921ca07962ca841b07f1074e07a91fe82c30214009414983e2052497980a90286051498241498e421db40a49300818f07c406381e3028e0c02048c0c503a600ac7b48161007602420e9c0c503a6078601580e883af09dca3b41d381ee134cadc40c583a603147b7414982925be20e9c02b018a5c4c01981f1009a47fa06ec34b01b902462a0816501223de2062c185018a14f4031803303e2013490241ab85925b12062c02b027206ac06281cf8a82150c91d40c5806603120d5c06300665c44393803323ee5ad4b1a9279047a49ea074c5432449032e8fb971d24f9031605e844502c900ae0629255018a5864015405daefa0084852402b80ba00ac856405d80ba06ac06285bb09be00ac22182c901ea075415e880703860a0c2498e85004240ba02ec1ab019603d4015805d059200ec359872700564c0479640cb835603d406284df0056032c0ea80e9057a57ec0e140cb835600ac06284df0b76032c1a68207036d06c614181a8835700ac89740ff8a7645f2074d7472275032e01980371e4e542477c40c5836200ac8b44071819616ec03881d7018a)) (q (ReplayFast.packedGroup 6 0x42cc393872525a606ac07a8229217506aeb7e86010486387c8218251009e3f120d4c07701aa08ca09dc0490a8604ea052c0f50149051e1429720827746ac0f290e92faa4932060c03101e20c8c0ef40a58592077a03ac02300ea458c895911703ca089c05640758046103c0118075014a3da401185430696467c01981e5002602b4915805901ea02ca052c027003207f48358e3b00fa013a03ac049004601d42a180f1245a467cb7e8f5880eb088c0139227027a48b2038c0f10062014616581de8093012426f802b0276557c241955107c60e8420f842310f601440dd95cb035501261a58013009201d2025d69d1d92007c89e404983ca06e4011807100923cec0258f28809308c403880ad004602940a3846b28f61314b5b816902ea012410281bb24f20f0c5b882c9072238b2052d0330096411a024c5bb087e018c011816901de00c4354932324f20f0c96680a5079a03041b98049070e0d220a3c0ef0352051c8dc8287232508c60f282308477006c706423180e2008c056822300c2458c8958227a84a4592111d117004e467a0a3c06122c6459481981f90559031e06380ac8047079401140c9a28a006c70a40b184aa4482054cfab04a63f3a011c0b10192008ca46802301925a0c058401d9f8a00747584023816202a405680c90d46018401182311e49008e01180252faa3efa011d7d52292008c7f940c98152089c00680b1019208040278223004e44dc8889133028e40b2111d12700964642100cf23004e3d1a064c22701520034058804f0192088c03080ad1e62509479740c9816202b410080270096032482191a507aa0992100c20120965f5481e420184760804bea91868477447c11cc3d504d508ce889801f1d61089e0588227016902a60f280a8845f376471580171fa506066ec8e1f002e3f120a8c181293902a6054822f02a202c402782311e4a008c7774231804e0094775422f82a202d40584229a1d20abc8734151816202a41148151009e02b4117948d2d0508be0f88005000600041649333039209dc39392f10de2059c0a79431045713141e6830c808f5a5c02381311cf1013e248834b009d0546248834b0d46013e0a8812902b25ebc02742298162089e0568121044e089611280270036381a113c2272faa452400c8e42844f009c00d97d51c31089689380191c550486a258120815302a40568f2d015202c401380c51e8d088e79080271e6d07560ea802704c502d605a8dbb004e370205ac01900363c92054c0b1016a02a4816802720ad087e0028001050a063c0ca93a70c8102a60549036843b5cb48a440b5816a02c410e8223226644e410f91368447009c8f091e523ce087e1ea827b0159087605a80b1015208748c483d504d602b210ec003015a05a416684d704361abc14383d5230d04862ac9112818f135c1c140b58162048405a80c701aa449a063c0c7060a452a063c305018e493205ac121052e02c401380b5227244dc14480ad04e605d40b482cf172102d60138547069602d4182918c843705a4166821a824306cc2a3834b043a02d4058800502424524926924b05964b5439e86f1015a135c8db41218a8e0a1c0588005000202b41398175064605a4a658b910e6e55e415b86d917422e7c2f08120843b02c40138297224a448c165828702ea02b413981691721086e26b80da843314fc94b420da54e5c720eec0f52031032e1e6820c816307ec058806101963cb20a3c3d503ba02b2065c1fb043202c403080ad019644cc1ea81468433003405840e781ce3eb2006c547001905f60be827e8163079405881b3ae6e4772058c0b1030a3cb208dc0eb1f0902c610b81fb06c608642a3811b263a02c40d9411b80ce16d42a181a3043654242629239247e046c91e421b806642540e380b284330d2c10b80b58b6a02d2058d17b07aa07e4058971c842f073c109d1770a7e4502021c04325d102ee05d8f2c839b07dc0e64211a0ae03bc864420fa86a4812106c4d7284e0b343b892d30fc658ca105c3cd1b9d07eeb9191a283eb0b2c14041e58b72517a038c42d00e1043607a810c83c303dc1774131804e47a2006c34f001900560988014829703dc0a5417b82f61d3a026c0690099074e00d86d0838f03d4056415f82be444a0d5c2051c3e03241244179a29614ec8c14161a28a1cc48a4415f8a82469a03cc06b01ee01e2084d13f00c3042400f802700c2012c0af8153869e054a0afc027245d04ae2a1923c821304240158179015a025407a81aa82130184015810924ea16ec0bc804b24a204ac01b9081092250f4a2f80ad24f2509493e412b821200ac928806124ea16ec0bc945f24fa081c056409da93e0272084c179021200ec0b080ac821304240bc8061009602b4164854102c200b401b812b023a16ec7cf834902be1244b5e815906e60e1c72e415f869e02fc932845d144504ae844907b2126034c9f4906f1d1613149864109838e05e4030804b005602b4164854102560d3c2dd81091fee057ca8484c5261a3faa084c5bb069e0b2412881392a1212442629371088a04240ab412ba4ae4a1c1a5808d047a152409541c780da05e40e9834f038e00dc83d80ad0a82424c046823d0a924244a129094838f05e4056806d01ea0b243598727038e078412881892a8e3e420f0c06d01ea1acc39e964c83a705e4030908903ea) (q (ReplayFast.packedGroup 6 0x8e01180ac813309dc0554081859a1cb2011c0810046457a040c5430046489203ad6b522c501ae0309168804706cc027802300ea15b4a1e846b00d6034c96e943d08d64ee43c5873f0f0a1dbc26983992e46150c742948f2d963ab2035d3b90f0a1c8c37684d301ea026c03593db2346026403082c92cda053404080d31d3902669ee93b90f161cfc3c287e109a603d4035923f06464e9431b96730dd609f4141850d2dc501d6027807501321524b9185432e4e50948ba4099ad721adcb9185432d6a45d203ac04f00ea152491c91a3284a48f203ac2c92d721adc39f966d23be48e40c896b5222501261ad8172804706cc03a802300d603d404c84d325ba01242a480b1059a5ae4379873f029e09140b3827707a65d32058d2dd0a8601f481f4049804601d404c80b10a863cb41af806b2e460124b9340b180ea008c2a19125231e5f547994099801a150c88c8f2b22e2030481a97d500fa45ba03ac00d004613a48d981b3016201d47ae85492d721bcc91f82cd236e01f483740759eba02c403a854701ee01acb5c86f30e7e026491f82cd029e09140b38277024902660ba829720de02640b48b9a816301ac0069235227e3d6c8ed91a1016248cc060807d20d903060358283043502c610f804880eb48fc91c923d1eba0f543b940238162008c03a96b10b6e15241a580c1092a1f540468202818306cc96e974c816301d42a4834b0161008e0069169001a150c0114075809e030406e854700ea0d2c046971881bb013c2a180748183013c03a8543036603dcb91972706be45d40a38f2c80eb06cc1a580750a8e02c6046809e80eb01d48a48f25228a5f6c3b6820d222501d603091a2809f013c006970e809f0034917402382124682006c00d0922008c02783f12eaa560c1b9852d01c610fa027c04f018204ea027c04f01625d040588023001a12440f281fb009e50f429f81bb04325094881404fa3ba008c00681e5092202c491e943d037607ec0278285284a43a40f98074816300341c9804f01610306027800d0163139c957405781ea0f1a027c0c1009e5d0402b40af804e008474c4057a3ba013e0608023001a12440f2943d015a02c406e804f00ae034c00a4057809e008c00681e500c21244056943d03b20862027c023001a12442dd81e5009e590c9f18389024e0dcc0b880af052a0ad402b40dd81820692058c15f00c202c2060c023001a12442dd843f028211641a496bd06e6109420f97430182003424885bb087e11641a480232d7a0dcc212841f2e86083c006849100460d2c05f806d28f616ec21f845906925af41b9838702b2368ca1e8425083e5d0c093816706f6111426281e501ba039429d90ff01ea0b24ab783b118c1039607290df0592501c76640e5a48a4384a12924081bb468c06e875b06c10376a5a971a81634514a129148801b079400640a98a7e150c755409f839e450203ac06d0596095c955933280e302a412880b0801b027c82f809f103601c4178809f23ee01c404f800d232e0a2414b8075004650f406e84392e8209cc86f83232712479a04fc071022605dc04f8023287a11ac178854707ea1d2c840828520425d6ca4781e90e6e17a42ca409f813e044c10c923c813f05dc078811301ca008c038943d08d6151c1fa809f05920b2c886832282ef0694089c07500e103960068070813f0a0c01b8e2527e21c42038c11320be044c9038113037201c48ee8219013e01a4b9f409f83e600dca318717013e1acc011802101a63af204fc0ef21a101c60dc811301ca027c0bb90d923ca47f490b963b00e21c9c0138025258607b47f0417783e6518c389872302ee47dc0f994630e261c8c38b92c300da08840df90d1006e03bcb1d86b3004a3f8a0dfc02327d2034c26283991d2105de19192a32191027e0f98061226e0184072828928c61c5c38992a70e46449c89592c300c216d401b802300da514c11081cb0582554c0df809f01de1a94012817683db008c0dfd3e901a613141cc8e9a8373465c089c1130372424206fc02d01bd06e60899095209650948104113822606ec36780e5238e00dc0dc81bf247244048038025040d06e601b8061228a14ec880928f040e046401290068227044c0d292ad0159069618e815e8283008c03983f109be0e9a089c1130282167c956813d221d05060a092ad027a44120a0d0c10592532c39c87e101ca46d48e686712ab1039601180e50305044e089859f255a018485a41138b6a03c41a5828703f600dc95681f303720694388808d0e260b0407287232aa6044c87a40e5804601cc1f883a3028218842118349090611641b9838909820394a7583ac837f139c9f441bb839e45d20dcd6f321bd06aeba6906e83535c9c91e404981ea0b34024413bae2e4892060d277244902168a580211d5d0126019973280470124011808505e2457a042c02300920bc404280758b6a0372038c2cf0ded01260d9807500920d8c0608071037e462488f81e5055e461a038cf2d027601c40fc81a903ca0abc85a41a9806603d41668711050a01dc0f281c32df901c60d481ab00e240ac0f290a100d2448c16581f704f608ac39441ab804201dc74c41a9a226079485297d5229104ee89281e5216e5f548c740c1818207b42a190e3234a0794bea9248818306142a1813b00ea01240d4834b03ca004c19180c100b2) (ReplayFast.packedGroup 6 0xb24091947a80ab1314140802f859202b2012c04b000200fc0f683cf0112009410284c52df21db4958836706b20f3c0f68025040a1314b7c876d25620d9c1bd87750d6e1ed495392f30926016c08b806d028614ec017805503ee07140e680a702265c9433b867502d64eb494e405583da01b410a810b017500be02a9124804b07b4036802f004a042c05d815f2f824632017c1ed022e01b41e7814302ea00bc08580bb02be0b2cba0405b822e0f3c02d8205098a5be43b692b12cca36ec70d81f51c0d016e02d8225024202d400d8e1b055e386202dc1ed00da0f3c0a1802f00b6042c05d81f725f602b202dc21500b607dc02e402f80da3ccc89c918f224a052408a4025804a52340178fc08113449c8a58f2505960584106828080bb381c89b94212cc9016e075802f859606d2000c04b007e00bc044834f017e01b404f805d000201b409d805a80bb027c044834f017e01b41e7902f0072017407e408982760d3c05f806d013e0224054814280030004054c0470042042c054409f815a03bc07a902c80a30144085974101e2058a028c05101e2046a044d02f224e452c09e911280eb40bc078912680a3039c8164043817e0052017c051009601b401f834f005e02fc044804322223a6c1d8817e80870d3c05f80ad01360b2403a80432246070c111407585920f3c1c9834f284a01d429d83b1223a4b140e5853f22425d44bdb9468811300fc1a780bf00960f3c056808922725bfc8884089815a0f3c044860f25f5022604281d680870814262946f223500be028804b007e02b403680891c0e00bc0e981750216010a044c06d01ea074c7084051809600fc028800100da0d3c009806f00bb011c085809e80a3449c05682232225012e8af804b011200fc02880cd0042047c92a954b00ba075474d97e91d09047e0668005000600040a083d903ee40dc0b897c1057650c4b3e811f2666428a0b8d0b72fd244e20a0cef91e66080409e8f2081c704f40d94051809600fc06681fd05fe014410d955f08d6050407780e31e5905068169013014a3be2028d7c100a203bc0ef8f2c80a340b48098ef901ea0142077c0ef01e2428a025c089007e0d3c0a0800102e2012c05f80ad1e52057c164912a82e300fc1a78171004201dc0ea8e9b1d1e089c1648ead034e0aec16e8084844700ec0de4141a2be033401f81ed044e088c0a0821b0056444485080a51e41089e2498234844744dc85a80a51e610506be085df034e050479194251e19086e89c90b71e6600d405242159e4603ac77541d7a24a00ec0eb4141a1423c840a0912283cb0d3c0b841d7a24a06f485b41b59f7e3bac0d3c3d90e6105d69c381752145022689e8089205e449c889813d0056452a0a5c2bb2862047c999408980ee3a7402f91270112033479290a503ee0b2499980990575048e23582ba811303d4852403fa2ea00fc8b440759e4202fc74c403f807e01d40368089079e40bcaab92ed2296111404f80bd010501d601f807502460b8a03ad02f00ea4292091c0771d4a017c044c75d2e9900fe8b4803f079e01b411080ad0112134c3b687710eea4a9c3da86ef0d6e052c09182c927920cdc0a3c1d7029d038e01a83d9282d00fe8af81b3007e08840a380e3006a033479640e380ee05a40718021019a3a3c73282c907b242cc39083592a0505a60348168828f088489390a50592051c00080cd1e4a057e1ec81f72862069c15d4147859201a4889803b2fe1038e01e86a90d4a1c8c3db92a72e4600ac0f992e1028e4d3c2bb92b305be0c2413c8215059606d46c2871a807f00fc8a2916b0192038c70a802f02bd06fe1ad816482bf42c4024c04902c9038e01f9163007e3854064916b226642c48a2837f005e03e4ae487632cd2461c29f91850b621e2c03486ad0592447c015918909aa057a01fc03f01c602b403681e51c1e381c0df8e0483cb006c1e7802f03a601e407a912c82870f3c03694dd06a6114a071c03f079e44fc704802f015a022403c876d25624a9c1b38041269e444a03ad127255a444a01fc03f227a457470680ad012a00bc00d97110e4e445c03a912a807f03340f282ff007e086c7078f2b05f642ac1bf83d903ee549c99580e30ebe050c12e421b807e0794110821b1c0e36ec6fd82c907b2029485983591ea9088607b80f92145086e00d82ff043500fe0f28e091e4a429489381f707b2029416490b30e424ac4979803e84371aa4391821b21464444015963b2271086e35487232e4600ac0f996b5216e5f04959417180e6004a079c0f3225a03c481a40ed82e244b40768fac84334fdc89f420fa24e452c0288f24841b1314102c4930e5d048e03683cf1aea444401d81f328de051c9a7963b25c24afc2bd82c3058e0a8410a93550245080e2688280807f0d9c01f950483fb00d401c8ef883db00d401d8f2083cb00d40178dba83b3459c1579164837f0b24269946e82ef005c0bb41bb80be3a820dcd561015906de00b8fc082eb03d40ba4177809a4acc0bac0eb1f3105c607580f91f6905a602f8e8e82bf18d4a19414783e64a7a0a0c3d904f504ee01d968082270f642bc410990f60eea072c0bf1d3d038e1ec806329b903762a1923d03f60e4c011804f01f238f4016806d0165014e02994288167087c05940c180661ac4ba740b186960d8c29f81b70b6e462a055c285271d)))) (q (q (ReplayFast.packedGroup 6 0x46cc87580272ced03c60088325064e02da076c0610009037e16497ec818f18a40784091a2960bc4002912f0046386c006917101f2459c036943d08d6024400d80de81230bc401680910046386a048c0c705e2008c04840c7805a0bc40118e53018e38dcb6580dc81cb44ec03092208157009c072400f83f6151c2a281a901561f742a1970f001e03b48af400f8a860014b8785470fba00acafc81b3001e45ea055c1fb010615140d480fd2282018408e923f015603a40d980f9055e0b2c10f80a71eba0a4402940ab80c248fc2a3921d0a8a06a423780ab036503f60fd8547007601c2078d15100c249a201ac069025900c601a8031208903be178923881cb001401080e481db005c05640eb817e04c2073c0d5027d037e8a3938c818301b406040bb807600dc05d40d79c8a37ac09e8e4081a301b4a4840cb89a6053a064c03b02b9031e01680371bf1030602f8ed281734a5406c9298816b1acc39386b50fce0b2c268820b020502c6142935c815f139c10240a181e20772048c033005a3732047c03705064b6200bc03b002d023603b802280cb019402f8e6a80830104a284085807600dcb8f407f80fe056a03ec2832079018e2a180b080ab00e405c404b811a0212024c0af046500fe00f8196802f0d7c02440059e5a005c8b4911b00c6454401f8005042600ac011805503f2012c05083d5011e1544068404b80560194025912b227a03e406080b080ab00ac03280332266458c8a280c903e203e435492b32cf21dbc16081cb012203fa025c04b015900fe01f917b00aa028405a8305018e01f481b40b5a24e01dc0108e9a814344f4011823a80ab01548bd8067adfa06ca02ac01701f25cdc10c403f800a0e4c011803f0442019a01fc225007e0b2c02a406780ce00cc35a877501421344a5796fd226502868c480a12271015601f820301910016109823d05e201940198017000a459c0f880ad228e03dcb7682cf065a1c9c39286f10f124b4c0a69433020a11147d980b52255001617885470426005c06f80ad228e008c002822501ae00fc2d88055092a032ca6240df842602b4019817300ca03dc07381bf01bd039e1a580c281430f540f880670066077c08880a10182078c3dd82c50af5037e8a480c1224d035e11297d50439015611293fd05920152068d1430036384a031c01722d2446c03180d701a244dc1e881b881a303e403383d1006a034430d942922920d741ac939081af018c06b800104261a0c06f84c52c6e076a06fc6830a8a019c1e8839306c60e6c95e876d08d64a9c0f540d783660f448bd81f12e01018e031802b22bd018e03181b303b2039c07c803501ae57cca7584c5079a186c8bc40d780ca035c060917881af021415781c280c7457c00080d70425015603183bc802f003406f8001222a44ec000800d002e03ac8ad802b229a44a402a81ae81d7003421680eb22b214fc8ab81592252124c18280ba81d70034157912881bf036406f40e782fa0abc0bc40df836645e488d97d50159031e0d9917b22f20abc88d40bd801a44ea05dd035001a40c205cc477279a532a05ac2c9029a5d6412140a980d20512052c6ef25a60292053c6b329a61cf48e240a5a5ca03e416684d5285a051c12240a388d64e9202ad155002e01549f4408f87aa07dc03280a3039604d4af6872107521ed40479742813f07048a74057803e015a046c027003e3b42044c00122a9005e00b9154810f00048a6408189a603e405e8445265e10cc1d487852dca5d4203dc06901ea4bf4b36405780be4bf402b40758002453a02ec05d039d01c609c915080bb0d3405c405780be506a029c54300a3017c766404b87aa00cc03c402980da06ea00bc56d002d00960168052802f009402e804b004600a400b404f805a00dc6f2404b809644b4703822f21464444016839102a9012e00b805d009e012c05680510a9245e4a12911a80a30b241a596b90d6e1cfcb5a91df011a01c2025d15f005300ac88d40258002009200bc001002e00960069150802f06cc02e90ad22f6009400b802301da45a401480771f6e112c04080571cc900a67d780571e49009602e80172826008a00bc0ed0096005c8968fad2272381c1178f23214600a403184d50d6a1e2cad89126802f012c0128fb51c1e3cac855801700a1009602580ed004a01d426a808700d2054403d80890d6a1e2cad8820e811300a40168f20810f374c02b8dba80f7014477540759e1a37ec7cc97c105fe07dc0148176804b386c01290b71e66014601480a4809745ec025912d1c0e08bc85197c100b64442025c05d009e45ec03a80ad059a0544076800100a2012a03ad41300b9012e0258e0d00b6445a02bc4d52e4a07dc3938725010e1e249698433020e015a02ec00122a1016e0f9802d06590146116805101be599c70440519f56112c889404ba29a3ecc01180171c1900febab914a804b06dc70d4001a2ea00fc0258001004a07f402d8f2d00ba0144897805528f611ac1ae92ba80a300fc0258001004a07f402d8f2d00ba01b41e7805101f901760fb85bb224e0154a3d846b057601ec160866f0c9d016e000802503fa012c79681f700b640b4063913880b70f3c036805b03ee0174165825726060d4c39092b120ed01760b8903e80b707dc8179127229601d4165814a804b00fc0258001004a3cb4056912f00aa) (q (ReplayFast.packedGroup 6 0x128c28381ef02f6032a009c02d002e006c03880bf00c5003e0018393015a134c0d982c909d209cc4bb802d007a0004007806d01f20014009914b008602d2009c003005a003c03681b301f2005c00d8071016a0242000c1b3005e0004038834b000a0e4c011804300da06cc05684d30026008495181bd00b60074392804f014a386a010c393000201c4011806d036603e470a931d00490076054806280270004038834b000a010c8a2805b1c110036237803b0ec21e24a56836b086210d425584050a0213aca4240038106000c006921d000600343ee40038006004c00cc0cd0009004e0d9800303f6000406c8005038e004c1a7803b00320084008804300fa00ec036801c804300ec00080d9038e004c0148ea500420076359873d22f202c48bd4019800a071c1a7913d2296452403682cb050a1bacb8287d30e7a010c9618011015a01fc74e40038366000c0fd80190076004c00e821f017e441200ec0190ada004c05c4019838e00640c281c700760b2c02b834f02ad000e0fd8003038e004c00e923f1efa009c09f401d838e000c0c2801981aa019a009c019228207ec00c800d0fba085c08c8012803301840fd4013869e000401d8005015a03ac06c80bf22f1000e0018001038e0d3c0098059013e04aa001c0030032000403081e5015d006600c90c10592000c10284c5069e004c0f2806f236a3acc9868000803300640018205098a124c0e390bb00d20b240f291b5079e4b043b886ef0342053a00cc5ed0001000e0d580310006007400c80b70091006600c8092803b00341a790a7016e02ac89d4003810600c400e81ab0072011c001802b0a860c0a015c039008e00ac14181c7006e068c01383232fa23d9201bc1a30a860c7c0c7808e8007007401881ab0072011c01580110522000c042854301ad000e01c8011008e00ac01b81c70006012c2a1807b21d1012e01c8047038e150c18f9661035a023a023c0050522000201cc03902d2014c01cc039008e022c0d14047806e071c002800100e6042410b80d90b6a036c22c81a9048e10fcb6a85210266025c0234039805600dc0e3804b0072015402f807b1d2d015602f8eae807300ac02581a322f500c60d581c7014200e4018911b0a8642ec1648086806301dc00ec01d014200740d58283006e00c404480190a86003407281c72e0a03b200cc061050600341a780ab003238e400881c7001a17fc02a4089801a00748a84031835600dc141801d038e003406080930d66033c39e935d0062542c29f80bc8063003404a806122ae00c40444095801a49c4018926e812700341a780ab026e02f200ec01d0356085c018800100c2150c2f680e3247d00760d291b500da02540d58039038e16d40188093007246d40368099234a387c085801d00223cfc11c90ba8133009c0004095835600e40e3807d042e00c40368085012a00f400d81810216469204ac0390b6a024e07491c6810b06c40004049801a43ba018c0ad009206cc006803100d2001407a82c9018a029a018c031010a3cfa02ad19d018e3d5a024c09d013202b42a18095085a01540248093205644448918ccd01bd015604a842d036602ec07a8055206640f406180a280ab0b2404a800d019245348b280bf06b20152064c283059203d412280c3801a0d3c39b873d25624b0c35980ab01d605649f4846b098a0da41aa92c6813302648a0409d869e030a04cc099015a0034034809d0092410c8ce9191199a0b2439e94cb01b246a204ec00d03660324164805702a501ee0d9807b00d20a0c04e40ed801a4942024c12100220122074c3cf2852505c23584c50885036e2da84590bb212ec21f40cb81ee032a067c10f0365031e40381b2817f081c0d940b783ce06ca018c033006102a6a1281b28147523c0d9409b8136001201fc03f0365027604e81892a8d0276034809c814300348d74035818a00d204fc03b016502660508210812744640069114810f444c02b8eb080fb03a48af407580ea059c092812704ee028a03ad34b0132036a008c011017d01ae009801183f606cc008834f06960d3427480ad04e60b244bb90c321d646cc013803b015100461a7806b00c203c41a58011069a02b4049827700ea03ec043407580fa03c403a809f2a3e1304b35409f80fa024c13b834d015a03e404a82c9266607a40978348812701f40788075069604a404f848d0126547a04fc0610002031a049c34b2f2e0e2a03ec0f100ea0d3c1a596712a3e563c09497af024d01d61a7834b0126127c14b807500fa4254944834f06960d3404f91f324e6494c14184d109d2257a04fc4710202256a03ec34f01260a5c1a5849f00fa027c05b85f1206102de237879f12b5027e1a7908880fb0d3c1a5828912b611dc239925680eb024c1a7834d01da018407980ad00ea1a6c0f481b3012a0b24999945b00f901d6056806101da0d3c1a581b3013e00040e08074813f033c1a7853300220d340ff8687016e5524b374093813e024c078c00501da03f2049c34f0a660d2c008852f019e1a6c05b80f10ed2024a07ec34d069e13a4056827304be03f44bb409f869e027c08680ad03c205ba07ec34f069a358204fc1e9069e0d2c1a680ad0366025416481c90e421c9c07e8061013e0184953834f0a660d2c297929f000209dc341809281fb0d34056834f069613a413989772186) (ReplayFast.packedGroup 4 0x1ac032401180220142009c0010a86001403490e8801f00040018543245e003c00981fb000200ec038854900320174011401983f600ec0388549006600b46e381831c99005e0d9804503f500560d9800103f603e4073800103f606b471d868129fa38fa007c00f002706cc00080f9006a02b2007c1fb001e00ec038808d03f605b4000400f83f6003c1c98013007600b403880231b5d004e0d98001002601b407c8015059603440c980a6802b00040028543001e3b42009c00103660014007806d0026150c00a82cb1da100560d9800101f20654053401383f600041c9803b005a0052007c1b3000207ec036839301f200fc0078013007600560388543004638f2009c1b3000207ec00f80f9014e08dc0c69544801f00040d981fb000a03e4036803f03a20e4c068800f007601c40118e60801f06cc0fd8001003e074407c8198800b07ec0308001a236000c8b48001003201f2000c39300020014056801700e2008c7084005815a00140008e0900220e4c01180711d3a01b40d982c909a6061ca03902f228601d48a58081042d000600081b30136001401e802d015a0b24269800f002635e400d801501a601bc0388209229203ec13b931f08d64ee43c192b10082038200dc1b3059201b407c86ad016e05cc03c81652b9a0134377840309e6))) (q (ReplayFast.packedGroup 3 0x1439b92a7033e07cc01d801100e1001600281b30002001c0fd800b002600ec038802d00124d741208e450322008c97080ee802706cc0fd80050016003401d8071005a00243908725254e4b4c0cf935d03e63914008c0ef004500360fd8001000e06cc004819d0336062c0c694b08017150c00040078002150c0d9800103f6000c008800b0026001c00c8285002e06b472a81b303f6004c1658019282a07cc0058007001a03bc03886eb0e7e0164154400d800206cc00181fb00260b2c00580190dd61ce43f086330e7a001c1428017035a0144008853d00da392c6aa8015001a01c200cc00f00d2439a008c0590022) (q (ReplayFast.packedGroup 1 0x3c0d44005836607ec0078005050a06a2002c00f03f606cc000800b001a00ec03880dd005a001439b92a7033e07cc00480ef1c7500260fd800b001a) (ReplayFast.packedGroup 0 0x7ec00081b30006002c0038005001202cc07c922e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38912 : (runProg 6 (evenMask 217) (s38912,get4 s38912 0) p38912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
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
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h52 h66 h67 h73 h76 h77 h82 h83 h85 h89 h98 h110 h111 h116 h117
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,Z7274,(R u1 Z3 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4758,(R Z7714 u89 89),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2030,Z5382,Z2030,Z2030⟩,⟨Z3042,(R Z6785 u77 77),Z3042,Z3042⟩⟩,⟨⟨Z267,Z4158,(R (R Z7371 u52 52) u116 116),Z267⟩,⟨Z1373,(R Z4937 u76 76),Z7812,Z1373⟩,⟨Z2214,Z5483,Z2214,Z2214⟩,⟨Z3236,Z6914,Z3236,Z3236⟩⟩,⟨⟨Z473,Z4350,(R (R (R Z7475 u52 52) u77 77) u116 116),Z473⟩,⟨(R u96 Z1560 96),(R Z5041 u76 76),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),Z5666,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,Z7059,Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4554,(R Z7559 u82 82),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1840,Z5214,Z1840,Z1840⟩,⟨Z2820,(R (R (R Z6380 u52 52) u82 82) u116 116),Z2820,Z2820⟩,⟨Z3688,Z7167,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4014,(R (R (R Z7301 u52 52) u77 77) u116 116),(R u1 Z42 1)⟩,⟨(R u96 Z1229 96),Z4801,(R Z7740 u98 98),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z5406,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3100 u116 116),(R (R (R Z6812 u52 52) u83 83) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z310,Z4222,(R (R (R Z7398 u77 77) u82 82) u83 83),Z310⟩,⟨(R u32 Z1418 32),(R Z4959 u76 76),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,Z5520,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6951 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z538,Z4410,(R (R Z7498 u82 82) u83 83),Z538⟩,⟨(R u96 Z1601 96),Z5093,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2463 48),Z5732,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3519,(R (R Z7082 u82 82) u83 83),Z3519,Z3519⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4602,(R (R Z7590 u83 83) u98 98),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1918 u117 117),Z5267,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2869,Z6701,Z2869,Z2869⟩,⟨Z3735,(R Z7193 u77 77),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z157,(R Z4064 u76 76),(R (R Z7321 u83 83) u89 89),Z157⟩,⟨(R (R Z1278 u17 17) u57 57),Z4829,(R Z7759 u98 98),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2134 u73 73),Z5437,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3138,(R Z6844 u98 98),Z3138,Z3138⟩⟩,⟨⟨Z353,Z4270,(R (R (R (R Z7417 u52 52) u77 77) u83 83) u116 116),Z353⟩,⟨Z1466,(R Z4984 u76 76),Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z5597,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3352,(R Z6989 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z628,Z4450,(R (R (R (R Z7525 u52 52) u82 82) u98 98) u116 116),Z628⟩,⟨(R u96 Z1648 96),Z5129,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z5801,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3564,(R Z7103 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1044 21),Z4670,(R Z7615 u83 83),(R u21 Z1044 21)⟩,⟨Z1960,Z5327,Z1960,Z1960⟩,⟨Z2959,(R Z6738 u98 98),Z2959,Z2959⟩,⟨Z3827,(R Z7214 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4102 u76 76),(R Z7348 u89 89),(R u1 Z201 1)⟩,⟨Z1328,(R Z4906 u76 76),(R (R Z7782 u52 52) u116 116),Z1328⟩,⟨(R (R Z2183 u98 98) u110 110),Z5460,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3193,(R (R Z6873 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z403,Z4314,(R (R Z7448 u77 77) u98 98),Z403⟩,⟨(R u32 Z1522 32),(R Z5012 u76 76),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5624,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3433,(R (R Z7025 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4498,(R Z7541 u82 82),(R (R Z720 u77 77) u110 110)⟩,⟨(R Z1734 u33 33),Z5168,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2776,(R Z6175 u77 77),Z2776,Z2776⟩,⟨Z3649,(R Z7134 u98 98),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z4733 u76 76),(R (R Z7693 u89 89) u98 98),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2002,Z5351,Z2002,Z2002⟩,⟨Z3005,Z6762,Z3005,Z3005⟩,⟨Z3869,(R Z7246 u89 89),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3978,(R (R Z7280 u52 52) u116 116),(R u1 Z9 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4784,(R (R (R Z7720 u52 52) u89 89) u116 116),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),Z5389,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3049,(R (R Z6796 u82 82) u98 98),Z3049,Z3049⟩⟩,⟨⟨Z287,Z4172,(R (R Z7377 u52 52) u116 116),Z287⟩,⟨Z1380,(R Z4942 u76 76),(R (R Z7821 u52 52) u116 116),Z1380⟩,⟨Z2223,Z5492,Z2223,Z2223⟩,⟨Z3255,(R Z6922 u98 98),Z3255,Z3255⟩⟩,⟨⟨Z484,Z4362,(R Z7484 u77 77),Z484⟩,⟨(R u32 Z1573 32),Z5060,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),Z5673,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,Z7066,Z3465,Z3465⟩⟩,⟨⟨Z894,Z4564,(R Z7563 u82 82),Z894⟩,⟨Z1853,Z5235,Z1853,Z1853⟩,⟨Z2830,(R Z6433 u83 83),Z2830,Z2830⟩,⟨Z3704,(R Z7177 u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4024,(R Z7306 u77 77),(R u1 Z89 1)⟩,⟨(R u96 Z1238 96),Z4806,(R Z7745 u98 98),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z5418,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R Z6817 u83 83),Z3105,Z3105⟩⟩,⟨⟨Z326,Z4236,(R (R Z7403 u77 77) u82 82),Z326⟩,⟨(R u32 Z1425 32),(R Z4967 u76 76),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),Z5543,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,(R Z6955 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z4424,(R (R Z7513 u82 82) u89 89),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u96 Z1605 96),Z5101,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2481 112),Z5746,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3525,(R Z7087 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z990,Z4618,(R (R Z7595 u83 83) u98 98),Z990⟩,⟨Z1924,Z5273,Z1924,Z1924⟩,⟨(R Z2887 u116 116),(R Z6721 u98 98),(R Z2887 u116 116),(R Z2887 u116 116)⟩,⟨Z3759,(R Z7200 u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z161,(R Z4072 u76 76),(R Z7325 u83 83),Z161⟩,⟨Z1309,Z4839,(R Z7764 u98 98),Z1309⟩,⟨Z2144,Z5442,Z2144,Z2144⟩,⟨(R Z3152 u117 117),Z6851,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z377,Z4278,(R (R (R Z7434 u77 77) u89 89) u98 98),Z377⟩,⟨(R u21 Z1483 21),(R Z4992 u76 76),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2304,Z5601,Z2304,Z2304⟩,⟨Z3388,(R Z6993 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z637,Z4462,(R (R Z7529 u82 82) u98 98),Z637⟩,⟨(R u96 Z1658 96),Z5141,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2615 113),Z5841,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,(R Z7119 u89 89),Z3591,Z3591⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4686,(R (R (R Z7620 u52 52) u83 83) u116 116),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R Z1975 u98 98) u110 110),Z5332,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z2973,Z6745,Z2973,Z2973⟩,⟨Z3832,(R Z7220 u83 83),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z4118 u76 76),(R Z7353 u98 98),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1349,(R Z4912 u76 76),(R (R Z7786 u52 52) u116 116),Z1349⟩,⟨(R (R Z2188 u98 98) u110 110),Z5466,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R Z3207 u110 110),(R Z6890 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z411 1),Z4322,(R (R Z7452 u77 77) u98 98),(R u1 Z411 1)⟩,⟨(R u32 Z1532 32),(R Z5016 u76 76),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2346 u77 77) u110 110),Z5636,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3439,Z7034,Z3439,Z3439⟩⟩,⟨⟨Z735,Z4514,(R (R (R Z7546 u52 52) u82 82) u116 116),Z735⟩,⟨(R (R Z1789 u33 33) u51 51),Z5177,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6221,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3658,(R (R Z7146 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z1148,(R Z4737 u76 76),(R Z7697 u89 89),Z1148⟩,⟨Z2009,Z5356,Z2009,Z2009⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6768 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3873,(R Z7250 u98 98),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3990,Z7288,(R u65 Z30 65)⟩,⟨(R u32 Z1209 32),Z4790,(R Z7726 u89 89),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5395,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3075,(R (R (R Z6800 u52 52) u82 82) u116 116),Z3075,Z3075⟩⟩,⟨⟨(R Z294 u66 66),Z4194,(R (R Z7384 u52 52) u116 116),(R Z294 u66 66)⟩,⟨Z1405,(R Z4946 u76 76),(R (R Z7837 u52 52) u116 116),Z1405⟩,⟨Z2230,Z5499,Z2230,Z2230⟩,⟨(R Z3262 u111 111),(R (R Z6935 u77 77) u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z4378,(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u32 Z1577 32),Z5080,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),Z5692,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,(R (R Z7071 u77 77) u89 89),Z3500,Z3500⟩⟩,⟨⟨(R u50 Z901 50),Z4574,(R (R (R Z7578 u83 83) u89 89) u98 98),(R u50 Z901 50)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5247,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R Z2836 u117 117),(R Z6543 u98 98),(R Z2836 u117 117),(R Z2836 u117 117)⟩,⟨Z3710,(R (R Z7182 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4038,(R Z7311 u82 82),(R u1 Z99 1)⟩,⟨(R u96 Z1245 96),Z4810,(R Z7749 u98 98),(R u96 Z1245 96)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5424,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3121,(R Z6835 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z336,Z4250,(R (R Z7407 u77 77) u82 82),Z336⟩,⟨(R u32 Z1432 32),(R Z4971 u76 76),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z5554,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3325,(R (R Z6961 u83 83) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z581,Z4432,(R (R Z7517 u82 82) u89 89),Z581⟩,⟨(R u32 Z1629 32),Z5118,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2514 113),Z5767,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,(R Z7093 u82 82),Z3533,Z3533⟩⟩,⟨⟨(R Z1011 u52 52),Z4634,(R Z7603 u83 83),(R Z1011 u52 52)⟩,⟨Z1931,Z5314,Z1931,Z1931⟩,⟨(R u113 Z2921 113),Z6726,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3763,(R Z7206 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R Z4080 u76 76),(R Z7329 u83 83),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨Z1315,Z4860,(R (R Z7770 u52 52) u116 116),Z1315⟩,⟨Z2156,Z5449,Z2156,Z2156⟩,⟨Z3158,Z6860,Z3158,Z3158⟩⟩,⟨⟨Z382,Z4288,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),Z382⟩,⟨Z1489,(R Z4996 u76 76),Z1489,Z1489⟩,⟨Z2312,Z5608,Z2312,Z2312⟩,⟨Z3395,(R Z7000 u98 98),Z3395,Z3395⟩⟩,⟨⟨Z671,Z4476,(R (R (R Z7533 u52 52) u82 82) u116 116),Z671⟩,⟨Z1723,Z5150,Z1723,Z1723⟩,⟨(R u50 Z2747 50),Z5862,(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3616,(R Z7123 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1101 21),Z4702,(R Z7628 u83 83),(R u21 Z1101 21)⟩,⟨Z1990,Z5339,Z1990,Z1990⟩,⟨Z2988,(R Z6749 u77 77),Z2988,Z2988⟩,⟨Z3859,(R Z7225 u83 83),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4134,(R Z7359 u98 98),(R u65 Z227 65)⟩,⟨(R (R Z1357 u82 82) u89 89),(R Z4921 u76 76),Z7795,(R (R Z1357 u82 82) u89 89)⟩,⟨Z2204,Z5470,Z2204,Z2204⟩,⟨Z3222,Z6897,Z3222,Z3222⟩⟩,⟨⟨(R u1 Z420 1),Z4332,(R Z7459 u77 77),(R u1 Z420 1)⟩,⟨(R u96 Z1546 96),(R Z5021 u76 76),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),Z5646,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3447,(R (R Z7047 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z767,Z4526,(R Z7551 u82 82),Z767⟩,⟨Z1812,Z5194,Z1812,Z1812⟩,⟨Z2796,Z6287,Z2796,Z2796⟩,⟨Z3666,Z7156,Z3666,Z3666⟩⟩,⟨⟨(R u21 Z1160 21),(R Z4742 u76 76),(R Z7702 u89 89),(R u21 Z1160 21)⟩,⟨Z2016,Z5373,Z2016,Z2016⟩,⟨Z3030,(R (R Z6773 u52 52) u116 116),Z3030,Z3030⟩,⟨Z3877,(R Z7254 u98 98),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4006,(R (R Z7297 u77 77) u98 98),(R u1 Z38 1)⟩,⟨(R u32 Z1216 32),Z4797,(R Z7733 u98 98),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z5401,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3082,(R Z6804 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R Z299 u66 66),Z4210,Z7392,(R Z299 u66 66)⟩,⟨(R Z1411 u83 83),(R Z4954 u76 76),(R (R Z7842 u52 52) u116 116),(R Z1411 u83 83)⟩,⟨(R Z2237 u111 111),Z5512,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6946 u82 82) u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z518,Z4394,(R (R Z7494 u82 82) u83 83),Z518⟩,⟨(R u32 Z1581 32),Z5089,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2459 48),Z5711,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3506,(R Z7075 u77 77),Z3506,Z3506⟩⟩,⟨⟨Z941,Z4590,(R (R Z7584 u83 83) u89 89),Z941⟩,⟨(R (R Z1896 u33 33) u53 53),Z5251,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z2861 u52 52),(R Z6557 u98 98),(R Z2861 u52 52),(R Z2861 u52 52)⟩,⟨Z3719,(R (R Z7188 u77 77) u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4054 u76 76),(R Z7316 u82 82),(R u1 Z103 1)⟩,⟨Z1257,Z4817,(R (R (R Z7755 u52 52) u98 98) u116 116),Z1257⟩,⟨Z2121,Z5433,Z2121,Z2121⟩,⟨Z3132,(R Z6839 u98 98),Z3132,Z3132⟩⟩,⟨⟨(R Z348 u67 67),Z4262,(R (R (R Z7412 u77 77) u83 83) u89 89),(R Z348 u67 67)⟩,⟨(R u96 Z1450 96),(R Z4980 u76 76),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),Z5588,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3333,(R Z6969 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z590,Z4442,(R (R Z7521 u82 82) u89 89),Z590⟩,⟨(R u32 Z1642 32),Z5122,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u117 117),Z5773,(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R (R u113 Z2521 113) u114 114) u117 117)⟩,⟨Z3557,(R Z7098 u83 83),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4650,(R Z7610 u83 83),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1948,Z5319,Z1948,Z1948⟩,⟨(R u113 Z2933 113),(R Z6733 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3823,(R Z7210 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R Z4090 u76 76),(R Z7344 u89 89),Z194⟩,⟨Z1322,Z4867,Z7778,Z1322⟩,⟨Z2165,Z5456,Z2165,Z2165⟩,⟨Z3182,(R (R Z6869 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z389,Z4298,(R (R Z7442 u77 77) u89 89),Z389⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z5003 u76 76),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2317,Z5616,Z2317,Z2317⟩,⟨Z3424,Z7011,Z3424,Z3424⟩⟩,⟨⟨Z695,Z4490,(R Z7537 u82 82),Z695⟩,⟨(R u50 Z1728 50),Z5156,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u50 Z2753 50),Z6035,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3620,(R Z7129 u98 98),Z3620,Z3620⟩⟩,⟨⟨Z1114,Z4718,(R (R Z7689 u89 89) u98 98),Z1114⟩,⟨Z1996,Z5344,Z1996,Z1996⟩,⟨(R Z2996 u114 114),(R Z6754 u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3863,(R (R (R Z7242 u52 52) u89 89) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z261,Z4146,Z7363,Z261⟩,⟨Z1362,(R Z4929 u76 76),(R (R Z7804 u52 52) u116 116),Z1362⟩,⟨Z2210,Z5475,Z2210,Z2210⟩,⟨Z3232,(R Z6907 u98 98),Z3232,Z3232⟩⟩,⟨⟨(R u1 Z426 1),Z4342,(R Z7471 u77 77),(R u1 Z426 1)⟩,⟨(R u96 Z1556 96),(R Z5032 u76 76),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),Z5657,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,(R Z7054 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z4538,(R (R (R Z7555 u52 52) u82 82) u116 116),(R (R Z774 u77 77) u111 111)⟩,⟨(R Z1817 u67 67),Z5202,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6363 u82 82) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3675,(R (R Z7160 u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z1167,(R Z4749 u76 76),(R Z7707 u89 89),Z1167⟩,⟨(R Z2025 u111 111),Z5377,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3034,Z6778,Z3034,Z3034⟩,⟨Z3881,Z7262,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,Z7275,(R u1 Z4 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4761,(R Z7716 u89 89),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z5383,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3044,(R (R (R Z6787 u52 52) u77 77) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z270,Z4162,Z7373,Z270⟩,⟨Z1374,(R Z4938 u76 76),Z7813,Z1374⟩,⟨Z2217,Z5487,Z2217,Z2217⟩,⟨Z3248,Z6915,Z3248,Z3248⟩⟩,⟨⟨Z475,Z4352,(R (R (R Z7476 u52 52) u77 77) u116 116),Z475⟩,⟨(R u96 Z1561 96),(R Z5043 u76 76),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),Z5667,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,Z7060,Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4556,(R Z7560 u82 82),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1843 u52 52),Z5217,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2821,(R Z6393 u82 82),Z2821,Z2821⟩,⟨Z3699,Z7169,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R Z7302 u77 77),(R u1 Z43 1)⟩,⟨(R u96 Z1232 96),Z4802,(R Z7741 u98 98),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z5407,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3101,(R Z6814 u83 83),Z3101,Z3101⟩⟩,⟨⟨Z320,Z4226,(R (R (R Z7400 u77 77) u82 82) u89 89),Z320⟩,⟨(R u32 Z1419 32),(R Z4960 u76 76),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),Z5522,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3317,(R Z6952 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z557,Z4414,(R (R Z7499 u82 82) u83 83),Z557⟩,⟨(R u96 Z1602 96),Z5095,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2464 48),Z5737,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3521,(R (R Z7084 u82 82) u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4606,(R (R (R (R Z7591 u52 52) u83 83) u98 98) u116 116),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1920 u117 117),Z5269,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2870,Z6714,Z2870,Z2870⟩,⟨Z3741,(R Z7197 u77 77),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z158,(R Z4066 u76 76),(R (R Z7322 u83 83) u98 98),Z158⟩,⟨(R (R Z1279 u17 17) u57 57),Z4831,(R Z7760 u98 98),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2135 u73 73),Z5438,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3141,(R Z6846 u98 98),Z3141,Z3141⟩⟩,⟨⟨Z354,Z4272,(R (R Z7419 u77 77) u83 83),Z354⟩,⟨(R u21 Z1474 21),(R Z4985 u76 76),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2292 u76 76),Z5598,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3372,(R Z6990 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z630,Z4452,(R (R Z7526 u82 82) u98 98),Z630⟩,⟨(R u96 Z1649 96),Z5131,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z5819,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3566,(R Z7104 u83 83),Z3566,Z3566⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4674,(R Z7616 u83 83),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1966,Z5328,Z1966,Z1966⟩,⟨Z2962,Z6739,Z2962,Z2962⟩,⟨Z3829,(R (R Z7216 u83 83) u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4106 u76 76),(R Z7349 u89 89),(R u1 Z205 1)⟩,⟨Z1329,(R Z4907 u76 76),(R (R Z7783 u52 52) u116 116),Z1329⟩,⟨(R (R Z2184 u98 98) u110 110),Z5463,(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨Z3202,Z6878,Z3202,Z3202⟩⟩,⟨⟨Z404,Z4316,(R (R Z7449 u77 77) u98 98),Z404⟩,⟨(R u32 Z1523 32),(R Z5013 u76 76),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R (R Z2343 u77 77) u110 110) u111 111),Z5625,(R (R (R Z2343 u77 77) u110 110) u111 111),(R (R (R Z2343 u77 77) u110 110) u111 111)⟩,⟨Z3434,Z7027,Z3434,Z3434⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4502,(R Z7542 u82 82),(R (R Z721 u77 77) u110 110)⟩,⟨Z1765,Z5172,Z1765,Z1765⟩,⟨Z2780,(R Z6193 u98 98),Z2780,Z2780⟩,⟨Z3651,(R Z7135 u98 98),Z3651,Z3651⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z4734 u76 76),(R (R Z7694 u89 89) u98 98),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2004,Z5352,Z2004,Z2004⟩,⟨Z3006,(R Z6764 u77 77),Z3006,Z3006⟩,⟨Z3870,(R Z7247 u89 89),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3982,(R (R Z7282 u52 52) u116 116),(R u1 Z12 1)⟩,⟨Z1201,Z4785,(R (R (R Z7721 u52 52) u89 89) u116 116),Z1201⟩,⟨(R u48 Z2041 48),Z5390,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3051,(R Z6797 u82 82),Z3051,Z3051⟩⟩,⟨⟨Z288,Z4178,Z7380,Z288⟩,⟨Z1383,(R Z4943 u76 76),Z7827,Z1383⟩,⟨Z2224,Z5493,Z2224,Z2224⟩,⟨(R Z3258 u111 111),(R (R Z6926 u52 52) u116 116),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z504,Z4366,(R Z7485 u77 77),Z504⟩,⟨(R u32 Z1574 32),Z5061,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),Z5674,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,Z7067,Z3467,Z3467⟩⟩,⟨⟨(R u50 Z896 50),Z4566,(R Z7564 u82 82),(R u50 Z896 50)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5236,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2833,(R Z6525 u89 89),Z2833,Z2833⟩,⟨Z3706,(R Z7178 u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4026,(R (R Z7307 u82 82) u83 83),(R u1 Z90 1)⟩,⟨(R u96 Z1241 96),Z4807,(R Z7746 u98 98),(R u96 Z1241 96)⟩,⟨Z2079,Z5421,Z2079,Z2079⟩,⟨Z3108,(R (R Z6829 u89 89) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z328,Z4238,(R (R Z7404 u77 77) u82 82),Z328⟩,⟨(R u32 Z1426 32),(R Z4968 u76 76),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),Z5544,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3322,(R Z6956 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z4426,(R (R Z7514 u82 82) u89 89),(R (R Z563 u67 67) u76 76)⟩,⟨(R u96 Z1606 96),Z5102,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z5760,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3528,(R Z7088 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z991,Z4622,(R (R Z7596 u83 83) u98 98),Z991⟩,⟨Z1925,Z5292,Z1925,Z1925⟩,⟨Z2890,Z6722,Z2890,Z2890⟩,⟨Z3760,(R (R Z7202 u82 82) u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z164,(R Z4074 u76 76),(R (R (R Z7326 u52 52) u83 83) u116 116),Z164⟩,⟨Z1312,Z4840,(R Z7766 u98 98),Z1312⟩,⟨Z2145,Z5444,Z2145,Z2145⟩,⟨(R Z3153 u117 117),Z6856,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z378,Z4280,(R (R Z7435 u77 77) u89 89),Z378⟩,⟨(R u21 Z1484 21),(R Z4993 u76 76),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2305,Z5602,Z2305,Z2305⟩,⟨Z3392,(R Z6994 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z640,Z4466,(R (R Z7530 u82 82) u98 98),Z640⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,Z5842,Z2734,Z2734⟩,⟨Z3613,(R Z7120 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1095,Z4690,(R (R (R Z7621 u52 52) u83 83) u116 116),Z1095⟩,⟨(R (R Z1976 u98 98) u110 110),Z5333,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2978,Z6746,Z2978,Z2978⟩,⟨Z3852,(R (R (R Z7221 u52 52) u83 83) u116 116),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4126,(R Z7354 u98 98),(R u1 Z212 1)⟩,⟨Z1352,(R Z4914 u76 76),Z7791,Z1352⟩,⟨Z2189,Z5467,Z2189,Z2189⟩,⟨(R Z3208 u110 110),(R Z6891 u98 98),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u1 Z414 1),Z4324,(R Z7453 u77 77),(R u1 Z414 1)⟩,⟨(R u32 Z1533 32),(R Z5017 u76 76),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z5637,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3441,(R Z7039 u82 82),Z3441,Z3441⟩⟩,⟨⟨Z747,Z4516,(R Z7548 u82 82),Z747⟩,⟨(R (R Z1791 u33 33) u51 51),Z5179,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6225,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3660,Z7148,Z3660,Z3660⟩⟩,⟨⟨(R u21 Z1149 21),(R Z4738 u76 76),(R Z7698 u89 89),(R u21 Z1149 21)⟩,⟨Z2010,Z5357,Z2010,Z2010⟩,⟨Z3026,(R Z6769 u98 98),Z3026,Z3026⟩,⟨Z3874,(R (R (R Z7251 u52 52) u98 98) u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3994,(R (R Z7293 u77 77) u82 82),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1210 32),Z4791,(R Z7727 u89 89),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z5396,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3077 u52 52),(R Z6801 u82 82),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z295 u66 66),Z4198,(R (R Z7385 u52 52) u116 116),(R Z295 u66 66)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z4951 u76 76),(R (R Z7838 u52 52) u116 116),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2231,Z5502,Z2231,Z2231⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6941 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4382,(R (R (R Z7491 u82 82) u83 83) u98 98),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1578 32),Z5081,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2456 48),Z5693,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3501,(R (R Z7072 u77 77) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u50 Z902 50),Z4578,(R (R Z7580 u83 83) u89 89),(R u50 Z902 50)⟩,⟨Z1871,Z5248,Z1871,Z1871⟩,⟨(R Z2837 u117 117),(R (R (R Z6545 u52 52) u98 98) u116 116),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3713,Z7184,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4042,(R Z7312 u82 82),(R u1 Z100 1)⟩,⟨(R u96 Z1247 96),Z4812,(R Z7752 u98 98),(R u96 Z1247 96)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5430,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6836 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z341,Z4254,(R (R Z7408 u77 77) u82 82),Z341⟩,⟨(R u96 Z1440 96),(R Z4972 u76 76),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),Z5566,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3326,(R (R (R Z6965 u52 52) u83 83) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z586,Z4434,(R (R Z7518 u82 82) u89 89),Z586⟩,⟨(R u32 Z1636 32),Z5119,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2518 113),Z5768,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,(R Z7094 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R Z1014 u52 52),Z4638,(R Z7605 u83 83),(R Z1014 u52 52)⟩,⟨Z1934,Z5315,Z1934,Z1934⟩,⟨(R u113 Z2924 113),Z6727,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3764,(R Z7207 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4082 u76 76),(R Z7330 u83 83),(R (R Z190 u66 66) u67 67)⟩,⟨Z1316,Z4861,Z7774,Z1316⟩,⟨Z2158,Z5453,Z2158,Z2158⟩,⟨Z3179,Z6862,Z3179,Z3179⟩⟩,⟨⟨Z383,Z4290,(R (R Z7439 u77 77) u89 89),Z383⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z4997 u76 76),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2313,Z5609,Z2313,Z2313⟩,⟨Z3397,Z7001,Z3397,Z3397⟩⟩,⟨⟨Z676,Z4478,(R Z7534 u82 82),Z676⟩,⟨(R u50 Z1724 50),Z5151,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2748,Z5963,Z2748,Z2748⟩,⟨Z3617,(R Z7124 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1102 21),Z4706,(R Z7629 u83 83),(R u21 Z1102 21)⟩,⟨Z1992,Z5340,Z1992,Z1992⟩,⟨Z2991,(R Z6750 u82 82),Z2991,Z2991⟩,⟨Z3860,(R (R Z7238 u89 89) u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R Z7360 u98 98),(R u65 Z233 65)⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z4923 u76 76),Z7796,(R (R Z1358 u82 82) u89 89)⟩,⟨Z2205,Z5472,Z2205,Z2205⟩,⟨Z3223,Z6898,Z3223,Z3223⟩⟩,⟨⟨(R u1 Z421 1),Z4334,(R Z7460 u77 77),(R u1 Z421 1)⟩,⟨(R u96 Z1547 96),(R Z5022 u76 76),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),Z5653,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3449,Z7049,Z3449,Z3449⟩⟩,⟨⟨(R Z771 u77 77),Z4530,(R (R (R Z7552 u52 52) u82 82) u116 116),(R Z771 u77 77)⟩,⟨(R Z1813 u67 67),Z5196,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2797,(R (R Z6357 u82 82) u89 89),Z2797,Z2797⟩,⟨Z3668,Z7157,Z3668,Z3668⟩⟩,⟨⟨(R u21 Z1161 21),(R Z4743 u76 76),(R Z7703 u89 89),(R u21 Z1161 21)⟩,⟨Z2019,Z5374,Z2019,Z2019⟩,⟨Z3031,Z6775,Z3031,Z3031⟩,⟨Z3878,(R Z7255 u98 98),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4008,(R Z7298 u77 77),(R u1 Z39 1)⟩,⟨(R u32 Z1218 32),Z4798,(R Z7734 u98 98),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z5402,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3088,(R Z6805 u82 82),Z3088,Z3088⟩⟩,⟨⟨Z300,Z4212,Z7393,Z300⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z4956 u76 76),Z7851,(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2238 u111 111),Z5513,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6948 u82 82) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z519,Z4398,(R (R (R (R Z7495 u52 52) u82 82) u83 83) u116 116),Z519⟩,⟨(R u32 Z1582 32),Z5090,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2460 48),Z5716,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3510,(R Z7078 u77 77),Z3510,Z3510⟩⟩,⟨⟨Z942,Z4594,(R (R Z7586 u83 83) u89 89),Z942⟩,⟨(R (R Z1897 u33 33) u53 53),Z5253,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2864,(R Z6561 u98 98),Z2864,Z2864⟩,⟨Z3721,(R (R Z7189 u77 77) u83 83),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u76 76),(R Z7317 u82 82),(R u1 Z104 1)⟩,⟨Z1260,Z4819,(R (R (R Z7756 u52 52) u98 98) u116 116),Z1260⟩,⟨Z2130,Z5434,Z2130,Z2130⟩,⟨Z3134,(R Z6840 u98 98),Z3134,Z3134⟩⟩,⟨⟨(R Z349 u67 67),Z4264,(R (R (R Z7413 u77 77) u83 83) u98 98),(R Z349 u67 67)⟩,⟨(R u96 Z1452 96),(R Z4981 u76 76),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z5589,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3335,(R (R Z6982 u89 89) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z591,Z4444,(R (R Z7522 u82 82) u98 98),Z591⟩,⟨(R u96 Z1643 96),Z5126,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z5775,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3559,(R Z7099 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4658,(R Z7611 u83 83),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1950,Z5320,Z1950,Z1950⟩,⟨(R u113 Z2936 113),(R Z6734 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3824,(R Z7211 u82 82),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4094 u76 76),(R Z7345 u89 89),(R u1 Z195 1)⟩,⟨Z1324,Z4885,Z7779,Z1324⟩,⟨Z2166,Z5457,Z2166,Z2166⟩,⟨Z3184,(R (R Z6870 u52 52) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z392,Z4302,(R (R Z7445 u77 77) u98 98),Z392⟩,⟨Z1519,(R Z5005 u76 76),Z1519,Z1519⟩,⟨Z2318,Z5617,Z2318,Z2318⟩,⟨Z3427,Z7017,Z3427,Z3427⟩⟩,⟨⟨Z697,Z4492,(R Z7538 u82 82),Z697⟩,⟨(R u50 Z1729 50),Z5158,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2754,(R Z6111 u77 77),Z2754,Z2754⟩,⟨Z3635,(R Z7130 u98 98),Z3635,Z3635⟩⟩,⟨⟨Z1121,Z4722,(R (R Z7690 u89 89) u98 98),Z1121⟩,⟨Z1998,Z5345,Z1998,Z1998⟩,⟨(R Z2997 u114 114),(R (R Z6758 u52 52) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3864,(R Z7243 u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z262,Z4148,(R (R Z7364 u52 52) u116 116),Z262⟩,⟨Z1369,(R Z4930 u76 76),(R (R Z7805 u52 52) u116 116),Z1369⟩,⟨Z2211,Z5476,Z2211,Z2211⟩,⟨Z3233,Z6909,Z3233,Z3233⟩⟩,⟨⟨Z459,Z4344,(R Z7472 u77 77),Z459⟩,⟨(R u96 Z1557 96),(R Z5036 u76 76),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),Z5658,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,(R Z7055 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4542,(R (R (R Z7556 u52 52) u82 82) u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5208,Z1818,Z1818⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6373 u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3677,(R (R Z7161 u52 52) u116 116),Z3677,Z3677⟩⟩,⟨⟨Z1173,(R Z4750 u76 76),(R Z7708 u89 89),Z1173⟩,⟨(R Z2027 u111 111),Z5378,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3035,(R (R Z6779 u77 77) u82 82),Z3035,Z3035⟩,⟨Z3882,Z7270,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u76 76),Z7276,(R u1 Z5 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4768,(R (R (R Z7718 u52 52) u89 89) u116 116),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),Z5384,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3046,(R (R Z6793 u82 82) u83 83),Z3046,Z3046⟩⟩,⟨⟨Z275,Z4164,Z7375,Z275⟩,⟨Z1375,(R Z4939 u76 76),(R (R Z7819 u52 52) u116 116),Z1375⟩,⟨Z2218,Z5488,Z2218,Z2218⟩,⟨Z3250,(R Z6918 u82 82),Z3250,Z3250⟩⟩,⟨⟨Z477,Z4354,(R (R (R Z7478 u52 52) u77 77) u116 116),Z477⟩,⟨Z1570,(R Z5052 u76 76),Z1570,Z1570⟩,⟨(R u48 Z2405 48),Z5671,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3463,Z7061,Z3463,Z3463⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4558,(R Z7561 u82 82),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1844 u52 52),Z5225,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2822,(R Z6397 u82 82),Z2822,Z2822⟩,⟨Z3701,(R Z7174 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4018,(R Z7303 u77 77),(R u1 Z44 1)⟩,⟨(R u96 Z1235 96),Z4803,(R (R (R Z7742 u52 52) u98 98) u116 116),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z5411,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3103 u116 116),(R Z6815 u83 83),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z321,Z4230,(R (R (R Z7401 u77 77) u82 82) u98 98),Z321⟩,⟨(R u32 Z1420 32),(R Z4965 u76 76),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),Z5525,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3319,(R (R (R Z6953 u52 52) u82 82) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),Z4418,(R (R Z7500 u82 82) u83 83),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u96 Z1603 96),Z5096,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2469 48),Z5738,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3522,(R (R Z7085 u82 82) u98 98),Z3522,Z3522⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4610,(R (R Z7593 u83 83) u98 98),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1922 u117 117),Z5270,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2876,(R Z6717 u82 82),Z2876,Z2876⟩,⟨Z3756,(R Z7198 u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z159,(R Z4068 u76 76),(R Z7323 u83 83),Z159⟩,⟨(R (R Z1280 u17 17) u57 57),Z4832,(R Z7761 u98 98),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2136,Z5439,Z2136,Z2136⟩,⟨Z3143,(R Z6847 u98 98),Z3143,Z3143⟩⟩,⟨⟨Z356,Z4274,(R (R Z7421 u77 77) u83 83),Z356⟩,⟨(R u21 Z1477 21),(R Z4990 u76 76),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2295,Z5599,Z2295,Z2295⟩,⟨Z3384,(R Z6991 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z631,Z4454,(R (R Z7527 u82 82) u98 98),Z631⟩,⟨(R u96 Z1650 96),Z5137,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2612 113),Z5833,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3572,(R Z7106 u83 83),Z3572,Z3572⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4678,(R Z7617 u83 83),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R (R Z1971 u98 98) u110 110),Z5330,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u50 Z2964 50),Z6741,(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3830,(R (R Z7217 u83 83) u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z4110 u76 76),(R Z7350 u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1330,(R Z4909 u76 76),(R (R Z7784 u52 52) u116 116),Z1330⟩,⟨(R Z2185 u110 110),Z5464,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3205 u110 110),(R Z6887 u82 82),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z405,Z4318,(R (R Z7450 u77 77) u98 98),Z405⟩,⟨(R u32 Z1530 32),(R Z5014 u76 76),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),Z5631,(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,⟨Z3436,Z7028,Z3436,Z3436⟩⟩,⟨⟨(R Z723 u110 110),Z4506,(R Z7544 u82 82),(R Z723 u110 110)⟩,⟨Z1770,Z5173,Z1770,Z1770⟩,⟨(R (R Z2781 u114 114) u117 117),Z6205,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3654,(R Z7136 u98 98),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z4735 u76 76),(R (R Z7695 u89 89) u98 98),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2006,Z5353,Z2006,Z2006⟩,⟨Z3009,(R Z6765 u82 82),Z3009,Z3009⟩,⟨Z3871,(R Z7248 u98 98),Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3986,Z7284,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z1203 32),Z4786,(R (R (R Z7722 u52 52) u89 89) u116 116),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5391,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3052,(R Z6798 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z289,Z4182,Z7381,Z289⟩,⟨Z1385,(R Z4944 u76 76),Z7828,Z1385⟩,⟨Z2225,Z5494,Z2225,Z2225⟩,⟨(R Z3260 u111 111),Z6930,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z4370,(R Z7487 u77 77),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨(R u32 Z1575 32),Z5078,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),Z5679,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3488,(R (R Z7068 u77 77) u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u50 Z898 50),Z4568,(R Z7565 u82 82),(R u50 Z898 50)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5241,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R Z2834 u117 117),(R Z6533 u98 98),(R Z2834 u117 117),(R Z2834 u117 117)⟩,⟨Z3707,Z7179,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4030,(R (R Z7309 u82 82) u89 89),(R u1 Z91 1)⟩,⟨(R u96 Z1242 96),Z4808,(R Z7747 u98 98),(R u96 Z1242 96)⟩,⟨Z2083,Z5422,Z2083,Z2083⟩,⟨Z3109,(R Z6831 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z334,Z4242,(R (R (R (R Z7405 u52 52) u77 77) u82 82) u116 116),Z334⟩,⟨(R u32 Z1430 32),(R Z4969 u76 76),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),Z5547,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3323,(R Z6957 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4428,(R (R Z7515 u82 82) u89 89),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),Z5116,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2512 113),Z5761,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3530,(R (R (R Z7089 u52 52) u82 82) u116 116),Z3530,Z3530⟩⟩,⟨⟨Z992,Z4626,(R Z7598 u83 83),Z992⟩,⟨Z1929,Z5301,Z1929,Z1929⟩,⟨(R Z2891 u116 116),Z6723,(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z3761,(R (R Z7204 u82 82) u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z186,(R Z4076 u76 76),(R Z7327 u83 83),Z186⟩,⟨Z1313,Z4842,(R Z7768 u98 98),Z1313⟩,⟨Z2146,Z5445,Z2146,Z2146⟩,⟨(R Z3156 u117 117),(R (R Z6857 u52 52) u116 116),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z379,Z4282,(R (R Z7436 u77 77) u89 89),Z379⟩,⟨Z1485,(R Z4994 u76 76),Z1485,Z1485⟩,⟨Z2308,Z5603,Z2308,Z2308⟩,⟨Z3393,(R (R (R Z6995 u52 52) u98 98) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z643,Z4470,(R Z7531 u82 82),Z643⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5147,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u50 Z2745 50),Z5848,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3614,(R Z7121 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1096 21),Z4694,(R (R (R Z7622 u52 52) u83 83) u116 116),(R u21 Z1096 21)⟩,⟨Z1977,Z5334,Z1977,Z1977⟩,⟨Z2984,Z6747,Z2984,Z2984⟩,⟨Z3854,(R Z7223 u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4128,(R Z7355 u98 98),(R u21 (R u1 Z213 1) 21)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z4915 u76 76),Z7792,(R (R Z1354 u82 82) u89 89)⟩,⟨Z2197,Z5468,Z2197,Z2197⟩,⟨(R Z3210 u110 110),(R (R Z6895 u52 52) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u1 Z415 1),Z4326,(R Z7454 u77 77),(R u1 Z415 1)⟩,⟨(R u32 Z1534 32),(R Z5019 u76 76),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),Z5638,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,(R Z7042 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z748,Z4518,(R Z7549 u82 82),Z748⟩,⟨Z1799,Z5181,Z1799,Z1799⟩,⟨Z2787,(R Z6243 u83 83),Z2787,Z2787⟩,⟨Z3663,Z7151,Z3663,Z3663⟩⟩,⟨⟨(R u21 Z1151 21),(R Z4739 u76 76),(R (R (R Z7699 u52 52) u89 89) u116 116),(R u21 Z1151 21)⟩,⟨Z2013,Z5362,Z2013,Z2013⟩,⟨Z3028,Z6770,Z3028,Z3028⟩,⟨Z3875,(R Z7252 u98 98),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3998,(R (R Z7294 u77 77) u83 83),(R u1 Z36 1)⟩,⟨(R u32 Z1212 32),Z4792,(R Z7728 u89 89),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z5397,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3078 u52 52),(R Z6802 u82 82),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z296 u66 66),Z4202,(R (R Z7386 u52 52) u116 116),(R Z296 u66 66)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z4952 u76 76),(R (R Z7839 u52 52) u116 116),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2235,Z5503,Z2235,Z2235⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6944 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4386,(R (R Z7492 u82 82) u83 83),(R (R Z511 u66 66) u76 76)⟩,⟨(R u32 Z1579 32),Z5082,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2457 48),Z5697,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3503,(R Z7073 u77 77),Z3503,Z3503⟩⟩,⟨⟨(R u50 Z903 50),Z4582,(R (R Z7581 u83 83) u89 89),(R u50 Z903 50)⟩,⟨Z1873,Z5249,Z1873,Z1873⟩,⟨(R Z2839 u117 117),(R (R (R Z6546 u52 52) u98 98) u116 116),(R Z2839 u117 117),(R Z2839 u117 117)⟩,⟨Z3716,Z7185,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4046,(R Z7313 u82 82),(R u1 Z101 1)⟩,⟨Z1250,Z4813,(R Z7753 u98 98),Z1250⟩,⟨(R (R Z2109 u33 33) u57 57),Z5431,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6837 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z346,Z4256,(R (R Z7409 u77 77) u82 82),Z346⟩,⟨(R u96 Z1444 96),(R Z4978 u76 76),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z5582,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3327,(R Z6966 u83 83),Z3327,Z3327⟩⟩,⟨⟨Z587,Z4436,(R (R Z7519 u82 82) u89 89),Z587⟩,⟨(R u32 Z1638 32),Z5120,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2519 113),Z5770,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3543,(R (R Z7096 u83 83) u89 89),Z3543,Z3543⟩⟩,⟨⟨(R Z1015 u52 52),Z4642,(R (R (R Z7606 u52 52) u83 83) u116 116),(R Z1015 u52 52)⟩,⟨Z1941,Z5317,Z1941,Z1941⟩,⟨(R u113 Z2927 113),Z6729,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3820,(R Z7208 u82 82),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R Z4084 u76 76),(R Z7331 u83 83),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨Z1317,Z4862,Z7775,Z1317⟩,⟨Z2159,Z5454,Z2159,Z2159⟩,⟨Z3180,(R (R Z6863 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z385,Z4292,(R (R Z7440 u77 77) u89 89),Z385⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5000 u76 76),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2314,Z5610,Z2314,Z2314⟩,⟨Z3399,Z7004,Z3399,Z3399⟩⟩,⟨⟨Z692,Z4482,(R Z7535 u82 82),Z692⟩,⟨Z1725,Z5153,Z1725,Z1725⟩,⟨Z2749,Z5997,Z2749,Z2749⟩,⟨Z3618,(R Z7125 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1103 21),Z4710,(R Z7630 u83 83),(R u21 Z1103 21)⟩,⟨Z1993,Z5342,Z1993,Z1993⟩,⟨(R Z2993 u114 114),(R Z6751 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3861,(R Z7239 u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4140,(R Z7361 u98 98),(R (R Z244 u77 77) u85 85)⟩,⟨(R Z1359 u82 82),(R Z4924 u76 76),(R (R Z7797 u52 52) u116 116),(R Z1359 u82 82)⟩,⟨Z2206,Z5473,Z2206,Z2206⟩,⟨Z3225,(R Z6903 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u1 Z423 1),Z4336,(R (R (R Z7462 u52 52) u77 77) u116 116),(R u1 Z423 1)⟩,⟨(R u96 Z1548 96),(R Z5028 u76 76),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),Z5654,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,Z7050,Z3451,Z3451⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z4534,(R (R (R Z7553 u52 52) u82 82) u116 116),(R (R Z772 u77 77) u111 111)⟩,⟨(R Z1814 u67 67),Z5199,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2807,(R (R Z6359 u82 82) u89 89),Z2807,Z2807⟩,⟨Z3670,(R (R Z7158 u52 52) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u21 Z1163 21),(R Z4744 u76 76),(R Z7704 u89 89),(R u21 Z1163 21)⟩,⟨Z2022,Z5375,Z2022,Z2022⟩,⟨Z3032,Z6776,Z3032,Z3032⟩,⟨Z3879,Z7258,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4010,(R Z7299 u77 77),(R u1 Z40 1)⟩,⟨(R u32 Z1219 32),Z4799,(R (R (R Z7735 u52 52) u98 98) u116 116),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z5403,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3094,(R (R Z6807 u83 83) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z308,Z4214,Z7395,Z308⟩,⟨Z1413,(R Z4957 u76 76),Z1413,Z1413⟩,⟨(R Z2240 u111 111),Z5514,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6949 u82 82) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z522,Z4402,(R (R Z7496 u82 82) u83 83),Z522⟩,⟨(R u96 Z1599 96),Z5091,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2461 48),Z5719,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3515,(R Z7080 u77 77),Z3515,Z3515⟩⟩,⟨⟨Z944,Z4596,(R (R Z7588 u83 83) u98 98),Z944⟩,⟨Z1899,Z5256,Z1899,Z1899⟩,⟨(R Z2865 u52 52),Z6641,(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3724,(R (R Z7191 u77 77) u89 89),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z141,(R Z4060 u76 76),(R Z7318 u82 82),Z141⟩,⟨(R Z1275 u17 17),Z4826,(R (R (R Z7757 u52 52) u98 98) u116 116),(R Z1275 u17 17)⟩,⟨(R Z2131 u73 73),Z5435,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3135,(R (R (R Z6842 u52 52) u98 98) u116 116),Z3135,Z3135⟩⟩,⟨⟨(R Z351 u67 67),Z4266,(R (R Z7415 u77 77) u83 83),(R Z351 u67 67)⟩,⟨(R u96 Z1457 96),(R Z4982 u76 76),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z5591,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,(R (R (R Z6986 u52 52) u89 89) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z621,Z4446,(R (R Z7523 u82 82) u98 98),Z621⟩,⟨(R u96 Z1644 96),Z5127,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z5784,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3560,(R Z7100 u83 83),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4662,(R Z7613 u83 83),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1953,Z5321,Z1953,Z1953⟩,⟨Z2946,(R Z6735 u83 83),Z2946,Z2946⟩,⟨Z3825,(R Z7212 u82 82),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4096 u76 76),(R Z7346 u89 89),(R u1 Z199 1)⟩,⟨Z1325,Z4899,Z7780,Z1325⟩,⟨Z2172,Z5458,Z2172,Z2172⟩,⟨Z3189,(R (R Z6871 u52 52) u116 116),Z3189,Z3189⟩⟩,⟨⟨Z395,Z4306,(R (R Z7446 u77 77) u98 98),Z395⟩,⟨(R u32 Z1520 32),(R Z5006 u76 76),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,Z5618,Z2319,Z2319⟩,⟨Z3430,(R (R Z7022 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z714,Z4494,(R Z7539 u82 82),Z714⟩,⟨(R u50 Z1731 50),Z5160,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z2774,(R Z6115 u82 82),Z2774,Z2774⟩,⟨Z3644,(R (R (R Z7131 u52 52) u98 98) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z1137,Z4726,(R (R (R (R Z7691 u52 52) u89 89) u98 98) u116 116),Z1137⟩,⟨Z1999,Z5346,Z1999,Z1999⟩,⟨(R Z2998 u114 114),Z6760,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3866,(R Z7244 u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z263,Z4150,Z7368,Z263⟩,⟨Z1371,(R Z4935 u76 76),(R (R Z7806 u52 52) u116 116),Z1371⟩,⟨Z2212,Z5480,Z2212,Z2212⟩,⟨Z3234,(R (R Z6911 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z471,Z4346,(R Z7473 u77 77),Z471⟩,⟨(R u96 Z1558 96),(R Z5038 u76 76),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z5663,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,(R Z7057 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4546,(R Z7557 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1819,Z5209,Z1819,Z1819⟩,⟨Z2818,(R (R (R Z6377 u52 52) u82 82) u116 116),Z2818,Z2818⟩,⟨Z3680,(R (R Z7162 u52 52) u116 116),Z3680,Z3680⟩⟩,⟨⟨Z1184,Z4752,(R Z7710 u89 89),Z1184⟩,⟨(R Z2028 u111 111),Z5380,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3037,(R (R Z6783 u77 77) u98 98),Z3037,Z3037⟩,⟨Z3883,(R (R Z7272 u52 52) u116 116),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3976 u76 76),(R (R Z7279 u52 52) u116 116),(R u1 Z8 1)⟩,⟨(R Z1198 u85 85),Z4774,(R (R (R Z7719 u52 52) u89 89) u116 116),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),Z5385,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3047,(R (R Z6795 u82 82) u89 89),Z3047,Z3047⟩⟩,⟨⟨Z277,Z4166,Z7376,Z277⟩,⟨Z1376,(R Z4940 u76 76),(R (R Z7820 u52 52) u116 116),Z1376⟩,⟨Z2219,Z5489,Z2219,Z2219⟩,⟨Z3252,(R Z6921 u89 89),Z3252,Z3252⟩⟩,⟨⟨Z478,Z4358,(R Z7482 u77 77),Z478⟩,⟨Z1572,Z5058,Z1572,Z1572⟩,⟨(R u48 Z2406 48),Z5672,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3464,Z7064,Z3464,Z3464⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4562,(R Z7562 u82 82),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1851,Z5228,Z1851,Z1851⟩,⟨Z2823,(R (R (R Z6425 u52 52) u83 83) u116 116),Z2823,Z2823⟩,⟨Z3703,(R Z7175 u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4022,(R Z7305 u77 77),(R u1 Z45 1)⟩,⟨(R u96 Z1236 96),Z4804,(R Z7744 u98 98),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z5413,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3104 u116 116),(R Z6816 u83 83),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z323,Z4234,(R (R Z7402 u77 77) u82 82),Z323⟩,⟨(R u32 Z1424 32),(R Z4966 u76 76),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),Z5542,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3320,(R Z6954 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z4422,(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u96 Z1604 96),Z5100,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),Z5742,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3524,(R Z7086 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z989,Z4614,(R (R Z7594 u83 83) u98 98),Z989⟩,⟨(R Z1923 u117 117),Z5271,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2882,(R Z6718 u83 83),Z2882,Z2882⟩,⟨Z3758,(R Z7199 u77 77),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z160,(R Z4070 u76 76),(R Z7324 u83 83),Z160⟩,⟨Z1307,Z4837,(R Z7763 u98 98),Z1307⟩,⟨Z2141,Z5440,Z2141,Z2141⟩,⟨Z3147,(R (R Z6850 u52 52) u116 116),Z3147,Z3147⟩⟩,⟨⟨Z375,Z4276,(R (R Z7422 u77 77) u83 83),Z375⟩,⟨(R u21 Z1480 21),(R Z4991 u76 76),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2301,Z5600,Z2301,Z2301⟩,⟨Z3385,(R Z6992 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z634,Z4458,(R (R Z7528 u82 82) u98 98),Z634⟩,⟨(R u96 Z1652 96),Z5138,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2613 113),Z5839,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3575,(R (R Z7118 u89 89) u98 98),Z3575,Z3575⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4682,(R (R (R Z7619 u52 52) u83 83) u116 116),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R (R Z1972 u98 98) u110 110),Z5331,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2965,(R (R Z6742 u52 52) u116 116),Z2965,Z2965⟩,⟨Z3831,(R Z7219 u83 83),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4114 u76 76),(R Z7351 u89 89),(R u1 Z207 1)⟩,⟨Z1333,(R Z4911 u76 76),(R (R Z7785 u52 52) u116 116),Z1333⟩,⟨(R (R Z2187 u98 98) u110 110),Z5465,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3206,(R Z6888 u83 83),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z408 1),Z4320,(R (R Z7451 u77 77) u98 98),(R u1 Z408 1)⟩,⟨(R u32 Z1531 32),(R Z5015 u76 76),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),Z5632,(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,⟨Z3437,Z7029,Z3437,Z3437⟩⟩,⟨⟨Z724,Z4510,(R Z7545 u82 82),Z724⟩,⟨(R (R Z1788 u33 33) u51 51),Z5174,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6209 u52 52) u116 116),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3656,Z7145,Z3656,Z3656⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z4736 u76 76),(R (R Z7696 u89 89) u98 98),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2007,Z5354,Z2007,Z2007⟩,⟨Z3018,(R Z6766 u83 83),Z3018,Z3018⟩,⟨Z3872,(R Z7249 u98 98),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3988,Z7287,(R u65 Z29 65)⟩,⟨(R u32 Z1206 32),Z4789,(R Z7724 u89 89),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5393,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3073 u52 52),(R Z6799 u82 82),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z293,Z4190,Z7382,Z293⟩,⟨Z1396,(R Z4945 u76 76),(R (R Z7833 u52 52) u116 116),Z1396⟩,⟨Z2229,Z5498,Z2229,Z2229⟩,⟨(R Z3261 u111 111),(R (R Z6932 u77 77) u82 82),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),Z4374,(R Z7488 u77 77),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨(R u32 Z1576 32),Z5079,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),Z5687,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3495,(R (R Z7069 u77 77) u83 83),Z3495,Z3495⟩⟩,⟨⟨(R u50 Z899 50),Z4570,(R Z7566 u82 82),(R u50 Z899 50)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5242,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2835 u117 117),(R Z6541 u98 98),(R Z2835 u117 117),(R Z2835 u117 117)⟩,⟨Z3708,Z7181,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R (R Z7310 u82 82) u98 98),(R u1 Z92 1)⟩,⟨(R u96 Z1244 96),Z4809,(R (R (R Z7748 u52 52) u98 98) u116 116),(R u96 Z1244 96)⟩,⟨Z2084,Z5423,Z2084,Z2084⟩,⟨Z3115,(R (R (R Z6833 u52 52) u89 89) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z335,Z4246,(R (R Z7406 u77 77) u82 82),Z335⟩,⟨(R u32 Z1431 32),(R Z4970 u76 76),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z5550,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3324,(R Z6958 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z567,Z4430,(R (R (R (R Z7516 u52 52) u82 82) u89 89) u116 116),Z567⟩,⟨(R u96 Z1608 96),Z5117,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2513 113),Z5764,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R Z7091 u82 82),Z3531,Z3531⟩⟩,⟨⟨Z1001,Z4630,(R (R (R Z7599 u52 52) u83 83) u116 116),Z1001⟩,⟨Z1930,Z5313,Z1930,Z1930⟩,⟨(R Z2892 u116 116),(R (R Z6725 u52 52) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3762,(R (R Z7205 u82 82) u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),(R Z4078 u76 76),(R Z7328 u83 83),(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨Z1314,Z4859,Z7769,Z1314⟩,⟨Z2153,Z5447,Z2153,Z2153⟩,⟨(R Z3157 u117 117),Z6858,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z380,Z4286,(R (R Z7437 u77 77) u89 89),Z380⟩,⟨(R u21 Z1486 21),(R Z4995 u76 76),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2311,Z5607,Z2311,Z2311⟩,⟨Z3394,(R Z6999 u98 98),Z3394,Z3394⟩⟩,⟨⟨Z644,Z4474,(R Z7532 u82 82),Z644⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5149,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u50 Z2746 50),Z5858,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3615,(R (R (R Z7122 u52 52) u89 89) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u21 Z1100 21),Z4698,(R Z7625 u83 83),(R u21 Z1100 21)⟩,⟨Z1989,Z5335,Z1989,Z1989⟩,⟨Z2985,Z6748,Z2985,Z2985⟩,⟨Z3858,(R Z7224 u83 83),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4130,(R (R (R Z7356 u52 52) u98 98) u116 116),(R u65 Z221 65)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z4920 u76 76),Z7793,(R (R Z1355 u82 82) u89 89)⟩,⟨Z2203,Z5469,Z2203,Z2203⟩,⟨Z3211,Z6896,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z417 1),Z4330,(R (R (R Z7455 u52 52) u77 77) u116 116),(R u1 Z417 1)⟩,⟨(R u32 Z1535 32),(R Z5020 u76 76),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),Z5642,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R Z7043 u98 98),Z3446,Z3446⟩⟩,⟨⟨Z749,Z4522,(R Z7550 u82 82),Z749⟩,⟨Z1808,Z5188,Z1808,Z1808⟩,⟨Z2795,(R Z6255 u98 98),Z2795,Z2795⟩,⟨Z3665,(R (R Z7152 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u21 Z1159 21),(R Z4741 u76 76),(R Z7701 u89 89),(R u21 Z1159 21)⟩,⟨Z2015,Z5363,Z2015,Z2015⟩,⟨Z3029,Z6771,Z3029,Z3029⟩,⟨Z3876,(R Z7253 u98 98),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4002,(R (R Z7296 u77 77) u89 89),(R u1 Z37 1)⟩,⟨(R u32 Z1215 32),Z4793,(R Z7732 u89 89),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z5398,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3081,(R Z6803 u82 82),Z3081,Z3081⟩⟩,⟨⟨(R Z298 u66 66),Z4206,Z7390,(R Z298 u66 66)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z4953 u76 76),(R (R Z7840 u52 52) u116 116),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z2236 u111 111),Z5511,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6945 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z512,Z4390,(R (R Z7493 u82 82) u83 83),Z512⟩,⟨(R u32 Z1580 32),Z5086,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2458 48),Z5701,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3505,(R Z7074 u77 77),Z3505,Z3505⟩⟩,⟨⟨(R Z904 u17 17),Z4586,(R (R (R (R Z7582 u52 52) u83 83) u89 89) u116 116),(R Z904 u17 17)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5250,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2840,(R (R (R Z6548 u52 52) u98 98) u116 116),Z2840,Z2840⟩,⟨Z3718,Z7186,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4050 u76 76),(R (R (R Z7314 u52 52) u82 82) u116 116),(R u1 Z102 1)⟩,⟨Z1255,Z4816,(R (R (R Z7754 u52 52) u98 98) u116 116),Z1255⟩,⟨Z2110,Z5432,Z2110,Z2110⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6838 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4258,(R (R Z7410 u77 77) u82 82),(R Z347 u67 67)⟩,⟨(R u96 Z1446 96),(R Z4979 u76 76),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),Z5587,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,(R Z6967 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z588,Z4438,(R (R Z7520 u82 82) u89 89),Z588⟩,⟨(R u32 Z1640 32),Z5121,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2520 113),Z5772,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3555,(R (R Z7097 u83 83) u98 98),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4646,(R Z7608 u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1943,Z5318,Z1943,Z1943⟩,⟨(R u113 Z2930 113),Z6732,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3821,(R (R (R Z7209 u52 52) u82 82) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z4086 u76 76),(R (R Z7343 u89 89) u98 98),(R (R Z193 u66 66) u76 76)⟩,⟨Z1321,Z4864,(R (R Z7776 u52 52) u116 116),Z1321⟩,⟨Z2162,Z5455,Z2162,Z2162⟩,⟨Z3181,Z6865,Z3181,Z3181⟩⟩,⟨⟨Z386,Z4294,(R (R Z7441 u77 77) u89 89),Z386⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5001 u76 76),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2315,Z5611,Z2315,Z2315⟩,⟨Z3412,Z7005,Z3412,Z3412⟩⟩,⟨⟨Z694,Z4486,(R Z7536 u82 82),Z694⟩,⟨(R u50 Z1726 50),Z5155,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2750,(R (R Z6005 u52 52) u116 116),Z2750,Z2750⟩,⟨Z3619,(R Z7128 u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1105 21),Z4714,(R (R Z7688 u89 89) u98 98),(R u21 Z1105 21)⟩,⟨Z1995,Z5343,Z1995,Z1995⟩,⟨(R Z2994 u114 114),(R Z6753 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3862,(R Z7241 u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z247,Z4142,Z7362,Z247⟩,⟨Z1360,(R Z4927 u76 76),(R (R Z7803 u52 52) u116 116),Z1360⟩,⟨Z2209,Z5474,Z2209,Z2209⟩,⟨Z3226,(R Z6906 u89 89),Z3226,Z3226⟩⟩,⟨⟨(R u1 Z424 1),Z4338,(R Z7467 u77 77),(R u1 Z424 1)⟩,⟨(R u96 Z1549 96),(R Z5029 u76 76),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),Z5656,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,(R Z7053 u77 77),Z3452,Z3452⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z4536,(R (R (R Z7554 u52 52) u82 82) u116 116),(R (R Z773 u77 77) u111 111)⟩,⟨(R Z1815 u67 67),Z5201,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6361 u82 82) u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3672,(R (R Z7159 u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u21 Z1164 21),(R Z4745 u76 76),(R (R (R Z7706 u52 52) u89 89) u116 116),(R u21 Z1164 21)⟩,⟨(R Z2024 u111 111),Z5376,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3033,Z6777,Z3033,Z3033⟩,⟨Z3880,(R (R Z7259 u52 52) u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4012,(R Z7300 u77 77),(R u1 Z41 1)⟩,⟨(R u32 Z1221 32),Z4800,(R Z7739 u98 98),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z5404,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3099 u116 116),(R (R Z6808 u83 83) u98 98),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z309,Z4218,Z7397,Z309⟩,⟨(R u32 Z1414 32),(R Z4958 u76 76),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2241 u111 111),Z5515,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6950 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z531,Z4406,(R (R Z7497 u82 82) u83 83),Z531⟩,⟨(R u96 Z1600 96),Z5092,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2462 48),Z5724,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3517,(R Z7081 u77 77),Z3517,Z3517⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4598,(R (R Z7589 u83 83) u98 98),(R (R Z958 u17 17) u51 51)⟩,⟨Z1912,Z5265,Z1912,Z1912⟩,⟨(R Z2866 u52 52),(R (R Z6665 u52 52) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3733,(R (R Z7192 u77 77) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z154,(R Z4062 u76 76),(R Z7319 u82 82),Z154⟩,⟨(R (R Z1276 u17 17) u57 57),Z4828,(R (R (R Z7758 u52 52) u98 98) u116 116),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2133 u73 73),Z5436,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3137,(R Z6843 u98 98),Z3137,Z3137⟩⟩,⟨⟨(R Z352 u67 67),Z4268,(R (R Z7416 u77 77) u83 83),(R Z352 u67 67)⟩,⟨(R Z1463 u76 76),(R Z4983 u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u112 Z2280 112),Z5592,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,(R Z6987 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z622,Z4448,(R (R Z7524 u82 82) u98 98),Z622⟩,⟨(R u96 Z1645 96),Z5128,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z5797,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3561,(R (R (R Z7101 u52 52) u83 83) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4666,(R Z7614 u83 83),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1954,Z5326,Z1954,Z1954⟩,⟨Z2958,(R Z6737 u89 89),Z2958,Z2958⟩,⟨Z3826,(R Z7213 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z4098 u76 76),(R (R (R Z7347 u52 52) u89 89) u116 116),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1327,(R Z4904 u76 76),Z7781,Z1327⟩,⟨Z2178,Z5459,Z2178,Z2178⟩,⟨Z3191,(R (R Z6872 u52 52) u116 116),Z3191,Z3191⟩⟩,⟨⟨Z401,Z4310,(R (R (R (R Z7447 u52 52) u77 77) u98 98) u116 116),Z401⟩,⟨(R u32 Z1521 32),(R Z5011 u76 76),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,Z5619,Z2338,Z2338⟩,⟨Z3432,(R (R Z7023 u52 52) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4496,(R (R (R Z7540 u52 52) u82 82) u116 116),(R (R Z719 u77 77) u110 110)⟩,⟨(R u50 Z1732 50),Z5164,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2775,Z6153,Z2775,Z2775⟩,⟨Z3645,(R Z7133 u98 98),Z3645,Z3645⟩⟩,⟨⟨Z1141,Z4730,(R (R Z7692 u89 89) u98 98),Z1141⟩,⟨Z2001,Z5347,Z2001,Z2001⟩,⟨Z2999,Z6761,Z2999,Z2999⟩,⟨Z3868,(R Z7245 u89 89),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z266,Z4154,Z7370,Z266⟩,⟨Z1372,(R Z4936 u76 76),Z7809,Z1372⟩,⟨Z2213,Z5481,Z2213,Z2213⟩,⟨Z3235,Z6912,Z3235,Z3235⟩⟩,⟨⟨Z472,Z4348,(R (R (R Z7474 u52 52) u77 77) u116 116),Z472⟩,⟨(R u96 Z1559 96),(R Z5040 u76 76),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),Z5665,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,(R Z7058 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4550,(R Z7558 u82 82),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,Z5211,Z1822,Z1822⟩,⟨Z2819,(R (R (R Z6378 u52 52) u82 82) u116 116),Z2819,Z2819⟩,⟨Z3684,Z7163,Z3684,Z3684⟩⟩,⟨⟨Z1194,Z4755,(R (R (R Z7712 u52 52) u89 89) u116 116),Z1194⟩,⟨(R Z2029 u111 111),Z5381,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3038,(R Z6784 u77 77),Z3038,Z3038⟩,⟨Z3884,Z7273,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38912 ok38912)
