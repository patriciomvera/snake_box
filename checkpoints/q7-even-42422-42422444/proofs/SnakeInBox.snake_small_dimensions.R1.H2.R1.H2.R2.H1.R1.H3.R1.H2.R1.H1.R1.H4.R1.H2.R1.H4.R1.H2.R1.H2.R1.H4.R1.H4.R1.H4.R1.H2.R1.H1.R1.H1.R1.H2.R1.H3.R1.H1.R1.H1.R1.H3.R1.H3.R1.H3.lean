import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s34963 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195245) (lf 9224263839749136498724) (lf 90117)) (node (lf 1035927981128999046) (lf 8855337958876459368472) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13826097355) (lf 7896107282434980642868) (lf 13826097355) (lf 13826097355)) (node (lf 16846332147) (lf 1319020) (lf 16846332147) (lf 16846332147))) (node (node (lf 112711552966797) (lf 1080949679992365084) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 8043618171436002656284) (lf 7583703057) (lf 7583703057)) (node (lf 1531287651155116117) (lf 9150666036628746534988) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 2056315) (lf 84671522357256) (lf 2056315) (lf 2056315))) (node (node (lf 14295670941) (lf 1144046255204073507) (lf 14295670941) (lf 14295670941)) (node (lf 16845856923) (lf 9150485867354883948574) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 1157562552315494408) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 111060070252556) (lf 3416479) (lf 3416479))) (node (node (lf 14832345229) (lf 7600770210677578252312) (lf 14832345229) (lf 14832345229)) (node (lf 1450145) (lf 9371873823335123632168) (lf 1450145) (lf 1450145)) (node (lf 16443580645) (lf 135250735710230) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 1107970178647539734) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3277173) (lf 135253218738246) (lf 1122313)) (node (lf 101716168335497) (lf 9150548914451132366872) (lf 101716168335497) (lf 101716168335497)) (node (lf 990906280989769868) (lf 7896134305132256542774) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104664461525) (lf 1157560357452955718) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961448981879765196810) (lf 963862685005709347) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11363716799950966136868) (lf 9372026939125384740892) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1108007568621101254) (lf 9298239993616737894484) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052310303523002) (lf 9127690248) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 48929945346057) (lf 9371648630159615164432) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091067) (lf 9372026940224896368670) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 1157552656979132428) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 738668406630432782) (lf 3375377) (lf 3375377))) (node (node (lf 122608365592731) (lf 7822176175558769311768) (lf 122608365592731) (lf 122608365592731)) (node (lf 1468220762757857351) (lf 8043618180232095678508) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129453998121) (lf 1157552657918656538) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260743) (lf 16375513110) (lf 3260743) (lf 3260743)))) (node (node (node (lf 92919001391241) (lf 3309947) (lf 9002920943954426413126) (lf 92919001391241)) (node (lf 1523884) (lf 7895918118056491204636) (lf 1523884) (lf 1523884)) (node (lf 936862535504150670) (lf 7896107285733515526202) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1684415537855774774) (lf 137449758998636) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 927837190414786694) (lf 1116991671687872547) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1107989974287311014) (lf 8043555122140730982430) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384969) (lf 9372081016405773746266) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 5682236762817187397644) (lf 2089087) (lf 2089087))) (node (node (lf 10404224882845128286218) (lf 9150404794865009737744) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341871) (lf 8043591156435308150824) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 17248141326) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 90169483231246) (lf 3522841) (lf 3522841))) (node (node (lf 303139) (lf 7527055291976643887128) (lf 303139) (lf 303139)) (node (lf 1035945575462789254) (lf 7600878309163263246382) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052579048063176) (lf 1157552658589745188) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293521) (lf 9224110711864247484442) (lf 3293521) (lf 3293521)))) (node (node (node (lf 15944059559947) (lf 819734300642795536) (lf 15944059559947) (lf 15944059559947)) (node (lf 3154436111) (lf 9150341751067296202780) (lf 3154436111) (lf 3154436111)) (node (lf 14027448521) (lf 9150512912042392404040) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 6051171642093026263048) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059465) (lf 963883575726948387) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639129) (lf 9371765731446508404766) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357895706) (lf 725164211529007112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056881) (lf 84671790792716) (lf 1056881) (lf 1056881))) (node (node (lf 981886983952629915) (lf 6420169582758764707864) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499769) (lf 8043618178033072422952) (lf 499769) (lf 499769)) (node (lf 1826977) (lf 141297579147286) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 9002902898769591320590) (lf 3162407) (lf 3162407))) (node (node (lf 10846928735012546469922) (lf 7600878297068635340824) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 119310502125705) (lf 9150512897748741242926) (lf 119310502125705) (lf 119310502125705)) (node (lf 7583948847) (lf 91270270517286) (lf 7583948847) (lf 7583948847)) (node (lf 3473761) (lf 1125984577426128922) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 111061815083046) (lf 1204359)) (node (lf 57727112241189) (lf 7600977376260437671960) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 9372026952319524274228) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867093) (lf 17248977012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112161730035853) (lf 819741997224189982) (lf 112161730035853) (lf 112161730035853)) (node (lf 16174686383) (lf 9371783744745506291740) (lf 16174686383) (lf 16174686383)) (node (lf 2007253) (lf 9372081008709192351820) (lf 2007253) (lf 2007253)) (node (lf 69827243499579) (lf 90169080578056) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 116560313417874) (lf 6715299469142098378768) (lf 116560313417874) (lf 116560313417874)) (node (lf 4094124077) (lf 9371864810638310735902) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 725164211797442572) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 135249326424076) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870935) (lf 8855148807692109463576) (lf 34636696870935) (lf 34636696870935)) (node (lf 14295867593) (lf 8855401018067335692328) (lf 14295867593) (lf 14295867593)) (node (lf 16443547813) (lf 738678859909857306) (lf 16443547813) (lf 16443547813)) (node (lf 3522875) (lf 909817289648668694) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852209157) (lf 3277175) (lf 134153975529546) (lf 40133852209157)) (node (lf 128104984289445) (lf 9150666008041444212760) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302214671) (lf 9371900852629469298742) (lf 5302214671) (lf 5302214671)) (node (lf 9298276040563618513076) (lf 1157559258209747018) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 87420906365063) (lf 1080958476085461027) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443154597) (lf 6641584558137745408030) (lf 16443154597) (lf 16443154597)) (node (lf 135254830145734) (lf 9298140915524447191126) (lf 135254830145734) (lf 135254830145734)) (node (lf 68727732019261) (lf 7453376393276635529224) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12416393353) (lf 7526983229984559317008) (lf 12416393353) (lf 12416393353)) (node (lf 12684992669) (lf 6641611585233067819048) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 1157559254048997388) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 78072573509646) (lf 3490065) (lf 3490065))) (node (node (lf 999903581619609754) (lf 9150341748868272947224) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 118211393167559) (lf 9150485875051465343020) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621357445551554600) (lf 1157559254988521498) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457353) (lf 1126008766681628694) (lf 3457353) (lf 3457353)))) (node (node (node (lf 756688309946753158) (lf 3441021) (lf 1044946171472969802) (lf 756688309946753158)) (node (lf 11068316686594672459788) (lf 9297870667660967264284) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1712209) (lf 8043708259921224646714) (lf 1712209) (lf 1712209)) (node (lf 140204444672183) (lf 1126035157578367094) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9346855575561) (lf 1116992771199516707) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252682399910) (lf 7379481342685233922078) (lf 135252682399910) (lf 135252682399910)) (node (lf 16711885013) (lf 9372081032898448162936) (lf 16711885013) (lf 16711885013)) (node (lf 8523800671) (lf 7453124193896525578252) (lf 8523800671) (lf 8523800671))) (node (node (lf 87421711769747) (lf 9150485859658302554128) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325087) (lf 7379517376979811090472) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 1157536164438687758) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 91268994875406) (lf 3293467) (lf 3293467))) (node (node (lf 10773096719422698307588) (lf 8043564126041450856472) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745223) (lf 8043618181331607306286) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150666052579047833768) (lf 1157560355171254308) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277139) (lf 9076545766473557393434) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42332338626565) (lf 1080943082922598416) (lf 42332338626565) (lf 42332338626565)) (node (lf 11745419407) (lf 9371720694350722990108) (lf 11745419407) (lf 11745419407)) (node (lf 16174948557) (lf 9371909869724328706120) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445145505848) (lf 8559928836122088685576) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850312) (lf 1135020364117164067) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 7822257243650597011486) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356811) (lf 10805641224) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 90169349013516) (lf 2105585) (lf 2105585))) (node (node (lf 33537051025421) (lf 7600761203478323494936) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564861) (lf 7896107275837910876200) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 141298384551958) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 9002920913168100835342) (lf 3309863) (lf 3309863))) (node (node (lf 100617059377319) (lf 8855256894083166552088) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638143177) (lf 9371909855430677545006) (lf 15638143177) (lf 15638143177)) (node (lf 201218144714798) (lf 1107976778603741222) (lf 201218144714798) (lf 201218144714798)) (node (lf 3162467) (lf 8560036937906308562980) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 2483134469) (lf 3260783) (lf 135251071254566) (lf 2483134469)) (node (lf 89462576903014139050622984) (lf 8043708241229526974488) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12249124504285802504204) (lf 9371783759039157452854) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1675407239156768852) (lf 909835987185123398) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 43431850270731) (lf 981871586225446942) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879653521) (lf 9371846795140289593372) (lf 11879653521) (lf 11879653521)) (node (lf 7986667591) (lf 9371909873022863589454) (lf 7986667591) (lf 7986667591)) (node (lf 140204713140443) (lf 9002749773083725561864) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 47832447000599) (lf 8855121781696298680336) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 9371900839435329765406) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 1157515273583230988) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 891789699281633292) (lf 3195149) (lf 3195149))) (node (node (lf 52231030431771) (lf 6346436649659320827928) (lf 52231030431771) (lf 52231030431771)) (node (lf 125358554317000) (lf 9150666016837537234984) (lf 125358554317000) (lf 125358554317000)) (node (lf 15638257831) (lf 1157516374034399258) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 909818389160312854) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 134155988795496) (lf 40134926082057)) (node (lf 128105521160329) (lf 6198817663272125448220) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858300559) (lf 9371909859828724056118) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040562678857908) (lf 1157559260223012968) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 113810124972175) (lf 963865983540641827) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307581975) (lf 7527028273677414498334) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 9372026971011221946454) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 8560199052099731406856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 8855148803294062952464) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 7895990182247599030312) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 141296773808142) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 6051225688587089690638) (lf 3277079) (lf 3277079))) (node (node (lf 270367) (lf 7379472332187444281368) (lf 270367) (lf 270367)) (node (lf 118210990497927) (lf 7896134299634698403884) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 747687708901818404) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244363) (lf 1108013059601661974) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900812294652559497) (lf 3359103) (lf 1126027458379612264) (lf 900812294652559497)) (node (lf 11879686285) (lf 6641584557038233780252) (lf 11879686285) (lf 11879686285)) (node (lf 5436448841) (lf 9371909862027747311674) (lf 5436448841) (lf 5436448841)) (node (lf 140204310323383) (lf 6051162634893771505672) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 82209907356971112272592904) (lf 963872580610506787) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639543) (lf 8043591150937750011934) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 141303753916449) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118619838) (lf 9224011624975863758860) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 120407060603027) (lf 9371909838938003128336) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 8043600163634562908200) (lf 17114325175) (lf 17114325175)) (node (lf 1056861) (lf 141296774512654) (lf 1056861) (lf 1056861)) (node (lf 3473693) (lf 127552879132686) (lf 3473693) (lf 3473693))) (node (node (lf 125906229469349) (lf 9371729699350954491928) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877768) (lf 7600959373956556062766) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722466349) (lf 11141390374) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424597) (lf 10335649818) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42333143932933) (lf 783709901133471768) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719405) (lf 7379517370382741323804) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 9372062992111659581512) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554745) (lf 747672307484508168) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12147957907) (lf 1117010363385823267) (lf 12147957907) (lf 12147957907)) (node (lf 1531963) (lf 9150422816960100646942) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051466) (lf 1157536164036034568) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227907) (lf 9002749775282748817420) (lf 3227907) (lf 3227907))) (node (node (lf 10478164998020239958042) (lf 6198817661073102192664) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105535) (lf 9298059825442386935848) (lf 2105535) (lf 2105535)) (node (lf 2105553) (lf 141300532297750) (lf 2105553) (lf 2105553)) (node (lf 3506473) (lf 1098956382189486094) (lf 3506473) (lf 3506473))) (node (node (lf 127005875314855) (lf 7379535382582227583000) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 9372026949020989390894) (lf 1663051) (lf 1663051)) (node (lf 62129722499121) (lf 13288874054) (lf 62129722499121) (lf 62129722499121)) (node (lf 3309923) (lf 108862657576996) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 11208351879) (lf 3441009) (lf 111063962566726) (lf 11208351879)) (node (lf 101716168335525) (lf 9371873814539030609944) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980237) (lf 8855337975369133785142) (lf 13758980237) (lf 13758980237)) (node (lf 139104664576213) (lf 108862456561734) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 25840603750411) (lf 1144001175226703902) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325524299813) (lf 8855419025868775440412) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426780905495) (lf 9372062995410194464846) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663513306) (lf 747672312182259720) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1252047979033067543) (lf 5829873768000938803216) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107741) (lf 9150566932148176764958) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 9396297740) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 1044912086612508684) (lf 3162383) (lf 3162383))) (node (node (lf 86441664369572614550798358) (lf 6862945483724127797272) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15302557900) (lf 9372080988917983051816) (lf 15302557900) (lf 15302557900)) (node (lf 1108013067185733798) (lf 17248239642) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3547567) (lf 13288128534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 16778215532) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 6862900449926877265948) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122609439694991) (lf 9372026953419035902006) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440148023) (lf 134151224066156) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113811198697607) (lf 1135002771930857507) (lf 113811198697607) (lf 113811198697607)) (node (lf 11437512781245968597014) (lf 8043537107742221467678) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8120901705) (lf 9150666044325327929434) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606975676) (lf 9003056017858387312648) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 50029725442059) (lf 6715398548333900709904) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228309039) (lf 7379508369780556333096) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 747686058359308302) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 8559982882616152113166) (lf 3408153) (lf 3408153))) (node (node (lf 1319071) (lf 6641611576436974796824) (lf 1319071) (lf 1319071)) (node (lf 127007486173319) (lf 9371927868729675431980) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803273) (lf 17248321572) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391821) (lf 90170288537626) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 846773498580074636) (lf 7600815248872875294748) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416017) (lf 9371927876426256826426) (lf 5436416017) (lf 5436416017)) (node (lf 9372063017957968232630) (lf 7453115184498247565320) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 79724190736521) (lf 1144024264971190307) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 7896026205547059920926) (lf 8120639529) (lf 8120639529)) (node (lf 8255135819) (lf 725157614459142152) (lf 8255135819) (lf 8255135819)) (node (lf 2105473) (lf 76973061881868) (lf 2105473) (lf 2105473))) (node (node (lf 120409073901723) (lf 9298275985030361579536) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371806279240076607646) (lf 7379535391378320605224) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827037) (lf 1157560353694859278) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 137448483930126) (lf 3178789) (lf 3178789))) (node (node (lf 125356406538405) (lf 7896017195049270280216) (lf 125356406538405) (lf 125356406538405)) (node (lf 15638012103) (lf 8855337970971087274030) (lf 15638012103) (lf 15638012103)) (node (lf 1639371844329504812) (lf 909818394999078950) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3318163) (lf 8560181047596826542106) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017453136196747268) (lf 711654505380560924) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288702993) (lf 9371765730346996776988) (lf 3288702993) (lf 3288702993)) (node (lf 22683533398) (lf 9371909871923351961676) (lf 22683533398) (lf 22683533398)) (node (lf 9445854497302812360888) (lf 1107960283042856968) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14295670931) (lf 1135026961187029027) (lf 14295670931) (lf 14295670931)) (node (lf 12685107355) (lf 7600959365160463040542) (lf 12685107355) (lf 12685107355)) (node (lf 1126020867820175514) (lf 1157559253780561928) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293443) (lf 8560036924712169029644) (lf 3293443) (lf 3293443))) (node (node (lf 12684861595) (lf 6715326495137909162008) (lf 12684861595) (lf 12684861595)) (node (lf 2105533) (lf 7822347321140702724136) (lf 2105533) (lf 2105533)) (node (lf 1892581) (lf 10805411862) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 10334978070) (lf 3457325) (lf 3457325))) (node (node (lf 127005338427527) (lf 7600959361861928157208) (lf 127005338427527) (lf 127005338427527)) (node (lf 1486230763086635018) (lf 7379517383576880857140) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 140753663295664) (lf 13557047370) (lf 140753663295664) (lf 140753663295664)) (node (lf 3228009) (lf 134151425392676) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 8560199067492894195748) (lf 286725)) (node (lf 1035927981531652230) (lf 9150485864056349065240) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14631403723) (lf 8043681235024925491252) (lf 14631403723) (lf 14631403723)) (node (lf 16846348531) (lf 2105452) (lf 16846348531) (lf 16846348531))) (node (node (lf 94568470151309) (lf 1144000075715076124) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702701) (lf 8855274910680699322396) (lf 11879702701) (lf 11879702701)) (node (lf 16443449557) (lf 9298239989218691383372) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979483) (lf 7305604282303086018568) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 98966516727954) (lf 1144050653250650147) (lf 98966516727954) (lf 98966516727954)) (node (lf 1126004373065261210) (lf 9298059819944828796958) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 725157614727577612) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 127552744914956) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615939724) (lf 7822131139562495524888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 7896161319033439420456) (lf 2105521) (lf 2105521)) (node (lf 1908965) (lf 141303753916438) (lf 1908965) (lf 1908965)) (node (lf 3424567) (lf 1125984577425457174) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3309941) (lf 137452242026566) (lf 13745036271621)) (node (lf 128105521160359) (lf 9371909843336049639448) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 8855364996966898057270) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 1126008769299300422) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961593097067841052682) (lf 1116985074618007587) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416622757) (lf 9372080982320913285148) (lf 12416622757) (lf 12416622757)) (node (lf 122060287959238) (lf 9372026969911710318676) (lf 122060287959238) (lf 122060287959238)) (node (lf 2072701) (lf 134149546344456) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028833030774806) (lf 6715326490739862650896) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685058221) (lf 9372080983420424912926) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 88520082161676) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 9529638926) (lf 3408145) (lf 3408145))) (node (node (lf 122608365592719) (lf 7895963151853741735960) (lf 122608365592719) (lf 122608365592719)) (node (lf 179225630408775) (lf 9371783753541599313964) (lf 179225630408775) (lf 179225630408775)) (node (lf 66527500509225) (lf 88521021685786) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293511) (lf 16509747222) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 9076707920249398837318) (lf 110511187435657)) (node (lf 1523886) (lf 8043492070646436053020) (lf 1523886) (lf 1523886)) (node (lf 999913480378728590) (lf 8043681238323460374586) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140204444672243) (lf 141304022384748) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 927837191354318991) (lf 927841584031383587) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135252682408119) (lf 9371720695450234617886) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885015) (lf 9298276037806919712880) (lf 16711885015) (lf 16711885015)) (node (lf 8523833463) (lf 6051171644292049518604) (lf 8523833463) (lf 8523833463))) (node (node (lf 10404368998033204142090) (lf 9371765723749927010320) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341855) (lf 8855247895680004816936) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 891801246435426318) (lf 14967038111) (lf 14967038111)) (node (lf 3195163) (lf 738668411462385678) (lf 3195163) (lf 3195163))) (node (node (lf 319523) (lf 7600842268271616311320) (lf 319523) (lf 319523)) (node (lf 1035945575865442438) (lf 7896026214343152943150) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9150666052579048063144) (lf 1098968479837356068) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162451) (lf 91269800181786) (lf 3162451) (lf 3162451)))) (node (node (node (lf 24740152582155) (lf 900799095143424016) (lf 24740152582155) (lf 24740152582155)) (node (lf 11879702695) (lf 9297915703657241051164) (lf 11879702695) (lf 11879702695)) (node (lf 16174948559) (lf 9150539933640156676168) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 78074452492296) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114908697043081) (lf 981897974504865827) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622839) (lf 7379535385880762466334) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 738678858701897736) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105599) (lf 7305604284502109274124) (lf 2105599) (lf 2105599))) (node (node (lf 981886983818403986) (lf 6715317487938654404632) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 499761) (lf 7527172394363048755240) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 90170758299670) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 9224263827654508593166) (lf 3211559) (lf 3211559))) (node (node (lf 1324083581899038754) (lf 7822239225953552613400) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128106595147913) (lf 9298086850338686091310) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523472943) (lf 141298385125414) (lf 8523472943) (lf 8523472943)) (node (lf 3490145) (lf 91270471270436) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1196166) (lf 3162479) (lf 127554489745446) (lf 1196166)) (node (lf 57727649128487) (lf 9371864807339775852568) (lf 57727649128487) (lf 57727649128487)) (node (lf 59929625469003) (lf 9372080995515052818484) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867061) (lf 16510099574) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828892453732493) (lf 900806791724818462) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686313) (lf 7896107269240841109532) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 8855401038958056620110) (lf 1761367) (lf 1761367)) (node (lf 1702429936701104218) (lf 7453223270889304653832) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 116560313417880) (lf 7379382255796850196496) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124061) (lf 7896134291938117009438) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 1157509776025010188) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 137448349712396) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915351) (lf 9150296712871999160344) (lf 52228882915351) (lf 52228882915351)) (node (lf 15369609417) (lf 9150548923247225389096) (lf 15369609417) (lf 15369609417)) (node (lf 1876133) (lf 738675009941438490) (lf 1876133) (lf 1876133)) (node (lf 3350935) (lf 1044925280483049494) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 135253487173706) (lf 22541666230281)) (node (lf 101716168319113) (lf 9372026936926361485336) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 8043744286519220420662) (lf 5302181903) (lf 5302181903)) (node (lf 9298276040563618382004) (lf 1157560357721391178) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 96216999387271) (lf 810743593928343587) (lf 96216999387271) (lf 96216999387271)) (node (lf 1098981675520925860) (lf 6715371534432717832222) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1777753) (lf 9371927891819419615318) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 8560181037701221892104) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14563877001) (lf 7600770206279531741200) (lf 14563877001) (lf 14563877001)) (node (lf 16980091053) (lf 6715398561528040243240) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 1107974028415385612) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 1098956382188781582) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843104910) (lf 9297915701458217795608) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007486189767) (lf 9371846803936382615596) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361843598065704) (lf 1107974029354909722) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3539273) (lf 1044946171204288534) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900803498022609030) (lf 3473789) (lf 9003056054142271029322) (lf 900803498022609030)) (node (lf 11068532865973856010252) (lf 9371657643955939688476) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436465229) (lf 8043735281518988918842) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 1157562559697469558) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 26939175854089) (lf 1135007169977434147) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 8043564129339985739806) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 141302814277665) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 8559928838321111941132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102815008792731) (lf 9371864802941729341456) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 7600878305864728363048) (lf 17114325179) (lf 17114325179)) (node (lf 778329) (lf 1044923633766301710) (lf 778329) (lf 778329)) (node (lf 3375389) (lf 9002758783581515202574) (lf 3375389) (lf 3375389))) (node (node (lf 10773132748219717271556) (lf 8855220865286147522584) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57729259986953) (lf 9297996778346138517550) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 1125990077601628196) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293523) (lf 108861986488346) (lf 3293523) (lf 3293523)))) (node (node (node (lf 24740957921293) (lf 1116971880478433296) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226767) (lf 6862972507520915324956) (lf 12819226767) (lf 12819226767)) (node (lf 14027432081) (lf 9150666034429723279432) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 639585921125171208) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252833928) (lf 1144027563506122787) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416524441) (lf 7896044219945569435678) (lf 12416524441) (lf 12416524441)) (node (lf 122610245001371) (lf 17248092168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069837) (lf 7895909108658213191704) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 8043681228427855724584) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 1318934) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 9224281842053018107918) (lf 3326247) (lf 3326247))) (node (node (lf 96218610196615) (lf 9150404799263056248856) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564270217) (lf 8855419035764380090414) (lf 14564270217) (lf 14564270217)) (node (lf 201219084238894) (lf 1157560355305472038) (lf 201219084238894) (lf 201219084238894)) (node (lf 3195235) (lf 747687705345048612) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 9597689991) (lf 3285391) (lf 137450094542886) (lf 9597689991)) (node (lf 89464347826477860678582280) (lf 8855364980474223640600) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432139) (lf 7822320307239519846454) (lf 14027432139) (lf 14027432139)) (node (lf 1675405039931916340) (lf 1157536168196784198) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 25840603766799) (lf 1080950779503992862) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686377) (lf 8043699236229295472668) (lf 16174686377) (lf 16174686377)) (node (lf 5839052823) (lf 9150666037728258162766) (lf 5839052823) (lf 5839052823)) (node (lf 139105067032763) (lf 9224110701968642834440) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47832447049751) (lf 9150269686876188377104) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 8043744273325080887326) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 747686058225090572) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 9224263826554996965388) (lf 3244301) (lf 3244301))) (node (node (lf 34636696838159) (lf 6420223625954293252120) (lf 34636696838159) (lf 34636696838159)) (node (lf 14228750536) (lf 9298239969427482083368) (lf 14228750536) (lf 14228750536)) (node (lf 16577781959) (lf 10335035418) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 1044926379994693654) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061028098951421956) (lf 3473785) (lf 135255500439656) (lf 9740061028098951421956)) (node (lf 6789194545579406164104) (lf 6346391615862070296604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858267791) (lf 9150566945342316298294) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 1157560359734657128) (lf 2023543) (lf 2023543))) (node (node (lf 113811198713999) (lf 981880382318559267) (lf 113811198713999) (lf 113811198713999)) (node (lf 65425170161687) (lf 7600815249972386922526) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973401625) (lf 9298276023513268551766) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 909801898767892488) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 17044376608779) (lf 9371657637358869921808) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228341807) (lf 8855220874082240544808) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 725164211931660302) (lf 6375989279) (lf 6375989279)) (node (lf 3293463) (lf 6125012664882062114830) (lf 3293463) (lf 3293463))) (node (node (lf 270365) (lf 7600833261072361553944) (lf 270365) (lf 270365)) (node (lf 127007083520135) (lf 9371873825534146887724) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899593) (lf 11006148641) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260747) (lf 1126027458379579414) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 12684992677) (lf 6715371533333206204444) (lf 12684992677) (lf 12684992677)) (node (lf 7583965261) (lf 8855419042361449857082) (lf 7583965261) (lf 7583965261)) (node (lf 140204310192311) (lf 6124949611188743929864) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82209907429036952849072140) (lf 1080966172666970147) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 6863008537417445982238) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 141304022384673) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 693631310174011404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120409073885339) (lf 9150666003643397701648) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 8855256902879259574312) (lf 12819226783) (lf 12819226783)) (node (lf 1056857) (lf 1098966829294845966) (lf 1056857) (lf 1056857)) (node (lf 3490077) (lf 9530343438) (lf 3490077) (lf 3490077))) (node (node (lf 125906229502117) (lf 6715425574329711493144) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532535098593320968) (lf 7822320302841473335342) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68726792233005) (lf 11141128230) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539285) (lf 134150754304026) (lf 3539285) (lf 3539285)))) (node (node (node (lf 42334217674757) (lf 1080947480969109528) (lf 42334217674757) (lf 42334217674757)) (node (lf 3288719377) (lf 7896026204447548293148) (lf 3288719377) (lf 3288719377)) (node (lf 6107619413) (lf 9372081006510169096264) (lf 6107619413) (lf 6107619413)) (node (lf 136905775456473) (lf 9126985736) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14295441555) (lf 1135024762163740707) (lf 14295441555) (lf 14295441555)) (node (lf 1414164371881811994) (lf 9297996769550045495326) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 999920078253801626) (lf 1157552656710696968) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3252619) (lf 9076536751577721241612) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 6346391613663047041048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 9371846801737359360040) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 141300800765974) (lf 1712289) (lf 1712289)) (node (lf 3522857) (lf 1125977980356362254) (lf 3522857) (lf 3522857))) (node (node (lf 127004935774343) (lf 7600896311467144855576) (lf 127004935774343) (lf 127004935774343)) (node (lf 50033081294923) (lf 9298276001523035996206) (lf 50033081294923) (lf 50033081294923)) (node (lf 111225898279994892218925104) (lf 17248600134) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342691) (lf 111061680865316) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 13355835527) (lf 3457393) (lf 127556637229126) (lf 13355835527)) (node (lf 92919941079177) (lf 7896161310237346398232) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 9150485880549023481910) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104933028053) (lf 141300532609094) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 43432789794827) (lf 783718697226534947) (lf 43432789794827) (lf 43432789794827)) (node (lf 1387141674337476644) (lf 9150566931048665137180) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 103367511432038939215052822) (lf 9372081009808703979598) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663513274) (lf 108860778528776) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1252047979033116695) (lf 6862891436130552741904) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107381) (lf 9298140884738121613342) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 17248124940) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 9003056020057410568204) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798350) (lf 7379454317788934766616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 891801247240732698) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 13556596758) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 135256305746036) (lf 92919001325703)) (node (lf 12550791341) (lf 7379409283991684235292) (lf 12550791341) (lf 12550791341)) (node (lf 122609439662223) (lf 9372062982216054931510) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826975031351) (lf 141303619682412) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198828687) (lf 1144009971319816227) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 9150341752166807830558) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 9298239996915272777818) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 9224416946743304585224) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50031738724379) (lf 8043564121643404345360) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 7600869298665473605672) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 1157516373229092878) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 693632415188598798) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 6715398552731947221016) (lf 1319069) (lf 1319069)) (node (lf 1035945575865450695) (lf 9372026947921477763116) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803241) (lf 891802896977936420) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457357) (lf 7305649328194964455450) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033287691) (lf 702640709056036880) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 7895963154052764991516) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 9372026955618059157562) (lf 7583965201) (lf 7583965201)) (node (lf 9150697582724241866934) (lf 8559919828922833928200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 97316511015053) (lf 927853678659469347) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 8043600158137004769310) (lf 8120639513) (lf 8120639513)) (node (lf 6107521051) (lf 1157503178686709768) (lf 6107521051) (lf 6107521051)) (node (lf 1056895) (lf 1107962482066112524) (lf 1056895) (lf 1056895))) (node (node (lf 120409073868947) (lf 9372080975723843518480) (lf 120409073868947) (lf 120409073868947)) (node (lf 516157) (lf 7600896320263237877800) (lf 516157) (lf 516157)) (node (lf 1827033) (lf 1125988427059118094) (lf 1827033) (lf 1827033)) (node (lf 3195173) (lf 7453376396575170412558) (lf 3195173) (lf 3195173))) (node (node (lf 125356406571173) (lf 6863008534118911098904) (lf 125356406571173) (lf 125356406571173)) (node (lf 13490512009) (lf 9150485876150976970798) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399271468) (lf 1157536166049300518) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3375457) (lf 891797395863027738) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95118293082253) (lf 783712100156727324) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 7379535384781250838556) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 8855419052257054507084) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 1125974681820774408) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12147990681) (lf 1144034160575987747) (lf 12147990681) (lf 12147990681)) (node (lf 16845873339) (lf 7822320294045380313118) (lf 16845873339) (lf 16845873339)) (node (lf 1810525) (lf 1107974028146950152) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 747674511205515276) (lf 3318163) (lf 3318163))) (node (node (lf 14832345243) (lf 6862900447727854010392) (lf 14832345243) (lf 14832345243)) (node (lf 1515697) (lf 7896134297435675148328) (lf 1515697) (lf 1515697)) (node (lf 1990885) (lf 17247862806) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 891797393312530454) (lf 3506477) (lf 3506477))) (node (node (lf 819750800968704134) (lf 7822320290746845429784) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1486237360156401674) (lf 9371765743541136310324) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1153054011328954544) (lf 17248632906) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3309929) (lf 135250937036836) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286731) (lf 3260781) (lf 909817291930681380) (lf 286731)) (node (lf 1384489) (lf 9298059816646293913624) (lf 1384489) (lf 1384489)) (node (lf 14631420107) (lf 9371864822732938641460) (lf 14631420107) (lf 14631420107)) (node (lf 137455464251635) (lf 16375881844) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 112160656195725) (lf 756691601501478942) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879702697) (lf 9150422815860589019164) (lf 11879702697) (lf 11879702697)) (node (lf 1777877) (lf 9372026965513663807564) (lf 1777877) (lf 1777877)) (node (lf 69827377979451) (lf 8559982879317617229832) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 116558702772370) (lf 1144052852273938467) (lf 116558702772370) (lf 116558702772370)) (node (lf 1548349) (lf 9371846796239801221150) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 1157503178955145228) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 9396125708) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 7895918115857467949080) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 8855392010868080934952) (lf 2105505) (lf 2105505)) (node (lf 15638241445) (lf 137449758998550) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 747687700647411734) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541129293829) (lf 3211639) (lf 127556905664586) (lf 22541129293829)) (node (lf 128104447402121) (lf 9150566928849641881624) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214727) (lf 9150512902146787754038) (lf 5302214727) (lf 5302214727)) (node (lf 139104664330421) (lf 1157552661139882058) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961593105863934074890) (lf 927836086473162787) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16443187381) (lf 6346436652957855711262) (lf 16443187381) (lf 16443187381)) (node (lf 135254830153943) (lf 9372081013107238862932) (lf 135254830153943) (lf 135254830153943)) (node (lf 68727732084845) (lf 135249057988616) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210760) (lf 6862900443329807499280) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 7379472340983537303592) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 141296640294924) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 909805195020648462) (lf 3440913) (lf 3440913))) (node (node (lf 855771900802187406) (lf 8043537104443686584344) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 179226167279687) (lf 7822320301741961707564) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621361844068098120) (lf 141297579819034) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3342663) (lf 16778215446) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 9224281872839343685702) (lf 110512261177481)) (node (lf 1417261) (lf 8855148809891132719132) (lf 1417261) (lf 1417261)) (node (lf 999913480378695822) (lf 9150485882748046737466) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905775538391) (lf 1157560360539963508) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 927837191354310790) (lf 963870381587218467) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135252279746726) (lf 6715398556030482104350) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564384921) (lf 9372063014101892137072) (lf 14564384921) (lf 14564384921)) (node (lf 8523833439) (lf 78074720927756) (lf 8523833439) (lf 8523833439))) (node (node (lf 10404369013426366930954) (lf 8043618164838932889616) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325111) (lf 9150395800859894513704) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 1157533965415399438) (lf 17114587343) (lf 17114587343)) (node (lf 3244315) (lf 9002749776382260445198) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 7822203197156533583896) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9150404811357684154414) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1157559255659610148) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195219) (lf 7305658335394219212826) (lf 3195219) (lf 3195219)))) (node (node (node (lf 24740957888523) (lf 927820693310300176) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702671) (lf 7379472334386467536924) (lf 11879702671) (lf 11879702671)) (node (lf 14027448465) (lf 8855401035659521736776) (lf 14027448465) (lf 14027448465)) (node (lf 66528305946681) (lf 7305550239107557474312) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6493974569610265067656) (lf 1080977167783411747) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622761) (lf 7527109338470707314718) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 747686057956655112) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105597) (lf 8559982881516640485388) (lf 2105597) (lf 2105597))) (node (node (lf 981886983952621714) (lf 6862891440528599253016) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1056829) (lf 7600959370658021179432) (lf 1056829) (lf 1056829)) (node (lf 1810641) (lf 141298250317846) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 8560199055398266290190) (lf 3227943) (lf 3227943))) (node (node (lf 1324087979945549858) (lf 7896026202248525037592) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 15638077641) (lf 8855401021365870575662) (lf 15638077641) (lf 15638077641)) (node (lf 201219084517454) (lf 1098969579348983846) (lf 201219084517454) (lf 201219084517454)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 11140956198) (lf 872488965)) (node (lf 57727112241161) (lf 7822347312344609701912) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 7379535399074901999670) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528305913909) (lf 17248993398) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171471) (lf 927828389891694622) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 8043681221830785957916) (lf 11879686289) (lf 11879686289)) (node (lf 5973401623) (lf 9150548944137946316878) (lf 5973401623) (lf 5973401623)) (node (lf 1702428837122097210) (lf 8560027915313891016712) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 30238650343447) (lf 7895891089861657165840) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 8043708244528061857822) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 738678858970333196) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 7453376395475658784780) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870927) (lf 9297870665461944008728) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369674953) (lf 9371909852132142661672) (lf 15369674953) (lf 15369674953)) (node (lf 16577798375) (lf 1157515274522755098) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 1125990074983677974) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 137452510462026) (lf 40133852274697)) (node (lf 128105521160357) (lf 9372062965723380514840) (lf 128105521160357) (lf 128105521160357)) (node (lf 100948774286038799349235726) (lf 8855401025763917086774) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150688575524852891828) (lf 141302814310504) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 113809185431687) (lf 819750793317302307) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 6862945487022662680606) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 9150666042126304673878) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 891787500258377736) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 119309428007049) (lf 7895918111459421437968) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091037) (lf 7379481348182792060968) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 1157560353560641548) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 1107963581577740302) (lf 3211543) (lf 3211543))) (node (node (lf 999903581619609742) (lf 9371702677753190219800) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 113812943986823) (lf 8043699245025388494892) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789404873) (lf 1157560354500165658) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162443) (lf 111057922768918) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900812294115631238) (lf 3506557) (lf 9224416983027188301898) (lf 900812294115631238)) (node (lf 90673421238059478307602444) (lf 6346436651858344083484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465225) (lf 8043744288718243676218) (lf 5436465225) (lf 5436465225)) (node (lf 135805995245751) (lf 5239505895649074839560) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 44531361898505) (lf 1144014369366392867) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655861) (lf 6862999530218191224862) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 17247862817) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889951) (lf 639588120148426764) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 120407194837147) (lf 7896134284241535614992) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 7822239234749645635624) (lf 12819292335) (lf 12819292335)) (node (lf 761945) (lf 1157552657113350158) (lf 761945) (lf 761945)) (node (lf 3391773) (lf 108861181181966) (lf 3391773) (lf 3391773))) (node (node (lf 99517413531813) (lf 9150368770466037219352) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 9371783754641110941742) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 1157562554194542628) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342675) (lf 111061009776666) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42333143965709) (lf 1134986279256350736) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105872015) (lf 8043591149838238384156) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 9298239987019668127816) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554793) (lf 693629111150755848) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269907) (lf 1135023662652096547) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 8043618172535514284062) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356763) (lf 1157533965012746248) (lf 138003676356763) (lf 138003676356763)) (node (lf 3195139) (lf 8560027917512914272268) (lf 3195139) (lf 3195139))) (node (node (lf 10478020867438799962124) (lf 8043483061248158040088) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564849) (lf 8855337967672552390696) (lf 1564849) (lf 1564849)) (node (lf 2105561) (lf 2105366) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 1044913186124136462) (lf 3424553) (lf 3424553))) (node (node (lf 127005338443943) (lf 9297978751853001097240) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012041) (lf 9150666020136072118318) (lf 15638012041) (lf 15638012041)) (node (lf 1974385) (lf 1125991177113255974) (lf 1974385) (lf 1974385)) (node (lf 3228003) (lf 9002758795676143108132) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 11208302727) (lf 3309935) (lf 8560181054193896308774) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 9150512885654113337368) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912724082829) (lf 7896107283534492270646) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675407238955171892) (lf 1044943976006484038) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43432789811215) (lf 1116979577059827742) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 9371864809538799108124) (lf 16174686353) (lf 16174686353)) (node (lf 7986667543) (lf 9298239990318203011150) (lf 7986667543) (lf 7986667543)) (node (lf 140204578660539) (lf 91268592222216) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1252030385236410391) (lf 9297843639466133225488) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094009373) (lf 8855401012569777553438) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 9395511308) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 8560199054298754662412) (lf 3293453) (lf 3293453))) (node (node (lf 52228882882575) (lf 6641584554839210524696) (lf 52228882882575) (lf 52228882882575)) (node (lf 15302492360) (lf 9372026945722454507560) (lf 15302492360) (lf 15302492360)) (node (lf 16577781927) (lf 10805788698) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 91266713174038) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152083120300036) (lf 3506553) (lf 137454523727976) (lf 9740205152083120300036)) (node (lf 8560118009301034123428) (lf 6641539521041959993372) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439695047) (lf 9371927874227233570870) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511255) (lf 1126027460996972648) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 96217938911367) (lf 1080959575597105187) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 7822176178857304195102) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 9372062999808240975958) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 9002920909869565952008) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32437673631771) (lf 7895963147455695224848) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 9150368779262130241576) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 738678859104550926) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 84671925010446) (lf 3326231) (lf 3326231))) (node (node (lf 270361) (lf 7895981166252251250712) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 9371900847131911159852) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 11007172644) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293515) (lf 137447141638166) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 11611185293) (lf 6862945485923151052828) (lf 11611185293) (lf 11611185293)) (node (lf 5436448785) (lf 9150566947541339553850) (lf 5436448785) (lf 5436448785)) (node (lf 9372063017957968363734) (lf 76974940848136) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 82209907429036952849072136) (lf 927851479636181027) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 7379517371482252951582) (lf 8120639541) (lf 8120639541)) (node (lf 6376087627) (lf 725156514947497992) (lf 6376087627) (lf 6376087627)) (node (lf 1153061709118423230) (lf 747674506507763724) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 102815008776339) (lf 9298239956233342550032) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325167) (lf 9150404808059149271080) (lf 17114325167) (lf 17114325167)) (node (lf 729121) (lf 1157559254183215118) (lf 729121) (lf 729121)) (node (lf 3359007) (lf 134149948997646) (lf 3359007) (lf 3359007))) (node (node (lf 98967590600869) (lf 7379508360984463310872) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399367) (lf 7896107279136445759534) (lf 14027399367) (lf 14027399367)) (node (lf 1639378441600868428) (lf 17248337958) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3359063) (lf 135250265948186) (lf 3359063) (lf 3359063)))) (node (node (node (lf 81000833945388945089052676) (lf 1116976278524944408) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703087) (lf 8043600157037493141532) (lf 7583703087) (lf 7583703087)) (node (lf 22683500628) (lf 8855392030659290234956) (lf 22683500628) (lf 22683500628)) (node (lf 136905775456441) (lf 909801896485765128) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147990675) (lf 1144031961552699427) (lf 12147990675) (lf 12147990675)) (node (lf 1414197357364871227) (lf 9371783745845017919518) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1126021967399051418) (lf 141296371859464) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3260675) (lf 9224110704167666089996) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020239958028) (lf 6420178589958019465240) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548465) (lf 8855355982071061905448) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 127554154201110) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391789) (lf 738675003700232214) (lf 3391789) (lf 3391789))) (node (node (lf 100617059360903) (lf 7896044216647034552344) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081278475) (lf 9372062977818008420398) (lf 50033081278475) (lf 50033081278475)) (node (lf 140753663492304) (lf 13556596769) (lf 140753663492304) (lf 140753663492304)) (node (lf 3178857) (lf 127554355527716) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 13356032135) (lf 3482023) (lf 13288439878) (lf 13356032135)) (node (lf 128104447402149) (lf 8043744270026546003992) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432077) (lf 9371846809433940754486) (lf 14027432077) (lf 14027432077)) (node (lf 139104933028021) (lf 1157559257941311558) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43433863536651) (lf 837761893560287267) (lf 43433863536651) (lf 43433863536651)) (node (lf 11363716799950966136868) (lf 9298140883638609985564) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415303) (lf 8855419056655101018196) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663316666) (lf 111059801817096) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1253401) (lf 8043483056850111528976) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 9371927861033094037534) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 891801246301208588) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 9224416948942327840780) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550765582) (lf 7527028270378879615000) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 9371765739143089799212) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 1157536165243994138) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 15570108438) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187370119) (lf 3244411) (lf 8560199086184591867974) (lf 110511187370119)) (node (lf 12483674284) (lf 7526983236581629083676) (lf 12483674284) (lf 12483674284)) (node (lf 999913480378728646) (lf 9372080996614564446262) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1684415537923154006) (lf 135250735710316) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 783713206245908614) (lf 927840484519739427) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322663) (lf 6862963501421172195358) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 9372026973210245202010) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 1125974681821478920) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 50029859659787) (lf 7379517363785671557136) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341879) (lf 7822230227550390878248) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 10805690382) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 9076491716680959082510) (lf 3473689) (lf 3473689))) (node (node (lf 1319065) (lf 6862972505321892069400) (lf 1319065) (lf 1319065)) (node (lf 963883583378350214) (lf 9372080991117006307372) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132506789159081) (lf 1157536165915082788) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490125) (lf 7453223280784909303834) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5033385995) (lf 711647908310794256) (lf 5033385995) (lf 5033385995)) (node (lf 3288719399) (lf 8043537106642709839900) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 9371864833728054919240) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372063017957162926262) (lf 630578721870413832) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 114908697059469) (lf 1080976068271767587) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639157) (lf 8855256897381701435422) (lf 12416639157) (lf 12416639157)) (node (lf 8255135771) (lf 88519813021704) (lf 8255135771) (lf 8255135771)) (node (lf 1056893) (lf 1125976880844029964) (lf 1056893) (lf 1056893))) (node (node (lf 837756402579759250) (lf 5829873772398985314328) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516153) (lf 7822257249148155150376) (lf 516153) (lf 516153)) (node (lf 1827025) (lf 1157562552718147598) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 8560181040999756775438) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 7379517368183718068248) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 7896134300734210031662) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523751503) (lf 1044926383820439590) (lf 8523751503) (lf 8523751503)) (node (lf 3408225) (lf 9076689881661633511450) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479126669) (lf 810733698323603484) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670225) (lf 7822257242551085383708) (lf 3288670225) (lf 3288670225)) (node (lf 7852466261) (lf 9150566957436944203852) (lf 7852466261) (lf 7852466261)) (node (lf 9445854497302006923448) (lf 6051225685288554807304) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14295474329) (lf 1117024657037197347) (lf 14295474329) (lf 14295474329)) (node (lf 12819325083) (lf 7896107270340352737310) (lf 12819325083) (lf 12819325083)) (node (lf 6241869909) (lf 1157560353292206088) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 9076545758776975998988) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186381) (lf 7379409281792660979736) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515681) (lf 8855364989270316662824) (lf 1515681) (lf 1515681)) (node (lf 1990887) (lf 134151224066070) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 1044919782924828694) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981531660455) (lf 7896107267041817853976) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1486237360290619402) (lf 8043618184630142189620) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1153054011328954544) (lf 15570575464) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3342697) (lf 137449960325156) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 141839281766404) (lf 3309933) (lf 108862791794726) (lf 141839281766404)) (node (lf 22542605918217) (lf 9371846792941266337816) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 9298239976024551850036) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 16375619700) (lf 2007157) (lf 2007157))) (node (node (lf 112161729937549) (lf 783713199668355102) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879702673) (lf 9297996768450533867548) (lf 11879702673) (lf 11879702673)) (node (lf 1810645) (lf 9372062994310682837068) (lf 1810645) (lf 1810645)) (node (lf 68727731871803) (lf 6125057697579801018376) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 116560313385106) (lf 5829855753602429288464) (lf 116560313385106) (lf 116560313385106)) (node (lf 4094124085) (lf 8043699237328807100446) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 141296639590412) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 134149814779916) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 8043492068447412797464) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 8043744278822639026216) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2007269) (lf 141304022384662) (lf 2007269) (lf 2007269)) (node (lf 3391803) (lf 11006148630) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133315338245) (lf 3252619) (lf 13556875338) (lf 40133315338245)) (node (lf 97318121808009) (lf 9371927857734559154200) (lf 97318121808009) (lf 97318121808009)) (node (lf 43435743043599) (lf 9371873831031705026614) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618513108) (lf 141300801044554) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9961593105864873598986) (lf 963864884028997667) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685058213) (lf 6420223629252828135454) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568621101254) (lf 9150566962934502342742) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732019293) (lf 137448081276936) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10330573028833030774792) (lf 7379409277394614468624) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 7600833269868454576168) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 1098966829160628236) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 1044913185855029262) (lf 3457297) (lf 3457297))) (node (node (lf 999887088878043278) (lf 8855193843688383250456) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 179226167328839) (lf 7896107278036934131756) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361844068098088) (lf 1098966830100152346) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424585) (lf 909835981346619414) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 1126008766681940038) (lf 110512261243017)) (node (lf 59926403915789) (lf 9150296715071022415900) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 8043699252721969889338) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140204444672215) (lf 1157562559563251828) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1187857) (lf 1080963973643681827) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 6862972508620426952734) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368585) (lf 9372081028500401651824) (lf 14564368585) (lf 14564368585)) (node (lf 8523833407) (lf 7305550241306580729868) (lf 8523833407) (lf 8523833407))) (node (node (lf 10404369013426501148682) (lf 7896107262643771342864) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325103) (lf 9371756729744811786280) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 909815644944941070) (lf 14966972575) (lf 14966972575)) (node (lf 3277083) (lf 9224110705267177717774) (lf 3277083) (lf 3277083))) (node (node (lf 10773132750418941878306) (lf 7895990173451506008088) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 57729796874311) (lf 9371765740242601426990) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150634525732254580904) (lf 1107975679092113444) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227987) (lf 8560036932408750424090) (lf 3227987) (lf 3227987)))) (node (node (node (lf 15944059559941) (lf 963849490866135056) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819226791) (lf 8043555121041219354652) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 9150548940839411433544) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950812216) (lf 7453124191697502322696) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252850316) (lf 1117005965339246627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 7600896314765679738910) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139035) (lf 1157516372826439688) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105593) (lf 6125057699778824273932) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 7379400274593406222360) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 7822320299542938452008) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 91270269943830) (lf 2105565) (lf 2105565)) (node (lf 3260711) (lf 909805197302775822) (lf 3260711) (lf 3260711))) (node (node (lf 1324087980348203042) (lf 8043600154838469885976) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14027399305) (lf 9150548926545760272430) (lf 14027399305) (lf 14027399305)) (node (lf 201219084517422) (lf 1157559255793827878) (lf 201219084517422) (lf 201219084517422)) (node (lf 3539297) (lf 7453232293481722200100) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 2483101701) (lf 3244399) (lf 134151559610406) (lf 2483101701)) (node (lf 57727112224777) (lf 7896134288639582126104) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493458444) (lf 8043618185729653817398) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727329169461) (lf 17249026170) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25839664226315) (lf 963857187447529502) (lf 25839664226315) (lf 25839664226315)) (node (lf 16174686381) (lf 9150485866255372320796) (lf 16174686381) (lf 16174686381)) (node (lf 6376054807) (lf 9298122896727891165262) (lf 6376054807) (lf 6376054807)) (node (lf 1702429936633724986) (lf 738665112927502344) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 47830836387863) (lf 8043465042451602014224) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 8043735266125826129950) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 738667313360044044) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 8560181039900245147660) (lf 3178765) (lf 3178765))) (node (node (lf 52228882915343) (lf 9371657641756916432920) (lf 52228882915343) (lf 52228882915343)) (node (lf 15369674957) (lf 8855419032465845207080) (lf 15369674957) (lf 15369674957)) (node (lf 15638257863) (lf 747686059164614682) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 11140382742) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 15570141288) (lf 40134926016521)) (node (lf 128104447385737) (lf 9372080980121890029592) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300615) (lf 9150548930943806783542) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298262528114529304756) (lf 1099005863232700520) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 96217938927759) (lf 927837185984806947) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 7379454321087469649950) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 9298239994716249522262) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419772) (lf 9224263824355973709832) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972878685320454280) (lf 8043492064049366286352) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564735) (lf 7600842277067709333544) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1157562552583929868) (lf 8523604055) (lf 8523604055)) (node (lf 3227927) (lf 1125977980355657742) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 6420241640352802766872) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 9371864818334892130348) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 1157562553523453978) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195211) (lf 1107996566926999574) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900812294652502150) (lf 3539325) (lf 1126010965705195594) (lf 900812294652502150)) (node (lf 11879686309) (lf 6420223628153316507676) (lf 11879686309) (lf 11879686309)) (node (lf 5436465169) (lf 9298122885732774887482) (lf 5436465169) (lf 5436465169)) (node (lf 140204310323415) (lf 630578716099051528) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 82208726765350394861289480) (lf 927843783054671907) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655833) (lf 7379508364282998194206) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 141303619682337) (lf 14564270233) (lf 14564270233)) (node (lf 140204578693311) (lf 9002650696090946486284) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 102814874558611) (lf 8043708236831480463376) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 7896026211044618059816) (lf 12819292319) (lf 12819292319)) (node (lf 761937) (lf 88520216379406) (lf 761937) (lf 761937)) (node (lf 3440925) (lf 111060204470286) (lf 3440925) (lf 3440925))) (node (node (lf 125905692598437) (lf 9297942723055982067736) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098593321030) (lf 7527172397661583638574) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 68727060930605) (lf 11140382753) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391829) (lf 127553684439066) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217707533) (lf 1143993478645309456) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780697969049742) (lf 6863008536317934354460) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 9372026963314640552008) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554777) (lf 738665108095549448) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537345171) (lf 1080981565829988387) (lf 10537345171) (lf 10537345171)) (node (lf 16711622809) (lf 8855274911780210950174) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 909815644542287880) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 738667311950757900) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875817996) (lf 9371648634557661675544) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564833) (lf 9150485872852442087464) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 108862456250390) (lf 1777825) (lf 1777825)) (node (lf 3457321) (lf 9003056021156922195982) (lf 3457321) (lf 3457321))) (node (node (lf 100616656707719) (lf 9371765728147973521432) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769480) (lf 9298239972726016966702) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584194665) (lf 1157562554328760358) (lf 7584194665) (lf 7584194665)) (node (lf 3260771) (lf 9224119724561060380708) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 13355786375) (lf 3408241) (lf 891803992932794406) (lf 13355786375)) (node (lf 97318121824421) (lf 9298086838244058185752) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738507) (lf 8043681236124437119030) (lf 14832738507) (lf 14832738507)) (node (lf 136905641320629) (lf 1157552660871446598) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 43433863553039) (lf 1134993975837745182) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 9371900838335818137628) (lf 1482805) (lf 1482805)) (node (lf 65427317907479) (lf 9372026966613175435342) (lf 65427317907479) (lf 65427317907479)) (node (lf 138005018534075) (lf 8560036922513145774088) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1252047977422454807) (lf 9371630615761105649680) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107757) (lf 8855419026968287068190) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 10805673996) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 909804097791148044) (lf 3326221) (lf 3326221))) (node (node (lf 52231030431767) (lf 6715371531134182948888) (lf 52231030431767) (lf 52231030431767)) (node (lf 15302557896) (lf 9372062974519473537064) (lf 15302557896) (lf 15302557896)) (node (lf 15503777959) (lf 10335821850) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 1125991174495322134) (lf 3522881) (lf 3522881)))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 16509747308) (lf 84122371432583)) (node (lf 8560118009301034123400) (lf 6715326497336932417564) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113813078204559) (lf 9150666024534118629430) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511223) (lf 1157562558757945448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113810124955783) (lf 1116988373152940067) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512784544570728470) (lf 7895963155152276619294) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 5973385241) (lf 9372081014206750490710) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606975708) (lf 9076707886164538376200) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 50029859676187) (lf 9371720687753653223440) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 6715425583125804515368) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 1157515273717448718) (lf 14967070935) (lf 14967070935)) (node (lf 3375385) (lf 7305604285601620901902) (lf 3375385) (lf 3375385))) (node (node (lf 270353) (lf 9371720692151699734552) (lf 270353) (lf 270353)) (node (lf 118211393151111) (lf 9371909854331165917228) (lf 118211393151111) (lf 118211393151111)) (node (lf 128108474212521) (lf 11006910500) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342667) (lf 6125057707475405668378) (lf 3342667) (lf 3342667)))) (node (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 12684992653) (lf 7379454319987958022172) (lf 12684992653) (lf 12684992653)) (node (lf 7583965257) (lf 9298140900131284402234) (lf 7583965257) (lf 7583965257)) (node (lf 9372063017957968363702) (lf 7305541231908302716936) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 82209907429036952849055752) (lf 1080973869248479267) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 7600878300367170224158) (lf 3825541145) (lf 3825541145)) (node (lf 6376087579) (lf 1157502079175065608) (lf 6376087579) (lf 6376087579)) (node (lf 1153061708849987774) (lf 9395421196) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120407194820755) (lf 9372026932528314974224) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325151) (lf 9371765736944066543656) (lf 17114325151) (lf 17114325151)) (node (lf 106390194915959185433296928) (lf 1107974028549603342) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 135249460641806) (lf 3490079) (lf 3490079))) (node (node (lf 125355869667493) (lf 7600869289869380583448) (lf 125355869667493) (lf 125355869667493)) (node (lf 14564270279) (lf 8043681231726390607918) (lf 14564270279) (lf 14564270279)) (node (lf 1639378441600868396) (lf 891803996489564198) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3359067) (lf 137449289236506) (lf 3359067) (lf 3359067)))) (node (node (node (lf 81000834017446539126980612) (lf 1143997876691820568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 9150404801462079504412) (lf 3288703017) (lf 3288703017)) (node (lf 22683533396) (lf 9371900864724097204300) (lf 22683533396) (lf 22683533396)) (node (lf 136905641238745) (lf 74774038626312) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14295474323) (lf 1080983764853276707) (lf 14295474323) (lf 14295474323)) (node (lf 11585104751533025091610) (lf 7527172388865490616350) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029609626) (lf 1098966828892192776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 91268860657676) (lf 3285391) (lf 3285391))) (node (node (lf 10537361549) (lf 6641539518842936737816) (lf 10537361549) (lf 10537361549)) (node (lf 1548449) (lf 9371864816135868874792) (lf 1548449) (lf 1548449)) (node (lf 2900002) (lf 141302814277654) (lf 2900002) (lf 2900002)) (node (lf 3440941) (lf 747682203089190934) (lf 3440941) (lf 3440941))) (node (node (lf 127005875364007) (lf 8043618169236979400728) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486237360290627659) (lf 9372080992216517935150) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140753663492272) (lf 13557309514) (lf 140753663492272) (lf 140753663492272)) (node (lf 3211625) (lf 11006738468) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 891803995215036551) (lf 3178869) (lf 134153707094086) (lf 891803995215036551)) (node (lf 97318121824393) (lf 8855401009271242670104) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 9371864823832450269238) (lf 14832738445) (lf 14832738445)) (node (lf 136905641074869) (lf 1107994370789785670) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43433863667727) (lf 927833887449874467) (lf 43433863667727) (lf 43433863667727)) (node (lf 1387172460931514421) (lf 9371927859933582409756) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 135804653068487) (lf 9371927890719907987540) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135045111048782010) (lf 127552476479496) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 31337759301641) (lf 8855139796094808195088) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107357) (lf 9150666011339979096094) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 1044923633632083980) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 1125976880844734476) (lf 3293455) (lf 3293455))) (node (node (lf 122606218076303) (lf 7600815246673852039192) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762757857351) (lf 7379535393577343860780) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642281) (lf 1044923634571608090) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227975) (lf 884758) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110512261111943) (lf 3277179) (lf 909835983628353606) (lf 110512261111943)) (node (lf 1425580) (lf 7822131141761518780444) (lf 1425580) (lf 1425580)) (node (lf 8191291231262545068174) (lf 7822320309438543102010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1684412239320891446) (lf 141303753916524) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 927828394321764486) (lf 963869282075574307) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 104465954168998) (lf 7379472335485979164702) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564384981) (lf 9298276025712291807322) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609204125884) (lf 639588114377064460) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 50031738740763) (lf 7896026197850478526480) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 7896017203845363302440) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 9530515470) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 6125057700878335901710) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 7379481339386699038744) (lf 1319057) (lf 1319057)) (node (lf 1035941177416278150) (lf 7379508373079091216430) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835670185) (lf 1044925284308811812) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359055) (lf 9076536759274302636058) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155085) (lf 783705503086960656) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8855193845887406506012) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 8855365006862502707272) (lf 14027448525) (lf 14027448525)) (node (lf 9372058511608756486326) (lf 639585915353808904) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 97316511015049) (lf 1144026463994478627) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639145) (lf 9150404802561591132190) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 141296371154952) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056889) (lf 6051225687487578062860) (lf 1056889) (lf 1056889))) (node (node (lf 981871590655615122) (lf 6198808653873847435288) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516145) (lf 7896044225443127574568) (lf 516145) (lf 516145)) (node (lf 2105567) (lf 88521021014038) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 891790798793261070) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 7527091320773662916632) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 8043708253324154880046) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523751471) (lf 1157552658723962918) (lf 8523751471) (lf 8523751471)) (node (lf 3440993) (lf 9076843004048964386842) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552868493) (lf 981870486713819164) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 7896044218846057807900) (lf 7583703081) (lf 7583703081)) (node (lf 7852499029) (lf 9298140910026889052236) (lf 7852499029) (lf 7852499029)) (node (lf 9445854496202495295672) (lf 6125012661583527231496) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14295670937) (lf 1135039055815114787) (lf 14295670937) (lf 14295670937)) (node (lf 16845889723) (lf 8043681222930297585694) (lf 16845889723) (lf 16845889723)) (node (lf 6241869901) (lf 1125988426656464904) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 108861046964236) (lf 3350935) (lf 3350935))) (node (node (lf 12684861581) (lf 7526983234382605828120) (lf 12684861581) (lf 12684861581)) (node (lf 2105529) (lf 9150512894450206359592) (lf 2105529) (lf 2105529)) (node (lf 16242229476) (lf 141303619682326) (lf 16242229476) (lf 16242229476)) (node (lf 3424565) (lf 84669643309078) (lf 3424565) (lf 3424565))) (node (node (lf 1035923583082487942) (lf 8043681219631762702360) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410416455883) (lf 7822320306140008218676) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 17248878696) (lf 16577896691) (lf 16577896691)) (node (lf 3178861) (lf 9076689887159191650340) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p34963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8430390f0a20b0c44882511985960b9c17582e105de441c5568abb15562aa411d8311154e0ce40798551156a18341504dcb818e059c0428083001206dc04690fd1b960db4877897104aa08cc11c82670b22080c889c345048543be398911301e2133c1888ace9b97059c098825104ae095487782330472164488b897d0b6e372c2bf8601221e0e240854dcb9b9637341c35117837a1cc42b68386a2271cc407880f3099e13445678afb16020b54284860d222305d4150874f10621dfa885c167030e04c40138023004a032c063808d001a0084042911106d643ec889910aa22b180c2bf511382ce0b9c1758aaf07120422888c167018e020c12a825704a2021409881b7011a43f488a832f06e244444b8897d001608cc11c85b70b7e07bc0f9898b12f20b4486e9113131944460b3808304aa094439891110996133c0848aaf221e002c11982390b0207cc2bf511582ce43bc11982390b2244044be800b0b6e16fc0f781eb131625e487382d1067243744c686e52227147487886bd0c0215fa87ec131011a06e40d2813121f204ec87e51118af61cc426584cf072d443e0e6910d86460aaa885c97122130b94081510786160b2c17382eb05c22aa455591058662154414d51038b2215fa880c1bd0e6215b426584cf02122abc87fc32305160e1a87ec36f011a069c1a9855b0a7a151c39889c9012e284287dc1b9034943e61b7808d034e0d241a9855b0a8e1cc487bc9f3012e26f287acaad05d625ea879c75306ce1c1c3ca50f18a3a1afa5b8c9ab0e922dc2877d0ed034a0e1c4b8856d0e6143b60dc81bd12e143ae151821903b143a608190df0211439e564874912e9438e2cb8202986b30d439650df89961cc23a4c1bd099e04ba398c1bd025d1c6e38d883b0f5d19be00f800a83c3059c0c38023004a003400780210e62078486f866f09ba438c12d824305e23c143528748a1cb30d43b148418f621f1a3a4c001028e1a343a487d91081438e00190c0a1bf07840128023030e1cc4013800d21be003400780011e123ba42c5857f0b263bfc21583a304c2029c870d0db0f3d437e0c387311e12180c78550dd8632433a86dc8270e394366247848d0aad435e42987848e63000c15a8730a1a7164c1e150d18bba1a2a867c6dd0a1e0d9c0ba878f107b211c3a641e184c207823ffc001028e1d1c37b87b307f91cc608a87310dee1d9c0f246eb904e20f20f0d0cf02ce031c00790d103c20c64375808304aa3fda375c0250006078c06387610dd61ffc8698084a1ab0f641dd50d3880e176a868cdb72197095404141e1804a008c0c381e1219e059c06581b7001a000c865878f0e021d340ba85030a1a143c0f180c700021d843b186eb0dde1ffc3d785db218e0fec81350cf82ce031c866c2450105432e15782b106cd43262c4857e8ce320e43ff466f9e12345c7838ee90bfe12242c582a90c5a042c3378671025d431e20c8084a18b1bac3ff85d4a1870aa40ed50c1a0fe078a85fc7eb0aed42f62c9865a8aa31df43bf87010e061e3c3a783670aa205d20f0c00303c2045485dc7672173204c39850b78ae20e141c1807f01cd42d684d83a2a1671f643d15077a0ee0ff2378c6f1000d1bfe3b584790dfe1f32858c013017d42be3ac8760a12f1ba43739096a15b001c37cc6fb0df142ae37f876aa1531dac1d390a78dfe1e92852c6ef0f3a0e9a851c187028e029c3a190a190761c6a84fc42720d942762498d82a1371e8c3ec8768a13312546b84c378dd21b9c2d085a3186d425e2d085a319594256248908b874e420623c879d186b20ec3e247b1904e1ec21cfc6e50dc6422c34e86990af615f43008603073d30ce12a81da873f070c843839f14ef383415a8d6c873f0dc40ee837f0582070c7068a7708f211d423d8c33080a108c1cb8577078a1fac37787630f3a41f41cf8d41086e37ca619cdfb09b6366253bc37903ba159c1c290810806101420c8183186629dc6cc4c338dce1b8c6198635186929de37486e707060dc484a8635186e29dc2ef8137178a2b7c05d826ea12b1b8c2af838506e229e409b908f83522b82840c6e90dca1b8c84790810c6a30d461c8c27187a17845e3823b173a173c71384db1b49423e24585710abe10f4221801b07820f641ed8d9903ba0dfc1c18237211e38a47188cf909b608345a8508f8dce423c61984db1bf5423e37186630c6a389426d8c348ebf1bfc3af508ba116423c26981c30afe180c70685770fde1bdc3e48479092a35b2845c4d303ba070c37486e507060dfc1bc858b0b0e160c11a8db9055638246ff8e030bde08245a1908b1725424e20c8398a11f134c0e1908f2123421c23c508f83ba15f424586e70dc60dfc1b882bf1ada196424a8e0ca11b08140eb507d838641f23e5c7d90f95421e8438576a117183c844c57708ee421e3f7908590261f22841c26f0485420637486e70dc630ec61b85dd184941fe2bb876310761faa83ec26103cd41ee3f785768eb320e43ac470f90721c3a83cc3fb20ef001c3d89075904e1bc2839c0d900260302838c63b17e941be31c8c98a0db417c1fe47b58fb21ed2835d05f07f541a600d800aa0bf417c3d85067a0c21eba832c0130015418e3f5906190761e7282fc6f320bb1fb42bb505b8946195282cc5d10ba632ea82bc83b0ec541560e181e6a0a70e0c1bf81e90469) (ReplayFast.packedGroup 6 0x25dc4be897112ba4524182837506520cb40bf8973131a1ef44bf83890716260c0ed860f04723bc42df8630a2a712ac26084cd098e26144c5898305aa183428384968f7b142c2e9877b849a10443bd87e50f7945260db80cb0046061c0f08021001e00340668025004e04c455f81a512ee45244ae81bb12fa25c4063838705160a4c14289731312439c18786e1012e26048a8914b030613ec28d851f0a42260c4bf898d0c1e174c12686b50ef22074425514b837606048a551518a8a177c4c7514f8f1a45364298850a29711844bb85750956130426684c7130a262c4c182d50c1a125c04384fd130e0ffc2795149801e000436c86e30dca1b9c4c7898d13160c4c30582d505421df4380878f06ce0cdc19e8141022a451e3a1914590761cb28a1c6d90dc61b94373898f131a262c1a0913d86260b5487cc60b21f90696010800f001a06dc06680cb004a008c0138131030e078455f808d037206940d38349069e0d4c1ab90f9065e0da42ac854712c2060c88391290db6343c4b49141227a264c04b899ea28326fc04b89f8a27b04041b68021226208e42db8399010208f289ac6370c762882898c1cd0479343e18382cd06ce343c14d512993a2025c50c51079376025c4f04b03801619bc57bc237003a0fba337c21d07b219ba4b4c9b9012e275a4b0c961012e25a255fc08d037a1cc4255855b0ac615b426584cf09a213140d38aaf15fa2bec5808a3b0dbe03ec567860d05aa154424b85050a0e2bdc581832d070e060c1978081157e0c3c87ec2a106ce343e3be88470f1d125e36f84810f9e1c043ee882d0aae125c333455185162afc18782a10efe1c0c3bb824883c3061c0988023004a032c0db808d001a003c2a8868103c20b2c1b5837321f6343c4b882e505be25dc4bc9105060643d2877c23b12e5343e1b9836b05d6441c1818aac89f308ec55241e18aa207840c380270046009406580cd036e031c006800f004243f4877897109f2343a693c4cd0cf9343e4be8681001a003c0108d2706d20db489a91291a1e08e4898859b0b7e260c4c59143226f181c1555129a26a0dc41b683690d02059c0e68973226e44f2890c345068e438e00e90e29a4f00340078d2722324482693c00d001e349c8948ee8a27f1f1c3a2c8270e8944a6129911c9a4f059c693912089f3008401190fd030e009c007800d018e06dc06680250aa243bc4be897109f20dc41b6836902ce44a489f82390b3616f42df898913161b848a080f91306450c0418607221d450e25a850909021f3c3e887010e0620b43a7866b06c205d28a0c68102ce44f6082913186e20db41b48487091244c435d8319131913e6010802321fa009c4be802512e2059c063913d227e059c27c8323010513e6340816709f20a2c04144f9826208e42db914121260e6420f830309f145060b3910089f313e44bd813b130d44fe0b390caa27b008c013897d2277031c885c10b22030e2404250ef82ce1cc487784cb099e44040848aaf06da442c77a91338472447e2c183969deb07340414551830e04c40138023004a03340db808d001a003c2a88ef506d60dcc1bd837f21f6447c4b8897d05ca44a64bb83112265447e17382eb1dd2446e2c581d89deb15440f08167030e009c0118025019603340db800d001e008487e911b06d20db41b8912921de25c44be8ef512e6447c89bc31501f2260c28481750e9e1d4438187050fa21de4126913704720aac2df8607131644e625a8480a26f07441549139043a0e6423390f10bfa44da89cc237073216f487891379312173c4c64ef5a272073477a91371dcd44e60c390ef226a25f289bc2ff04ce090a89ac97706220dc41b683692267059c0859131890e0e24244897f0a1a05d43a887050f76104435f898d0b9a44be4c4846d225716f42fe51298042003c00681b7019a032c0128023004e07842a890fd22360dc41b48187221625f4894816702060414895912d89120aaa895c97305520c54243838912fe14340ba87510e0a1de412685d30d7e2632894c023004243f40c38025001e00340db80cd004e154406581e12236442c4b8816722520414244910ea253008401190fd030e003c00681b7019a009401385510196078488d910b02ce040a885c1670e62132c26784d1098a04245578afd15f62c0428486df22522afc18a910aa2530db41b49123839a096288dc187223643bc4b89123224344844b951278ea21c143bc8248a23f25cc88e823902160e242de911ea2430c544be82490ef21c143a881750a1214348908982a24743bc4be8167223225dc18891231a4e0cac4c686dd0a1e05d43a98707109a1ac4303860f0c16260c4c584c7224b16fc33f4d27a232448c4bb828b070e15a42b78d131a1a087408584890d7e349c33f898d0c16262a891c9770dca1b9c4c6898b0216182c2448d28a237059c8808971223625cc18a897d02ce041412487790e0a1d440ba850d22430e244bf511f92fe26242e88eeea23b162c0ed511b820644661458323039a34466888d0d070d44060b387312202132c26784d1098a2afc57e8afb16020c5428486df221705d46e5c74d0e021f7486c455182ce061c09880270046009406581b7018e0234006800f0042442c04180851b960b2c1b5837306fe43ec88c897105ca0b7c4bb89790622441487a823b12ea0ce486e8551131a)) (q (ReplayFast.packedGroup 6 0x7441cc4b5f81da058a5aec5bf224a0fbc33e8617168f164c32f4aa5811a06e40d685470abe06dc18d838705160a144b08aa516830c54893816c967b180c32a4aa5935e025c4d94a61811a43ec0768a60945b1b6c36f8a2c94c71c243f34a618536040a52dc6db06c1294e0f482be8e8716fc1f790d30cf90d864ee89d5156227c214dc1b9022a009c01280cb019a06dc046800d001e00841b082cb06d60dcc1bf82e705d60b8417790fb035a148c2ac853d0a86151c2a480ed0e860a6c0a580fd149a29445588b51169e11cc5a64a5196be2d842398b5c949b2d0459e8473167d0a6e01287430536058a3a1c6db0dbe2e5a14dc115004a032c06681b7001a003c3a18a4d053605b452d8a5114a6298425881a50c16181c53183010d750a6e007874d0e9e1c04381878f0efe0d9c14d8b47067a2cda526caa514a20c3c11d8a4c968b1c0c4174aa586222d045a28b3f0a0612c4547c16f14cb155c3a688470fb91d0e0db874314ca29c6188816d0e9e1c0c3bf829a94cb296404b8a4e8e872ca404b8b3a86c306e439884ab0ab6132c26784d1098a069c0d680ed065e0d241a7835706c2053407d87430ef2299436d86df18e1299653284731802343c60a4a659806343c60b477998c62ffc60986df1a1d1d0e61f8c4108e6310a1b0c32f06c22d645b78b4914ae0c2c36f82d10e5b43cc0b6436182120db4197836114e22a445478a7b0db60b4489981cd14ca0c24207c36704921e3c423877486c30db41b0816d0e9a1d4438087050fba1de489981cd081e14241248ba717521b7c86c440f84922e921b0c36906c20c2c18a8c3f188231145cf8509092e073489b41e18a2e146c4c38473130504560db80cd01960094011818703c20454046813106d643ec207897105da262c000800f05ca25dc16f89790dbe2ac40a087430dde1cb408b84b112ba0dfc1b982cb154a0694303860d0c16260c4c6851b0d7d2ac61988d0e954b06dc06680cb004a008c013818703c20454046813106d643ec207897105da262c172897712fa25741b982cb00420004187830712e643d40a083650e8625fc377872d022e12c43bd89830c1a141424b477b811a131c07b800b047625d404b898108c20eb48ac822307dd103e1b982cb0262003c00082e705d60b841778a3115562aa455d80fd156a183425a81a5061e0c1c552814106ca1d0c55886ef0a0a1cb424b8116834b1b7c150877d0e021e3c41683670566199a08ac1151de20dc41b68369030e008c010800f001a06dc06680cb004a009c09881e1157e06944ae81bb12fa25c40808983081e25cc8a8897f0ef60c5c8af898d0a42060a3bdc77b225d457e06391510042003c0068023004e06dc06680cb004a04c40c381e1157e06944ae89711de20da41b68115081e021a8a8c18700460084007800d036e03340658025004e04c40f08abf034a25744b88ef1022a04044c180f512fa0234233800b22be26041d6915903de07ac8a882f106b215142225151800205043a186ef0e5a045c8a884670889457e1b6897d012e439c1aa81eb131e08dc2de91578bba26228a8c539225711cc4c3440f8202061c4be8131039a08e42db839906cb06ec28f808103050456010800f001a06dc06680cb004a008c0138131030e078455f81a512fa3bc44bb915d21ce025c4c0846106e20db41b4895d037625c4063811512e60c3c895898922a2452c0c1851b0a3e260c3bd897e822b3bc41b4818700460084007800d036e03340658025004e04c40f08abf034a25740dd9157130604540c184fb0a2e147c290898712fe26341b286dd0c1e457c34386b110961c143dd84db081d04560c38023034a0084007800d036e03340658025004e04c40f08abf22ae260c4be8ef122ba439c04b898108c20dc44ae81bb00020604040897f0a0a0d948af82f122c20d6415681150e5a1bbc3a1814308e62614260853f0ae945963ee9163908e1f3a8b0c46106e20cbc1a8854512f215d468784cd0dbe262a8afc32f000225ec0a0834506961d0c4bc898f0dde0b3436d872d06ce045c3ca84ad0a5e1f8e38387e30aad45761a3915d12f50d962828ef1065e0694010800f001a06dc06680cb004a008c0138131030e078455f800106ca0c1c4bd8141068a0d2c1a3874312f2263c87386ef012e1cb408b84ad0a5e18ec2ab87db0fba1c2c38088510f721b2c20784df0ffd455e7788371030e008c010800f001a06dc06680cb004a009c09881e1157e06944ae81bb12fa25c4046851b098e03dc005915705e245748738097130211848ac857503de15141ac515d865e0d341aa8979131e456e36d8d0ea2af0084007800d036e033406580250046009c098818703c22afc0d2897d098e3bc44b8808d000225ec0a0834506960d1c3a18979131e439c37780970e5a260408b8461075a4564245863b07de07cc2df821d0cba124c7ff4ef1830e008c010800f001a06dc06680cb004a009c09881e1157e06944ae8ef112fa25c4080898322aa25cc3bb91568ef714142e8877aa2b30eb400f51578042008c013802512e2257419281bb070e0a14007800d12fa04048aa823e8eef1b9437386e9131a262c4c48507062e182425a85cf090209343e888310eed45561459119039a020411c91498b6e0e62778c18700460084007800d036e03340658025004e04c40f08abf034a) (ReplayFast.packedGroup 6 0xd346014b41968244644d84c13810608ec0ae4bff8a7215d24b0c96113852ea6230853906ae27c42ba83ff098e0e625d3cba7029606840a48027004602340108ba9004203b455245fd8dd211b42fe4aa5850a2a9400581eb04652ea60768961138605740768105011a2ea25e8c55f0ac20e1a5d4c461098e03b40af85110a722ea41c083830ae92ea618d8461098e122458182aa974f052c0d08b5e973f14e42308b5d87fe110a564c6e90bf9258604b809521cd0d5e28885130731052e0d08149022a009c01180cb036e031c006800f004225841ab897d0126064c4df8285159203e40a591329593053452d89d512ce2b240854a5b86aa0d1c1a68a5a95930c440b6874d0e021e3c52984870912277416690dd06ce281436c832b0d7d0d5e5648357022a031c046800d00422d74770846106da020c04281cd04720f6420c844096bb2b241ab81a102920454011800d001e0084770836d018e020c04281cd046608e41ec84191f763ef421382671387260404989c295f31e3c1b34ac9822a003477081a122750d5e08a80c7001a003c5648af906ae020c7704af99b1a3bd46854ac9801e003408a80c7029a0a2c0d0810b071202146848d0b1dbe094c1c349618342052408a80270046032c0db800d001e2584197836906e22b244be8093137e0d541a3834d1806296a564c1a1022a031c0068ee122020412552c66f001607ac11b4a078bde17a24ffc11313c125860d08115004e008c06581b7001a003c4b0896702062d044d881cd1b1a0d5a4b0c1a1022a00340078961020527c62308ba70ae92586063810512c23b824ddc97912d3024c4dd496192c225a46c6496186ae25824b4c1cd12c30e240454357839a362487f41a180421cc426584cf03420db488f83970b1608e20d0c0210e62133c265856d0ad6158c0de8149022a009c063800d001e0684076810921fe020c1ab82850536057c1c983ff08410d5e39884cb01da04241ab911683431cc426784cb0ada06f406381a083a303b40ae414b9dea052a0d0c1d103410d5e18d815c85370a6c04b809515910a6e57c809317a1074639884cf099603c40a6828b2266073c1cb41a1821243fc041814a82f708cc11c859104050536041911d1dbd052e76f81d1072d052608a8023004a032c06681b7011a003400781b905360534165836b21f606b4291853d0a86151c2a4817b029605240d089ad134a268c4cc86db066e1a241ab82e305ba26a44ca8635060e1d0e365914f06cd0d5e4d686db134611cc4d08997156204044ca41a186f60dac04682e505be0bb451681a100160bde0f5826e834306dc4b49107156243da0bdc08d03720dac0d685490a8614f40db8aa5011a0dac87d80ed2211053614d81b9004e008c012808d0e860d4c17b814d1336264c04b899f0a8e11840d3814912c1053617b874306ae0d4c1a7834906e20cbc14d81b9004e008c06581b7011a003c0d08547034e05240a68a61140e27c44df89dd14b627fc36d86890a5205ec5ae857509562e7c501863705a21b2c428870b0f1a20ac1b386670612181c88789b0973f132426189fb08e627f25aec4630bbe2802530c46112c32e9422241a185ee1d0c1ab8353069e0d241b8836d053604540138023019606dc046800f0042441c8a0912921ee1b6c558896912c2156c2ae854303422d7489a865901ea26ae5818fbe92c3008c14d874306a6003c0db80cb069243dc1a7910706ae44a436d8ab112d2009c8a0802106da0bdc1b881b9011a00340d3814912c2130426691350cb205dc8988ef292c344a4883896113562ea43c284670c6e29823c2c6590f0a002a530c10102ee2e7c77949ab82f615d24b0c5bf224a08dc33e86170b2a080c32f87858762128a17bc74306ae0d4c1a7834906e20cbc14d81b9022a009c0118025019606dc00689611336257c4d68999132e264c36d830b012e05b44cf874b0e9a151c230870b0e021e143c7836705a226a417b84cd0d121a142ba89a50a2a26aa4b0c74306ae0d3c1a4837106d20cbc14d81b9022a009c01180cb036e0234006802114c2300c4b0854717fe069a4b0c35706a60d3c1a4837106da0cbc4b04c0392ce281c4f889dd0db60c2c0b6874b0e9a1c2c38087850f1e0d9c1688a0305ee1a04344868513fe281430e85150d752ffe5ff80ed098e04125ffc4610aea03b40b18511020925860db9107228244a487b89610db60c2c0b6874d0e021e3c1b382d1175216fc11c84cd055244925d4ca15012e2732530c74306a60d3c1a4829b0046032c046800d001e29842a38ba894b7296c5034ba983722d7c0d34ba787ae10fa5d2c3ad00152d7e076810294c306dc88390f712c225a416691048e870a6c0dc802700460094065808d001e008487d81ad0ab615742af853d0a86151c2a48a610292052c3a18b5f134a268c239810113412d7e192838721fe0a1411e46598cb215f432e4743836e1d0c4ca89ad133e266400586db012e2ac44c9899703ea0afa3a1cb5f0db628b43a18a0696bf06dc5af828512d243dc5589107057e07bc0054b5f82f20e1a3a1c5bf224a0fbc33e85ff0b26197c3a1801d057d298604681b9035a15242a1853d053604540118025019a06dc0068a61154b257c4d689a513461b6c2818dcb02dd2986007800d0196008c08a829b14c22a9404690fb037206b429e8b5e973f))) (q (q (ReplayFast.packedGroup 6 0x16fc892861f0c2e19f4303861d137218cc50b8a1913e6283436e84ca938b065404981b7011a25844bf89c70202271425689c90db21b9437389cf139a27b6304850713a3155c8b28480939311842fd847313911dde04689c10eed272e36d84fd0d12257e2ab895f0d95132e18686850a0e132a4e0c0f51549257e8a687da8c2f0a142df91250c2e19f411b81ed0cbd1dde04689610eee156c07a8a608eef11844bf89850202260c23989870bf60dc43bb915512e507be5d2800b03de007a2fdc1bb13d90786010800f001a033406580250046009c0a4814b029a04540db808d03c2064c0ca80950bf6257c255856d0982133426389c1135e266414281bb139627945108a1b059a1b7c3068ab1034a27d41828ba69397044c4f589e305aa1834239849713ce14145cf89de935f283c4cc89fe92bf0a144e5895f08c226bc4dc8999037627444f28a210dbe2ac44fa831f068e0e1c3718659144618dc52749d1822627ac4e889f10dc627bc32c8635149f36b4526c1771a5927c60dd838706aa0d1c4f789db0c6a1d0c4f389ed8a2e2ffa4e8c2d50dbe0c14196836713da1e3c3058701137b1df4150495f850a06ec4cc89e1059a27444af8a150dbe2ac44f9831f070e1b944de8a1693a30d541a38a1922b627ca4e5c9d7137227064ec811313a626661a68998937314fc1d484a2935f118414286e70b7e44944af872d0cfa0fbc2ff8355069a2d1a2fdc093037606dc0468961137217ec255855b0ac615b426084cd098e271c4e689c505aa18342398497139214144e0877987fe27c22fdc461012606540c981b7011a17ec4e686df05aa25fc4e38113137626bc3bc86e5139e26f618990f88ef306ec3bc8574935f145c28d89c908e627123bcc4b105aa1b7c29c85451392274431a8743137a1de41458293135e272c187824d86ce1e3c3c887010e061dd4417824d146317bc334474385aa1b7c3a1497f88c214fc1d484448bf7024c0ca81930376023437385bf224a1cb433e8607138e18cc2c38113175226ec4e4864913a21b6c23989c50c3617ec4e741e18042003c00680cd0196009401180270292052c0a68115036e02344bb81e104b60a148ae899912f225fc4c584cd12bd25fe0a581bb0292008c06581b7001e000436f82d5156225fc4bd80a7063e1c741c386f30dca1cbc4c681170626182c25881a493330a140f4826e92ff1b7c0dd8ab112f60c7c1c386e30dd2455c4c7495f83761b9c2df9125070e08e42c4832903b507860db80c7011a25840f090e68bf70c4c280868309971b2c358885110a6210a0f0c977228606ec265898b05aa0784255855b0ac613042639153130a041c4c1898d01da18341968183092e452c282855186ca25fa0f0c1bb12ee450c265898b08c21cb44c285510bf607842ba45fb85aa1b7c29185390a8a261c4c78635068217ec3bc897b0e870c1c34487428ef306ec18f8345070d1cb623081bb0a7e0ea42ba83ef0a36147c8a4455192ee06ec8a184cb13160b542308985096215444c1860d092e11cc27d8bff130d15464c58979130a18e423081bb0a3615d42a2898f0cb215442fdc2930bbe26222a8c0f7135605dc5818ef28997118426685bf224a0fbc2c3848907522ea44c1829ba25626120a6c1b70e621d2407d80fd0956156c2b1856b09a213140a6809303260a6c142872d0bf6132c2a882cd05aa306a2fdc34d14a5154626585510bf61b7c633811318351cb618f8347222d17ee6878779060e306c30690fc8aa330340898c4089972fe40898c00853706dc14d8bd317aa2efc5ed860d05aa125c239850517ae2f3c1ff84f302ee10820a6c731098a134407e80fb0e92059c57e8afb157e2b3c580860d02f20b5436f855108e6445c57f832f02a62b8c18390fc8297052408a80270046009406581b7001a052c165814d0996266c5578a5705ce0bbc0c98b39151e2dba265c2cb05ca0bac17689d512fa259c5a08a02829b052c1658149022a008c01280cb036e00340078021099605344b8895f0126064c04a8993133e17ec396830b062a266411d89908bf711841bf837b0dbe1b844d489a70b7217ea0a6c37f06fa0b2c0db80c7011a133c17382e105de293c5188193012a2964230814d01da2e940af83ef0b062ea20a6c14d22363b7a0a6c37f06fa0534526808494a316140ec4a4d88c20e2c1c4841f03b22ea42ba8d8b0a8a14fc32c8a51149a3efc6878495169d053611d814c94b32cec5bf8a8f14b128c65188a711551293e0db8b5f0126064c5948a4f151e2cd25afca3115522aec5558aa706221b7c19c872c9683064c547c3110dbe1cb24bac097012a25d2265c14b05d60b9408a80c7001a2d7c0858389010a3b820a5c149022a009c0118025019a06dc006802102962d044cd8aaf14ae1cc40ca84ab099613445b38b6f0a121b7c5474b418296052408a8023004a031c046800d00421d244b88093012a264c5a0899e974f0d1c1c34b418e9225c45a08ee101da0414263897100162e940af915903ea14e44cb81130946268a5a0c749168211841b78371069a265c08989a3098214fc1d4857507de10fc2c1848721252d0623087492216020c0428283064610645e88442834308ec041414b829204540138023019606dc063800d001e06840a58ba712fa024c0c989bf12ce03b45af8c1316820da41b88355068e) (ReplayFast.packedGroup 6 0x13ee287817489f313ec27c45058ace0e141bc850489f71b8c2b3838506f2002c27d8a790a0b03b40c144fb8dc6157c1c2837109f630440768da9026a423a27dc6e30abe0e141b880ed1b52132c6bf81a91bce2b842cb8187040609a46aa44f99afe1b8c2b6855f1c3a128c2498c3089970de41b8839f0605125e02d83f886c308245ca429b8dd21b9c63e85cd197107be00387c910261bd20f0c8390e1906963b58199a14e0e920a6c6e30a8a15d20a5c5310dbe18d41a183670f1a1c2c3aa885103321374365414985160734119411589621b7c16883390c720d9c3348b450f210336532817481970dc42af81aa804b009c0118025019603340db808d001a003c01081150292052c0dd814d05960dfc0f081a512e2266c04980951326267c0f789a1099612ac2ad8563098213344d189a9022611cc4cb89a505ba265430687bc83df11841bf81bb0a36131c2ba853f1346044c4cb896103d703dc00541a583c20dcc16581b7018e023417282df05da07bc27c8193032a02540f589dd13f2275450181130dbe27f41b08777065a125c4fd84b50c1a06941878313136228141b285210535125e29f837f0376146c25f829b08be15d2196c14f00150a6e1b981bb0536060a0f5c2ed05be0b941bf82cb03d60cb424b84fb135e27944ec8a21096a18340d2830f136a0c1c11d89f489f713044dc449785da0b7c17282cb13ae278450a8a0d0dbe12d43068ab1034a27cc187823b13650cb60dd848b022626bc4f089d313d612d4306849709f6141430b89df0a721de20f5c2ed05be0b941bf81bb0a36131c2a881eb08c226e42ba89e513b228842a286df0cb2288c5588637065a27d20f5ca0f01ee07ac0054551898e146c17682df05ca0dfc0dd848b022627844e989eb08c217ec2ba89e70a8a19644f786350e86276c196c0f7065a05dc7798ba50016086400f44f985da0b7c17282cb036e25f44bb897913161b7c55890f509f2260c25a860d034a0c3c87744f985da262c04680f709f212c4005898503d70ec40f544f98a360bb44c582df12f20b944bb837f06e60b2c0db80c7065a1dec4b9830f06020694303860b0d762632196c51b06e606ec0c18389053708ec04341ef85be078404689751376270c0f78093022626fc4bf89c683df07844ba89c305be26ec17682e506fe0dcc16581b712fa25dc4c586df156243d40f78983096a18340d2830f12e60a6c260898508e6125c4c3850502a6154214dc4610e5a17ec14d41ef92ea270c23082df13760bb41bf81bb011a146c26385750e5a15144c2898f0cb218ec07b81ef02ee3bcc5d2866f07dd07be1728fbf071a1dec0ed41e186fe0b2c0db82e705d60b8417781e103de065404a832d16722d245b786df15622d6407e8b67096a18340d2830f04762c92196c2ef05c20bac173837f0596133c07e84f908c217ec4c8832d167e2e2c5c18b870dbe12d430684fd13a126460898b51166e2d345aa84fd096a183424b44f985962dfc59d8b4b16f21b7c25a860d156206945ad830f04762c9a0f7c2ef05c20bac17382cb15522aac55d86df156203f487a8ab5096a18340d2830f09f107860f08aaf01262cb20f0c1e1099e03f40f780931656044c1968b3083df11842fd8ab515720cb42398ab683c307840498095165d07865538097156505360a58149022a009c0118025019603340db808d001a003c010814d03c225c44cd80930326065404a8993133e07bc4c886d90dca1b9c5b889a9020226ac4d049918202132c26089a30226265c07a800b12c307d48ac41ef932a07bc36c86e50dce2dc489e89a883df26544cd81bb03de268426584ab0ab6158c26084cd134626a423982d50c1a26943dec4970a0a1de44ce44cb934211842fd832d134a11cc4d141ef9336131c0f7432d88c206ec29f83a90aea0fbc28f824d8b060e620f7c995133611840dd851b0aea151429f89ad13461b6c0898997069a07bc1c38283051207544c889a7061e0cb44d482d50c6a12c4126432d865a05dc244867f07b2124c775432d891219fc24983d91f7507be4cd830506520cb44c88b710f7a0e244ce41e1836e0234398874901f603f4255855b0ad613442628aaf16722d9c5b78b69012a183416a847316ca125c5b5850516ba2d8a0a6c14b037605240138023004a032c06681b7011a00340078021029a07844be80930326065404a89bf13f20a140f7832509960e1c1a689dd022627f407a800b0eef0edc0f5c1eb003d132e36c86e50dce28145018101135627ea0f7c2850376275452d81ef070e1b6437286e7140a44f450141ef863e0ca412041e18042003c00680cd0196009401180270292052c0a68115011a07843bb84cb09822704049808d12c2271c08989bb01ea07ba265c095032a064c0db808d138a132c36c86e50dce04044cc89b9142a285c50689ab896a27b24ccc28513321b9c3718659135627945119135149d26ae37386e30ae2044c4f789eb01ea18d452689aa935f278c0898a1a89970a1419281bb070e0d541a3834d099628b44d789b9143227cc4f08a150c6e0b440808a0d096a272c50885170a6e15d4233846d1412284c28285570fba1f7c38087030f7220bc5188410935f0c940dd8285070e0d541a3834d099626bc23085fb0202185c4f28a21144627d450d8a1d096a44d44e546178226278c23989e68997)) (q (ReplayFast.packedGroup 6 0x1b9c61d859d0dca30f43378b9d0b9e1b6413d85f310361c143f0879310321c0c39d88170e021d343dd8e3b0c162fec39689ef05b606d43dc84b90202048c3bc8a788cdf1b8c39689ef0f721ba461c86e7187602bc60e859d0dca30f42b8838507060dfc1bc877b0c162fec3378c1f0b9a38b43b5825901f20404384800b010a008401880e916ae00640a4476b8dd21b9c0e981cd0b951c2637186e918721b9461e85cd19ea1b9c61d80af183a1674716872d13de0b6c25c84570db20e0c1b887090be609d413f8281178e2d5c4a1822501b209ba384c1b512e62062337c6e30dce30ec39689ef05b606d40578c1d09721ba461c84570cde1c2402f808100fe29e44a182810ed61c8c39287270e021c0c382874d0e761e4c3f0877902491c2633786e30dce30ec3728c3d0ef6182c5fd872d13de0b6c3748c39015e30742ce84b908ae0e0c1bc8259038a07341e98b570f5609fc10a87090ee51dee37186e718761cb44f782db0f761ba461c80af183a167425c84570dca30f436c8e3b0cd617344198c1f0e0a1ea41e9866f8dc61cb44f780af183a0084016866f12851cb63dc86e30dd230e43738c3b015e30742ce84b90dca30f436c838306f21ef43bd80ff01fa2fec53c831305aa19ac396882d04b21c040e289bc8ef71ee437186e718761b943bd8c3c8f7b1eec3dc86e30dd230e43738c3b0dca30f45ce85cf1c761dee30587bc8e5b017c37186e918721b9c61d80af183a167425c86e5187a1b64396877b0b9a250c03f8c1e8f7b03fc5fd47bb89121ee637186e918721b9c61d80af183a16743728c3d185218241cb911f0b0e38c23bbc6e90dce1b942c0862709f315f42e040af8dc61b9c61d86e918721b9461e8777183e17340578c290c1238ec208c587073102be37186e918721ddc60f84530dca30f42e6850b09f200843738c3b0db215c42b680af07de166c3dd87bd12860a042f988170e021ee4208806d14f204042448bfb0c1638ea3dec6e30dd230e427c80210ae20e141c180e9015602b45e385e1184d1eee2b884f9004215b405783ef0b361b8c3748c390eee307c22986e5187a173428586e718761b643de805f08221ee43dd87010e0a205c42585f306c61ad43058bfb0a4303e400540af8dc61ba461c86e5187a1ddc60f85cd199a114c28584f900421b9c61d86d907060dfc1ec88511c5a167c5ab8239046e165c10187bd00be10444bf87b90e021f742ab80af04aa021a057c6e30ae20e141c180e9016602bc29047bd8dc61ddc60f84f9004215c41c2838301d61ef44a148518dc61ba461c86e5187a1ddc60f85cd09f200842af838507060dfc1bc837100360ec40d691171af630c4570810f13dd1dde1c486e30dd230e43bb8b5709f200843728c3d0ada0dfc4c185cf173a19bc4a1802b10a1260e37286e3187a1b9c61d8c290c121ba461c877716ae167c7168e3b0b0226323bbc4f900421b9c372838306fe1ddc4c18e3b1322166c11c838907160aa431849918eee260c71d8e2d0b6e0e244c6c6e30dce1b942b6855f0c4e17fc71f83d91c3612842488c3093071b8c3738c3b0dca30f43048389185125fe37186e7187612c425e8c3113de0ec44b0c0f300151dee37286e3187a0c6428786e91872116c14081b70dce30ec36c83850cd620b441787010e061d3439287df02e6034c2ab8131031e02340658ae08eef1b8c3728c3d12c21b9c61d86d9071230a430484b50a0e1ddc2cd866b105a1c043e784808eef1b943718c3d071230a43738c3b0c120e2c3748c3909f200842e78b9d07060dfc11c81cd0c6217bc71844f98dc61b9c61d86e918721b9461e838306fe1ddc2cd859f16ae13e467a82390b9e17342c58b9d183e07341c48bfb0c62182c67c44f98dc61ba461c86e718761ddc2cf8b570dca30f43bd8047007e01144f78943036a116c27c8c1f0a1617343de805f01ae1c8c38087b908211ef637186e918721b9461e85cd1a4a01b44c644f98dc61ba461c86e718761ddc2cf8b57008a250c02389ef007e1ef43bd897f07120e2c4c184f9173a01ac4c6ca791317141400544f98dc61ba461c86e71876167c5ab86e507060de412c84f9039a18c24c1c6e50dc630f43738c3b185218243748c3907060de46928d290b9e18c48918b9c92ff1b8c3748c3908b61b9c61d84bd036a017c4bbc0d712eb1c944b9c7030e76049a3bcc6e50dc630f436c855f070a0dc428783190aae05cc1b381970262423a3bbc9610ef21dda4b0c6e30dce30ec2b6837f05b61ef4428c73113dd1dde37186e7187630a425a86e5187a18243748c390eee173460f85cf173a1b641c183790cd620bc381872510a233cc3378cf91286160414086310c4e1dac2be8259039a170a428c6e30dce30ec61484b50dca30f430486d90cd620cc382876f105e1c0c39286e918721ddc2e68c1f0b9e2e741c183790ef61dac12c838b07da071471882150c6207345ab476b80be01fc4a181b70ed51ef616c82db16ae011c4f7477b84fe0a045ab804512851de637186e918721b9461e8389183e17343bbccf507da38b23b5c45b01ad1d0e00b800a8e830c4c35a472d8632143c33586b50e1b20b435dc847108919be2b88385070601fc07544f98dca1b8c61e86e7187630a430486e91872167460e859f16ae00fc27c46178e121d022a8c6871b5d1486613853315c1) (q (ReplayFast.packedGroup 6 0x1d344d48aa0937f16142e049bd8dca1b8c3748cc70dce3314304860b194603fc604478190a61e024ddc38306fe0de41b8911700be1ba437186e5198e1b9c66289bb001600ec01e899b006e004c5ca85c912fe2c844ab82d9199635dc6a6827d0326061c86e8da102ee2a824ddc3850dca1b8c3748cc70dce331436c85670abe0dc407680f301e203bc0d48ca3181218ac5508b210a0e18241898ccf135236a43a981370e0e32f442689b989ea1a0435849b59c3a35fc37486e30ada157c25189b3892632c24d8c2db0cce049c41a89af8fca1cfa4a5c5a1129526b629081d89357006400549a9863205d23a0c60b0e81262e38381b50e7e049a4bfc6e90dc625fc2ce898a92ff1ba4371897f18dd03362cf80cc934b155c069899d0fc126862b88385070602b4073499f8e7620c43ef499d8e0a1c9a4cdc56d0abe0e141bf83710e62004c0d6499990a61d524cac56d0abe128a412c83b1049264e0e08db88deb1bd4003499188860f0a428c37f06e20afa2e9c6e90dca1b8c2e98851198d18a631485210c4d263600580ed09e9262e2d18b94930716240ec497f8b3e2dca4b9c6e70dca03f407d862a929700bc67949438c7232c246fc6e70dca1b8c6648639196d21462e88bbc8ba71ba437185d290970e0c1bf837906e2005488b481b8dd21b9c2e486e3198a28ac5ca8c6f0b4600c467945d38b9a174c5dd408b8822022a3c7c6e70dca03dc07a862a8eef160437486e70dca1ddc2e081010f1d1046244841090330dfc1b882c2853b0c0c121408b8dce1b8c64386e519120a741bf837905563014305808b103231e42c1839507b238742498d7e9033022c2b6855f0b060e541ec84a2902f0dfc1bc912c8fdf0fb41ca47e9853a1b8c3728c890dd232141c1837904b22ebc2e78e028f7309a40ff472d857e02ba045c6e70dc6321c3748c8501162ddc27dc59f1bfd03360158cf281171fa437386e3190e1ba4642808b053a0e0c1bf8239046a00543dc8c5d0b3a332c22b84b906f20964005805f0dca322436c855f070a0dc427d80f101f203d40258c77152a35dc0d480d90a120c640668b09032a353227dc29d06f20e0c045825900be0dfc11c80210e5a1b9c3718c870dd2321411a80150f7231742ce8e31199612e400586e519121b64602862b06260b54335882d01ee1c0454a874d09f51fa614e838306fe08e411a87bb802a1dca3dcc37907060a7412c86e300be00843738c870dd2321402280471296282c0db828108b6035c25e876385b625d2045c29d0dc61b9c64386e519121ba4642838306fe2ebc2e78e2d0b3a167c62e8b770f9208e4022894b01162a54043898a853b1b8c3738c870dca32243748c850ec62ddc2cf829d175e075c2e785851c590a7612a829c8f1f15f43144763853a1b8c3738c870dca32243b1860b0c12301463b81cd020202223b1c29d00be071437386e3190e1b94644876312961e3c54a80890a1e0c640e68c0505aa06cc888478f853a1b8c3728c890dd2321403d87b88ec71b8c3728c890dd232143b181cd175e173c1548e3a8ec71ba43718c8508b60a040db829d00be07143738c870dca322436c8c0506260b543b18a0b05421df43bf87010e061c8c3c7874f01a60d9c3dd84fb15291eee04686e70dca1b8c1c2817701fa032c3158b09031a36a23b1c6e70dc6321c25e82d50dca322418986e9190a116c14081b7053a017c0e286d90abe0e141b882a10efa1c0439187390f1e034c0918367011a064c0d68b08853b1b9c3718c870dd2321414e859f16ee1d8c3dd81cf0dc61ba46428399091217bc71d47c98ae215b41c1837f007e2bda3dec01d046d1eee3b186e30dd232143728c890f732ebc2e78e3b0ed7162486147638dc61b9c64386e9190a0a742ce8c5d0b3e2ddc37b894b0dca32243058609180a31dc0e68baf01161daa37bc571070a0e0c02280ea853b1b9c3718c870dca32243748c85053a30143b187b9039a1bdc5d78a950b9e38ec080860918ed1ee66ff86ef0dc6161437386e519121ba42e1857d0f721b943718e031baa1a94707869b06020e7a3dcce090ec71b8c14e82a918091bde371829d180a37fc3728c890dd232142b88385070607341178baf01d6022c4a546ef8b0a1ba43738591043a170a14ec6e70dc61b9414b8dff0b0a237c374837f06e20a74314857d0bfe170c10e82c1015e15dc14b86e50dce18ac3718c870fde1bdc3e4847b0f72383214ec6e30dca32243738c8705aa0c4c30582971bfe16140e288df0db20a743be8701105a19ac25c8c5d0aee07642d887eb0dde1e743b186e70dc6321c3728c890c16333c1898dff0b0a237c3748c850ae20e141c185c30b820814117821d078a03ac6f3894b03c607941408115074a0f6470e47b98c7211d23bdc7e90aed1de6244862a8ee703b4005476b82022a52396c6e70dc6321c3728c890c1618246028c77020203fc54a8a0b0366143c18c8175097a0b6c09387098e9a211c39c45cb8e0a206a045c167048a173c035808b1a4917262e585790b9118c640e87a88c5718c42bd862a8cdf0e0c1bf9065046d02be37486e70dca1b8c36c8c3d187230ec0578c1d08ae12e42ce872d13de06d416d866f173a09ec2e785f310321c0c39d81270e12017c371872d13de02bc60e8571070a0e0c010802d01d6250a384c6e30dd230e40578c1d08ae) (ReplayFast.packedGroup 6 0xdc488b80f1137a03fc6bf8ca3055212d402082d9172a00ec005404186fe26f40678d0707060dc41bc91170dc61b9c3748cc50db219ac020895700d609645dd40418082010c4bf4277996218e4057424d8dca1b8c3748cc70dce331430582970ef235fa067c6e50dc61ba466386e7198a017c4dd8a2b036a12f416d827706c209dc37286e30dd2331c3738cc5019e3024305824d00161e3c6bf42778dc61b9c3748cc5137628ac16d84bd0db21b9466380cf1812182c2f38b21021a02bc1bf8371058618cc333882d0e021df4189829e849304dc2a840cf819e1ba4373837f06f2092413b86ef0b221bcc155427784920dfc1bc82770556112e2c5870484ef093406786e90dc609242b8872d0ada09dc1f785970402179c59086e7198a26ec51582db097a06d43728cc70db20dfc1b886070b0e0b0c31985ff0caa199c31383a9105e0e2464b8703011614cc22587df0a15103e40e876e84ef008420782768e0b09540eb42778dc61ba41248b95019e07743738cc5137628ac16d84bd036a0dfc1bc82ab038a049c39e82550e0a2eec3b7827704211cb612689bb009e206a18bc6e50dc61ba4663850f0a0e2a840808ca284931b8c374837f081e443c5dd8379055607142f38b21137628ac3728cc70e5a328c28389c1062e0922396c24d0a41103e15486e30dd2179c59089bb14561b9c372837f06e2161c40b86270bfe0b0c057810d0dc61b9c3748cc50ada157c6c184a512850c5e37286e30dd2331c18b85e71642033c3738cc5137628ac16d81b500be1b640f48bf1067e09c420746fb90621cea379c5810b85179e126800b01da09721b0caa10a1e26a4384812284bf1e441b3425d8abe0e141b881a884970c0c62d40cf849a1b8c37489bb1456033c00586e90dc6157c1c2837f06e203b43964249821a02ba105c37f06f20aaa0c7cde71b8a081c67c40cf87060dc410580cf04dd03462c185c0819f093406886e30dce1ba466289bb14560b6c25e81b500be0e0c1bf808d031e008406c812512ae0124025873b07c61c0c11a872504aa033c13c8bba831f034437486e70eee063c2c7858507b217020c7ccdf1ad21ba4371838306fe35dc11b818e841735a437186e70dd233144dd8a2b05b606d402f86e5198e1b645f8826104be097469889c50eee071412a8bbb062e103a0c7c20d1729034612686e30dce1ba466289bb14560b6c25e81b50dca331c36c85e700420494005873f0e0e20d4068859b0cd618243058ca301f23022068c6e30dce1ba466289bb14560b6c25e81b50bce0084092873b0e061f7c39c87010eea1d342af8371070a03440d68b211a6235c46b4838306fe35dc0c7823506c235920c7c6e30dce1ba466289bb145612f40da805f0dca331c36c81c504aa2eec18b8249049609e410585d312ae2e54045804500fa31bc55083c70a1e05cc0c785568bcf0dc4068838304de270a068cd691ae226ec37486e31202273412d80d113921ddc2c2825503ae08140f187650de6203c2f340d1811a093437186e70dd233144dd8a2b05b612f40da805f1202008406c812512ae0124025873b040a0f1438181e30e4a1da406886fb089e1e8c1d149cd8dc61ba45f889c3138b023437186e70dd233144dd8a2b05b612f40da805f0042036409289570e7609cc3818725019d270e3bb8255047d1dde66f8d690dd21b8c1c1837f046635941038b948a17142c2ab454f80121ba437186e70abe0e141c1837f06e2006c00e81ad046e08cc590858f0b0a27142e08cb1174a043c64b80951a61115613e802b0dc61b9c3748cc505b612f40da86d90ae215b439d876d105e04941b183ef0b36084c33481dd0c66271a1b1c0090dd21b8c2af838506e22e9400d8c9719b606b404a8b20849b1b8c37386e9198a26ec51582db097a017c3728cc706f2153c1b1831906260c5c5508c09177605dc080836500f6022c4ab845512ee00b40158c6f172a09343e4454f8dc61b9c3748cc5137628ac16d84bd00be1b9466386d9070a270c2a7850f0a0e142c5508ca3011605dc080808100fa30245dd89570c1609e43bb80cb16422734335859b12ee00b40158c6f0f922e524bbc1b512ed273e39d88310e4927360da882f106a1c0c38387250f221cfc06983670326048a3bbc6e50dc61ba466386e7198a0404604860b1456006c0098019071227246378777005a33e24e1c6e30dce1ba466289bb14560b6c25e86d91386006c00980191392166c4e686690cd618cc30389c71381273637186e70dd233144dd8a2b05b612f40da805f0dca331c2af838506fe0dc441688350e021c1c3a6873f1352048c55081770e5b06a4590810d0e59272e6518101181127262b8856d07060dfc11b83ef1035271e37486e30ada157c1bf8371094e0b1c6588111015d270e37186e9137628ac2b6855f070a0dc40d68b211386271c0878cb1138a128a4e3c6e30dce1ba466289bb14560b6c25e81b500be1b9466386d90ace157c6b9812313821ce430387010e9a21144d486b115421a040bb84f71ac2137c65e49c38832270a4e2c6e90dc615c41c28383076e005c1d88c9701d231bc4ab802d012a336a4e1c6e30dd2157c1b88385035a2c844dd8a2b082227040878cb108020edc4ca49c18dc61b9c3748cc5137628ac16d84bd036a017c3728cc71afe048c304860b0e72328c60487010202))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c5de8ac3177209245d1404187b6013201dc13b026a2c7201cc6e90dc6033c01c8aa10a0a05c43a180cf0dc61ba401c8aa10a0a002c37186e70dd2331401c8aa1007601044b98a2b036a05c401086d9097a26c4319856d0abe0dfc1b88015058e129c13b417180821b9437387790dc61ba401c8aa1019e25cc282817100161b8c3748a2b0ae20e0c1c280cf01d6255c2a78b95103600ac1b141718dd21b8c01c8aa10202328c18b86e7198a25cc51582db097a00ec36c85710ada161c24083970f9e0fbc380859b105a19aa020ce0900771b8c374803915421b9466386e7198a182430589ca8073033c37286e30dd2331c3738cc50ae20e141c1837f06f20dc401d80eb222e255c5158039011601b466b802b172a1044694860b181201042e98d2480830e0c1bc9122807315c406780390ace108201dc6e50dc61ba466383190a1e1b9c66280210082328c0cc8171145612f401d4171833200e437286e30dd2331c18c850f0366033c3738cc50db215c42b3838306f226f407f8c0902e21d3c3a987030e0e1dfc42682a10d6a071412c86f2833300e437486e30ace157c1c283710331010601c86e30dd2159c2af838506e201040ccc13103522c8409b84f31979010637186e70dd2331425a8198807301040768038807706cc16d81270e1205c201cc6e30dce1ba46628039194612d43728cc70c120a7c02081310632143c0d981670db205c400581050e9a00ec01e8701172a25fc41682d90cd500e614f8041007203b437486e30ada157c1c283710016004c00b81ad09462c84658810f145626f424489b4853f01040768039053e1154005429f8dd21b8c02081310a16328c27086e90dc60104098850b194610b43738cc507060dc41bc837f222e28ac16d84bd0ae20e1406780eb12ae0a7c65e84ef0dca331c18c850f03661b640158171172a1d34380882d0bce166c33586690c0e18cc30245e78f92002a285c6e30dce1ba4662838306e20de41bf9117145612f40ccc6e5198e0c6428781b30c1205c40cc874e885b1b8c374838306e20de41bf8039222e28ac2b88385019e03ac4ab856d0abe002c22a84e100562e543e4854f0b62128c2168cb1021e2c82270c6e30dd215c41c18385019e03ac4ab8cd700da0e243f444558dc61ba41c1837106f20dfc88b8a2b0ae20e1406780eb12ae15b42af8c6f103600b42a784a3136633b214fc4d3053d10b62af8371070a06b437486e70dc615b44cd801b003228ac2518655138d0a7e02081670abe0e141b8840501da057c0d680b70015092e1bf8371057e1654161404187e21ba43718041197a1b8c37483710abe0e140d48b210a5604dc3728cc70632143c0d9837902e21d2c38587d709c21a04343824a8083366414f804100150d8618c850f0d621c34333429f8dc61ba41b8855f00720e140d48b21026a316c3728cc70632143c3738cc50db215b41bc83030d020a7c65180f901e63024515860b05aa12f408786b11962211425287010c6620b4333429f8dca1b8c3748cc70632143c3738cc50db2182425a86b11092066638187d10901010637186e906e2157c01c838503522c840c380cf07060dfc1bc81990082022c20089a112ae01b468280130032445c66b82330bce28aa020c3f10dd21b8c1ff8041192d066601c81990072061c6a041998dd21b8c1c1837f06f20dc4009801b0032445c51589c9021e04344e38585196202bc2c6864d0afd010637186e906e2157c01c838503522c84099818b030e033c2b8838306fe0de40208843108a212438587010e061efc3ee81990026006407591170466255c5158b9508aa206a0ccc6e50dc61ba4663850f0366033c48086e7198a1b642b883850706039c6828d3712ae004422780070aae10b437e84b109720662020c6e30dd2033c3728cc70dce33141c18379008209645dd829f041630243058dc5048e34a214fc3190a1e1b642b3855f0c0e26e2020c6e50dc61ba466383190a1e1b9c66286d906fe0de43a086b5226e302201cc0410e021d3414f8d7b0dc61ba40678379070600e412c8bbb048e359201cc66f00821c043e786e50dc61ba4663850f0dce331401c838906c2328a01cc50b0cde01043808739071a022c37186e9019e1cec03689570dee00e44d6473b819e346a39cc6e50dc61ba466386e7198a328c30484b50f9e143c240466f8cde1cb62c583968de710842e9808a8cdf142c0e280410e021df43a686e50dc61ba466383190a1e06cc06786e7198a15c41c2838313520a8460486f312ae039c009872d043608bc07c866e8e5b03fc02746f38dd21b8c063806b0de62eea150c60b05aa0a82379c1cd0aa303fc028450b80821c043a686e50dc61ba4663850f0366033c3738cc50ae20e141c180eb12ae142c65185510c1630244d4806b1776073437980ff10351bce06786e30dd215c41c1838501d6255c3728cc70a1e06cc02087010e9a26a403687e90a160e2465145518dd21b8c0208701108a1d343728cc70632143c36c85510d61179e0158b948aa31a0437186e90dca331c18c850f0366159c2af8171026213d426e8cbc8a171b8c37487cf0dca331c28786e7198a0d863049138853f1b8c37486e5198e0c64126c50f036605d2020c6e30dd206cc3738cc50e72010451584bd05b6048a020c6e30dd20934604882d0dce33141c1837f06f2) (ReplayFast.packedGroup 6 0x198c46f8d77187a1bbc16340f7807207ac07b85ef19e903de0f580ef19e60f6407b41eb83d60f6c077427785b208520f5c0ef04ba1b9437186e7199200e41c1837118e6167407b8d4d03d6013410d8ddf04c216c20f5c25d070a15c41c180e70b161cb41ca807f0a42076a07bc6e90dce163c4df40ef8dd21b8c372857107060e140f580e912b603bc2a785830dce0bdc2c885c30ada157c1bf84450e0607a44ca812f0cb209dc51740ef8dc61b942b8838503d609742b6855f06e203bc1f786ef0ee606ac38640ef81de1b8c372857107060e140f580e912b61b9c664803918e6167407b8d4d19e6032469040f78dde0bda077c25d0dca1b8c1c2855f06e203bc07b8b2281df03bc2b88383070a07ac07490c70dca1b8c2b88383070a07ac074895b0abe10fc64d80951a9210946a243d3897a116c14081b70b3a00b406b83d30e561e643d540ef84ba03bc00540f78ee606aa077c6e50dc603dc1c2855f06e205dc07781ab164503be01c86e50dc61b9c6648c730b3a1ba40778995145e1c1c2e983630e0215ec2e040f784ba1b94371800b01de28bc37186e50ae20e0c1c281eb01d2256c02f80390502116c3738cc9097a15b416d897700562e641b8855f02ee06ac59183ef0b0603dc4ca87092126174c32c81e9087e1c0a0f5c6e50dc61b9c664803900421c2c2ce859f18e62e643908047008a28bc4ad82db097a116c4bb86e30dca00e43738cc90e16167c5cc81eb04360bda0f5c05f00721b8c37286e719921c2c2ce8c730b3e2e64022895b008e097406781eb0416041c282810a83d71b943718389191201b40f58aa28e171c2c1f687068e4300e437286e304fe0a045cc804512b50bde2b8855f07060dc417b470d8e122c8a385c6e50dc6157c1b88385035a2c8c37486e70e0e172411287098dce1b8c1bf8371132a0afc32c85d28e0f1b94371855f06e20e140d68b2304ba35346bb81870ee6368212ec55f06e2097400a80170ae20e0c17bc44504de1c0a12ec6e50dc6097463983850ae215b42af838306fe0dc4074895b05ee007409781ad145e2c8c0168cdb012616c61378bf685ef00e437286e30dce332412e8c730b3a15c42af82f71a9a385c2d88e25087e109c64d42f78ae20e0c12e86e90dce157c1b885c9088a0bdc381c6e50dc6326c01c85e117ed16c637186e50ae20e0c1c280e912b600e43738cc904ba31cc2ce8d4d19e6153c064858b072a1064690425d8b621b94371825d19351bce3f2872884bb002437286e300721b9c2b6855f07060dc42f08bf704de212c0fa801d145e30f43c2825c8b6315c42af83ad088914ce140845b01a50d8e37386e30b1a195213bc6e50dc60dfc1b8827684bb129c12e42a192b603345cc427785861bca067c587019d06666bb8493196d05b62448396819f05b40cc80cf0dc61b94373856d0ace157c2448ca50c4e18042ff84a1196e26342398cc0833305b437286e3070a15c41c1837f0ed609dc00e801b002e08cc074895b033216041b142778dc60a84373856d0abe09dc251865904961952150c5ff04ef157c2b6827709421b94371837f06e20a8213bc6e50dc60e142af83710a6505b637386e50dc60e142af837102da09dc2d884890c4e17fc29986e50dc615b42af837f06e21284150c5d305862c8c61e899b05411c0637386e50dc615b42af84a304961bde61e865904b91bce12e8c3c8a67006c2e985328b6305b413b86e50dc61b9c1c2855f06e218a42ff85b08cdf002c2f3c0ed060503c6078800a8b63174c591800b01da06a20b6c411083205b20cdc5ff0b0216342bf416f8b6215fa0b6c0390dc61b94208807f12b6116c14080811546017c1c2855f06e205bc098877301da066c1ad8c9b02da14ce0d68b2286b715c42af844283370e142b6837f002604bc244810482db06dc04a853301a61c843938853103a1d543a8819b06b605b20b7c6e50dc6179c66083850abe0dc40b781a91645179e2b3855f09e505be01c845b050206dc37286e30ae2157c281813702de36743a688470e46034c214808d0886326a2a7c0390dca1b8c2b8856d07060dfc11c83ef1732252c63941998dca1b8c3738cc900720e142b6838306fe007400b8235025e2e640668a2e819f181c0cc877300be1b9437186d90ace157c1c2837906e2002c3c781a90a9e2ef453483190366143c0ba87530e0e21343588681060613d4067454f86e2157c1c281a900721b943718e030b9e2a8c59185d30bfe153a2e9c6e50dc61b9c664856d0abe0dfc1b884a5058632dc05786390226360a2a7c6e30dce10442c9865710a21b9437183710abe0e140d480390b9e2c8c2b38d991ada04dc0c38cc11a8213cc1ff850b84d203120ccc773033113861ed839484bb1b9437188df04ba32da22ac7e50ea510b62ff857e86c71ba4373858f0b850c5e1ed804e8543237c65b8a2f04bb04446c1419986f20dc40cc830300720e7c30082490b2e163c6ef85ef1bc509262c3857e8333159c1bc838503061b9437182490332097401d8daf05422a8c54f8687151100ee01d8a9f151204fc52542a1849206642088243048200e437185710ace0e141c1837906e2108412c8171019609bc377803b053e369201dc03b15ea04dc62c429f8bde368213bc38306f2162412c42498dca1b8c300869a8333159c2af84f482e310dc20240cf8dca)) (q (ReplayFast.packedGroup 6 0x1a6c1808699047e157c2b384f30ada16442bc83850ae20e0c3e7821b04aa0fbc07580c107fe0e523e7c76f0dc615f437285e70d360c042af8591070a0e0c1bf8371047206a43b78269047e00641c18379017a036412c45e78ede1f3c2f389aa8f9f1dbc2ca85910f9d179e3b7837906e209a42f382428f9f35746a68d590d861f3c01c47a98e96319c2cf8b688edf15f437286e30f521dba3e7c5ef1aa11f2626e84d91b391dbe3b781e68f7f159c2af84f08edf164c2c7837106fe0b043a680af0abe15b425286e70f7e38dc7258d87092a1d3c61785df0b3e1dbc5a747bf815e1b0c70647ab8dd21b9401c8cbb0d0a314a0f3c1e70dc615f437287a98d361e9e180839f1ba91e8e1d385e90f1f1df43cf47858c122e123bfc6a50aee1a3437587ec8ddf42a482a424b8dca1b8c12586ef18a21a0c627477d904e203a3bcc0af0bba30b2381c5cd0115092e37286e30e0631320f3c24b03cd1dbe6f781c3040a4302125c6e70dc615b42af824a8e7f1ba4373873e8df3001c37c876883cf1ba42b6855f06fe0dc41608df309421d343b780af185a383446286c30bba177c0f38dee8eef15dc00386f90fe11dd63b790991c411dbe248909c8ec732645f085df19251c2e37486e30e162f72125c24b094619623aac6e70dc600e465a859d18d11d4e610863719191d3e37486e7195a18dc616474b8dd21d2a3a6ca771ba91bde37486e70dca1bda3a5cb89212e319238ec6e70dc600e44bf871d0b4231c23a0c59f0b422f6a39fcbed1666168c5ec473b8dce1b8c01c8cb50b3e2e3239cc3a70e57001c3ce883b0dd91ca637486e70e5230dc60c859f18351ca637486e716a62d542ce8b488e4f41fc0f24723985a2d3c2cf8c2e8e432df45bf859d16c91c7637386e312fe2e5a386c6c30bd50bde37386e305ed1c2e64885df19150bde17b870b0c6e18d45e1470b8dc61b9c17b80af0c722fa2384c83b1019079e85481e68e0f16745c5470399521a1465547018fe615da37bccc31726168c63646ef8d121a1c02146b3853632fa310c57907291866697840d1c8517ce2f185e10071174e0e190c08b6316c4497809f127516c604a80971595153e63f8c7b0b9e2eb2298c57720c60e8a286c187014e001c83a871c8a1706cc16b81268a0b1864310857e89f71b8413f85a10be5126e14680e687a317a41fc87b510290d8e29d86d685ef2f148388be685ab11c414a80e88543119c289857484bb11bc07341eb8dca0ba430e867a834b0c6435941998b061fba0bac5590aba1082097c4c10a7e11842ba40f9836e01b4286817481ef0b6c25e8557133e048a078c6030d35010e0788043001503360d281e480871b8c372838506fe010c2b68013025e28bc00c80cd01a2157c1b882bf187a35b408884a3196d03c606680d10b061b9437186e90dce0e142af837f06f20dc4076899503522c8c2e9858d06c619642e1860314a60a72066c043011a1b9437186e7199200e42b8856d019a03c465284b501ee16742cf8c7317320fbc022804700421c844ad8a2f036e116c3b180d481ef033407b40f1819a03c407bce170dca1b8c4ca819881e30334021808d0dca1b8c3738cc9007215c42b6859d0b3e31cc5cc83ef071201140108721008e32244ad8a2f08a606dc16d84bd12ea0352066c0390dca1b8c3738cc9019a31cc2ce8dfe81df09a412140cd8dca1b8c3738cc900720f6c07780cd0b3e2e64021801b0ee60dfc1c182370086006c1cd86e50dc60e142b6855f06e206a40978b23145e06c417b83a90a150336021801b07b603bc37286e3019a2e64021801b06fe332c37286e3070a15b42af83710ee606a46bb81eb0dca1b8c591804300360e6c1bf8371021a0bdc61e83a914a60312066c0ef0b161b9437186e7199200e41c28571070608140ec81d701e228bc066895b01d601fc00580f9073103be37286e30dce332401c838306fe08e427d8b9880871b9437186e7199200e41c1837f01de03dc02180d11a9a16742cf8c73173203ee1ed823881a31ba4373858f019f0f64068404381de033c1ec80cf01ee03bc37286e30dce332401c83850abe0e0c1bf83710086167c5cc8239008a011c4ad8a2f035a2c8c049809517ee326c82983a90ded010e06786e50dc60e142b6837f01f628bc09780cf01de1b9437183850abe0dc4021895b035a35dc5918187012a368464d80ed174903ee12e802101f5097607b86e50dc61b9c6648039070a15c41c1837f01d208e415040fb81de0f6c67940cf81de0e6c37286e30dce332401c8c7308ae167425c849b07a21ea440e873d0a0a332c0678a2f05b6049a067c6e30dca033c60580390dce3324639859d093614146658457097203bc1cd83d10f4e20c43ef86d9070a157c1b880ff01f606b46bb8ca515462c8c0ca85090aad033e24d80390dca1b8c3738cc918e616742828ccb019e38c422b84b901de0e6c1e887a9103a1cf412e82d50c1a049c6528961145d141637386e901de163c068449b8dca1b8c63983850ae215b41c1837f004203a44ad802d03d704bc51740f781ee1b8c372857107060e140f580e912b606dc077839b0ada157c1bf8371025e06b45178b23005a00ac6398b9905ee0ea464d8703012a34c40868a5318790bde37286e30dce332425e82db019e0dfc1b88cb7021e14c46bf81230e6e214c3ea849b0c66) (q (ReplayFast.packedGroup 6 0x1b7c3344173836605ca365c6db0d95199e36f86668d5f1b7435741c9838207220e5c1c10395071e0e081c681af06dc06b40d3836e034a093c1b5024d048e0da8122824b06d409246b18dba1ac235ac6dd0d691e263cc87888eaf1f943ab40078f16001a39ac78b0e691c5e3c5871688bb1f6422e47338fb21cca38ac7d90e291e0e41887828f0f211c3c347e7902620823a3c8130e8d1f8641388028e27209c38947df90761fda3eec839103d1f6e41c87f48aef1fc42bb45578fce155a3e0c7e10aad1e563ef85568f271f742ab46fd8fb6155a22ec7c108b90d9e3ca83668ddb1e4c1b340078dfa001a27dc6ed000d03560db80d483cb070c0f241e38386078a0cec1b10339115e22b84fa86c71b8c1b148438dce349a24dc1bf093509760df825c8a6706dc299414985ca052241fc6e521e120be172910e81d706fc07540e5837e0392074c1bf01d1039e0df80e6830706ec0c141ad837206b20d4c1b9035117e637485f88bef1ba42fb45f58dd217d235fc6e50d7d19fe373867e8daf1b8c36b467d8dce19f233dc6e70cf519e63738678834f06e40d341ab837206aa36ac6e30da91b4e37186d28da31b8c36846bd8dca1af235cc6e50d711ade37286b685ab06fc16a436586520d92416c3c50b4920a6109879186ce1e443b6c8310ed91e5e1b3855714c61e5a40ec17702c51e363c6836690370d9c3cc8796902f03b40b2465d81b202fa223c4910cb91106223855d0881143602c850c901f016c84f47eb8b0615fa3cec403083209623bac1c301991d4e178824504810b061608df28e9709a400c80c485ef17bc47f42c18582032c37386e30ada157c17b860320b50bde2b6855f0946157c2b882f7088a1d2c20284d30ea6361c6ae8493102d1d4e3a987748e971d2c3ce465d89b2422a17bc56d0abe0de41b8865d05ee09a400c82430606128c3f584230f391fae202815901891e7670787758dca1b8c6b6849321160e9c3ce883b0fd615dc479868311e919762b8855f06f20dc421e82f704d2006412180c50606055400542f78cba0b0617b82c10ea710ac6a042c185821d4c20284d30eea422a3a9c55f0ae2111417bc80f05ee3752160c2f7058215c42af843d0ada1284407874b10321cec70642c18ae2157c21e856d06fe0dc46f58ddb084a0b04250873b8e761b9c37187528e971d2c2128d48902f10ac845480f81960dfc1b882c3101b09a400c82028f4f1e9c1cf47f38602090a3f7c26f047d0bde0ee865d05ed03c61cf83010dca1b8c07847798d4a38c23aac0391bfe17bc701470b8d8600e217bc56d0abe12840ee86e906fe0dc41608df305ee096c3a687750ef21d5217bc1dd0ada157c250837106fe0b0438585f305ed1c2e6f9856d0abe12843f787750e151fbe0ee837106fe0b042b6855f09421ba4211874d0eea1d5405785df18591f5e30186988cbb032c37386e30ada157c1bf8371057e19723d4c3010d391e9e37286e30602092c34e47558e9a1dd4377465d8946197238fc7d90e3d1d3e24c83a68e832b6404a893e8e771b9c371873b20de02ba39dc6350c7630920fcc1f900151c8600a800a8e0f2b7c04a89408bcf198c31f45a38d4a18422d0cb01012a2522265c6e90e42132c2d1859f18bd132e37486e71926168463043b9874e18fc3d083b5902620a20f3c813107d032e0f3848b0196165c1c1858f06fe0ed41dc8237002e0f6c1de43b98bce0234065859706e20e0c13782430f4e032c2c983710b2e0dfc16083b50bce02341c1826f03ce122c2c783b905ef0bdc70643b98dce1b8c2f982611bbe37ac6f786c3007232642cf8b80876b179c04680cb0b2e0dc41c1826f04860ee43b984cb1ba90e161c2855f06e206b2125c4ef073d079e06585930ada157c25281e70bce0234065859706e20e0c13786e90dc617cc3a041e78bce0234065859706e20e0c13785930ada157c0f3824b0bce02341c1859706e209bc2c7837f046e005c121859307560ed41608773099637ac6f18ddf0eaa17bc3a741e78bce0234065859706e20e0c13785930ada157c0f3824b894a1c2a0f3c5e7011a165c1b8838304de164c2c7837f07560ed43838ddf1c66098416082f6819715b42af81e70b2a12842f3808d0afa1b9437183850ace092c34d8699060213cc06587750abe15c42f3808d088a10042ca85910f5207dc0f6823b0fae1fbc39d842b0bba1d3c71047ef8856385a3d4c5e7011a08fc3d490b70fda2c2c049894c8497079c2ca877503ce1fbc12181f903ee15b42af85950942159c4c6855f0ae2179c04684450dce1b8c202824b0e96392c3a9c75319211fbe0f385950eea0de41b883030ada157c0f38595094215c42f3808d088a1fbc0fb81f904761f5c3a5840502b6002a3ebc6e70dc632446468c210fae18dc71f47ef86f20dc4181856d0abe079c2ca84a10ae2179c0468445047e1c2c3a58401080a42dc0ac87a90fdb025c04f892c8e7f1b9c39f47218dd21b9c39047238dd21b9c39147e989de1a623ebc6e90dca322c64785cf17611f563418e468f531ba43718bdd0e832f942ee8be88e7f1cfc3a08b350b3a2cb2383c6e70e0e1ea23a5c4290856384a383c6e70e96425c38347d196022f6c04989488edf017483645e79a821dbc2ca837f06e20b0c2f347cf90761e741d145e78ede09a400c81fb0b2e1b8c2be86e50bce) (ReplayFast.packedGroup 6 0x15ec34c8dcd0496100c20386e30dca15ec34c8e030cae091c20c8d2e8caf070455f85831c6d092e32b84d31c06159c2af87e909ea092c160882d0b16264a416c77b0aee1f6c3e5882d0b0615dc3e5877b0fb6032c6ea8e0d1bfe382400e84790bde198c2458aa70b4920b606585811baa38346ff801d08f217bc2458039078218d441647e98fd2383a32bce0f0dce032c371857b0cae195424584d30dca15b42af869b0fd20bc4251855f06e206a4156837f057e35b45c08d9916fe35025c0c4370e952dfe0c38059028e451c08d4b79a0fe41f23f4c57b0dca1b8c3f44b77892a42425b9c71f014d2dc602c90a296c705dc0af4b2d86f20dc41814b1d883210023e7c4270f9e125a0efc1df0581276e2f78c808ec700741e041df965a383c0ef8e0313b60f142b8855f163a1d8c221801b0dd21b9c2f788fd0196159c2af905d217e1df43ef8a070b4e096c10287f303fe0e7c2798d9109b632e20efce0313b60f1406586e90dce15c42af85ef163a1d8c47e844300360f04245857f0c06417485f8e2b0efa1f7c4128a070b4e18fc12d820503be07fc6ed4ae1819615fa265c59b0f7a132a4edcae113b6134c5b18b2d1c1d2dbe20384e096c7032c37286e30afe1a74300860306022d8c1cf8dea96cf180c2524ae1878a0b0400e80cb077e2d9c5708b6b8ae2157c134844296cf0f14160801d01960f04326857e96bb00545ae4b638cc638225aec21b009d1ef6065838306fe1ef24edc3c5104e37ec1e289db16b91ef61df80170f79276e00283fb072e276c3d94b5d96ce0e5a596c3c5165a00e45b18683072e2d7437488f716cf41ec4edd08513b52d9600d83be96c71b943748b2d11fe0f14701877b0ce2209c2ea4b5d8d021efa5acc48b08f12cb65ae83c50b3a17bc16080cb0ae2157c3b1844300360f042458b59165918f6361863c96b3070c5ac82691bc52d6637386e3116e177c481476381962d643b14b1d8196108c5ac8b1c96bf28442ed4b5d8bde389a020c01700812d6e10481e296b32d1c1df4b578436075a3fec1e321561ff25aacb4700150cb6004837906e20cb41814b53848a07225a8c9b508092d360c380a6969342cc1d14b4787060dc400d801d04dd2d062bd869a967f09840f14b3b80b242b259cc01707812cde0769064966b090c37286e30ace157c1bc8371060613cc34c4b338d761e4a3b1cb1d0dd21b9c3718762966342ac82a4b2f89b211e2596c4d921212cae2ee8bee8c9b193440c4b298386417256ec3ff09e127a64f4810f15b925ce029897290a7014c4294991817a12944c84b279c6e1b0c7194b258eb6415c0f24b23a17e1f7c2d547cf8f9e1eba590c21b1611262e4c58366963b17cc37486e70dc62fb42ee8bf4961300540ff473f8e7e17cc2654b038ee606a2580cb0119e608246734b01840e083c6ef4afb83060c940834af78a360c7c0c14af5851217e2570c01d04052b3e1eb8396957f17bc50885d89577198c2d34ab5878a1712559c0c5017e2ac614380ea895314fc2544aa9884a0fe2553c3c507812a966bb8d75070d2a8e03c87170f6d2a8635886bb15f12a5624a84749457161411783e31456075c1df828f13f12a3e15a81e4951309148464a79a0ae078a421c2ed108529de0d480c494e30c8c141838694cb1a8434d85151431298e14785f894c30ed43b34a4f8b22293a52dc6ad0a021e5a4ebc49513ad296624883a494a714642104a4f843a07fa526c58b0bfa0a4c14781d694630a8c0ec4a2f88f6134c23b4a2d88d6126a515c585045e0f8c2e24a23803a006c79f4a218cc2189a2e8c3f90ba217a20bdc17b03f528761f6911e94371a8434c83210d7d286619386be90730b8c33d42c9884e20e2162c2c906d60b1241cc8390745285e2c183d907292856176867a9427082472d4a118ce21dea506c75912ad036e06d808294170a943164a09a166272a501d0b3074d27fe82f83f893f711a42fc49f988c617e24fac3fd13e7210423b49f1840a279a4f7d0b3074927b62b584a493cf17bc2d449e38cf617224efc6010b0215fa4a4c4db1291276e23d847693b300744df49d7856a046a4eac3db072d274e1ea83be939b163c1ec83be92af081c4ab49bf8b1e26fa4e5c425074d272600790ac938f0ad482a49c5a10a11e23abc75706cd270e1e2847b223d270683383fc90ab2d1442a49bf87b20f024dec407137711ec1cc49b98b06447c1ca84bf0a3215d24dac4d308f126ce33085c08f0f1e1c57c49b1878a26b623d83969353081c2e949a187960e924cfc2ad040a08024cdc8450aed265621383f920ce0e9a4c6c2df058525fe23580e892eb0a9c0ed441f883e0e624b9c0c900ed256e1078957801e07224a6c48b08460f0a4a5c4db077e0f04211848b12930ff442087f692870cac35f4941878a108c1df493b880e237e23d839290a7032400686f10e2601da428c20504b607fa425c011039109263008248909305dc04448478b160e62422c7cb08e920ee84387f690730fe4418c3c5104f101c1ca482189b61fdc42083fa903f1804864481d81da2072409c3db1007005c02547898f12155a3fbc4db08f11fd621383a68b97172c3e0414b8362052a1b0c6dd06c103de0da80f68fe306cc86747e583664372285c4b70a15069636e81a48fb306cc4d4479985ca43fa3c5c6e7224919ae36f866a8cd3)))) (q (q (ReplayFast.packedGroup 6 0x14845cd407d8ae2159c701808b0842017c01c80430b9e0b04078815b0dce1b94371808100fa2b0c4db8937021a043c1e980af176e2eac32683a90712189c5d980bf176a02543048d5481eb15c42b38e030116108402f80390086173c07886e30db204c425c836500fa2b0c4db8937001606c40c3818905b60a0429980f50de62e6c1898366897304c402185670abe13cc2d084b90c1237ec02e8e0301160b0407880cb0dc6252c26d8389193d16866fd805d058203c4065856d0abe18cc25283c30846132e24a89488973159c098855f09e6010c16c8dfb0dc6136c54f8a2705b612f41b044b582b62b8222ec7df104a16ac4cf863e85b30b0406882d881171de4045418f848a1ba43729059031d11460e18726876f03c4005435b8bde1c2a196c20d03c50b666ff80f105b21dcc3e442d982b6077c2b386810abe13c46fd82c101e2032c37486e70dca1b6470185ef00721eac65c8cbb11ee1b0c36286c70d521a9435390bf20f615dc84487df210a12d400585a9065a0b6423c8a990cce122c0d98835106e0f0c3f1881b0846102413e845c81e30b04078815b01961ba4373801d06b60f3c1db83b10b8211446ef435b81e2007400d8d3b0ae20e0c00b80e90abe0dc40d6815b01961ba4373837f058e37ac1ad83b7076217043de8ddf03be132c38e87290c6e16821adc0f1003a37ac1bf8371058e006c69d8dfb06b610a439d40f181e2034416043f38386126415a80cc81e30b040ee8dfb0ae215b42af838306fe0dc400b801b0e6206b4074823701e20f141d683b1079e0b1c1f984b91a62336c6ac820d056a153e5558b4f021e265a25cc37f06e207741e782c709721c8c2a7820d19fa0ad466f454f956e2dec04a893489730dfc1b881dd058e15b439886e70972153c66f8d83041a18e43f4454f856a044c0888cfd041a25c225cc6e90dce10a46118b4b0b3e30921f9c37f06e207741e782c70abe06b4373838306f235345528e330e760ad405787410c6a1c1a078c01b03ba37ec0ad83f3079e122c25c8d4d01e2016c71b84d908f21f1c3d8882707f512e60ee83f3079e0edc228c38306fe005c11b873e87e70e0c1bf81dd002e08dc00d8371058e0fcc3a6872887e7070c1c1837f06f20dc46a68aa51c660ad45bc43cf8dce1b8c1bf8371057e196217bcc57026a2a72125c0591699082e85080a4831f1ba4372854e82b7162c0c7815b06fe0e0c2db823907b60b020c7c5830b16056c1c1837f046a08e400a824b0af60b043de8b6b0ee62cd20adce03105a0bdc0c782c10736162c2bd80cb0dd21b9c37286e3198632545c982d902b618cc32a83a918da1bdc25c8669106618c41058c830b0e0fca105c451079d056e2b8824b0abe1b9437482f7031e325422182c10b16161c37286e917261b9c66180430b06056c1c683db07523284657820b0c6a37241078cfc82b7160c00d80430af61b9437186f7164e002c0ad869887e71ba4372838b071e160c37b820b19410bde17b824b1bf50bde2c38e090b16380c160818f0b060bdc6ff824b0dd215c42af86a507e637340e0905d0efa281c3818017003a006c580844316f91c0e12d80cb0dd21b9c0ff8def04122e44304860b170a14845a145f380ba0ff21f9c6e30dca15ec34c84d30d360c044c9876f1b310bde2c38583031e380c2c5824b0af61b9437185ef0b9a37047128e3103821a9471b869909a60a6e82f83f6831f0b0470180cb08462c8c21485831656063c2f787031a9a0e2c5b2418f9656161c59185f308460b04701858b01961e1400d83bf07160e341ed8b55168e15ec37486e50dc61a6417b83f305362fac134818f0c12327217bc0390dd20bdc3ea8c7a96ab1ba45ba83f3171e2d1e0ad800a8f0b2cac2c38583164610a421182c10b161ba43738d371a9a355439f838d07b61e1466d4b2b964617cc21182c101961ba43728043165617745a383bf0716320c1f98cbb16aa056e125857b0dca1b8c2b3855f0f7e13cc0ad869a84171b9437386e9198638c4306820b180d2c8e2f984230582162c12580cb0dd21b946de8b2300862cac2ee8b4717260efc125858307b638941078cf09647092c2c58dbd08460b0470186e90dce160c2c38e251c5217bc39f838d07b633c43c2c20f0f0a2e4239fc0cb077e2d1c39f47038bba1c0a508c01d04011fa64518b2285ef1ba43738c810c1231d2125c2f7048a092c70186e90dca1fa42f78a1111fe41743f086eb0baa1a36203824108060bc4269868c9423092c70187e90bde00e436186a51422161c7224a118bde00e4341857b01961b9c3718655091627145084b2b80861ba43728b2b17c5195e12d823e85ef092c70182f70cad2dfe0bb80ed02112a9e0c2825b01890bde17b8aa70496380c37486e516fe1a0c2ed87e1105a23fc82e4b7f8af6032c37186e70caa122c23c87c7210a1f8450885da954f092c2bd80cb0dc61b9c17b86550916380c203840309a611e43e390850fc2284441685d694231a947048589132641ea416c5ef0fd3160c6ff42f78496380c17b87790d86161c72286a50b061ba43728e330bde175c47f8a108ef300e42e6804285ef0bdc36186578b06161c3bc42f785ee39142c48dc90382195a17bc6a50b061ba43728e3305ee195a3bcc039008617bc3bc46578ef62afc3388e330bb616043528e448497162c12586e30dca) (ReplayFast.packedGroup 6 0x154c2aa8685066e2a821cfc2ed0f150e1e121823f063a0a3412c438586561af20b7c5b702dd0e0e56486bd0b5a277c35f437f89a219fa095c12b07d6012a1bcc23f068e09021b8c089010a0a34074410982120414173873086b742848a280a7129a046a18bc2230576080201cc03914e10b6601c89b8854300e4150412f807204ba160c039175106ae01c85fa832f00e43cc415b807215d2068c039070d032e24883a08073065c065815b0afe180c70681970196056c2bf86011c12032c0ad8039032e15fc3d382c11baa034407784370d2e1012068c2c1035603446ff41ab9a820dc416c855f0356380c6cc86e90dce17bc3318b1f030e35b216cc19700721b9437184ef0f51065e0cb8e02853f0bc41214197832e383c16084b50072056c06586e90dce375416c85ff1c121a9459487e10dd60a7c2e08dff0bde175c2ea82450d190a7e1e2829f07b633aa14fc0d11bfe083414f42d98582383c70686c301a21d520cbc2c106f20dc400e81970cde090a0cbc2c1003a065c005429f8dd21b942f788ff02ad0a7617b8b1a832f380c0cb8e0f058203446ff835b1c19065e70184b51c1e17fc0cb86a51c11065e13483851c1e159c2af80ed09ea1b946b68d411b32061c26e8b1a82e704dc54340fb80a642b2078cbcb179a1a0c5e440b38c2a11dc058c7cb104501f62d48a890bb1010e20c819880730b6401c8d87076e03b401c82c101e2032c1bf8371073e065c6b483c300fa0b0c0b940398dce1b9401c80b10166010c0cb8cb2808702cc0588e03008600e437486e70b9a065c65640d38a6a0d0c4af40b38086101c01c8e0305b203c46fd86e70dca159c2af87731b5e13dc26d86b28163125424682d9091603ec16080f101960f0c70180430ef214bc6fd840b081a102401c86e70dca1b642b8855f0fc61f0442b899d0d960d7c1a183410886023406980b10b9a2fcc059895881631ba43738b1f0162254a0efc5ef0b4a281c3be87f881f7334c668807d81961b9c3718b3c80870b042b380d101f600e46fd8e030dce157c0ef819700fa0a7c279804309b6329a021ce030582159c06881df00fa0a7c2b6837f01e2032c07d819707820f6c3988043007237ec373855f09e6136c512810f1631077e07880fb008600e437486e7163e065c01c82c101e2032c37486e70ada0dfc1e08cad07b6043c3988a28832f056c065856d0abe063e5b3857e8087157c1b881a90086002a07dc2d90582034471b80391c061ba437385710ace03ec21089da81f70b040ad82d901a238dc0ef80fb0072380c37486e70e0a08140ab85ef11f903ee16080f102b6032c2b6855f06fe0dc400581970582034416c80f102b603ec102818f07b60c5c0cac0f3072d03ee0ad82c101a20b6471b81df0072380c37486e707060dfc2f78b9101f631aa0c7ce371a02083c6e64157a17e1f7c4f3408b948204344b5407b946e043c4b1403982b6032c01c9115007203c40ab807b0ee60b646fd8daf00ba136c0458b59058203c4065837906e20f0c1e78b6b0539022e16087bf1bf6380c16c815b0f8e1f0c3d8875907f6101c5b78089031e034468082551c6e256c6e6403986fe0dc416180f10abe15b4252807b011600e416c81950f7e392c24a863714e62b6461581370ee636ba0cac2c101e2032c2af856d094a0f0c0b987730329055e16080f102b6032c2b6855f06fe0dc41db8157032f15fc30184a505860f0c0b980ed032b0b0407880cb0abe15b425283c3084637ec1cf8d911bd60174265417381e2032c5b5820282af01ec2b885670842022c16c8dfb0c321efc03e8daf165a136c0a8ca93160e04d4623414f94662b0409d8abc80f7055c04580f10dca1b8c03d81510d3a002c0a78d9882a303c42b3855f00160544279407b826201ec098839f1bf6017416080f102b6032c2b6855f0afe180c11f84a50786108c5b584cb1bd501ee2b3837903060b04078815b01961b9437185710ada157c03d84f30d3a15fc11d86031321055e16c8e0e8117157c1b8808a81eb036402540af86020902021c6e50dc6055c0aa869c8073157c1b880430072022e0d4807d81e21dca021c2c101e2056c1c1837f06f20dc488b83db12c20e5a01cc5710ace380c045842100be00e402185cf05b21b8c36c80f500fa02bc4c7896f136e06c418c850f02e601fc3a88455107a245c4ce884d0502116c29986b1032606541b386650f2502be03e80f50ae2159c701808b0842017c01c80430b9e0b6437186d9036a0b6c25e80af032e064c0ca83d309720c64287817308aa20f41b385f10f2512e6534807f12410f4e0ca81931bf6016c25e82db036a15c42b38e030116108402f8779008600e437186d90502116c1e9809507f21edc25c87c10f2e267418c80d71106009400344b98a1e141c5488389152d065e02f8ac3149601fc18c850f126605cc1e98455160a21341c486b10c122c42057c07d01ea15c42b38e030116108402f80390086173c37180af1586292c03f83190a1e24cc0b98533133a1d42057c4bd05b606d42b885671c06022c210805f0072010c36c810d021e02bc25c807f0b420a0422d85330e4a26745a281970cce18cc40c41978d5a1aac37681970f81168637189510c9a12d225cc5710ace380c045842100be00e402185cf05b203c43718a690632143c0b98455109a1ac4304860b176a)) (q (ReplayFast.packedGroup 6 0x98c13381e901a2228416e87a304fe084445f830f060e229c11d88d0852b07040ef8ff11e820ab40e18fe30ada001424586e3074e1e7c3d090db0efa42e414a825b04c6099c0f480a7014a1e8c2f5828106860b547dc847102320bcc17c830101a23ff415d84de85e707047dc848b03ea070c7f1856d05e6034415d8ffb0d863ff427f84b085e707046db8db3060a0dcc161864b0422227445182f305b61e1a108c1c1038600ac16b8791042111c60e08f8685ab00140e08f4103be3fc424586e3074e1e7c86d829504b6172a14ac2ad0382077c7f8848b0dc60e9c3d083b50ca60a5429f90850882111422f89b508050a560e08f4103ea070c7f1888d115e23ac04988650d8e177c7fd88e50b2a11c416a829515921b961128b088ca7122c15681c10d82194c3208ffa8dc707040ef8ff10db310ac7a046c783823d040fa842b074e22bc44687a101260ed443286410bbe23942388515852a17e2272c53f088a15ac25041df83823d0415681c31fc615b40ef848b07be13947dc85151fe6114c12d854108463e1c00286a7830e046c05390db0e5d150635384048a2b10a40e084e51f72122c002894889cb122c28a84d308f21f1c3d887c50e120704245851509fe3ff426983df03863f8c2b6845304b615047f984e50d4e108c217870d02b612747fd46a7803a100428382a189820a822a0c0050a3f10a41fe44ff89a6070400284ef09fe3fca28ac1c103ea14542588ffc8a2b07041ef81f503863f8c2b685410ac614547f9840308a6147c131826702c20be406882bb094915061ef81c10a8214547f9454189160ab40e081c31fc615b4202842f08a6108c0ad825b093a15047fd451589b214522a0c6c30e1a19041da88108a2b122c00284ff88520ff44e287b289bf1b0c7fd43df83ea070429b849f0a7e15047fd84051f0e3fcc1ef8fb909623ff426c86c311f50f7e26d81871121077e0e08f4107be070c7f1801d0b2e0f0c29c84350a8a077a258c301102d102617d824083bf07047f981c31fc600742cb83c308460f0423083c503ea36dc6d980051fee137c12d8af50a2a3fd42f781df112623dc477890107a212c431a84ff0812136406945158382070c4ec8fe289bf07047fb81c31fc600742cb83c3078211840fa81ff05be0f6c4df8ff50bea08e42f78291112622d4049886887bf07040e18fe3003a165c1e183c108c2110c26f84d30382070c7f1801d0b2e0f0c21183c108c23d040fa856d08a6096c13383df02b6139427185151f723ff436a8f87030e2dc444b868511310f7e0e081c31fc600742cb83c308460f0423083c51e8200141ef83e1099e3fd42fa8e890d4e2054405871f0fb602947fb85ef13ce00ac43946a783821a9a26fc1c103863f8c00e859707860f04230856d09be1ace33784028d4f281c7fb466f882e0f5c0ad45cb814e061c7c344538b2e00742294549847e0d1416f866489bf07040e18fe3003a165c1e183c108c2110a229c1ff05be090c1a281f78cde090a0fac1c103863f8c26f845303ea15242e581f71fe2165c1e145cb88a6137c3594549869e150c0d641f788a60d3c26f81ad0d4e07dc46785cb09a607042a1854911c223ac3448ffd0d42180c2488ffa83eb114c0fb81c103863f8c0fa82428d8b1b0c7fe46b3869e1aa62a381ac8b971a9c35485cb0a8e238a354c4df08a60d3c29e81ac8d4f07042b681c31fc6137c7a08423085210ac7f98ff1080a100400e85070b2e14f415084c10785174621483fd0e36029a229c4530b9707dc0e084df03863f8c1218267035907de26f834903ee114c0d644578d8623aa229c1c103863f8c26f8f410a8e150c29e8549080a3fcc21488eb11c62384461863b1ff6165432f860309b23ff20fbc1c103863f8c26f8f41030a36dc6d980050d4e096c0fa81e9047607dc34685230a8e150c29e840507863fcc7f88429014e227c45288e311c2436c850871f0f3e1ebc40a83a3092e17442f484af08a613fc2e584568d4f070426f8f41047e1a9c2ae85470a7a15242028ff3085223ac45785df14c62392353c34909be06b2346c3490359137e0e081c31fc603bc0e081c31fc6137c102826900321a341bd822304420bb416f8ff51d12080c2cb85951fe23fec1e581c11fea3fdc2fb85ef13ce231c47e87fb0c7227ba346c349038215b40e18fe309be09a4337c23f0ccb0a2c18e80d089bf07040e18fe304d200640ff81fb0b2e165415680ef1fe23fec0c281c109723e1c24c84df084610942028ff28c9b08742c885c68c63444c0fd4619849e08fa2fdc0190b6d17c60df81bd002a18c22b6c56d0bf606fc0dd81bd038617c40828dd1001203b46b58d950c4e34f430c8ce90c63086c0244627837e06e42db45fb837e06e40e1856d0b1617c46e885fb0a421dcc0ec8d951ad6086c67486190b6e34f230cc1bf0372061c064885c8bf7070c6e8856f0ac206fc00c801d002a34f46b58df1094633a424980c910cd17c60df81bb2196345a2dbc269017916b626985a18926422a2bac1bf037602122b8c20703c628343b0456d838236d22b3c1bf037206f4507890d012a26122afc46305122b222aad0b30ff5141e2cb83be89bf046c1d384cb8e6a1e9225cc3490a7a05640d444b589be0ff2246d05720c20e9431c81e4881703ac1e9c287047d0f3e3258838876f130c33e43a18a9a) (q (ReplayFast.packedGroup 6 0x7040e18fe303260a542ca82f3040611c4133826304b615b412b80d11fee0c5c5038ff483eb001400180a5006a078438c407580420f1403a81c103863f8c0c982950b2a0bcc101847104c6096c1008395072615ec1dc85831fee11ec32d8ff50916281c422881480eb07041e281c31fc6064c14a859505e6080c238825b101a3d04002840700ea107420c8ff715ea3fcc24b83d10f5a17bc3ee8ff5223e160c23d91150b823ff4330866d0b463fe203ac0210382070c7f18193052a1654179820304020814238826304b620347a0863303ea36dc6d9800500063ba407280c910ba2184052833b0e321c7c0f0870f102a00cc03b80750bd20434167827b062a0ae615c878304bd0bce22b81c103863f8c0c982950b2a20347a083b7003a3fc418282f3074e1e6c0f081fd040a00547448003006a0324774829f0951115e0e081c31fc6064c14a8595101a3d041db801d1fe2001422b8ff3132a101c00a8e89078a0f2c1ca85831fe912a60e081c31fc6064c14a8595101a3d041db801d1fe2001422b8ff3132a101c18282f3074e1e7c3a2879b03c207f410280151d123e1c0018035018e02140b381771f72061c0a044578382070c7f1830503260a542ca81fd047e077c145845709a61e7222bc1c103863f8c182801d1fe20bcc1db908a87730bb42da8238876f07040e18fe3003a3fc42498f86860b07040e18fe3003a3fc47c384930382070c7f1847104b60054744801d1fe23e1c0048193052a16544068f4103ea00141d3879f21b6029405380c9030e3ba47dc8b6305ab134c845429583ea07040e18fe31ff60b5412d82691e8211c422b8295001200747c38ff10e9e061c182879f1f721df43868ffd060213fc0b2429585aa07040e18fe304d23d0413382631ff6064c2b68295076e0f7c25483b90d8616447fe8201044a088c74480d105f6090412b8ee901ca0324430863b10cd0f7e2a286d687730edc0e08ffb032612a41ef83b90c6e18d446243df85aa0a542af81c11fea0edc7fd819303863f8c1ef88c5060a3fc42cb83c1108608021efc1c11ff618ec1ef88ee89530edc16a847108ae07040c988cd11ea044c7c343b9919223c431d8902876f0a5416a81c103863f8c13382631ff6064c2b6853f0dae0edc2cb83a9040212a47fe83b909623fd42af83df096b231c480863711f912c611180d105f627e412085c106562d02254c1c103863f8c0c98295076e165c10083a905aa099c29f86d7091611c41348f4104b63fec00286c30e1a236440a88110e3e0ed4052863d095208941118e89005a21dc2628730895307047fa855f0b3a24021dbc2d50382070c7f1826909c90a5616a84710382070c7f1826704b63fec0c988c3052a0edc7f883050f460e9c470879f0efa17ac31b88e7077216447fa83df8bde3fda1dcc4c307710ede16a84710326230c0e081c31fc609a47a082671ff6165c283820107860f7c36b88eb0c6e239c2df82ed076d11c60e081c31fc609a47a0856d084610a42158ff31fe200742cb83c307be150222bc1f5032622240e081c31fc60b541348f4104b63fec002888d014e1c7c40a85eb0e1a18dc31d8ffd112a223c26184e5003a165c1dcc20105da0edc4ef867a85ab064c0e081c31fc60ee40fe82d51ff607d42b6824303ee115c1a582ff0d8a22621dcc1c103863f8c7fd82d5077200547448f8700323d040c990e31fe20c1417983a70f4242e43cf90db03ea00140f984570146045c015888488af07040ef823f0486070c7f18ffb05aa0ee47c380191e82064c8718ff1060a0bcc1d3879f0efa15b40c38fb90fe60bf47fe86d101a21b0c386828d012621ba1dcc1c103863f8c0c990e31fe20c1417983a70f3e1bac3d881f50ada00140fd8243047e07dc17882fd06960bfc7dc8ffd0d8612d444c868f1fe6134c09b840306ca220a16ac1c11ff6070c7f1819321c63fc418282f305a90c160e084991f0d0bce0e081c31fc6064c8718ff103ea108c3a586d885ab07040e18fe30326438c7f883a70f42421423a81c11ff6064c0e18fe308f60b5400482f303fa0bac172810685e707040e18fe31ff611ec16a801d00120bcc17782e9020d0bce0e081c31fc616447fa857d0af23fec179866314163fe2179c8e7095223c216ac1930382070c7f181fb0406081411182ed05ca08842bc857d0b2e3fd43168e891fe23fe41e583a703e3198c2aa85aa832707d40e081c31fc615b41568193003209a406285b708460b542bc857d0b22165c2ca81f11fea3fc47fd82dd05c612441d383b90f42198c8428ff908ea11ec31642d585aa07040c981c31fc60064134856d03fe0b7c0fb42d58382070c7f18193068a03ba0f8c1f1047e077c318828d01a1064e0e081931f0d0a560e08ffb1ffa1b4422b41df84860c7411f4193852a077c0c982d4851f098c147823e85ab07d40e08ff10926223a13fc5450da905e617c8178832707040ef8ff104fe064c0e08ff11e82061c7dc827f05a905e60bc815c85ab0be40fa8241065216b40b0427f83821b620c9c1c103be3fc4156819309260e9c2658118832707047a08193052a077c7f882ad03863f8c2b6810f11c20e9c3d083b504fe096c049886708ca145447785df11ea19041a88ffb05760344146823e84ff07040ef8ff1074e1e7c86d82951e8236dc6d981c31fc615b400288b1014a) (ReplayFast.packedGroup 6 0x145422788ef0a5a0d0447f847320261a9480785ff0afe164c803839d11ae16941c48a2088e7134c0b381c300de15b40fa9009001213a40ad847708f61cb426781048683070c03782551dee07d48048dcf1ba615b41c286910d0213bc274869312023f0c0ad88d302d605a425583370f120bd2165c1c300de15b40fa90090b16132c80685ef082e104c12a8ef7049e094c3198dcf1ba6108c1ff84e5140e1794477825b068209cc297824308e60e1434087f305fe1b2c7e180d110b205a4165881a88e71b0447b81c311fe1a0c3eb901288af070c037856d03ea40242c584cb049e104c2fc8417201a094c122819b0b1a403c41f911520261a942ed88ff100a1f9c0f3845707fe139447c88f308e623b430883891365115e20288e909a643421dbc06f038607d4804856d08ae10042028413082e1454254856d00de070c0fa900908ae10142008413082e145480683b7200e162c0cd858d201e445425890128a2b14dc0ad84c1097e1cb2254c1c300de07d48048457080215b41db84a9200d115e0e1856d00de07d480483b7200e137c209841709ca115c2c684a889cb04bc29f872d097e056a26fc58b108e100c1ca84c70a721444230815a8953070c80581f52012104c2fa900d0bde12a44774457838615b403781f520120edc803858b0afe44542ff9013201e115c39683950a324034258c6b70d4a23cc254c4931f1d115e0e1900f2026108c0fa900900de0f141d187a1210a115c1c4841707fe403435b86a511e623b423988f888af211c5178402876f162c2c982c5086e10d421783b707820b0435943b78b160ea424e872d06520e52162c401080a0efc1e182a18a6e0a820fac1f503860edc2548ef683eb0b1424581c303ea115c002877310423f0a162c1c303ea15542728425200e115c1358515084615b41e18579058a137c1e8c3d101a10b160e181f508ae1094803842307860edc77b858f0962402c1628245201a17bc03b42c5838607d42aa84e5084a401c22b826b0a2a0edc77b842307e20b142a183c3077a163c2c9900b0bfa4044258900d0bde237446388ef02ea18ec36b89008a871554272826b03ea108c22b80c70a8602fa162c1c309ca07d4211855508ae031c05f8425200e09ac16285930786150e2a18b0289cb070c27281f48b5f025c04a88868aab070c1db8ef703ea108c214842508ae3d2480380c1018e08fc122900d081a01dc2f789cd20150ede0378255047e01bc0e183b704aa07d42b684291e9209ac26a82408a2b07d40e1826509cb10a47a441f580de15b40fa825506f208fc120858b09ab0954382847109ca076a224c4d913e907d62da81c300de001477b858b0aaa403420683f90f5a1ecc38786710fba42140fa84d5048a076c14b8515201e185435186a52026040422444d5881a070c002800300f2176c0b386a30912403c35290130893070c23b84d309b63f0c3f983010d3e058434e860306a6151c36b41f5800a070c77b900d081a0fe43d990850f5a1f74338870f0b6a1554037858b07e2373c6e9800311b60e2428c88d5084211242b5846903ea091403c85db0a1e0c642d7860708ea11dc25784d909aa172e59986b08b5f070c037900f0d4a404c2e588bd03b2182c47382ed0cfe19ec2d791148b97239403781c3052e0734309889f0cc2167c2e4900a83eb070c77b900d081a236c1f885550a321084234806f0b16076c0fa8515143113fe26c84768997090411f81d703b6132c18d84fe8b6b11ec2aa45ad8b1e005c51545a38bfe19f2272c31b09c915560e1806f000a1cb442383c5080e0fe43d787ad20c21f7c33883a3200e070c1ec900b078a01bc2c5900d00fb17bc03e45418602058a28ac76b00dd115e0e18429084a115c7a44507848208fc27fc34709cb0a1406844df80de132e0ed82e503ad08ae151822a80ef001400180770bb21c5c404422b84560762258c1c3080e100480484a9881a4032238c2550e0a0b940ed44578036401a1e8c06f04a60edc4ba43b9803a141a190c21b06410ede2c5806e865314640ad432183ae0c8c0ec4317843a075a182c01d07850bce129824085b30c8412042958af2080213dc45f088507d645288e50b9e23a20c9c1c320261b0c80840758bde2402037c56d038200140e18fe303260a542ca880d1e820bcc101820104b6098c133847100ea3a24110822501a23fd40fa8ee900de09ec50385ef0bee2054405871f0ce202942ec806b048a220418f824084f707047fb406f838207d477481c31fc60a542ca819305e6080403a8e89044a3fd410182630ada099c11080d108e2096c4068f411fee001450385ef0bee205438f80a500de01b44548329110107d60e08ff70382070c7f18193052a1654179820304c615b4133820100ea3a2411080d104ae08947fa847104b620347a08005140e205438f80a50482031c18f808280eb09ec20381c103863f8c0c982950b2a20347a082f30406096c2388201040a01d40fa80c91dd215b4002841d08323fdc7f983d10f9e17bc7f88ff507b227644e6853f05b109ee0e081c31fc6064c14a8595101a3d04179820304b611c4100820500ea07d40648ee9018e0c14405827b010d0c160e081c31fc6064c14a8595101a3d04179820304b611c4100820500ea07d40648ee9018e099c131856d0fb6021c12b80d11fee0c5c4f38ff484f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158430184f50bb602622dac2ab021502ce35280b2813302642fb8640813306e404c874b0c8102760df81b9037606f432940999be2374430185b50c81023e0df81b901320274047892a8c83345c0298d3c8b6b15bc2b081bf037206ec0de80c3017e096c004815d09460bc42da8641092611e43e2905720aa194e0458061096119060028d851afa1dfc6bc4635837e06e48584613837e06f402445fd80aa344c68e8d1f0ade0df40dc81bb0ae60e0466a823707de08341e58a5702662aba2fbc1bf0372006c21b80be8bd724fc0308a728bb706fc0dd90c68bb342bc0e445b799ba081c6b145b5837e06ec11d80831a2d16be3528b5e8b4b0df41c08239002a08d22aac1230df6097a2a2c3190d61150e0df81bd040a00ac0288cd48a5b11ec085452385ca0b74100451784a625d226ac4dd08f113461f18017077d12c6496810d121911062138738824b0b6c25e8125139e03521e8c093067e06721a5c2df050a07a411b434185b6199a179c4190c410b8626384bf07810a5628b84f4851f10dc2004275875213941ca85190e5909ce2ca911484bb124c23a421188f604120f9c17702b9073e2348af4813f08041a682dd007101d65b9881480df005403a82e705c20a540ec400380de162c0014075809209745ae400380de000c04f82630ada099c03a82f3036743ac068414b89620456214842b2031027e1218075800615b403a826304ce08ec1e8806f0006086415181d480eb01d4001806f00f3162c8754075847e0a3c001806f0ada094c127825501a20cbc1a282ff06920bf41a590e3039e01d40fd81fd003200542ca80e50bee052c03c8115088a15642ad853f0d7a060c39883ef013d045603c800303fa16540fd80150032438c2b2855d0ad6118435e81830e62129c04fc1b3036e027c370828103e613540498889110a225c43c888f0b3e0c6408a41f3836e22e444d887b10e20c64108409f916a024c44940758ada01bc129824f01a20d1417f834905fa0d2c0e78255051e000c10d81cd00ea16540f985f7013e052c2db80eb08ca1d2a0a5cf511ea60d047ab409f8bee000c871856d01a20cbc04680e500f2027c2ac855d0a46156c29f85390d7a060c1f781b304e6024c45c88bb115a22ac45b88b5116222cc13a83130502044c0a54273910e224c445888f095e09ca04fc00321c6023403c8441088a159422f84f5080501d60378003043615b4129824f01a20d14871834b06920954147880d01ca13442b5855b1592111403a807980f222342d7885c80f301e442f809f10c901e604985af115d01d67a88f5300f201d2268c0030ada01bc129824f01a20d1412a821b039a0bf439884d089ab21ac44a88c910ea024c0868f2289a3000c1018009020e2bdc081427384e606dc22d84d10bbe2412268c4d509a20c64189887c89ab143c280887e89a31b843cb82750bbe233213ac2cd05a223020d9c86910be218442d886310da21ac433827503660c642ce8114839f000c0378253051e13540e781cd0a5a15fc268867d0bfe19fa268c06f04aa094c2b184d10992060c085452d8afa165433e86790ac6132435e862e89ab000c037828f03fa15e42ca81d9055219e2147c00300de15b42c2821d0b220a3c2e184ab0996135411f8317849e0c5a26ac23b03e9132e120824304a6093c25ac26701a112c67a684251e9d0a3e2b6806f00060a3c2c281f504a60c5c121826701a212ac57a846d0c9912ae10e858505d2076218bc2530b2208742c2823b03fa0d140ec82dd01a107d62c28316800701bc2b681c303ea4024001840700ed064e12a8192895316141b1c58d2229064e11f824106f213520a6c51d029901e603c88b50bc6239203cc5df0bba22ba001c1c303ea4024037856d0b1601dc20980030596094c1278079080a0d8c0c9848386aa0d2c1214193838601bc2b681f520120b2c12780770826162c129840506c617e4241823b05fe064c47589010bc222ea241c1c303ea4024037858b0ada01dc20984190596094c127840506c6115c808824306a609ac7a4849b0906064c4758899012a21ba241c1c300de15b40fa90090596093c03b84130b1617e4129900d082e13a40ad8473096a17bc80583e90e5a1704241857d107e1a6a239c4cd09921cb222bc34d22250d8e037856d01a228c40e19011201a01bc176822d05be402c5648363068317bc25a407980de070c2b681f520120b2c129824500ee000c80884170826162c1ff84e500f20d0412183b7089f0d541ef43b78d3a0e7635086010d7d0d060e1806f049e094c806856d05fe03441a081d905da08b416f900b159217bc47788fd0c72231a1a0c2a300dd0b2e2c584ca80f3070c0fa90090ada01bc03b841700f205361c282d90d7901e60e181f5201215b40378077082e104c2728003202201e40ad814d086a064c803849111e901e60e190130ada01bc0fa900900ee105c20984e50006404480680790e5a11ec24182cb201d01e60e190130ada01bc0fa900900ee0ffc80683e9201629342f7807885971a942ed88f3100a1f9c30886390c6a232c482854506a21b4a03cc8f711fe1a0c343890111a615141a586d280ef137c2004003838601bc2b681f52012162c1db84cb201a095477b824f048a00140018413082e17e422b900b0bde176403b8801100e1f7c38487150f9601e4165840511ca) (ReplayFast.packedGroup 6 0xc241c48b0e861306ec0de852c83db06ec1bb8569037a190c54e86bf03da187430d810a860f00ac13e898a83db15a41bb81bb0c862a7435e86bf0c0206e45218335053a15cc1c08a9b0d562b2454c86d30dd20c241838a6714da188c2bf81ed14ba167c6fe41ed86fa0e040e6823503da090a374c1bb037e247414084bd05b61b7c3038561035e0dbc40d88370dd51b4e0dd8643153a15a41bb839d873a1af2357c6010d411aae2b483770d7a1afc30086a10d4715841b7819b0dad190e0dc81bb14860cd40df891d053a15cc186864315360b6c25e86d30d56166c37686a30d3a12f416d86dd0ac206bc1b7881b106e1aba355c6a305b612f4369869d0dba06ec0df891d0ac206bc2b9838106de2b2454c828110360d9c41b89af0d561abe37486688d57213c351869d01aa1aac35786631c7a1bfe301869e8d5706ec1c0857315922a6441b81bf123a116c25e82db0dba06e452181af0d56155c37bc18b02451aae25e856106de1aac375c3410dd318cc36b46d3837606e406a85610ae60e041b78e410dd21b4c01d86f70b362b2437546f7837206ec52185350dba06fc48e81af0dde2a64140845b10361e5c41b86ab0cd51bbe2b983810bf11ba636e81bb037e24740d785730c661ba42cd8669106e206c376c2790502299c5318a988dd3035472081bb0ae60e0437646438d4606ec14e80d50ae60e04321869d1c821ba4376cac91c6a1bae2f78a988dd303540dd81bf123a06e452186e319fe00b40158a8d0b7e2972371c6e30dcf0fb40df81bd00951b8e0098d5b030e3612321c6a30ade15841be836f0c861b4c33d86010d3d190e35181b90376290c14e80d50c86192453a810d0d3e361215bc78d0f020ada06ac56106de1a0436a80d48d6b06fc0dc892505022bba344c1b903762bc409b8a8482e706e40dd81728b7706e40dd81bd12ca04dc4bd42b9826a143c58d429d837206ec0de8987026a25b2078c573070216ec56440d58ad20ddc34086bd037206ec01d829d0dc62a0462b850f06322bb429a8343037a27dc0df89450db615840d78573070217e462985df0502116c2ee80f118920ae421e8443011a1a243e086fd0f2e26744cc80d5023e0672344c4b3097631341d48c428d0b267437642b98ad20ddc34086bd053a1b8c2b983810bf2314c2ee81bf128a0a042ef86c303722bb40dd8a8118ae143c18c8535068606f44fb86db035e0dbc34286070d1209bc0ee86b516c207a4607810d059e0ae235ac28100560b5c40d8829109e17bc35a4689837e25142b983810bf2314c14081bb15020c640de89f703722bb42b681af011a17dc13486890dce17bc38090ab20aa37740cd8de88d0b15a41bb86810d7a0a743718c49037e25142b983810bf2314c14081b915da06ec5408c57063214d41a181bd13ee1b6c2b68561035e1a14222808d04d21a2437386a50e022cc46f246e79c323784377810f1af11a2608682cf0eae0672342c4370d0a1a946a781871af11a166a981871af90a760dc81bb0d121a1414e46e3837206ec341817382e62bca36cc1bf03760ddc1c0808504b11b4620c8b1d08060a3c160839485c30b840ad46c786aa09bc2ca86d6836b0a0c12c41b1836a06c4249811682871d140a142e985d2187c33f46c5851a03aa360c059000d1ade0e180068d6701744a446918a261082347c3db16711a1e21490768cf309ac13280d089bf0ffc26f46418b1a1faa2fec129009116de1b482ff09060eda2a1d05d0efa281a14fc58f07b2160c2e24005800a15a42b084f309e206ec0dc806586020742002c4d300ca11ec0029088813342943e2406580ca0ffc42381bf0376431c04c839b0ade15cc1c983990b060fbc320837d037e06e41c080130c2617ec11a4119848e212a04ec1bf037217ea04ccdf100ca0ffc14785750c81023e047805300b23422047cd0300aa34ca032c1bf0376431c14f808f0ade01942fb8561037e06e405f84a3070218d404c837d003208dc2b983ef0bfa150c04e8ce50232359a2a1cce11abe04661e58493023102760328635013206fc0dc80bf003217dc14f808f0ade1584251838106fa08dc00480c304b615cc1f781bb06de134c277815d0daa0afc11d809d0cb219fc2ff865f0af2075c2a185b70ba5150e2498119079633a214fc0650bee37c208cc1bf037606f44a389fd15162da40308542811f02646fe4065813206fc0dd80651a96014c8638d1e80cb10042038099037e06ec2b98381000a431c564808f1a06353c2f78abf00ca018c48f409184b60a7a047c0990ae60e0456481bf0376431c0028053011e0244691409b837e06ec8664091a0ba1df40df81b90bde281c04d8091126102660df81bb0132431c08c4653837206f46168b15021a287a2f5c1b9037a26040888b0a823306fc0dc84d302321902250c58f21a904662fd85f70c6a030c12d809d8bd6176c1b7837d058e15bc2b084a1023211e43e2906120ae194c6f48d2b1b02027482a4653837e06f41d2865319ba00bc018890c8ca706fc4e38d1319ca0274017893e8bd70dbc1be82c70ade158425081bf0376347470f8d6f1bae125415a85ea823315bc2b084a10232387c6b78dd7092a1bfc0f1411986de0df416381bf0bb611e43e29061228a415c0f18d131ace339404e83a5127e00b408c45db8922124c6c04099833616343f584d30ad2)) (q (ReplayFast.packedGroup 6 0x6e40df89250ae60e0422d845915de2b8c07bc5b9159103c603581b90376034c51c8503037e24942dd81af0ae60e043f187930aae21343b8883d22c6185c07b8aef159203c42dc8aad15c60b5c18440f780d606e40dd80d31472140c0df89250b7603542b7837d06ee15a42f6828101ee181c35f867f0cf605cc2cd858d034a17342e78ae5029e03e45748123159a0b4c184838915c5048e0dc81bb14720c64091805f0499048e1bb838104b216140e683890b8903e60dc81bf124a06ec51c83770702183c3ec8acd00be09640e281cd155a00ac16b821481ef06e40dd8a3906ee15a42a28af30d7e186c2408ae881a703dc2b48377073a06fc0dd806b026e246c3778a8308b60a040dc80f700761b6c069852b0b7603540d781730d3a140472085ef1c6a03e434482db097a1e5c3f186ad106a19aa07cc1bf0376246c3718cff005a00ac53d85bf14a903de0dd806b026e15cc1c080f70bf22a0a07bc06b026e06ec0928a6b01a606fc48d852b0b7615841bb856906de1b5c36a80f90c66180c34484bd0246140454386bf0c0e03dc1a0864f0ca220ac53f8a6f1332044c1e8412581a601ac29581370b7615840dd83770ad20e041b786d70daa18cc30180f90d1212f40918501150e1afc30380f70682193c3638651105629fc0468a6f1332044c0ce412380d616ec25e82db037e06ec09b891b08b61b8429581af06ee15a43f188350cce181c35f869e81f315841b786d7037e06ec09b891b08b60a04370852b0b760df40d783770ad20e04199815114de29fc08682cf1af212cc2f78aa50cda1afc6be8a5b02e503de0dd83770ad2140427e8a8714fa141435f40d3837e06ec0358137123616ec0dc835f068606340c4833f067600ec5358a6f0dde0ccc541868908b6049401581e914a901ae0358573070204d40de806b13ee034c62a84bd05b607ac0dd8a81037e25140dc8aed06fa06bc1bb856907020a0422d80f705ee1af435f8601024603e4188831502d22ff45d089770c4600840158b61039a05248818238824706f44fb81bf128a06e457681bb068606340c4833f067600ec0928bc9181e1a8c010802b06962d8207cc0f908b60a043cb836702d61bcc4d78533030e048a07cc28101f103de14084bd05b60c6407b80f98322062c2aa40f78632143c22d8281097a0b6c3cb818901ed034e0f5806b037a27dc0dd8a81037e25140dc8aed01aa15bc1be81af06ee15a413b80f905ae0b3c1698b61181e2ff4078833318a600ec22d853503da1afc33d839f05ee18cc621850f0976034a0f6c1bd13ee06ec54081b915da06bc303861f0c3a312c17b8509096e172a0f5c06b0ae60e0437081358bf2314a07cc06b04fa09dc07c81bd13ee06ec54081bf128a06e457680d50ade0df40d783770ad20e041b38af904be1bcc4d781eb0d761db462181ed16c200ac2858c4b026a1afc33f82f70b3616e428781a5042a314c0e2845b0b9e035c5d0805f04b107b6035827d04ee03e40df894501aa03c40f6845b18a509f60dc8aed03760d0c19d803b0666303a13bc1bb00d62a040dc8aed06ee15a4188831917fa14b417b41ed837a27dc0dd8a81037e25140dc8aed0ade06bc1b38af9135e1aec0f58c43073e04d46258509096e1bdc3cb41eb935e12ec18441358c0e186c17b850f0d6103e60df894504fa0a045b080f118a501ae06a81bf037206bc0dd829d03da04d4185892f00d6152c2a9854d096e12cc25d84bd161e2c4c57f8b1901f2054401d81eb04ee206c13e828115720cd458b42778ade06e416b82d315722b4430f839e83d715bc1be81b910b2213c36586330cf6181c30d845482a315841b786470dad03e60dc81bb06620cdc56d8333007501ae0dc81ed026a06fc497830b053a06bc0dd80f9157200ac13e82d702a200ec3778b170dc2116c0f5833115b60ccc58c859f12ee0b5c13e802b037206ec1bb838100be01ac0a7812704b21cf40e2840f04ed07ae16b830682a30a7416b81bf037204d4497830b035e1b6c19b830681f306e40f68135037e24bc14e80d5035e06ec1bb856902a203e41ae82cf05b60b4c56d8b1915a203c458b845b066600ec0f586330c962c4c29786cb10ae1f8c15c852d8c3a1afa0f5c1b9037604d4199803b037e24bc22d830b0ade06bc0f5883905722c6c34e86071c921ac442686c90fc50cce2b0836f0c921b5a07cc1ed026a06e40dd80f906660cc419b8acb15b600ec0f4c1e9070715841b7838283d307a42b0837d06ee15a41c0836f0d7a1afc35182350dae194440f43838dae1bfc36a40f983da04d40df81b9125e15cc1c080f9050217e458b40f983da04d40a881bf037224bc185829d01aa15bc0d7881b04be213c37d830915fe03e4568838316320e7c303861d057211563588b1a870707b409a81b901f22b4414e81bf125e06bc0a8830b04be1bec1848aff066a2c5c40d87d3109e0ddc2b483830d7e181c3128b0f0a12120207cc1af03da04d40a8830b04be1bec14e80f9024d0e0e0f6830b026a03540dc81bb05722c6c0d286b10c16173c3038ad1105e053a19ac573070216f45644309805a049a0a8c1b90dc21b7c58b80f1163103e60dc81ed026a06fc497829d06ee15cc2b48381005a2bfc07c86e10dba2c5c1c18b1a81f307b40dc8135053a06fc497802d15fe0a5c18581af03760d9c22a80f902a2) (q (ReplayFast.packedGroup 6 0x124c0048577133642cc39987cb08fe11f420483cf08f2108c293844d0f2a1bec0938185030e19747a741178882160c81281c10792124c00485770eee42cc39987cb167601541e784791e9e3c041e283cb027a3a7408b80d9023a012a0d8d0311c0e06c21e4c4410b36070424983c88b3f10944e0840881f317bc07c43f589261ddc2bb90b30f9610241fa84788b3703b47e6456d85fe090a2abc4db084a16822aac4db00ba1094836455381da3dda2a6c4db09fb109484543c9941215da1e3c55b035906c6249870120f642fc4cd8735210a41840d88479079e102429384fd07920f1c4e8454b81da3df22a4c72b079d15163db8aa88a6b42cc1e745318a8e06a2220c441060a162c7c34441860a110476b801101da3de4297c0550a5b000c3bb452b8b163fda292c2090bb22d6a051d0a10145110620c84408a1f17bc10687fd0b51142e384875a8a132d4c11f450589de1012281cb250395130e02c8409030e130a177c2090eba1da40e4c1c905de2d6a182c3050a03000c2bb44d784060b7c0ff4305892642cc3e583050811134685d89d68987438405144b780b21dda25ac2bb0405049e08b811b059e049a259c0ed1f9d12363d287cd060d12062499081079d1176313857904d220340b6854901dd11660ff820305be08e222acff5041a3f8a164c20f0591114e134823e8883000c20084230806134c29883c511be422220ac2d51e45103e24283eb072507be26d805d03dd102e24984db211503e62f480f916b5102624983a68133124c04c825c87bf0d4c0d442d589262c7420c842305aa100a1e8c49310750f3e24983a4874315642b184a2873f0944120428981a22f442b784a2827300740a782251612080409c828886bb15e4191835c873b08241038e68870b05dc082438384be056c217840086ff101420085370a2613d21b3c43504bd0226041897f01110c96155832502090d7e0dd81bf010502ce26c80b286bb002429182aa86470c8c18d824086971e941d2425782fe095c0414343868a034212fc41504bd0d061b4837506e60b0c11c8200834f14f40d3433f884a3d9a19dc35303590cde0de81bb02050a261d48289066d0a1e14380e8866f0ea44fc85c885130a242e4433589b60fea199c225009d0cc60e0870106331d7c103895705de174a18ac49113350c4e27184028623144428c8402861b01740034309856a079453085e6860f0e9c182c42316a10bde103895703c60bbe122865685d343940f142db802e0f8c1e042d789b6017483c42d386021a82164c1cb0c1a16aa15cc05d1e690a7626c908884fb090413bc379060509d612b840884bf106c0ad424d89ea00ea10ac2a1080907be0f784768427016c16441ed80ba252a0f5c05b088101be10d806e83d3162c13a41af87aa19ba0d2c1c120f506760e089c8832300344b9418d84ce18c20c5c6c50815062622990e282e7098c30c416d80321ee20b5c58702d905a62c2864c82a3165c182414f8b1e134209fc5970ec504ee177837e8273130c1e741378a3a0e1209ac58b0729049624685aa824708041018219042e12d207cc77d0ec903de2bc8413072a03c6230840081af17bc6bc40d58cc61172069c5950afd033634f869d0c060f7a05cc42320d901b60df81b9161a253c0498bde80d708bc0eb403b837206ec0b08d95037206ec035806d027e04ec3778a45037a25742b0836f0172034c01d86d70c9e066c3288a41146e04446bc85ef1ae900ee06986070172035c0dd806b00da04fc0df81b9027624643778a4508b60a0437081bd12ba03542b681af06ee15a401d83b7066e1af47208a490bde140418686b11c6a213442785910b1e1f8c40d8ded1c4612cc25d82d7059e0332069c0b90afa035c0dd806b00da04fc0df81b9027624643778a4508b60a0437081bd12ba03542b7837d06ee15a435f80d314921a7c01d8501061a390419b85ef01e238d425e858d0cf6291a05cc0d7037601ac036813f037e06e409d89190dde291422d82810dc206f44ae80d50ade0df41bb856901721afc5248501061a034c01d869d066e39042f78e3501e212cc25d84bd148228ec523867b0b6619142bf40f1837206f40dd895d0ade06bc37e8797229a0b3c16d86cb146e291c319883881a715a41bb86bf070502e606b81bb00d601b409f81bf037204ec48c86ef148a116c14086e1037a257406a81af0c0e02e45248501061a1ac442687e3096e12cc25e8a3f1482291c30f8151146a00ec16983a081730ddc2b486bd0c0202e4311857e817306ec0de8505021501b60df81b90ae60e04069892500da116c2fc8aee80db01ac2dd806d0d1212f416d80b9037206ec0698a390272140c0df89250ada06bc06b855701e2008c3bb40f18c2e049a06bc4d700d501b605c81b901a601ac0dd80f900da03c4292852915d6054401d40b98372034c0dd83770ae615a41c086e10db61b74577803b15e62b2435186be80db06e406981bb147201ac2dd80d50ade0df425b84b309762ba45758ae302a200ec07b86b500da02e433e867f05d2192c30d8acd15a605cc18982d3067a1fc205cc0f70d6a06e4577815101f206fc49283770ad20e041b781bd0b3616fc556802b05ae035c392876d042607742ef85dd158e2b9c13780b9076e012467f406d837206fc49281bb147201b41c48ae481ef15cc1c080f681f3) (ReplayFast.packedGroup 6 0x33a46f881bf037217ec2b78561094e01843b48d6b00561d2c6e8402b9ad606fc0dc85fb06fa0dbc1638e0b037e06f424c893f13ca374401581e480c306fc0dc85fb19d242cc3c385db074e0e9421180bf001235ac1be81bf037206ec1c081bd0962022c013802d005e26144d182330e2e432c002806102661ddc6844787a16606fc0dc85fb06fa0dbc16385db037e06f449f89e5005a0e923c2cd5f093236aa0e3c209038d1e0e68e80111b751e063be81e28eff10a42f9477da0ae13ea37ec77d0dfa37723bec207041a36fa04ac1bf037202523bdd0610e3111e63ab84788ef30cdc89681048eef06e40dd815e8ee316443f5476f86fa0ddc19b858b05551db688a86508423084423b476584921942388c71103211d8e1ec911e8eb7003438b4757800e1f32328c5610ca10d2e003834a8eab06e40de875113ba25f408989fc8ea31d4460a810f15a91d46088810d15f9159e3d886f0887f15842b9843f03721d142b38c21021a2c2a3a6c0250e1d0fce6f883f31c151d2e15a8e0a8bcf179c1da87228e8b10ac39d8e108e8306e40dd873f81da057a04acbc112720254562473d9bb2136c6c745eb830e16c60dc85eb15ad01b60df81b90b6201b239dc4250852350a39cc42707451cd62b081b9037615a40af815d060213c20bdc37d070205ea07dc7170eb9000e00180fa862b000c18a413d800604f205cc00301710a76001829c88fb000c23e473380062dda324c0030c910f4600183d087eb000c1fa472f80062cea360c0030d811526001854885af000c16b41ef800607ba186c003061916be00185ae83d7000c0f5464f8006193a395c0032111150e00185428e53000c83641578006055a393c003157d1c9600189fe89f7000c27d46f180061bc237ac0030de91c0600187008e47000c83d471d80061dea38dc00320b91c6600190be8e2f000c85640078006001a286c0030a191c3e00187388e17000c3bf47078006203a381c00320d51bfe0018d3910a6344a0a3c003028d1bf6107820d1b611bee00188528df3134c178803a887b02f4061801b08791bde242848702b50a6e001829a8de70bb4361c28b046d179636185e48ddf160c2e346ed8a7e1292035c58500d51bae2c581d68dd309a415f451b84aa08f2113c24f044e075a1a1c2dd0685060e08181070a36060a371c46315e91b861ab84f48a6302f429880c083f700640fd46df810a119405683708dbb144425f853702b50ca61cb8395097e0ca236dc41907291b5614186d485a70b4c28245dd8552260a1e8c05b0bb907060e083d0864300541904523802a148a199c015066501be1bd806e84db1654136443b803610ea2aac5930aa903d600980f485b7163c16d46d582ca0d4c13746d385ce0aaa364c18502c91aee26981648817109c2054627901a05b407784b5068a263225ac595003209a431384b50d7511b62368a6288bb006422e409f8b0a027a09cc591027112de00e84b6844700642c882228d8f1cc42b181828d7705b4134826d03ed1ad61178a508a4f006c29346b1803a002a2f4c425074515de2bb85e88d5b281c3c783a28d430d8c7d145e9a0c2415c1d185e903c5088e313826901de05b411f82ff04461992190c3210be2086c5ab824f0d411aae81184930d4509b615e826d04051a8e001899a852711a414946a1831a0342344c5c705270a4c2fc468781da3dea337c49108e9027e2c8809e81a717fc06944fd8926136427e466da15607222a6c4910a9919ae0298ed285a70b4c3f94309892a0c2209ec13d2159199e02d80531e0117ce26d85f281d30a44074465d986a11d22f6c0ed1fa117a61028ab48a13096c3ac8508827b125439987cb027915de2f685e88367145c0d9435b830e0d6a05cc5770f961fdc26d805d0171195e26d89f3066902e624580b9078519461b7856906ee0936181824c8c9f016c343464d848a096c29241c98412072209ec13d13ad192602c81870c921bd20a3c059030e051c37a427f84fe1952325c0ed1f01192685c811a8c8f03b47e1464389e608ec01d45238be2148a318c5ff0cda18b210ac5f7086e0854147460f9e6a183c7ea462581da39b2311c0ed1fad187e1028a788c3b125442240a5a1b6029230dc0d10cf2186617e823c8a470c84590821b16ae08040ec8283069a148c068409f949e08740ec809f03ad185e29180388327064c12a835e896f189c1348188892f10a424b41c3838612da307c261138d181e2c991148bbf070410485de8bfb098450345df8df22cfa21dc49f08760f0a2eec42920d9176627784028b9f03b47ed45cd81da3cd22e5c009044217f22dac1bd06ee06ec1be85b485a7113c27782d28b7b015476445bb8ed207922dcc5790012149a2d9c26100e90e0e0768fca86cf0d9c27484e3070501d603a8a06827304e416d41478e8e051a1b3c40506ce100a2aac49d07c20f02293c4370bee0b1223ec49513350d46202844d080104f609e847885c315e400482e084ff196c1a8827e889b0ffc1dc82a102a1110624e83c087a3091c42942e186220b8208bc58b022d0cd602e8334822f045c7c38441022e3fcc2ab83c981da3ee208bc11708820b8c0e085551f350b8e0768f7883630b8c33f411d81b2002483980bd0486151c1a481a8822f0f240e083d10382161c2c183c90362110408b8011001e3c0474e8df51bf2)))) (q (q (ReplayFast.packedGroup 6 0x24c008800d19c61b9c50e800909120aac19b409380e235ac2b78561037e06e40de8d0d001e335440986e7143a00541f687830946004c23d8d1300a2124c6818205013209743f682e880e3345c038800d19d101c60df81bd07da08bc028403f807e01c468b800d01260df41b782bf0be233a2049c1bd001a15bc2b081bf19d2204c2518093013a06fc0dd8a7300ce24fa049cd6b037e06e40dd81bd0226022c03384b080e301c40498d1719d206f40df88130ade15842518525013b06f40df8813059d024e0dc81bd0bb6008c013897c80e300fc2c58d6b013a01c404983890926125468e8d2b0b261db40768ba508021cd2049c58b1ad606ec0de810501da124c24a8d1d1a56164c3b64071801a01c41c4809302360b3e6b584931be1046e2458d6b0ade0df40df81bb037a204c082810b01da0aa424a86510cfe33ec30190bc8127162c2b7837d0ae60dbc15f82c30be216541f7801d012501c60df81b9037601c448c8069147901c60df81b900e2019c494409d807e345c292858b0ade15841be837707020dbc14484a507620ebc049c7730ed900fe6b5856f0ac206fc0dc81bd013a00440078d1f19aa204c28684a30f060f1424983cf0f361e843ed90b9007e24b408d8985059e024c10282090092005468940938b5216ac22d8281097a25da01fc1bd037e0274008800f19aa204c3c1837d0702347c6b5850d078a0f3c3d290ab092606e42b78561094600fc30982350bf635ac68181870ee6342201fc1bf007e00540098d131a0608245ad8093126902766b5856f0ac20df40df81bb06ee0e041b781bd1a220034671881309461e0c249850d078a0f3c3d090850a4a0274004810508f6097204ec37d0702184c2d2809d046916966b58d35030e1dcc6c44525837e06e40dd892d00ce2902286c1bf037a01442d2804a89ef0ad42dd447981da1d0a1f9c4d30e7d050e2228404828335ac37a8747028102460a380910a1905060c381410df2050a1d2c4d907490eae24984788287061c0a186f0874b159c1fd415d85521224085414988521c92099c0ed0e69025601d84f701da06e40dd815c80cb019404a8d6b00ca01b4099858b031d04ce6e8874b06fa0dbc15f856f0cfe06e40de8dfd1c0a382c3318adf13d6043c617409580da04ca032cdd11ad60dbc032806d031e00bc1c0802b04de052411f406586fa0e0411a836f057e15bc33f806d037206ec04a80650e9615bc1be867f03720eac1f98dfd074a36521f9c1b91b8e36246df8663030e2b7a1d5c1b91c5e370c6d383a58412061c555414987161b6204ac6030cb501b6036838106de165c015826f0fe608fc2b085930dae00bc1d983af0756163c2be83770ad2025435f8698812b15842b484f30802101c1c4824507020dbc137837d057e06fc0dd81bd0b6a042c86581cd009205241d280951a790e9637f8ce4812b02546ca414986fa0ddc1c0836f154a1c9c6bc406d8b2615bc2c7837d0cfa00bc1d9857d0af218a41c0836f0b2e00ac13782430fe600bc1d585930d2601b204ac1bf03721d2c2f58187012a025c491406d880a0df41c0836f04de0afc69e806d0e7a05243a58d6a8293098404a409b8dfa33a2017c02f0b1e277c2b7837d074a19ec017858f01360f0400482db027e00ac1be81bb07020dbc2c185c721d205243f743a5805e163c163c6030fd5026e017858f0b06063a017c09b077200ac2b085730886026c09f83f3055a165c0c7802b005e0e9469e813f091635ac1dc84230b2e00742928381000218d4163825b0b16116231ac00f004a176c0c3858b1b11176e0df81b9037a249c01489068a4b35ac69e86491b290fce04d813f0b2e063c00e837d037e0e040de82010b16012c11c418f8ade15840c742c799b21a9c670409b837e06f404d805119d20b1c1f986fd1ba2148613085d287e700ac69e42c7813600ac0df81bb21960b1c09a84070b16075c1228d3d0df6345a163c1bf037a0144674409b86fa06fc1c081bd100608da015c1bf037a00ac0098635058e026c1d5804a813706fc0dc802b002602f404d825b0c6a108c2fd81bd0c26081402583c507e6378470c8d790812426c0f143f387e6078c3b4876121661f6c1d189e71c290fce6eb86ad1bb90b1e0158013037e06e42fd81bd058e1484309820500960f146b583f31ba1148601583a5837e06f440942c7813600ac00981bf037217ec1be83810c2608d4099c58b2229026e01580130dcd00be18084ef007500ae015801b005e15bc2b08583137e0d8c2524031a0ae1c62017c1bf037200ac00d85f719d217ec018802f1b623764007852d000a017401d83011b1d00be0df81b90bf633a4015801b0bee02f4018825b005e36d40078dfd1b6a026c29240d78e2e0bba017c6fd1a2e37dc006825b005d018602b871680630e041be8237037e06ec86585730ad2446c2108521108d00be02b8780805733a40df81b90bf60df41bb857307020dbc6f8802b0c0601840178d67026608dc55283cb041a2b2406b8b6c805f00ac301864119d237c416381bf037217ec2b7856106fa0e0411b802f0946124c0df81bd126a00b44d1402f8ade15840178031094606fc0dc81bd120e0df41b7890d02260afc48442c78056180c03081bf037217ec1be836f058e0afc3aa42c78ade158425141338056180c32040618ade15cc32083ee8057) (ReplayFast.packedGroup 6 0x7ec0d642118636084222ac53908be0342226c24f0906027221fc4cd0cf50a16142837b06da051a12fc53f04bd0b0e2c182db143a13840a784bf0a3214fc16180d0887b162c291408f87da2874047872087ff26fc4e683d905810fce88d804f01fe1cb21e9c2eb046d0ca6875851706510eee057864d0fe50ec61ca839708be09320aec3b9027e117c0ae4325864a041a0b1c15f0d1a058a1bec241047e0bf417c837c85570dd41bd82aa875f10941c6cb490a010e06277854081bb0374042437d84c602721bbcafb02090dbe0bb86de867b14a419e86370d96215433442d985b21ae21b3c1b50fe50c7618e836185fe02721afc3e9223d0b6619582d886a300f43a4434b8a32119c068404988d601221a1c31b068e027219bc4d90e05001600e859703fe284488d86eb069a0012199c50509de0c04066432982e6027417e8196862f1004073840286171dec52c42f58176090c0ef830285d318ec73c42e188aa081c107900a859f101c39242cb849a0e5a162c00f0a59088608b857e843f087c110809c8587117c1f28394858314fc1ca845f04bd0afe1b982e503050ace26c8728854300240604289a152078a002c0050c2d097e0028328849b001437b4239800a1b72108c005068506ce00281b2813f001404f41f7800a186a0f4c005089906fe0028350837b001417041bb800a0d9a0dcc00504bd048e0028122835f00143684197800a132a0c7c0050cf1062600284de82f70014150415d800a07a20adc005062d051e00281f6828300142834133800a1992097c0050a29049e00284e482430014165411f800a06ba08dc0050589043e002818880ef001403b4039800a00e2086c005025d039e00282c081a700140cb40d1800a056a04ec00501a1026e02d8006812b001404c8095094102662098400812f001400d83bd012b1b74202409393ae2a9c4e3408f81e60cca045c9ad0d45012603f86c4807f039c24d83d28077136c381402f813a0efa015c58701a5001601581b903760fcc002803f000e1f3401581bb037a03b41084005805600143a0402b8ac20ddc2b4836f00560932016c08b14e500ae01d8049005600bc6cd8785037606fc863808f007e0242015c02b009215bc2b0802f094e00ec0dd81bf218e023c04980951be235ac0c38681007e12640a084fb0e1e0d2c324914508460acc20284d3028e0c2c0dc81bf125a06f44c2802d097635ac093873721ae0bd204ac0491c15024e6b581bb037e00ec863808f009200bc01f8d431aae1264048c007091901b602e852c80cb1bd48428474807701242b78561005e129c1be836f00560b0c04a402f86ee0dbc048803b060601941ec802e80cb0ddc1b7809100760c0c0de81bf102601241be82c30702025c2c58065046e165c00e90e3031e0f0c2af80931c0217bc6fe40658b1600ac1b7837d0586075c11d90e300da09240328d3c812f0dbc024837d058606f40df88130ade15841c082390132165c04b4099837a06fc409837d070208e41b78049058615bc2b08a11012f026c2528096812315842b4809109e5025e04b80988123194403686510ac215bc02484a5021a15ec34b809107b20e541ff83ba812315842b78049094a17dc1b7837d05860e04121802f04de0f1400e81510402108c1028005007e1c5c04887fb1a96279c6a74091800a134c01f8d6b0e2e02443fd8d9f13ce368a086c6510ac215bc02484a5021a0f04124857f0b160e342da410d801209243b7857e812f025c6b540999ad606e40de854e812f025c089811121d9025e6b581b9037a268c0868ab6812735ac0dc81bd012627a432940939ad606e40de8653022604444c4408f8056023a038c77b08110126038863300921a04328404986fa162c1bb858705560cdc1c085730b062b241bb85690b0e1afc2b7837d0cfe162c15581bf037a00240498049012e33a46da8dfd1c02083c2f78b431726182c5c84097870215cc2c18ac906ee15a42c386bf0ade0df433f858b1ad606ec0de8dc31c7238bc67b85ef041e269c52f8b931722047c09083608127045c2c1858b06fa06fc1c081bd0472204c6f84071812e194430181bb037e431c1be836f01260afc2b7856106ee15cc1c0857f005619042c9844504de128c2028243047e096434a865900e219fa04bc37d06de024c15f856f0ac2194401591150b26128c04ac0971a79024e2ca876c807f02541b7837d01320b0c2ca8093007e15d408780ed0eda1d941c785b481330254049803f037606fc86385610ad2043c004835f013205ec0768642813306fc04a81b9007e06ec86385fb01320df41bb838106de06f44098289012f1d142b08573088635ac0de85b1087e044c04b410f81260df40dd8377037a1de204bc10f13c1025601f835f012a024c0dd81bf218e15841be83770ad206f409984f3007608ec0ae8097023600243bc415d8042057204bc5610ad206ec0df803f218e13cc01d82f11ad606e46778ce1030e136c565892f012e1ffa0aec0931b6a003c674411b81260df40df8381037a01243738234813b164c2524095807e06ec0df90c70ac215a404c835f0056027411d8094813b15840df81b90ae610f204cc093007e06ec0df90c70aea101c0008d6b037a34d46a3800f19b2204c6a1873b0812419c5544093837606fc865803e80e306ec0de815c807f00fc1be837700e2)) (q (ReplayFast.packedGroup 6 0x9ac01c83430481111e02e805b1d81037e04e818f0026037c29843c980b61c5a10fc0750015080e2fb8700840308041018267043d0f0e03a8742875312441c5c5010f9613521b7c427088d0d76248848c86b71d743b482f6868301d4832432b80ea1c82017c56b0aba00bc292407f80fe28b2187c32b03690a4658e8431023909e626084a282770db409d4263847e095e02480c283d30dbc3b941c38b2e12620dec01d0b2e0efc16083c0835f10943a7417b80ea06ba0a3c1870949047603a90930db62c7408bc311098e031e21c80d08143183431f407580ea162c0508f8680eb031c05085830b16045c7fa83c9023a3fcc2dc817b08463d0402c818700ea096c130810f1fc504762c580a10792047408bc0a10b16045c7f8411d801217c2063c52b0143045c2c1811d203602848038209203a0e0c098871d0e02174c3ac90ab04b6098408c82f704863d3477f830f1d35028608e811707063e6422e8f4d0a0201640c3819d0e3e14b474d8011018e028477f413b852214c2095c00f00223952031c06304f2269208ec13b0256051c08e81c3037a16e47a9872f05dd070e0a3812b041215e400485cb0e3a14242a1411d8276051c09582090af20024000800f002204740e183bf08460ea4731850d1d41070e1ed85691d41047609885b9037a15a42dc857900120f041df848b0846095c7808e9d0a86096c08e413b8bda051c09582090af200240ab87190e020f1482b83c1077e2cfc2e6848b084616e42cd85f70002095a095c13b0c8e04ec00485f10a0240242dc8f4900b206740958e94828f04ec2c1900b0b0612cc0a385b90b0604ac7a88e9f001e070a0a3c5830af2002425980b9204904ee26b8131021e096c22e85830af200240a383c507160f541eb813b037a07a41568201040a055c1318f51204a17ec2a041e98af2002413181e901723d3a131c5f11f3507a62bc800906b61c620dec0090be2409a09dc45d0752043c13382630b16161c1ae85830af200240bd813b08060d0427181ab013a0dc41a7414788ba0ea426b8131021e099c131858b0b0e0d742c1857b0af2002409f83bf0a7e051c04c813b037a0d0425e844f072602742b1841903d2286c1a74147821e11742bc8009077e108c09f853f0916135c12d858304f60e4c23d81470c1640941e190268c17017439441478b0617ec2bc847509b61f147a78f9b028e409a304c4db09ba40b22fdc4db2049026e04d870089af03b42f684d7021e096c22e857900120ea4740820f0a86172e4a0815689af160c25944418846150a1d4c12b0af200241ed868f077e14fc13d84430726119413fc0f3102504ee2bd8579001202640bd8435088206f4201839307ae0ea427181ab04fe04ec08542578d4624ec392412b813205ec21a81bd0b7200241ed83930832105c01f812b01a107fe02c852c81f3098407c41478fbe00242a1835b08460ab41df8201078a27c2063c579001207fc10184d708ae051a050c25b04c6099c05080c704ae172c04e44e589b60f421e1c57900121c7435187db09160f041e183c5084613944f345f78ebe19b22f8c579017115060c38540861f002406c830f069202f22f5c4070cad171e15d812282f715e400483bf0af200241e1840502f610022e0c107021603b41b240ff8b1603fc1518749072d0a4e2e382930b810dee1068b3e86e71a242e0434f86f60dcc12c827c824b0f2c10687df024906a61a781a88ba3083c00781ca8077017401d40a3801a028a226c2530899150602d85d0812f10dc04b434d869a1ba224cc3db0931040e076810288ab150422a45db8b0218c222ac51308a90d2e263834a8b6b1644372443b8b2610ea2aac0170aa90b2600782c8836705cc0d9446f80120ffa05fc009018a02fc23785b5156108e62928238834f03b4202853d034e12e40d4826b048511be004846f156516ee1238956874b103402b83a48b571afc2d5449d893a03422dac46b072916c623d86a28b570d541a3869a85031a7c29d869a822713a4202407b85021f92016c02d00f6044c088895c89c714e4271842f01a115464f78500825f0fb450e86b5045e1542093c0770826105c09781270809169621289c1139515d626d864e85770af415d809c84bf002412f83c086b701641ad457388d2298a2b7c40d0e4d15a61e281568a671c742f790c488c30e641ca8461049913261e5838c874f13241af430f80260364298408382ee020a158c58f07b2160c2e084c90ec50abe1d3870c806b003c10683cb09260f3c3ba879b05620abc0f087590fb600d44ad81cb0b5209e4299830f0d09158621a842f049a0ec42afc11f0731153e120869d0a3a250a1efc0bf07be03022a0c55b0ac62b72294c4290e5102c623a80b10c2114962ae856b0945148e02b87028a3f104c068451589d20932286c2610a85026621780988a0f0aa43b585dd0de618b2272c8510a85079e304872303ce1a2a081c1770205110620b8413086a047c2c9844101a113861ea80d088df118423780be89bf14042158a028997134c39544bf8862100225ec3c10dda0efa25dc01d07ff160c1ff44b186de1002253c1170015129624a865d13ad126600b868f05820efa22dc51901a109b600c826c874f1e3c1d342cf884e016c1678398842742cc3da8212827700ac320813a8637016c28f40a380a6032405184fa835b) (q (ReplayFast.packedGroup 6 0x3bfc166901a85e7100c189839509d20fa406842cd841214ac38e426b84d615e41799093163a03dc08b429985224192135c57904d509b61988e9a84d70bcc20c831681bf037c0c7856c839310d408940cb801e081c022c77d167d00860228fdd0b2e3f2200cc0cb00323f3401081c90c52154c2ca864b03d715e424641c99f96006401085971f8500867e680cb00323ee401085010e0242cc3da875f215607ac21283a3078a15042038aa9000207220f5c70121561d7c19885790c623f2c4ea859308f63f5423e83c080433f34065802103d63f64314854a83d700840658fb9003215e42c98fdf06623a144ea847b08fa152a0b6c245080e1c9a065c0190af23f340f5826b053209b428090b3059a109409d82130af205b42ca89ab1e7a032c4d88314859b14047e289ab1e6e016c0ce87211d050a6613581eb1f9a00642bc826d0a02082438087b521562cfc1988203000218341d78831155109b60f58fcd00423f643148f7c84d73f340f58fbb0c523dd20f5cfcd003215e42cb8fb903d614048348f3300b610a40ce872516de39fa0f5cfb90e021d7c85582f70bf505b673f90651e6504ee1e583ae81ab101c1e28540808b16542c98fc4804300642c7858d1f9a3f2c01086291f0100862c78fcb0c163f3200cc02103d609ac00c80d505323f3200cc01904da05b4134813b0a62116402280d901c226ac2a08a5309c50a6679a814f1fad09ae01080d51f9a12ec7eb8f7909fa3f2a111c05b058907ae06a8fcd03d6088c7eb8fd51f963f3c38c87090ace10942f2422383d600841118fb90a023cd410f8fcd00b606747404223803a05b422e826909320a620f5c02101aa07ac7e682231fae3f547e5836f1e69088e313802083d700744e689d90a7e12dc4f6844281ab00840f5827300ea180c32084b501aa3f347e58f351f9e1c6483087390e420f2c74041eb81aa3ee40108fcd04923f2c7ea8fd303d63f3c38c85e720c20ab4135880d1e6907ae248808f04463a0479a800f03d5035601082cd0042092425b8339049200747ea8fd31ef23f3c24a87190d46035423d83c50b990ce600e80cf13b22734231853f08850b3613980750d610b1e24984de85830044296422589b20ff20a7c4d907a104e611285b502720f8c0a785810dc6171215bc4d90e650ac626c864e853304ec22c41af8ef606ba07cc58309fd028621282b280433f0c15880a10c663f3431680f905823f3c01082c684e3004400140219f9e09c401082091fae3f2c26c87070bfe01d430a42719f9e1c743ac871920ae08247e581e503c60ce46cb8d931fae3f4c74084d90ba2256c1e582cd053209c424082b6858303e47e68fb90e46421431a82c11fad03e60508fcd077e127c16387190e3a415c3ac911500ea3f2c318802101f1127e1588fce877f02847dc911500ea18d434783db002e4194245849f077e110c2d885088c6b1c743ac871920ae18c617b8e808c5b0284216c587085918567eb8fd10bdb13640ab89b10e55159e2f78fd088bf1f7c38c42c788be3eea07ccfd10bfe109407c42b181423f3416385ed0c2a0ac21fec56707f90ac67eb8fcb05623a0400783f51ef1185630a8fd68bdb3f3405082c71f8218547dd85010f9617b45974629884a01c230ec3c50115151635b85448c3708242e946178e3215de3848576814302847e14615853a11ec3b1461188f61caa1e0ce8105c61d0a160c3db002e0f0215ac337137a0a72158c6111439033e14f80cf05622852050cfd501420ad47dc421f802e1a3c1ed83bf043e0b02050cfd50b063ee4050848d1f95028616183d902d63f4c7408207001e02847bc461389161d5c597461188f60a721e0c3c109162cba306cf3720ca3a0a305c4910e3241844e545ff9d02419479a42b59f9e3de410482b488a3082422845fb8e863a021dac3b5223905760ae8134891b124424645358a6a1402023c2a90ed605ac02383b48be316bc3528407137618522edc58b0bfe0aa424485db0a0d140e23d861c856b0ad422841f189220f2c0f889a0876b12242e08846851310ac13082888143125415a8a8f0a061da43b387cb076a028454a445f87e21c8c38c908520c217b44d08e7d08ea11ec1d783c509c6117a2f6c4931ee9179e24885e687870f0c4ea45cd89c6002a11cc3eb0471117e7de850121661fd48328f3088b7117c22d45cb89b2148a196c3cb216a0cb227fc4d907b20e543b1840708f60fec42084fe836319540d8865e88630dd413740c78862031a2dcc11d0015150603a83948a6f0c5c1ca446b8b16064a143c46b050d0f560b8853d017e41a2193c1370d7a0c9c88e43a7874e0f9a1d0c3d5026904361d08419163a0434201417b82f6002a0a0c9f913f61002099c133028114ae3ac81188a4b11bc834451f83261082284c3d5002e27541c9857908be274a10ac099003605c421b8527042a025c29b84ef163a15e44ea80ea893b127c24e43e78b1e0f642c1837284730f9c068410d821a08e41c944e380ea0e5a1aac3550485135e0da824281d70f7c0758ab106da29da26ac4170a3d131e20084e3080503c607883908983136c259c03b094b26f439544a3937a11da246c6a313620c2a227c50108562d221a1c5c103b50b961ed816a842f085c10c809c82170b94175810a86230f3c4d8825c84d712443fa42658622131c068403984ca) (ReplayFast.packedGroup 6 0xc3a0c3c1870665024e0049021092a1fdc35987c50846451482b809285570f14155433388de3e6218ac10d008201d41b1902b08de406403a848c862703b400c4307801e3a72086c10d015e09143f9825b00864194183858306c615c42468ea4860f010c0869065015e09143f9825b20d20c1a187c4250c2d0c1e2b88e9a85ef0cc474e42e1803626fa086c0410032010c1708001001e0bcc26d852520ca04342cf8e7285e7419474e42e180820064021806d1f36160c83283631d3a40ac103813d09ed013638b835a80870104026801901da010a16dc2610856185a0c2c1850d750a3e18087f3103a07cc276833a80870104026801903ba0c043f980af00860a0c137835303e506c618087f30daa02ba0c3c4db00ba06c2026c041009a0a3c125818685ab01d4303424b80ea13020c3c24b05aa003c7a790251f3608240c382d72056134454742d780ea40640838e9c85ab3d3c02c85df20490a3e0268041051e092c26d805d0a9a01d42d284930d410b0e21285f2855711ec271424b9e9e1394125428f809a0a3c2378f4c851f013402084e5051d04360868e9a851f002414783ff1eb50a3e02c80cb00ea00241ff8ea91f4e287423d814706c6410a136c3750556060a0f6c4db03631094394404d809a06c40078e63009a06c4000804103da3d3c26d859f1e4507b602687431e9906e61ed801703da15e40dc8620809b1394020804d04970e6c08a8f9b04c2092c870840884d715b404e410d8332043450e404d83621394135804104da013481e426d801e09843a1861b1d6109ae02084e5001e160c1b1901905861d8c75b847b08fa39d2101c2130a0107be2c18390838f10ac1308576837304344ea41b183fe01040b0c06d1e9d05160f7847b0732101c16b411d84c226a2086c47b0bd5041e2c9849881cf103416b40bb80ba01642de40878796021a040c4ef0bb2141404080f68083080c02085d90a0a13bc073808186021fcc05780bb01020582073c1dd0bb2106c27783010fe616dc1cf826e815b17641c08081015d021e1068156808309b4101804108322c742018313084613a40a280e7037212fc17b8461090a16e408e8583072602b41e284cf010e0e8c08382450f360a5c3ac8957038e3a12073c041040605140ee839b163a106420180e7094e007c2698423212a0432073c0e70db504361cd810d067209ac1248419080613a42698b1d08460c4c11c86db0af606c42d08f80828b0a3c0a28fca851f2c74211833902e23f6479b850d1fb5080e07b820304db01047dc420381ee0104770804104da0a3c1018a1d0332146424280c702261352147c0410c69080e00882031f9d09b607b826d00823b82136c0f7002209b40208f3500a6001c06b8fcf0b060d8c1ae8fd484db09b407bc5d9082e13bc3f980af0b6e03da136c26d00823de477080111e6a014c00187690196183c11a85551d0109b60208fca81ef0c3c199404384860904141826f06d2135a020c04304da010420c8b1d0806108c26985a11f0d0106136804100863ba4021828f1d12004c25380f70c0612347fd40f780860a3c7449065044203dc7c3877b08120f3c21183c5080a1454271428f8086015400686b706ba3fec30186411fea0f2c2a48f86851314043e590b309220c1a136c041008605147f8425d83763fda020c0431e82010402183391fea2c74211850d1fed01060218f4100b209747fa80411fee3e1c0c3842b0b65097602080431e823ba402c858306c63fec1ae86b7001a3a2450e847b028e3e1a020c04303ba09747a08ee91fe2072404c803f008201140068e89049a0f0a020c20505c20104744425d80863fc4096c1c904da04b20dcc25d0802101427481b884bb10e406381b90625010e12e804305120bcc147800f05aa0a64739428f85aa080c7ce41b1880613a4222856b08ca06c404384830d2a0944841428984ba010c19c8419163a100c21184d30b423e7479181bb1f3d0976147825d0086023468a8d1905123c0c78282091dae124c01a8e55068218740ab42898b060d8c2468f0883373c240cd8f0684bb010c147825d1e063b141048ed709260a22147c0550581097612e8ec504ba160c1b18f0906ba1b040958a1d08f6051c76b425d80aa004435b835d0f9a1c5c3ae858306c640dc2dd8ea5143a11ec12e8fa2837710ac286404b8cde26c452c40438086012c0b8c1710375012e02181450096010c11ac1c90259012e021804b046a00440078e4d090a09843b18a130ba508d613681ff046a01541018eca84db15ac1d3423581ae1c5c1ad8e688097010c0a280430392012c096c4d5098d013610485208097010c0ee80170ad60f8401f826d009601340968285046909b61f0801705b61314025404580b2011210ac39309a618420b8c41907ae12141c940958b061d8c2b08094828b05c42748437051e006c10a811f0779010e136800f1d3609b40088eff053209b40088eff0002077420c840309d20c4c11c839308f6134c0218b1d088a119404390c704a2059c07e8051046a0dac137824305e211dc89f814484db0dbc18a829904d9045e20c8b1d21261b6c25f8116862b0c54166436f862a0dbc02c8f4c862f106418b86da86df035c80d4315862a0ce4179c4190b060bca19cc419163a100c2c180e707290c562978efe85ef419411c854085e712fc17942cda03a))))) (q (q (q (ReplayFast.packedGroup 6 0x96c21185431ea5097e03a8316837f165c03a8099037e10d412f82650abd0f0602980591dc5029e3f9830104b6016c37890db0c9e10a426980a6875f3a3c0068eee83f309240fc87f2875b0f447324021896e008207dc0fb12b5035e008800f1cb10206008800f1cad008606b82690c4e1fcc25a81dd13560eb41d78fff004206942808081210a1ed41619042875f035c13487f3096a0ebc00c85010f961ed404982c31f5d0ebe04080d6875b26ac06b82690fe60eb404080190a021f2c3da82c320310eb622e848c8753136c1c1433580ea0eb2161c075066a136c2514155810e3fc206bc4b702aa26ac03a80d72032408c26c84b30705035e0aa89ab075e182416180d7096a0ea481542c3a05a109416187af20c210247d243af82aa0c4c4d543ad891a40aa1cbc08f20350e1e24884931db505564d5829102a90e061e5855086430c842e243698b0616441c082f58ad619cc1f4837285c3124431e40eb803610dc04b817b01d5025e1a080968543165c1ed825f0e4108561d682148443096c21180c8841741a403a8397159e107c21d84e083bf184c170409787b6275404c809680db0fc40368018836b0dd40a841ad8b2a08820d4c5830a6d021e04380931f0d021e04381a904163fca0d4c041074e3f8c7dc87211d123e1c24981a91e8210ac26180590e9906a602089ab1fc5021e04381a91ffa13f47f941a9810e3e347c484d90e0e3c847c68f8920ca39bc09d8f8b0b060302043c39b1f0e124c0d481ad010e14d44e186a2835b00ac25a836883530a247fd40ef8d5e153a060c425053502061488081001209a4077823f070e077c05e80c105fe096421c8285035206b20a8c151036a0964121836d06050556004826901de0e1c05e82a102aa0d2417a436980e2108c2158401080a3d1c7a2840709a60ebc7a143678b1a1712141c0af0fe60a0c137836906cd0a6e26c84a505350efe224847b059d0ef626c83bb80ae00341fe43b98ac6156c278437586d20dd413781de8193014c06443af8e161d4c2d743a7815a03da1cfc40303031b7c29c818109e90e4679f80531dcd0e063b88591070218121c5c401080a13ac26a40a78d92029a157c491055d0dae122836a841718a47c340c9801a032410584fa870b015c1ae4113818e044a1c0c5870ad60fa433b8372855f10ac13082ae86df124426f425d883207a458e41f1841a07c2025c7cd0095021e7f18ff11fea021c7448f8704ba024c832425d84ba3d02043c0871fe90dae20385ae810f021c7fb435d801a14b21adc20d0a410cb6215826106590d4e1e5844e83df122c21184a0817302e40c24065800e01943db83f908f6101c0f7434789b20cf213dc0570eb506163b980188147015c051818507f908f617c823c828f016c02b8ec4805f051c00b877301c2162c1ed872d026a146400b819302ea108413d802f0779051e0a38479003106e62148448828f06e41a38ff30262051c0708f4e828f06e41a38ff30b16041c81583db0e5a11ec10f9009028e3e6a1a3c1b9043e40241ed8035205a18241a385790c220e5a1a3c68f09160e2a070c58b07b61cb409a8519002e064c21081750866038219ec40d0a450ce6776820d1ca10cce4e38e7284ef08342e940e181c20f7a120c7271df1043600d810c82a308fc1208347086209da09fc2470e4d047e09f8151086a047a193c42f07ba0ee2190c43f0b850c5612d82f10a350c3e187800f00223932187ce61001a3b0a184ce71001a3b52183ce9f001a3c0a0edc1d90d86076a179c2a314a10bbe002815d040a15a210fc597043d0a3e076828e817f01d405f425f80ea097a16bc2d106790afe17582be819f163c06742ab808e176a13fc0ed070903c620980f08413147419341f386560c8209cc5910271011e02385dc83d7015c223418781da07ca01ac1c5006903d62c4850680bf017c07a413d841a0c2207ac041006a3fca02fc0f5000201d402080ed00be006206ac0d50a01043621989d281eb00d40208ff3008203b400c80750289037e03a827f13a903661528350809b049474e4035809a0104189804d049600d206bc05d008701d4021405f89b6010e39589bd0e0500d602680090086010402f8209006a004400783071f36166c09880d71e0209d406c80df06d604a429880f504b60f145ad909b079d035e7cd807505ae40ac54790190ed2140c4ea403580be0134021808d0082043406b82ef077642cc00c8df51bf201547808f9b079e00d41e28e9d09c603cc07a410d80be0134020830f05de0eec00c901905aa04f48154093892614d415586a280bf024c0209024809b024c0218041009a419402f8011021a41a4314818680bf010c832804d0126010402f810d03d6035c1dd805d003107ae02080430126013408682f320d2406c2498a0906b504360468df51bf207ac812405f8126017c08680570e2e035c3ae8e9f0b7640ba179d0651d3d07ae179803520d24062026c04320ca07ac187804d1ce50c3e0208f9a83d7024c7ce410d8256024c02090251e02043474e41878126010480d90191d36013600780410776006402e804c821b01041dd801900aa013206ad0b30f6a109455480d50745024e18a810d0082061c04985570625024e0c3810d062a010c020831300ea0d8c2378092830f043403a8363062a0104199818700323e8c3f9825b03d6) (ReplayFast.packedGroup 6 0x8b417940218042010a039c43907a9018e0db8062804b3d040438043004a3f9403980a51fce03547db8059039202640b8824d1dce0f0c296800d1d0d029604383f1004a010c7f2802f1d0e04e4021802500e602bc14782451dce1bec2068fea80e7021c02180251fca01cc0528fe70233161c2088489159e046a039c043004a021c7f28fef014a3f9c7f680951fd63fa4352871d0bde026c29986710bae3b9c1c880730a5902960218025029e3fba012c155014a046401240d5851e035208cc16b04920ecc02fc05f0015029605280250b0e10440b582e507ae0f6408c811b80860dd42b084190716054208cc26102d60f1474590030a1e4012052c02500b610442038148808303643b94025804a02940208ff2811f023c74440a5804a0104052871b0f6203543bf801881ab010c14140a580b60094020828f0032136c2944069893a1282012c0d500d2016c08c82610852046c7498f8d165214b401280a482370fc40174119829e01a208ac4290775035e50b8763019e05d4234824c81ab021c034814f200101a67f981551ffa01a404dc17b08322c7410a840280d30b6404a8099007e140403480031dd101a604c85f5019a0ebc04d806906721482034c00d1d221a942f7853300d22552066c01707b6204c0058075032901b602d806c8177101c2ea40a78826105c126835f01a1026e746800d1dd9024602c866a8087010c02a8086811f0034774406d884e0efa02ac06d01360154021801500020354005406d81360154008804300da045400a800b01263e6a036cf01060a3b5a032c59505760054100404b80b2087a003c0070095015604d80550f7601b202ac0d7019a026c0218055022a00540534055819a015400c80bb0a59015604d8043011e00542538537080e0464048805500c9046679c8ec1027e3cea048c015094e14dc203808f01223ca4793813f00c9045612f8720819b033406bc7bb01350336021809b019a07fc00c40cd802a14b402c81a88137010c0b0809b001e0334187825d03d1033602180cd0136058406b842700021ca4392820309a6101c03a817702c615741b840d7801e00443148e4e819b010c0b0809b019a003c132800f0022046c0de40cd84460a3c06b409b819a026c02186291e45033604d8f4f0136010c0b08e6304463d6438e8719019a1d64830882508463d4c08a8f570b2a04641e58f510b060bd41c541198a6a3c8a08ac49114b20b844d083c50cc23d442c885830dde1b6c10281191d8903360388f228123124c048409b8136033402181150359012e3d2804a835b00ac2968053035a07e61b7902a835b046c1448f08822b03340b080430c02161c0fc81ad04e60cd2066c09b0086033426f84931f3d0336066804302c20a841cd8353056204540388f9a8563046c2278501060a0f1438a8f9d0b22160c3b886051f4a0e5420382930cea0df412285af03223c1a150c4df092639ca066c16100860a8422783cb019a409426f8583092209cc81542a1819a3a7213ac4d307f906b61d381ad05a509961638e7481ef016c2138224819b03dc2ec841b0a0a13bc13a83010b6e1afc06642238bb2106407b416182c2003c0958e810086088c74e8e63081639ca111c419163a100c21184d30b4239ca10fc0531dc105860b0804300323cd429680531dc22c7420c84230806134c2d08f7882c307fc0b080430a5a015420a8ec4841f097c00541e99cce18a472f41c3884a1c920dec3051c9d06a6029800b04be024c76940a78016024c79240658016097c0498ebe808701947f88065014e3ff40d48ff309b23d0402d801d008506a610f80651e823a2400e817b03863ba2021c0430015032613f86d316fd01960328f4d014e408c064901900b6045415940c9814e01947a681a90e420e0c076805901920b0477f41a9814e019474d8f4d0236407477f80fb0382406c20381a8830b2dfc13f82e722190366244816b16fe036413f413989ca006208dc419163a097c39081e90193106458e825f0e420e7c00540b9899e0fba032c01d07fe019405380b9005e398c7a78f59003a3d44107800b00ea17b47a940b9817209947a840658976019205cc3270b2e160c1ec89d9058a1904322837280cb019405c802f0192003c08d82b12049046e00e820f029e1c743ed800b00ea409c4f383c5037903260a78e9c817302e400e817a8173087c09580b90386061478240b9803a165c75080b91d3d01960538223019240b4017805b1d4e003c816801d07b227644e6848b08460192064c01d0b2e04e4087811b1d4e096c21180c902f63c2a111c0a7054240b401782231d4d0a8600e817b206a3c2c2cb801d023610bc211810f04b60a8481c8ea7048e281c285895a858b00742cb83d906d212f2110c0530581070e2cb801d038503ee0078053048e03ea0e1c10f0442046a0c2c52d00b200740bd8597021e046c12d84230a861dcc77240b9821e046c12d8440814f029c05c8ff11e9a061480c811500b60ea4394418580ea3d3412f8537203a3bfc20381c1048e3a6c39383968173029c0df8597001202e405381bf001206140538075038606fc18981ff001e139474e40a78d620b147f887211d36003c80c8f4d062e029c7e543179e9a15d480c42c58d623d343908e9b074e3f2c02c82c51fe106167f984e5030902e605c8f4e84cb00742cb810f0236)) (q (ReplayFast.packedGroup 6 0x4062058d019029601c2019c017006600bc05887230e3642143d8811101964192088c4d906363c8c27e8f4c816300cc058906500ea03b40a840b1806600bc38c850120ae02c4314902281633cbc7d4826104262d6c2c19034806702c426c8b290e3a1c8c28087010f621d648428033019641a408884fd0e5611ec74d8207001e067418681cb00ae006414b8b7f1dfd04461988e72819703b4031c2c3003100ce26c8b290f620c6c39190851e4613f43958b2f08f600cc3b181608067123c39584ad0e3a1f6c3ac81e10a0204741ce84511eaa398c69f811108fe0b24007819d12ae00cc1e6806281632ca439187190f62421483080cb1f4a18a4811906900ea02c2065cf5900b6032c753411d823a39a40bd8b28823b04747a8417b8f620c6a0b0c4d906620eb20aac6671e9d040e17e8103025202720a8c4c10031052622f85a88183030481f413f80e63b6209cc0731f3d033e0538135108e0f9412640c180e63eb205dd025060e05147e740978b16025a034c4b31fa1005e7fb800183ba005c03480b3000202ec03b8121080e091406085af0e4e40c2060c7272069025e04b911a8177077405980010b16029403b81210a2e029c127809d0176063c21c81a3025e095a05dc1dd01660004090824500ee101c0ee80b31eb216bc7aa40b3808e04e406a4097857e076a000c097000202cc2c580bb019e030480c40cf817613642c587190e4612cc8309085053a11ec423872d08ce033c1f7906505c60c441c140cf853a11ec423872d08ce162c2b1851e8177162c00d877301763f3438c871b09ba1f7c3f0872b08f6211c3968407078a01f481240bb8ee613642c5871b053a12cc3f0847b1f9e3f4c2b388470d4a02ea059d02d0b161c6438d872320c21ec484280b19f4a0c4481190690586188a000cf591e9e02c42c58f4d1e460fd400082b4816300bc7a784d91ea23d5473183470e1609dc18a8ec4812f025c05880cf016604be11783ed00260fca059c0b3203204962c580c180e63e6a059c58b0a2e02940c780b3024a13642c584b31f9502ce05280b30b160302092c12509fa3e82092c4d90b16140419e870b21661f2c17883110a363b5a067c09701620774035801f0ee6033c7a740b18b1616b41ec85250b1e1d8c50b847b090a04040ba845b09420a4c2458661024a1a9405841258a4a3da476780eb80ae03e2067c4d90b1612cc79a4097819e162c7ac9023205a025c075809320ca162c0c980de81d713047c140978b1603b404b906501bf1c64391850120c242141888e7b04f63b72067c5251eb101ce38c80730e4502ce076901f1d36054477f817721d20a5c07f80b308f609fa04bc0ed20ca02940bb90e901fe09fc23d86ab1f4901a6034815480e74214830831080d3009400d8773009a0064834871b0e461ec484282c31fe5013600d9069012e05ec026807500e5013600d877301d5005e0ee808d004a162c03480cf002e013402380998c0a16642bf404d83ba035402683f100ee0484203824502c216bc38c901f206240ec0928ea2809b026438c8163203240ac0269024813304bc816401780d20234012813f002e00bc3a1817b0132048424d80de827f077406a813f00ee04842038419048a071c090824500ee10642038190827f077406a813f0e32415c0cd8195205904fe0b187190e1240d421485fc81ab1dac2ee80d505160f4a067c069011a00940678149027e0774155858b0a2e06f4113822b013a072403b812708ae120c0d486590ab619fa0e4c1c90376065482041c9832a412a0dec1bd00ee04842038419048a071e2d787271e361bec75c41bd8e32415c0ca819a836f06a409a8399090e08e20d4c417082608e4165414983ba0aac09f858b0a2e052403b8121024e101c20c8245049e0644115844d013a115c32c84730cfd06463938ebb0df63c720a4d0450376413209fc163025f162c0a440cf811a009403480cf025e04fc0ee82ab0b16041c0c8419ba0960dec75a41919d460d6c818413f835211ac2c581071d3a3c04333835c825f162c0838160819f023401281630b16041c02d8ea703260d747854069811a009409c8069025e033c09f80770242101c12281910b5e407c157903a832304bc046806b02c104fe81681952051033e09c80a50ec6285c0678485082619ec1f3412f82c604fa067c06b0272162c3b18a17019e121c2348101084101a60468025027204bc0c88069033506b627582fd02c906a603b836b0241066e2c68633011a01ac2c581952052407c75180770242071c2038419048a1c440cd41958b161c8c29087e7040a07640eb8297048a17c2034c08d00d6162c1ec8763142e01a423d8487020205d421083b108d2128414f848b040a11d43e690ab167d04063828c3304aa08a408080888323058c09741718486093c17e809c82c7016c2c582b482a300341d2412f827e04bc0a8858d0b160b6a0b0c58b205a3a9c03b812103261c6c20382451e161c4c0c84151811a01ac8228eaf00ee04842038419048a1bec789412f8b1601a4816406b833201ac03f812e827f016c2c5813f0293080c811413f8b16285c20383d9011607bc3924139891205ac2ee8411055204ae2df82090c5501a63b184870132158403440eb813203aa070c09701c1023e095808e82370a4412f40d585520ed2037c06f008501560e28054814b) (q (ReplayFast.packedGroup 6 0x1e8198307000d00660008035004a162c018801900e63c8a018c001006a04940124019800200d4012858b0405005e00b81d7050a08da00bc24f089a0c745324011800200d401280a50b16145c001803f00320f940088847090e093401a80250b1600cc04e86cf095210fc1f282ff0d7e0edc140853d0afa17e42e182050062005a008c001007e0f942c580108033000401a80250b16145c052803f0066027417f84a900061cb409a8485090e19ec0ba8421107e13cc00c403f8c0200ee0b5816f0bb9006634f846909f1005e0f281e3055a096c1ac40118a2e0294019809d05fe1a4441f83550d39000e2c58517014a01dc20b81210162093c22684e9063a0eda000c1dd002202cc0088003038a000400b81dd003201142c59039007641a4076902709b201a201dc58b204e407401d803f08e204fa01fc58b03ba00ec01f813f02ee1c1412a80db046d01162c580770242045c20b8413008a0a8c88d82eb0b82121412680c70132101404b853d017d0116090824f00ee012420b858b022e01340938517031e076c226809d048603fc108806105fa0d2424280bd00120dda00cc0170022000c2c581c50002077483280ed01c2006481c80c109b200fc25985ce807f136401f4019a0ca03b4070858b0a2e08ac113809d00ee049c22b84830352156c03040178022000c2c58517038a00040528033013a005c292858b0182407400c86291f690066097858b0076064c00c403f80e612cc7bf403b80ae13f473b800d084a089200cc4fd1db1005e2c58517014a063c09780770242033c02484390346030a001c0190022071400080030b16005c01d8f671ee23dcc7358f6d0536136410682770e321cac2f085e30fbe079c2d3403b802e006400881c50002000c01d816320a20d6c75e403b9d660d6c8244017803200440e280010b1600bc00b8f671ebe3dcc19f829a802f00bc00881c50002162c00b8203029e411a00bc011038a00042c5903f007e413a001c01100d600642c581c50002000c3828101040a211c3b1872d080e0f1400b85211ebd005e00b904f059e3dca00bc03f1ece13640884003803200442c58517014a00cc04e806b038a000400180ed05fa005c01d8045209e3af47b98429001a028a022c0451ece03ac7af404580a6011407c9026808b40fc75684d9022900ee78b8ecd1e3e3c4402d80f8802f00440e28001002d000e008806b003207140008003080e211c50b847b002e40fc8238f5f03d606e200bc58b002e40e42c5803b007f01b481340179e2e3b340368f1e80070064008806b038a000478280170006413c75e8f731fc200342ba400380d6000c12280450df600fa022cf671ebe07ac07c400380d6162c0eb8205007e00340018f67028a3cea001c00d00061da459f403f9cd63ab4759805301f1005e7828017209e3af40f5800d0a89005e2c58017048a075c102803b00da3f34759800d008900ee7b3833f077a39aa019c24f0452075a00cc1dd0022006403b8419024201fc0198245080e071400080171d9a39741ad8f18806701dc090824f024e162c28b822b019a06a4226809d0ab6115c03040198022048412280770832101c0e2800100d63c1400bcf530df63a82008c019002e00ec2c3848902d6104484980f1078a0534008804d006600fc1f784cf099a18ac19182a50072090c11f825906da0c0c076810502a61014211838d0102032a01fc48902d610442c390930066053420b906500260fac07680c7069e069c06280390c56168c3174033882e0fb41af80a7018e0264202834f0a7a1d2405f83768023161c244909303ba046406c811902d60f142c384892126077450e83eb036a0e2c211877b0746140438080330bee004477f403b803200fc01d8419163a0a44201829900161b7c2588439052900ee00c803f002e0774027808f0b0600ec04c80a708c2100204cc55b08720e2a01dc583069e00ec20980a70316156c21c8731080a14f405f80c3064a09b40e7838904660d9c4f1404f803200fc02681dd20ca004c1a080ed00760d3c0d4855b087210141bf81a709a614ec062825b069a013c030c67f0cb20262027c3ed143a11ec0798477009e187c3e2403f8032018401f8419163a100c107811b0a7200f42b280e309ea05dc863403d8a72103c12681ab072600f4082403f8032018400b81dd06ea06d423c803f01be0b3201fc0ed07da066450e80b108261214275803f0716151c0d6816502be03f402882310265037e18285010e023b5c00880030bee3c9a030c019002e018406f8095011f023c38083310bee3a7a06fc1dd01b306d400f877281971c0418c85f71d5502c62c180a70a6d018620c8b1d0806083c12e81808077100c20084390dc100ce78782711eb90066058801700661044203816b078a161c03082e5019605ac1e28411080e136408882e500760cdc2e5801900b603b43b980d920ca3b1a065c15101da4194065406180c2037c26c8411080e2ca401d85cb0f6200641fb877301b2109477f40df8822101c01d83370b96006402d80ed0ee603648348ec480c3047420884070b0e00ec28080190ee6036406f808100c23c4a08ec411080e161c594850102a21ec4076877301b2125c8348ed1061e0182088c4250746419c1fb40cb96521c643d89061092e17a47b14033806602c600b82f7005e3e6c05890650126) (ReplayFast.packedGroup 6 0xfbc3968173028204841b290eb036619fc0cb844d065e115c1338349006e009c011852c804f0f0403980908047049c32c872d08f601dc0908137023e064c0318173011a03940388189004600a4013897912d22422013c659004e243c48689111226245c48a84af0b3a1a0c16b4027804e022c03d8067005a0ba44b7407b870e395a014c7d112ce28044858a0513ba0b44033807a804701fc006802900461f443a88947127a18e476d407f9d3601cc739407189961012028c6e1028501060878267036500f61018f48806f01c486f40358956170a018cfab079639d2001c17701da00f40188035090e00dc0c3815f06020bf400184f0806f00c4076800b007a05dc147803705fa1a34001c55d0082432c2c5844b000603a2020c031004a00e6000800e806b03b4005827f16fe0b9c01a8351014a01043968184806b09fc5bf82e70062061c17c82fd013a028c1288083013600e2018c035007a03b40058051006e0be402081770062067c054824d2196032201ac051007a03b44d5800102ee4194834815f0772042401a8255013100d607689ab000241a4424838f006a0262028c0ed00161fcc18080b5030d00f60bb80ed015600f440e815f080a0d24354403d815613ac01e81590676090a01ec25d030e0bf40768179015a08fc128809d015613ac0058177020604a4069827f00a2100404280e30079014603f834b00a102b60c3823b08322122055c0ed015a002c0bb9065096202c422a80b3030e098c05581a0816702d425c82428163057c05b8404814f3d743938f5e814b05dc041809b01520224398836d078d028e0bb8085051a212201bc17701da20740c3853d09e2158c288851304fe021401b8108813703b40418037001501e659b8e708023161400880788077101c01d4099801e021e0438fe4812f145c09140438b16010a047c56b0cf605a203cc5dd055212241cc812b02d500167958005004200047a54005800a01147b0400580023d2c002807907b208141e28f7102ae3dba040c043043a3d9402182050436055c1e58e6680fb086c0ec407982ba0082038c2e705d60762037c56b0aba135403b406da1d60152034c45d0651018e10d832b03e6076403782dd04d207ea02ac17300a901860b9812100f20c740cb4055832e0bec1b04047808e035200dc12102da01da007c01b001e12d402a400fa01a01b480480711dee015c00d806900c23a54007840d048e07047a4856f00c6402c0ef901280e301b4804801b00d2018474a800f0b2614041e48f4908760434126820a80db006c03480611d2a164c2938f49201a026c77b80fb012a402a034d00700be402421280711f1d017e02f900680c70b5483440618e8601d4083401b838a00840309009202201a47c782b7202600bc74a800f20121c040d285010ebe42143da83c91e92006c1ff9009038a402c4ad8245015e018c0054069838a00840309009200e3e3c0e28021035e4042030c1c500424044030804d1e92026c1108ef680c30a24803405f860a3e3a019c12104a601dc04c803309aa08b423983e90b91013e0b681208097101c03b404980b60ae2022c58b00e500fe1ab84f080770f1403e4039850e08fa009c013030500d612a817701b6145c23881f68067063c00cc171047d004e36390e8800f016c02b8eca8007145c113822b01390006000803500060094003801b00bd001e00080350006001c7f84003802600042c58003007608d2001c0030026001c80d8077024205b480e40038002004c06785590066000a009c1dd000200442c58007032600e400c803f0026011400d90690ee60b5438c87df20ae130405d85671fa63f54027820d1575011677f83851d3500fe80c802f20d20b5401f403980720114024802f0095013e0008ea51d021fcc12d83328097162c01d80010326051c0ee84c10e32415c02580ed0362134c27384ed0e06034420383a080973cd47e7837b1d010126003901b1e9a052c286901c808b00e42c58193000e40648128f4f02aa3c040178e9d001a1df41bd40398b1600040c981dd0022001c254806b0072406474d8eff001a0114073901c808b064c77f83831f9640740d884d30679004e009802f0ee613047e5403fa05640a47cd9025027a3a7201dc485159d00e62c58193025a035a00bc05b06b9001e0008035010e162c0c980170002162c003839b003200ec2c58077082e104c0908033049e06a4126872d01720d0c1518039063a090a01dc58b00e63e6c3058fa28067156c08940178002162c30181dd00220e6c0198077008a104c1b181a9049a1cb405c8017068500ce2c5813900e63b5c7cd840d00ae070a018c41d01b9006628b80a50066063c135400783ba000401a80250022001c076858b0a2e02bc1278019006212347ab403183ba000401a80250b16001c07680110a2e02bc12780190062080c0fc40118c0200ec008403181da13bc0d840198fe6180c0d8826f06ae16aa008c489008e03d2003c001006a00942c58193000200d4012858b003201dc090824f000e08ac024831d089a13a407740078032000401a80250022162c0ee80d5007e001c7aa8e6300623d42003c04b000e0cb40dd8ea08093162c0db40458c06156427486cd143500fe15586030b1601dc090812708260d9400b911b03b60bb416f810b0cb21b3412640178546005a018c1f11ead)))) (q (q (ReplayFast.packedGroup 5 0x404c01f84d9006e1a9423d872d005a09e42498ca8804b003c00b8ee70b16123477e8025006600d201cc00f002e000c7738847026a009423d83c5006a0c2c77e8037202600ce2548032806f006c14e9008806704c400b80330702124c0164025801e005c59b802d008a009201ac0031ca500b60018ed4802f401c0058017001e00ea00bd007005a11ac80380391e923bdc74a801b002e4022019cef900063f1a004c0090e41004e0048012806300240d8402b801243a2005c0090015008e00489aa8037006c010858b0045009e10c85910069008e01080270652008a013c009004226ac0b9803102820484013824500ee101c00f80a7006600ac00283051e5e16bc7944033801200844d5801f00ee101c0b981410242009c12280a7060a0a24796403180da008200fc0090d61006e00d809500bd006e004801f003601342c581210326091401990690e8600c47a4804f0df61c9c74c40338242091480a8727202d007e025804c80370024026830500364194035803680370024026800b02420914182839b003e006c004804d20ca16140c9807702420c142b98ed5061200cc2978f76809f3be437d8e96809b003c012804d010d00e60049068803300e400c4041832e008201dca23011a0092016c0090e8500a655183fa80373e543938f92801300a4049801b00120ffc0168001200d006e016801b0002402a016c01b005201d40048021013e0104039901a803700a403a801b00c20084016804f2042407438e84950fb619c4351847b09c600ec1cc4061803600040148093200d006e0008041003601460078fe2803703b40008041201a3f0c125801b2011010603a80210b2e010422b81b2809f024c014402d8b2a00b2020c0750012025a018c04b04823bea016c0750012145c0b985c6805300b40148075001200040208fad1f22008404f90eb03663eac0f9818d0bde00c4102814880830104010807501da43ac0f98009013e00b41258f7d02761892020c0ed0002092c7bb402d805a1a1c016802904963e9a016c02d00023e3c03a80408073094c11e402d804200047c74029805200047c78fa3037e0a247cc4029807200043198075005a01443408363005209cc03b804f1f2901460008039005a0024028806100ce3e52030c001007200b4004806100cf05cc09082530b8d01867cb842d00ee04841b5900e80a3000401c802d0b2a163401bc0771f2a013c7c9402d80423e12014c0751f263ecc1398fb080470184090858b02e6050401180278b2208742e1815b0956065a011c58b011a01bc03b8127023e01442ad819300c60fbc0b5806f00ee049c08f858b0326018c04680510ab6) (ReplayFast.packedGroup 4 0x640a5872909b218247eb40118032004a006c019047e074c00940078042002a002c00b00420014005801b004601247e680591e9d00162c5800b00da002c0b980050b2208740038253001a027413381fd057a17740068585043a1644190846d011e298a006c585004e12ac2368168800f002c0028585001a06ca002c00b02e600142298773002a001c044817d001a02740218470801f052c80c8e9d09924092006c2670c31001e3b9800b002a007400284530036001c00680531e2a39641a98f0c801b3d9c7ad80810dd5001e00a801d00ae016c0038e4d02763b1a002c00b00d2002c12a8063048a006c006800500a63c5c78a8727080e04d417783c5089e3c32002cf651ece3dac2f7871d0e4e19c420385d70d4a211c2448004801b015c02d80071d9a393409d82ef1d8d002e028800b0022011a005c00b001e005c00d900903da0032007c0170036402402e800d8c523dda005c00f002e006c8048025005a162c005800d0c5201e401e400b802e006c804802500163d2401480f7202500a600b801b201200940058f49084e015c13a80308017002c00d900900ae005c0509013015e0c043f98245016a205c0e884d302ce0eac014840d1f2900b600b839b010d00960018039001e403c00b839b003640247738efb02ea162c28b883f004a)) (q (ReplayFast.packedGroup 3 0x42cc7cd902b2032052c3a74009800e0a8c0058173054e027400480070016164400781f48013001c001800b004605cc15382a3013a002c13382430016006c004400f8016099c00381cd03fa0d140204009a242003a002c003000e002c00d800904aa007c0fa8023001d000e003800b02e6001400482550006008c044817f00260a8c02a827c8027001c12a800b03aa0de410b40058016008c0058007000a0ca4021800a800b002c00380050026005610c911a80270014003800b002a15e428b807d00250056003800b087a002c002802b00260c7c02040058016008c00382a3001601540b982a7013a099c00f80050036) (q (ReplayFast.packedGroup 1 0x240028010801b00240018005000e002c0b9804100560c7c04e82670019002600581f3000d000e0018007001605cc00d82a70046002401780650a02) (ReplayFast.packedGroup 0 0x10016001c0028003002900160058007001a06cc13380030a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34963 : (runProg 6 (evenMask 217) (s34963,get4 s34963 0) p34963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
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
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h25 h41 h50 h51 h53 h55 h57 h69 h74 h75 h85 h89 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u105 := (R u41 Z2083 41)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34963 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,Z7538,(R u1 Z4 1)⟩,⟨(R Z986 u81 81),Z5017,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5611,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2924 113),(R (R (R Z6514 u25 25) u89 89) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z293,Z4173,Z293,Z293⟩,⟨(R u32 Z1221 32),Z5143,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5811,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3105,(R (R Z6782 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z504 74),Z4717,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1512 85),Z5274,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2351 48),Z6028,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,(R (R Z6984 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u74 Z715 74),Z4929,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1655 96),Z5396,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2550 113),(R Z6286 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R Z7305 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R (R Z7703 u25 25) u89 89),Z141⟩,⟨Z1023,Z5044,Z1023,Z1023⟩,⟨(R Z1974 u118 118),Z5681,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2989,Z6596,Z2989,Z2989⟩⟩,⟨⟨(R Z321 u3 3),Z4289,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1333 u10 10),Z5189,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2236 u105 105),Z5848,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3157 u117 117),(R (R (R Z6834 u25 25) u89 89) u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z574,Z4767,Z574,Z574⟩,⟨(R u96 Z1549 96),Z5309,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),Z6080,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,(R Z7054 u75 75),Z3392,Z3392⟩⟩,⟨⟨Z766,Z4945,Z766,Z766⟩,⟨(R (R Z1787 u3 3) u33 33),Z5459,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2647,Z6328,Z2647,Z2647⟩,⟨Z3647,(R (R (R Z7350 u25 25) u75 75) u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z184,Z3871,Z7773,Z184⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5067,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2026 u119 119),Z5711,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6686 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z349 u69 69),Z4457,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1408 u89 89),Z5217,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2273 112),Z5868,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,Z6886,Z3211,Z3211⟩⟩,⟨⟨(R Z639 u9 9),Z4846,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1581 32),Z5347,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2433 112),(R (R Z6128 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3439,(R (R Z7084 u25 25) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4970,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1815 u97 97),Z5524,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2675,Z6380,Z2675,Z2675⟩,⟨Z3694,Z7410,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z249,Z4001,Z249,Z249⟩,⟨(R u55 Z1167 55),Z5085,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2061 112),Z5765,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,Z6734,Z3052,Z3052⟩⟩,⟨⟨Z386,Z4625,Z386,Z386⟩,⟨(R u96 Z1445 96),Z5257,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2319,Z5970,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6935 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z4907,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1632 32),Z5368,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2476 112),(R Z6236 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,Z7142,Z3498,Z3498⟩⟩,⟨⟨(R Z957 u3 3),Z4994,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1853,Z5563,Z1853,Z1853⟩,⟨(R u55 Z2797 55),(R Z6430 u118 118),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3761,(R Z7482 u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R (R Z7580 u25 25) u89 89),(R u65 Z25 65)⟩,⟨Z993,Z5021,Z993,Z993⟩,⟨Z1927,Z5649,Z1927,Z1927⟩,⟨Z2958,(R (R Z6524 u25 25) u89 89),Z2958,Z2958⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4205,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1236 96),Z5147,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5816,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3121,(R (R Z6795 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4739,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1521 32),Z5284,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),Z6042,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,(R (R Z6990 u25 25) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z736,Z4933,Z736,Z736⟩,⟨(R u98 Z1749 98),Z5404,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2557 113),Z6294,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3596,(R Z7312 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z156,Z3855,(R (R Z7709 u25 25) u89 89),Z156⟩,⟨Z1028,Z5051,Z1028,Z1028⟩,⟨(R u55 Z1993 55),Z5692,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2994,Z6620,Z2994,Z2994⟩⟩,⟨⟨Z331,Z4353,Z331,Z331⟩,⟨(R u74 Z1353 74),Z5195,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2241 u75 75) u105 105),Z5855,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3167,Z6848,Z3167,Z3167⟩⟩,⟨⟨(R u74 Z605 74),Z4775,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1559 96),Z5327,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),Z6092,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,(R (R Z7063 u75 75) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R Z773 u75 75),Z4949,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1796,Z5470,Z1796,Z1796⟩,⟨(R (R Z2651 u50 50) u51 51),Z6340,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3656,(R Z7369 u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3876,(R Z7803 u118 118),(R Z188 u66 66)⟩,⟨(R Z1116 u21 21),Z5071,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2030,Z5727,Z2030,Z2030⟩,⟨Z3032,Z6710,Z3032,Z3032⟩⟩,⟨⟨Z354,Z4501,Z354,Z354⟩,⟨(R (R Z1412 u75 75) u89 89),Z5225,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2280 112),Z5872,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u55 Z3228 55),Z6893,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z645,Z4865,Z645,Z645⟩,⟨(R u96 Z1601 96),Z5353,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2437 112),Z6140,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3447,(R (R Z7096 u25 25) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z906 u50 50),Z4974,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨Z2679,Z6396,Z2679,Z2679⟩,⟨Z3703,Z7421,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z260,Z4033,Z260,Z260⟩,⟨(R u85 Z1186 85),Z5101,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2070 112),Z5778,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3077,Z6742,Z3077,Z3077⟩⟩,⟨⟨Z404,Z4641,Z404,Z404⟩,⟨(R u96 Z1452 96),Z5261,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2335,(R (R Z5986 u25 25) u89 89),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6948 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z679,Z4913,Z679,Z679⟩,⟨(R u96 Z1643 96),Z5376,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R Z6244 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3505,Z7149,Z3505,Z3505⟩⟩,⟨⟨Z967,Z4998,Z967,Z967⟩,⟨(R u98 Z1858 98),Z5576,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6442,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3765,Z7495,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3822,(R (R Z7586 u25 25) u89 89),(R u1 Z41 1)⟩,⟨Z1010,Z5031,Z1010,Z1010⟩,⟨(R Z1950 u34 34),Z5662,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6570,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z304,Z4233,Z304,Z304⟩,⟨(R u96 Z1244 96),Z5156,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u41 Z2203 41),Z5827,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3134,Z6803,Z3134,Z3134⟩⟩,⟨⟨Z522,Z4747,Z522,Z522⟩,⟨(R u32 Z1531 32),Z5297,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),Z6048,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3373,(R Z7004 u118 118),Z3373,Z3373⟩⟩,⟨⟨Z740,Z4937,Z740,Z740⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5412,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2605 113),Z6300,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3616,(R Z7324 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z161,Z3861,(R (R Z7720 u25 25) u89 89),Z161⟩,⟨Z1035,Z5057,Z1035,Z1035⟩,⟨Z2007,Z5697,Z2007,Z2007⟩,⟨Z2998,Z6664,Z2998,Z2998⟩⟩,⟨⟨Z335,Z4397,Z335,Z335⟩,⟨Z1377,Z5199,Z1377,Z1377⟩,⟨(R u48 Z2248 48),Z5859,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,Z6857,Z3181,Z3181⟩⟩,⟨⟨Z618,Z4780,Z618,Z618⟩,⟨(R u32 Z1573 32),Z5334,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R Z6108 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,Z7068,Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4956,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1800,Z5482,Z1800,Z1800⟩,⟨Z2664,Z6350,Z2664,Z2664⟩,⟨Z3665,(R Z7386 u75 75),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3880,(R Z7836 u118 118),(R Z193 u66 66)⟩,⟨(R u85 Z1124 85),Z5075,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2041 48),Z5742,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3043,Z6717,Z3043,Z3043⟩⟩,⟨⟨Z375,Z4529,Z375,Z375⟩,⟨(R u32 Z1420 32),Z5242,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),Z5946,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3259 u119 119),Z6900,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z651,Z4893,Z651,Z651⟩,⟨(R u96 Z1605 96),Z5358,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2463 48),(R Z6152 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3455,(R (R Z7122 u25 25) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z924,Z4978,Z924,Z924⟩,⟨Z1843,Z5543,Z1843,Z1843⟩,⟨Z2750,(R (R Z6406 u25 25) u89 89),Z2750,Z2750⟩,⟨Z3710,(R (R (R Z7439 u25 25) u89 89) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z265,Z4065,Z265,Z265⟩,⟨(R u32 Z1203 32),Z5128,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2076 112),Z5787,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3082,(R Z6766 u75 75),Z3082,Z3082⟩⟩,⟨⟨(R u74 Z488 74),Z4681,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1466,Z5265,Z1466,Z1466⟩,⟨(R Z2342 u105 105),Z6000,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3321,Z6956,Z3321,Z3321⟩⟩,⟨⟨(R Z694 u10 10),Z4921,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1647 96),Z5380,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2484 112),(R Z6260 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3514,(R Z7164 u118 118),Z3514,Z3514⟩⟩,⟨⟨Z971,Z5002,Z971,Z971⟩,⟨Z1871,Z5583,Z1871,Z1871⟩,⟨Z2856,(R (R Z6498 u25 25) u89 89),Z2856,Z2856⟩,⟨Z3773,(R (R Z7513 u25 25) u89 89),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3828,(R (R Z7697 u25 25) u89 89),(R u65 Z126 65)⟩,⟨Z1017,Z5035,Z1017,Z1017⟩,⟨(R u98 Z1957 98),Z5668,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2978,(R Z6582 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z314,Z4249,Z314,Z314⟩,⟨Z1325,Z5183,Z1325,Z1325⟩,⟨Z2209,Z5836,Z2209,Z2209⟩,⟨(R Z3152 u117 117),(R Z6813 u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4751,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5304,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R (R Z6059 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3382,(R Z7022 u118 118),Z3382,Z3382⟩⟩,⟨⟨Z747,Z4941,Z747,Z747⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5417,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R Z2626 u119 119),(R (R Z6308 u25 25) u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3620,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z174,Z3866,(R (R (R Z7726 u25 25) u89 89) u118 118),Z174⟩,⟨Z1041,Z5062,Z1041,Z1041⟩,⟨Z2018,Z5704,Z2018,Z2018⟩,⟨Z3009,(R Z6678 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z345,Z4413,Z345,Z345⟩,⟨(R Z1384 u25 25),Z5203,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨(R u48 Z2259 48),Z5863,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3206 u118 118),Z6871,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z627,Z4814,Z627,Z627⟩,⟨(R u32 Z1577 32),Z5342,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),Z6118,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,Z7076,Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4966,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1810,Z5502,Z1810,Z1810⟩,⟨Z2671,(R (R Z6360 u25 25) u89 89),Z2671,Z2671⟩,⟨Z3672,(R (R Z7400 u25 25) u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3886,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1147 u118 118),Z5080,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2048 48),Z5746,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3048,Z6723,Z3048,Z3048⟩⟩,⟨⟨Z380,Z4585,Z380,Z380⟩,⟨(R u32 Z1431 32),Z5252,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u41 Z2312 41),Z5958,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3264,(R (R Z6927 u75 75) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z660,Z4901,Z660,Z660⟩,⟨Z1624,Z5363,Z1624,Z1624⟩,⟨(R u112 Z2472 112),Z6164,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,(R (R Z7127 u25 25) u89 89),Z3488,Z3488⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4985,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u98 Z1847 98),Z5547,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6418,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3756,Z7455,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z272,Z4121,Z272,Z272⟩,⟨(R u32 Z1215 32),Z5137,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z5806,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3100,(R Z6777 u75 75),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z495 74),Z4701,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u85 Z1500 85),Z5269,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2346 u105 105),Z6020,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3325,Z6965,Z3325,Z3325⟩⟩,⟨⟨(R u74 Z703 74),Z4925,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1651 96),Z5390,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2506 113),(R (R Z6274 u75 75) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,(R (R (R Z7296 u25 25) u75 75) u89 89),Z3531,Z3531⟩⟩,⟨⟨Z981,Z5013,Z981,Z981⟩,⟨(R (R Z1894 u33 33) u53 53),Z5588,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6503 u25 25) u89 89),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3795,(R (R Z7519 u25 25) u89 89),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,Z7540,(R u1 Z6 1)⟩,⟨(R Z988 u81 81),Z5018,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5612,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2930 113),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4185,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1229 96),Z5144,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2176 98),Z5812,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3108,Z6784,Z3108,Z3108⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4725,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1515 u89 89),Z5275,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2352 48),Z6030,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R (R Z6986 u25 25) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z721,Z4930,Z721,Z721⟩,⟨(R u96 Z1656 96),Z5397,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6288 u75 75),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3575,(R Z7306 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3848,(R (R Z7704 u25 25) u89 89),Z152⟩,⟨Z1024,Z5046,Z1024,Z1024⟩,⟨Z1977,Z5683,Z1977,Z1977⟩,⟨Z2990,Z6598,Z2990,Z2990⟩⟩,⟨⟨(R Z322 u3 3),Z4301,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u74 Z1347 74),Z5192,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2237 u75 75) u105 105),Z5849,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3158,(R (R Z6836 u25 25) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z588 u10 10),Z4772,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1556 96),Z5312,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R Z6082 u118 118),Z2401,Z2401⟩,⟨Z3393,(R (R (R Z7057 u25 25) u75 75) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z770,Z4946,Z770,Z770⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5463,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R Z6330 u118 118),Z2648,Z2648⟩,⟨Z3649,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z185,Z3873,Z7774,Z185⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5068,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2027 u119 119),Z5712,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3026,(R Z6688 u118 118),Z3026,Z3026⟩⟩,⟨⟨(R Z350 u69 69),Z4481,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5221,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2274 112),Z5869,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u55 Z3222 55),Z6887,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z640 u9 9),Z4848,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1582 32),Z5348,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),Z6134,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3443,(R Z7090 u118 118),Z3443,Z3443⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4971,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u97 97),Z5526,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2676,Z6390,Z2676,Z2676⟩,⟨Z3697,(R (R Z7412 u25 25) u89 89),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z250,Z4009,Z250,Z250⟩,⟨(R u85 Z1175 85),Z5086,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2064 112),Z5771,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,(R (R Z6737 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z392,Z4629,Z392,Z392⟩,⟨(R u96 Z1446 96),Z5258,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2329,Z5974,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6937,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z669 u69 69),Z4909,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1633 32),Z5373,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),(R Z6238 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,Z7144,Z3500,Z3500⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4995,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1854,Z5564,Z1854,Z1854⟩,⟨(R u55 Z2807 55),(R Z6432 u118 118),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3762,(R (R Z7490 u25 25) u89 89),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3818,(R (R Z7582 u25 25) u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z996,Z5028,Z996,Z996⟩,⟨Z1932,Z5652,Z1932,Z1932⟩,⟨Z2959,(R (R Z6526 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R Z299 u66 66),Z4213,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1238 96),Z5151,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨(R (R Z3126 u53 53) u57 57),Z6798,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4741,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1522 32),Z5286,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),Z6044,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,(R (R Z6991 u25 25) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z737,Z4934,Z737,Z737⟩,⟨(R u98 Z1750 98),Z5405,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6295,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3613,(R Z7314 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z3858,(R (R Z7710 u25 25) u89 89),Z158⟩,⟨Z1029,Z5053,Z1029,Z1029⟩,⟨(R u55 Z1996 55),Z5693,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2995,Z6624,Z2995,Z2995⟩⟩,⟨⟨Z332,Z4369,Z332,Z332⟩,⟨(R Z1355 u89 89),Z5196,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2242,Z5856,Z2242,Z2242⟩,⟨Z3175,Z6850,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z606 74),Z4776,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1560 96),Z5328,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),Z6094,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R Z7065 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z774,Z4950,Z774,Z774⟩,⟨Z1797,Z5472,Z1797,Z1797⟩,⟨(R (R Z2652 u50 50) u51 51),Z6342,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3660,(R Z7371 u75 75),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3877,Z7805,(R Z189 u66 66)⟩,⟨(R Z1120 u21 21),Z5072,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u48 Z2032 48),Z5733,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,Z6712,Z3035,Z3035⟩⟩,⟨⟨Z359,Z4505,Z359,Z359⟩,⟨Z1413,Z5230,Z1413,Z1413⟩,⟨(R u112 Z2281 112),Z5930,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,Z6895,Z3234,Z3234⟩⟩,⟨⟨Z647,Z4875,Z647,Z647⟩,⟨(R u96 Z1602 96),Z5355,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2457 48),Z6146,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3451,Z7104,Z3451,Z3451⟩⟩,⟨⟨(R Z907 u50 50),Z4975,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1828,Z5540,Z1828,Z1828⟩,⟨Z2680,Z6398,Z2680,Z2680⟩,⟨Z3704,(R (R Z7435 u25 25) u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z261,Z4037,Z261,Z261⟩,⟨(R u85 Z1188 85),Z5104,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2071 112),Z5783,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,(R Z6743 u118 118),Z3078,Z3078⟩⟩,⟨⟨Z405,Z4645,Z405,Z405⟩,⟨(R u96 Z1456 96),Z5262,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2336,(R (R Z5988 u25 25) u89 89),Z2336,Z2336⟩,⟨Z3318,Z6950,Z3318,Z3318⟩⟩,⟨⟨Z680,Z4915,Z680,Z680⟩,⟨(R u96 Z1644 96),Z5377,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3506,Z7151,Z3506,Z3506⟩⟩,⟨⟨Z968,Z4999,Z968,Z968⟩,⟨(R u98 Z1859 98),Z5577,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6444,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3767,(R Z7496 u118 118),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3823,(R (R Z7587 u25 25) u89 89),(R u65 Z115 65)⟩,⟨Z1014,Z5032,Z1014,Z1014⟩,⟨(R u98 Z1951 98),Z5665,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6572,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z308,Z4237,Z308,Z308⟩,⟨(R u96 Z1245 96),Z5160,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u41 Z2204 41),Z5832,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3141,Z6805,Z3141,Z3141⟩⟩,⟨⟨Z531,Z4748,Z531,Z531⟩,⟨(R u32 Z1532 32),Z5298,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),Z6050,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,Z7008,Z3375,Z3375⟩⟩,⟨⟨Z741,Z4938,Z741,Z741⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5413,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2615 113),(R (R Z6305 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3617,(R Z7326 u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3862,(R (R Z7721 u25 25) u89 89),(R Z162 u3 3)⟩,⟨Z1036,Z5058,Z1036,Z1036⟩,⟨Z2010,Z5699,Z2010,Z2010⟩,⟨Z2999,Z6668,Z2999,Z2999⟩⟩,⟨⟨Z336,Z4401,Z336,Z336⟩,⟨Z1379,Z5200,Z1379,Z1379⟩,⟨(R u48 Z2249 48),Z5860,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,(R Z6858 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z620,Z4783,Z620,Z620⟩,⟨(R u32 Z1574 32),Z5336,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),Z6110,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3428,Z7069,Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4958,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1801,Z5487,Z1801,Z1801⟩,⟨Z2668,(R (R Z6357 u25 25) u89 89),Z2668,Z2668⟩,⟨Z3666,(R Z7387 u75 75),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1126 85),Z5076,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2044 48),Z5743,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3044,Z6718,Z3044,Z3044⟩⟩,⟨⟨Z377,Z4537,Z377,Z377⟩,⟨(R u32 Z1425 32),Z5247,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,Z5950,Z2295,Z2295⟩,⟨Z3260,(R Z6917 u75 75),Z3260,Z3260⟩⟩,⟨⟨Z654,Z4898,Z654,Z654⟩,⟨(R u96 Z1606 96),Z5359,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2466 48),Z6158,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,(R (R (R Z7123 u25 25) u89 89) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z927,Z4979,Z927,Z927⟩,⟨(R Z1844 u34 34),Z5544,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2754,(R (R Z6407 u25 25) u89 89),Z2754,Z2754⟩,⟨Z3715,(R (R Z7441 u25 25) u89 89),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z266,Z4105,Z266,Z266⟩,⟨(R u32 Z1209 32),Z5132,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u41 Z2084 41),Z5788,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3086,(R (R (R Z6768 u25 25) u75 75) u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u74 Z489 74),Z4685,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5266,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R Z2343 u105 105),Z6008,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3322,Z6957,Z3322,Z3322⟩⟩,⟨⟨Z695,Z4922,Z695,Z695⟩,⟨(R u96 Z1648 96),Z5381,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R Z6264 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3515,(R Z7166 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z972,Z5004,Z972,Z972⟩,⟨Z1873,Z5584,Z1873,Z1873⟩,⟨Z2866,(R (R Z6500 u25 25) u89 89),Z2866,Z2866⟩,⟨Z3774,(R (R Z7514 u25 25) u89 89),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3829,(R (R Z7699 u25 25) u89 89),(R u65 Z127 65)⟩,⟨Z1018,Z5036,Z1018,Z1018⟩,⟨Z1959,Z5669,Z1959,Z1959⟩,⟨Z2984,(R Z6584 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z315,Z4257,Z315,Z315⟩,⟨(R (R Z1328 u10 10) u25 25),Z5184,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2214,Z5837,Z2214,Z2214⟩,⟨(R Z3153 u117 117),(R (R Z6830 u25 25) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4757,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5305,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R (R Z6060 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,Z7024,Z3384,Z3384⟩⟩,⟨⟨Z748,Z4942,Z748,Z748⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨Z2628,Z6314,Z2628,Z2628⟩,⟨Z3642,(R (R (R Z7345 u25 25) u75 75) u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z175,Z3868,(R (R Z7730 u25 25) u89 89),Z175⟩,⟨(R u85 Z1070 85),Z5063,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2021,Z5706,Z2021,Z2021⟩,⟨Z3018,(R Z6680 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z346,Z4417,Z346,Z346⟩,⟨Z1395,Z5205,Z1395,Z1395⟩,⟨(R u48 Z2260 48),Z5864,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,Z6873,Z3207,Z3207⟩⟩,⟨⟨Z628,Z4821,Z628,Z628⟩,⟨(R u32 Z1578 32),Z5344,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),Z6120,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,(R Z7077 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4967,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1812 u97 97),Z5505,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2672,Z6366,Z2672,Z2672⟩,⟨Z3675,Z7402,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3977,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,Z5082,Z1148,Z1148⟩,⟨(R u48 Z2050 48),Z5749,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3049,Z6725,Z3049,Z3049⟩⟩,⟨⟨Z382,Z4589,Z382,Z382⟩,⟨(R u32 Z1432 32),Z5253,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u41 Z2313 41),Z5960,(R u41 Z2313 41),(R u41 Z2313 41)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6930 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z663,Z4903,Z663,Z663⟩,⟨(R u32 Z1627 32),Z5365,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2473 112),Z6166,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3489,Z7137,Z3489,Z3489⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4991,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u98 Z1848 98),Z5548,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6420,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3758,(R Z7456 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z287,Z4133,Z287,Z287⟩,⟨(R u32 Z1216 32),Z5138,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,Z5807,Z2136,Z2136⟩,⟨Z3101,(R Z6778 u75 75),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z497 74),Z4705,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1501 85),Z5270,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2348,Z6022,Z2348,Z2348⟩,⟨Z3326,(R Z6966 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z704 74),Z4926,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1652 96),Z5391,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2508 113),(R (R Z6276 u75 75) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3533,(R Z7298 u75 75),Z3533,Z3533⟩⟩,⟨⟨(R Z983 u81 81),Z5014,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5597,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z2891 u119 119),(R (R Z6504 u25 25) u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3799,(R (R Z7520 u25 25) u89 89),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3814,(R Z7541 u118 118),(R u1 Z13 1)⟩,⟨Z989,Z5019,Z989,Z989⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5624,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z6522 u25 25) u89 89),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4189,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1232 96),Z5145,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5813,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3109,Z6787,Z3109,Z3109⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4729,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1519,Z5276,Z1519,Z1519⟩,⟨(R u48 Z2359 48),Z6032,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R (R (R Z6987 u25 25) u89 89) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨(R u96 Z1657 96),Z5399,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2552 113),(R Z6290 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,(R Z7307 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z153,Z3852,(R (R Z7706 u25 25) u89 89),Z153⟩,⟨Z1025,Z5048,Z1025,Z1025⟩,⟨(R u55 Z1989 55),Z5684,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2991,Z6608,Z2991,Z2991⟩⟩,⟨⟨(R Z323 u3 3),Z4337,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u74 Z1349 74),Z5193,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2238 u75 75) u105 105),Z5852,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3163,(R (R Z6837 u25 25) u89 89),Z3163,Z3163⟩⟩,⟨⟨Z590,Z4773,Z590,Z590⟩,⟨(R u96 Z1557 96),Z5317,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R Z6084 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R Z7060 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R Z771 u75 75),Z4947,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5466,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6332 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3651,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z186,Z3874,Z7775,Z186⟩,⟨Z1095,Z5069,Z1095,Z1095⟩,⟨(R Z2028 u119 119),Z5714,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3028,Z6704,Z3028,Z3028⟩⟩,⟨⟨(R Z352 u69 69),Z4489,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5223,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2275 112),Z5870,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u55 Z3225 55),(R (R Z6890 u25 25) u89 89),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R Z643 u9 9),Z4854,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1599 96),Z5349,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),Z6136,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3445,Z7092,Z3445,Z3445⟩⟩,⟨⟨Z883,Z4972,Z883,Z883⟩,⟨Z1818,Z5529,Z1818,Z1818⟩,⟨Z2677,Z6392,Z2677,Z2677⟩,⟨Z3699,Z7414,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z255,Z4017,Z255,Z255⟩,⟨(R u85 Z1177 85),Z5092,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2065 112),Z5775,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3068,Z6739,Z3068,Z3068⟩⟩,⟨⟨Z400,Z4633,Z400,Z400⟩,⟨(R u96 Z1450 96),Z5259,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2330,Z5978,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6940,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z670 u69 69),Z4910,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1635 32),Z5374,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2478 112),(R Z6240 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,Z7146,Z3501,Z3501⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4996,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u98 Z1856 98),Z5573,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6438,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3763,Z7492,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,(R (R (R Z7583 u25 25) u89 89) u118 118),(R u1 Z36 1)⟩,⟨Z999,Z5029,Z999,Z999⟩,⟨Z1934,Z5653,Z1934,Z1934⟩,⟨Z2962,(R (R Z6528 u25 25) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z300,Z4221,Z300,Z300⟩,⟨(R u96 Z1241 96),Z5152,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u41 Z2193 41),Z5825,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6800,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z518,Z4745,Z518,Z518⟩,⟨(R u32 Z1523 32),Z5287,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),Z6046,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,Z7001,Z3351,Z3351⟩⟩,⟨⟨Z738,Z4935,Z738,Z738⟩,⟨(R u98 Z1752 98),Z5407,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2603 113),Z6296,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3614,(R Z7319 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z159,Z3859,(R (R Z7711 u25 25) u89 89),Z159⟩,⟨Z1030,Z5055,Z1030,Z1030⟩,⟨Z1999,Z5694,Z1999,Z1999⟩,⟨Z2996,(R Z6656 u118 118),Z2996,Z2996⟩⟩,⟨⟨Z333,Z4373,Z333,Z333⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨(R u48 Z2243 48),Z5857,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3176,(R Z6851 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z611,Z4778,Z611,Z611⟩,⟨(R u96 Z1561 96),Z5330,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),Z6096,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,(R Z7066 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R Z775 u75 75),Z4951,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1798,Z5476,Z1798,Z1798⟩,⟨Z2660,Z6344,Z2660,Z2660⟩,⟨Z3661,(R (R Z7372 u75 75) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3878,Z7807,(R Z190 u66 66)⟩,⟨Z1121,Z5073,Z1121,Z1121⟩,⟨(R u48 Z2035 48),Z5738,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3041,Z6713,Z3041,Z3041⟩⟩,⟨⟨Z360,Z4509,Z360,Z360⟩,⟨(R u32 Z1414 32),Z5236,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2285 112),(R Z5934 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3249,(R Z6896 u118 118),Z3249,Z3249⟩⟩,⟨⟨Z648,Z4877,Z648,Z648⟩,⟨(R u96 Z1603 96),Z5356,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2461 48),Z6148,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3452,(R (R Z7119 u25 25) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z920,Z4976,Z920,Z920⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨Z2748,Z6400,Z2748,Z2748⟩,⟨Z3706,(R (R Z7436 u25 25) u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z262,Z4041,Z262,Z262⟩,⟨Z1191,Z5122,Z1191,Z1191⟩,⟨(R u112 Z2073 112),Z5784,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3080,(R Z6764 u75 75),Z3080,Z3080⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4665,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1457 96),Z5263,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2337,Z5996,Z2337,Z2337⟩,⟨Z3319,Z6953,Z3319,Z3319⟩⟩,⟨⟨(R Z692 u10 10),Z4916,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1645 96),Z5378,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,(R Z7158 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z969,Z5000,Z969,Z969⟩,⟨(R u98 Z1860 98),Z5581,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2840,Z6446,Z2840,Z2840⟩,⟨Z3769,Z7498,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3824,Z7599,(R u65 Z117 65)⟩,⟨Z1015,Z5033,Z1015,Z1015⟩,⟨Z1954,Z5666,Z1954,Z1954⟩,⟨(R (R Z2971 u50 50) u57 57),Z6578,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z309,Z4241,Z309,Z309⟩,⟨(R u96 Z1247 96),Z5164,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u41 Z2205 41),Z5833,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3147,(R (R Z6807 u25 25) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4749,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5299,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),(R (R Z6057 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,Z7010,Z3378,Z3378⟩⟩,⟨⟨Z742,Z4939,Z742,Z742⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5414,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2616 113),(R (R Z6306 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,(R (R Z7327 u75 75) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3863,(R (R Z7722 u25 25) u89 89),(R Z164 u3 3)⟩,⟨Z1037,Z5060,Z1037,Z1037⟩,⟨Z2014,Z5701,Z2014,Z2014⟩,⟨Z3005,Z6670,Z3005,Z3005⟩⟩,⟨⟨Z343,Z4405,Z343,Z343⟩,⟨Z1380,Z5201,Z1380,Z1380⟩,⟨(R u48 Z2254 48),Z5861,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,Z6860,Z3184,Z3184⟩⟩,⟨⟨Z621,Z4793,Z621,Z621⟩,⟨(R u32 Z1575 32),Z5337,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),Z6114,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3430,(R (R Z7071 u25 25) u89 89),Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4960,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1808,Z5493,Z1808,Z1808⟩,⟨Z2669,(R (R Z6358 u25 25) u89 89),Z2669,Z2669⟩,⟨Z3668,(R (R Z7391 u75 75) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3883,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1127 85),Z5077,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2045 48),Z5744,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3046,(R (R Z6720 u25 25) u89 89),Z3046,Z3046⟩⟩,⟨⟨Z378,Z4557,Z378,Z378⟩,⟨(R u32 Z1426 32),Z5248,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u41 Z2306 41),Z5954,(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨(R Z3261 u119 119),(R Z6919 u75 75),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z656,Z4899,Z656,Z656⟩,⟨(R u96 Z1607 96),Z5360,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2467 48),Z6160,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3460,(R (R Z7125 u25 25) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4981,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u98 Z1845 98),Z5545,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6408 u25 25) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3716,(R (R Z7442 u25 25) u89 89),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z269,Z4109,Z269,Z269⟩,⟨(R u32 Z1210 32),Z5133,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z5798,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3087,(R Z6771 u75 75),Z3087,Z3087⟩⟩,⟨⟨(R u74 Z491 74),Z4689,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5267,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R Z2344 u105 105),(R Z6012 u118 118),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3323,Z6958,Z3323,Z3323⟩⟩,⟨⟨(R Z697 u10 10),Z4923,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1649 96),Z5386,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),(R Z6270 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,(R Z7293 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z979,Z5006,Z979,Z979⟩,⟨Z1886,Z5585,Z1886,Z1886⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6501 u25 25) u89 89),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3793,(R (R Z7516 u25 25) u89 89),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3830,(R (R (R Z7700 u25 25) u89 89) u118 118),(R u65 Z130 65)⟩,⟨Z1019,Z5042,Z1019,Z1019⟩,⟨(R u98 Z1963 98),Z5671,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2985,Z6592,Z2985,Z2985⟩⟩,⟨⟨Z316,Z4269,Z316,Z316⟩,⟨(R Z1329 u25 25),Z5185,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2223,Z5843,Z2223,Z2223⟩,⟨(R Z3155 u117 117),(R (R Z6831 u25 25) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z565,Z4763,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5306,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),Z6066,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,Z7026,Z3385,Z3385⟩⟩,⟨⟨Z749,Z4943,Z749,Z749⟩,⟨Z1770,Z5453,Z1770,Z1770⟩,⟨Z2645,Z6320,Z2645,Z2645⟩,⟨Z3644,(R (R (R Z7347 u25 25) u75 75) u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z176,Z3869,Z7770,Z176⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5064,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z2024 u119 119),Z5707,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6682 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z347 u69 69),Z4437,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1404,Z5211,Z1404,Z1404⟩,⟨(R u48 Z2261 48),Z5865,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3208 u118 118),(R Z6877 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z633,Z4839,Z633,Z633⟩,⟨(R u32 Z1579 32),Z5345,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2431 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,Z7080,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4968,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1813 u97 97),Z5508,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2673,Z6372,Z2673,Z2673⟩,⟨Z3677,Z7403,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3981,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u55 Z1155 55),Z5083,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2053,Z5760,Z2053,Z2053⟩,⟨Z3050,(R Z6726 u118 118),Z3050,Z3050⟩⟩,⟨⟨Z383,Z4605,Z383,Z383⟩,⟨(R u96 Z1440 96),Z5254,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u41 Z2314 41),(R Z5966 u75 75),(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6931 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z665 u69 69),Z4904,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1628 32),Z5366,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2474 112),Z6168,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,Z7139,Z3495,Z3495⟩⟩,⟨⟨Z936,Z4992,Z936,Z936⟩,⟨Z1850,Z5560,Z1850,Z1850⟩,⟨(R u55 Z2795 55),Z6426,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3759,Z7459,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z288,Z4137,Z288,Z288⟩,⟨(R u32 Z1218 32),Z5141,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u41 Z2139 41),Z5808,(R u41 Z2139 41),(R u41 Z2139 41)⟩,⟨Z3103,Z6779,Z3103,Z3103⟩⟩,⟨⟨(R u74 Z498 74),Z4709,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1506 85),Z5271,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2349 48),Z6024,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,Z6969,Z3327,Z3327⟩⟩,⟨⟨Z705,Z4927,Z705,Z705⟩,⟨(R u96 Z1653 96),Z5393,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2512 113),(R Z6282 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,(R Z7301 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R Z984 u81 81),Z5015,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5603,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2892 u118 118),(R (R Z6510 u25 25) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3800,(R (R Z7521 u25 25) u89 89),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3816,(R (R Z7579 u25 25) u89 89),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z992,Z5020,Z992,Z992⟩,⟨Z1924,Z5648,Z1924,Z1924⟩,⟨Z2946,(R (R Z6523 u25 25) u89 89),Z2946,Z2946⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4197,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1235 96),Z5146,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5815,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3115,Z6793,Z3115,Z3115⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4734,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1520 32),Z5280,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),(R Z6040 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,(R (R Z6989 u25 25) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z735,Z4932,Z735,Z735⟩,⟨(R u96 Z1658 96),Z5403,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6292 u75 75),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3591,(R (R (R Z7309 u25 25) u75 75) u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z154,Z3854,(R (R (R Z7707 u25 25) u89 89) u118 118),Z154⟩,⟨Z1027,Z5050,Z1027,Z1027⟩,⟨Z1990,Z5686,Z1990,Z1990⟩,⟨Z2993,(R Z6612 u118 118),Z2993,Z2993⟩⟩,⟨⟨(R Z326 u3 3),Z4345,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u74 Z1350 74),Z5194,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2240 u75 75),Z5854,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3166,(R (R Z6838 u25 25) u89 89),Z3166,Z3166⟩⟩,⟨⟨(R Z591 u10 10),Z4774,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1558 96),Z5319,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),Z6090,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,(R Z7062 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R Z772 u75 75),Z4948,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5467,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6338,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3654,(R Z7362 u75 75),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z187,Z3875,(R Z7790 u118 118),Z187⟩,⟨Z1114,Z5070,Z1114,Z1114⟩,⟨(R Z2029 u119 119),Z5720,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3031,Z6708,Z3031,Z3031⟩⟩,⟨⟨Z353,Z4497,Z353,Z353⟩,⟨(R Z1411 u75 75),Z5224,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2279 112),Z5871,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u55 Z3226 55),Z6892,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R Z644 u9 9),Z4862,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1600 96),Z5351,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),Z6138,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3446,Z7094,Z3446,Z3446⟩⟩,⟨⟨(R Z905 u50 50),Z4973,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1824,Z5531,Z1824,Z1824⟩,⟨Z2678,Z6394,Z2678,Z2678⟩,⟨Z3701,Z7417,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z258,Z4025,Z258,Z258⟩,⟨(R u85 Z1185 85),Z5097,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2067 112),Z5776,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3075,Z6740,Z3075,Z3075⟩⟩,⟨⟨Z403,Z4637,Z403,Z403⟩,⟨(R u96 Z1451 96),Z5260,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2331,Z5980,Z2331,Z2331⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6946,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z671,Z4911,Z671,Z671⟩,⟨(R u32 Z1642 32),Z5375,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R Z6242 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3503,(R Z7147 u118 118),Z3503,Z3503⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4997,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u98 Z1857 98),Z5574,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6440,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3764,Z7493,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3821,(R (R Z7585 u25 25) u89 89),(R u1 Z38 1)⟩,⟨Z1005,Z5030,Z1005,Z1005⟩,⟨(R Z1946 u34 34),Z5658,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2965,(R (R Z6532 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z303,Z4229,Z303,Z303⟩,⟨(R u96 Z1242 96),Z5154,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u41 Z2202 41),Z5826,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6801 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z519,Z4746,Z519,Z519⟩,⟨(R u32 Z1530 32),Z5293,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),Z6047,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3372,Z7003,Z3372,Z3372⟩⟩,⟨⟨Z739,Z4936,Z739,Z739⟩,⟨(R u98 Z1755 98),Z5408,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2604 113),Z6298,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3615,(R (R (R Z7321 u25 25) u75 75) u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z160,Z3860,(R (R (R Z7718 u25 25) u89 89) u118 118),Z160⟩,⟨Z1031,Z5056,Z1031,Z1031⟩,⟨Z2004,Z5695,Z2004,Z2004⟩,⟨Z2997,Z6662,Z2997,Z2997⟩⟩,⟨⟨Z334,Z4389,Z334,Z334⟩,⟨Z1368,Z5198,Z1368,Z1368⟩,⟨(R u48 Z2247 48),Z5858,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3180,Z6855,Z3180,Z3180⟩⟩,⟨⟨(R Z616 u75 75),Z4779,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1572,Z5332,Z1572,Z1572⟩,⟨(R u48 Z2407 48),Z6100,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3425,(R Z7067 u75 75),Z3425,Z3425⟩⟩,⟨⟨Z777,Z4952,Z777,Z777⟩,⟨Z1799,Z5480,Z1799,Z1799⟩,⟨Z2663,Z6348,Z2663,Z2663⟩,⟨Z3663,(R Z7375 u75 75),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3879,(R Z7811 u118 118),(R Z191 u66 66)⟩,⟨(R u85 Z1122 85),Z5074,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2039 48),Z5741,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3042,(R Z6715 u75 75),Z3042,Z3042⟩⟩,⟨⟨Z374,Z4521,Z374,Z374⟩,⟨(R u32 Z1419 32),Z5237,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),Z5942,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3253,Z6898,Z3253,Z3253⟩⟩,⟨⟨Z650,Z4878,Z650,Z650⟩,⟨(R u96 Z1604 96),Z5357,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2462 48),(R Z6150 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3454,(R (R Z7120 u25 25) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z922,Z4977,Z922,Z922⟩,⟨(R Z1839 u34 34),Z5542,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2749,(R (R Z6405 u25 25) u89 89),Z2749,Z2749⟩,⟨Z3708,(R (R Z7438 u25 25) u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z263,Z4045,Z263,Z263⟩,⟨(R Z1199 u119 119),Z5127,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2074 112),Z5785,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3081,(R Z6765 u75 75),Z3081,Z3081⟩⟩,⟨⟨(R u74 Z486 74),Z4677,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1458 96),Z5264,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2341,Z5998,Z2341,Z2341⟩,⟨Z3320,(R Z6954 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z693 u10 10),Z4920,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1646 96),Z5379,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R Z6258 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3512,Z7160,Z3512,Z3512⟩⟩,⟨⟨Z970,Z5001,Z970,Z970⟩,⟨Z1869,Z5582,Z1869,Z1869⟩,⟨(R u55 Z2841 55),Z6448,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3771,Z7500,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3827,(R Z7600 u118 118),(R u65 Z118 65)⟩,⟨Z1016,Z5034,Z1016,Z1016⟩,⟨(R u98 Z1955 98),Z5667,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2976,Z6580,Z2976,Z2976⟩⟩,⟨⟨Z310,Z4245,Z310,Z310⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨Z2208,Z5834,Z2208,Z2208⟩,⟨Z3150,Z6812,Z3150,Z3150⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4750,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5303,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R (R Z6058 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3380,(R Z7011 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z743,Z4940,Z743,Z743⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5416,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 Z2617 113),(R (R Z6307 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,(R Z7331 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z172,Z3864,(R (R (R Z7725 u25 25) u89 89) u118 118),Z172⟩,⟨Z1040,Z5061,Z1040,Z1040⟩,⟨Z2016,Z5702,Z2016,Z2016⟩,⟨Z3006,Z6672,Z3006,Z3006⟩⟩,⟨⟨Z344,Z4409,Z344,Z344⟩,⟨(R Z1383 u25 25),Z5202,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2255 48),Z5862,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3205 u118 118),Z6861,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z622,Z4812,Z622,Z622⟩,⟨(R u32 Z1576 32),Z5340,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),Z6116,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3432,Z7073,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4965,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1809,Z5498,Z1809,Z1809⟩,⟨Z2670,(R (R Z6359 u25 25) u89 89),Z2670,Z2670⟩,⟨Z3670,Z7398,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1129 85),Z5078,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2047 48),Z5745,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3047,Z6722,Z3047,Z3047⟩⟩,⟨⟨Z379,Z4573,Z379,Z379⟩,⟨(R u32 Z1430 32),Z5250,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u41 Z2308 41),Z5956,(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨(R Z3262 u119 119),(R (R (R Z6921 u25 25) u75 75) u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z657,Z4900,Z657,Z657⟩,⟨(R u96 Z1608 96),Z5362,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2471 48),Z6162,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,(R (R Z7126 u25 25) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4983,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u98 Z1846 98),Z5546,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6414,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3733,(R (R Z7443 u25 25) u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z270,Z4117,Z270,Z270⟩,⟨(R u32 Z1212 32),Z5135,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z5801,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3092,(R (R Z6774 u75 75) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u74 Z492 74),Z4693,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1489 u25 25),Z5268,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2345,Z6018,Z2345,Z2345⟩,⟨Z3324,(R (R Z6960 u25 25) u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u74 Z702 74),Z4924,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1650 96),Z5389,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z6272 u75 75),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3530,(R Z7294 u75 75),Z3530,Z3530⟩⟩,⟨⟨Z980,Z5007,Z980,Z980⟩,⟨(R (R Z1892 u33 33) u53 53),Z5586,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z6502 u25 25) u89 89),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3794,(R (R (R Z7517 u25 25) u89 89) u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3842,(R (R Z7702 u25 25) u89 89),(R Z139 u75 75)⟩,⟨Z1021,Z5043,Z1021,Z1021⟩,⟨(R u98 Z1968 98),Z5679,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2988,Z6594,Z2988,Z2988⟩⟩,⟨⟨Z320,Z4281,Z320,Z320⟩,⟨(R (R Z1330 u10 10) u25 25),Z5186,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2232,Z5846,Z2232,Z2232⟩,⟨(R Z3156 u117 117),(R (R Z6833 u25 25) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z573,Z4764,Z573,Z573⟩,⟨(R u96 Z1548 96),Z5307,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),Z6078,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,(R Z7030 u118 118),Z3388,Z3388⟩⟩,⟨⟨Z765,Z4944,Z765,Z765⟩,⟨(R (R Z1786 u33 33) u51 51),Z5454,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2646,Z6326,Z2646,Z2646⟩,⟨Z3645,(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z177,Z3870,(R Z7771 u118 118),Z177⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5066,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2025,Z5710,Z2025,Z2025⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6684 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z348 u69 69),Z4445,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5212,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2269 112),Z5866,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3210 u118 118),(R Z6885 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z634,Z4843,Z634,Z634⟩,⟨(R u32 Z1580 32),Z5346,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),(R (R Z6127 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,Z7082,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4969,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1814 u97 97),Z5511,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2674,Z6378,Z2674,Z2674⟩,⟨Z3680,Z7409,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z247,Z3993,Z247,Z247⟩,⟨(R u55 Z1166 55),Z5084,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u112 Z2058 112),Z5764,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3051,(R Z6732 u75 75),Z3051,Z3051⟩⟩,⟨⟨Z385,Z4617,Z385,Z385⟩,⟨(R u96 Z1444 96),Z5255,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2315,(R Z5968 u75 75),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6932,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z666 u69 69),Z4905,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1629 32),Z5367,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2475 112),(R Z6234 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,(R Z7140 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z941,Z4993,Z941,Z941⟩,⟨Z1852,Z5561,Z1852,Z1852⟩,⟨(R u55 Z2796 55),Z6428,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3760,Z7477,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z289,Z4169,Z289,Z289⟩,⟨(R u32 Z1219 32),Z5142,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u41 Z2142 41),Z5809,(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨Z3104,Z6780,Z3104,Z3104⟩⟩,⟨⟨(R u74 Z501 74),Z4713,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1507 85),Z5272,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2350 48),Z6026,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,(R (R Z6983 u25 25) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u74 Z714 74),Z4928,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1654 96),Z5394,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6284 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3566,(R (R Z7302 u75 75) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R Z985 u81 81),Z5016,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1899,Z5610,Z1899,Z1899⟩,⟨(R u113 Z2921 113),(R (R Z6512 u25 25) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3810,Z7537,Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34963 ok34963)
