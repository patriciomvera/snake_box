import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s17270 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 9371864823832450269238) (lf 2113602) (lf 2113602)) (node (lf 103366442524836) (lf 1125976880844013580) (lf 103366442524836) (lf 103366442524836)) (lf 6376087639) (lf 3252619)) (node (node (lf 113809185431687) (lf 17247862817) (lf 113809185431687) (lf 113809185431687)) (node (lf 96718788214909369626001440) (lf 137447141326868) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 13577380161131920359472) (lf 1116987273641484332)) (node (node (lf 102814874558611) (lf 111061479538708) (lf 102814874558611) (lf 102814874558611)) (node (lf 14631403723) (lf 9224281848650087874586) (lf 14631403723) (lf 14631403723)) (lf 3326211) (lf 7600959361861928157208)) (node (node (lf 1384489) (lf 137449758998566) (lf 1384489) (lf 1384489)) (node (lf 990910679573217476) (lf 13153910852) (lf 990910679573217476) (lf 990910679573217476)) (lf 3522871) (lf 9298140884738121613342))) (node (node (node (lf 40133852274697) (lf 9150485882748046737466) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639529) (lf 76973062275084) (lf 8120639529) (lf 8120639529)) (lf 14966972575) (lf 3539325)) (node (node (lf 82209907429036952849055752) (lf 88519813693448) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 565315) (lf 7231862349700968775702) (lf 565315) (lf 565315)) (lf 68727732002875) (lf 1080973869248479299)) (node (node (lf 85837127663781805736230924) (lf 1157540563022135318) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12322848423588720623686) (lf 882795694837497892) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 3408145) (lf 7379454319987958022172)) (node (node (lf 1523886) (lf 17247830086) (lf 1523886) (lf 1523886)) (node (lf 8120901719) (lf 7248609350) (lf 8120901719) (lf 8120901719)) (lf 3162439) (lf 7379535391378320605224))) (node (node (node (lf 6198790635083801870468) (lf 9371864833728054919240) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094124061) (lf 78072573640718) (lf 4094124061) (lf 4094124061)) (lf 2105561) (lf 711652308504789016)) (node (node (lf 47830836387863) (lf 88520081850380) (lf 47830836387863) (lf 47830836387863)) (node (lf 116561924366468) (lf 1125982378402562070) (lf 116561924366468) (lf 116561924366468)) (lf 14020102025499227553852) (lf 8043483056850111528976)) (node (node (lf 86441664234464075638292494) (lf 88521021685786) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14027448525) (lf 1125990074984267812) (lf 14027448525) (lf 14027448525)) (lf 3277083) (lf 8043735265026314502172)) (node (node (lf 1450159) (lf 1126010968322555978) (lf 1450159) (lf 1450159)) (node (lf 67626072694859) (lf 14093713490) (lf 67626072694859) (lf 67626072694859)) (lf 3162451) (lf 9150566937645734903848))) (node (node (node (lf 112710479093893) (lf 9372062995410194464846) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228341807) (lf 90164651393044) (lf 4228341807) (lf 4228341807)) (lf 68727060930637) (lf 1144000075715338268)) (node (node (lf 84628054252200188107210760) (lf 909815644944941070) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 114912455598217) (lf 84669643407386) (lf 114912455598217) (lf 114912455598217)) (lf 1056889) (lf 7379400274593406222360)) (node (node (lf 1319069) (lf 11007172644) (lf 1319069) (lf 1319069)) (node (lf 118211795902611) (lf 111058593857574) (lf 118211795902611) (lf 118211795902611)) (lf 3211559) (lf 8043600158137004769310)) (node (node (lf 16174686381) (lf 738665108095533064) (lf 16174686381) (lf 16174686381)) (lf 9224371956933029609626) (lf 3514795) (lf 9150666020136072118318)))) (node (node (node (node (lf 9798992004) (lf 9371900852629469298742) (lf 9798992004) (lf 9798992004)) (node (lf 3691307031) (lf 84671790792716) (lf 3691307031) (lf 3691307031)) (lf 6376054863) (lf 3408249)) (node (node (lf 927828394321764486) (lf 725157614459142152) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 2105535) (lf 14093533204) (lf 2105535) (lf 2105535)) (lf 66528440148023) (lf 981880382318731310)) (node (node (lf 120409073868947) (lf 2105364) (lf 120409073868947) (lf 120409073868947)) (node (lf 42336231399437) (lf 10335731738) (lf 42336231399437) (lf 42336231399437)) (lf 3482023) (lf 8043744270026546003992)) (node (node (lf 57727112224777) (lf 107760797139012) (lf 57727112224777) (lf 57727112224777)) (node (lf 65426781003847) (lf 115461874925636) (lf 65426781003847) (lf 65426781003847)) (lf 3408193) (lf 7379481348182792060968))) (node (node (node (lf 1188989886728962057) (lf 9298086856935755857978) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416622745) (lf 909804098462236684) (lf 12416622745) (lf 12416622745)) (lf 729169) (lf 3539327)) (node (node (lf 7674638256168252833928) (lf 10805641224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1613893) (lf 90170020102166) (lf 1613893) (lf 1613893)) (lf 69827243499579) (lf 1080977167783411779)) (node (node (lf 8117414157133615939724) (lf 17248206870) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 122609439694991) (lf 90167201808420) (lf 122609439694991) (lf 122609439694991)) (lf 3522833) (lf 7896026204447548293148)) (node (node (lf 11068316686594672459788) (lf 2105414) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8120901657) (lf 884806) (lf 8120901657) (lf 8120901657)) (lf 3342663) (lf 7600959370658021179432))) (node (node (node (lf 1155085) (lf 8855401035659521736776) (lf 1155085) (lf 1155085)) (node (lf 8389107741) (lf 9530032142) (lf 8389107741) (lf 8389107741)) (lf 9445732885817342951584) (lf 927825091357073432)) (node (node (lf 87421443301523) (lf 88520082161676) (lf 87421443301523) (lf 87421443301523)) (node (lf 1468220762355195970) (lf 9224281846451064619030) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 140754468946140) (lf 7379508356586416799760)) (node (node (lf 87421577519247) (lf 141297579900954) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027432137) (lf 107759387836454) (lf 14027432137) (lf 14027432137)) (lf 3440925) (lf 9150566931048665137180)) (node (node (lf 7583703087) (lf 141301337997394) (lf 7583703087) (lf 7583703087)) (node (lf 121510733439179) (lf 137453047332946) (lf 121510733439179) (lf 121510733439179)) (lf 3293523) (lf 9298275998224501112872))) (node (node (node (lf 918828891648401540) (lf 9371927891819419615318) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8523341879) (lf 1125990074983677972) (lf 8523341879) (lf 8523341879)) (lf 13429734148749316948012) (lf 963857187447791646)) (node (node (lf 7969822190145161576584) (lf 10805690382) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 118761216090248) (lf 7748515301152875118618) (lf 118761216090248) (lf 118761216090248)) (lf 2105593) (lf 7379409281792660979736)) (node (node (lf 160531650773029) (lf 10805100582) (lf 160531650773029) (lf 160531650773029)) (node (lf 119860996235410) (lf 852006) (lf 119860996235410) (lf 119860996235410)) (lf 3375405) (lf 7600896314765679738910)) (node (node (lf 20535754804) (lf 693629111956094984) (lf 20535754804) (lf 20535754804)) (lf 8389369941) (lf 3228003) (lf 9371864822732938641460)))) (node (node (node (node (lf 11074117765) (lf 9298122883533751631926) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407757334) (lf 76972793577484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8523603999) (lf 3219847)) (node (node (lf 1187857) (lf 1157509775756574728) (lf 1187857) (lf 1187857)) (node (lf 2105533) (lf 137447141638164) (lf 2105533) (lf 2105533)) (lf 13872528070710259286072) (lf 918833285130903604)) (node (node (lf 981886983952621714) (lf 725164212468531222) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 114912724082829) (lf 90166933110820) (lf 114912724082829) (lf 114912724082829)) (lf 3178761) (lf 6862900449926877265948)) (node (node (lf 101166882300068) (lf 13154656324) (lf 101166882300068) (lf 101166882300068)) (node (lf 103366625961301253300994070) (lf 13154304068) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3522881) (lf 9297942731852075089960))) (node (node (node (lf 110511187370119) (lf 9371909862027747311674) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228341787) (lf 9396125708) (lf 4228341787) (lf 4228341787)) (lf 1827025) (lf 783705504496336912)) (node (node (lf 115459056910483) (lf 1157503178955145228) (lf 115459056910483) (lf 115459056910483)) (node (lf 117111747322053) (lf 10066640918) (lf 117111747322053) (lf 117111747322053)) (lf 139105067032763) (lf 1080981565829988419)) (node (node (lf 34636696870935) (lf 141297579245594) (lf 34636696870935) (lf 34636696870935)) (node (lf 5436465225) (lf 909817291930681380) (lf 5436465225) (lf 5436465225)) (lf 3277079) (lf 8043618171436002656284)) (node (node (lf 11879686285) (lf 137449758998598) (lf 11879686285) (lf 11879686285)) (node (lf 14564384921) (lf 16778215494) (lf 14564384921) (lf 14564384921)) (lf 3539273) (lf 9371846801737359360040))) (node (node (node (lf 42334217805837) (lf 9372026963314640552008) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980091067) (lf 10066509844) (lf 16980091067) (lf 16980091067)) (lf 66528037642281) (lf 774704902311346204)) (node (node (lf 118209782161559) (lf 88520082243596) (lf 118209782161559) (lf 118209782161559)) (node (lf 40136939708425) (lf 137449020801046) (lf 40136939708425) (lf 40136939708425)) (lf 2089087) (lf 8043618164838932889616)) (node (node (lf 8191210140627843104910) (lf 882795697723179044) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399313) (lf 6979895334) (lf 14027399313) (lf 14027399313)) (lf 3408159) (lf 9372080982320913285148)) (node (node (lf 7583703081) (lf 141304022384744) (lf 7583703081) (lf 7583703081)) (node (lf 122610245001371) (lf 966764) (lf 122610245001371) (lf 122610245001371)) (lf 3359063) (lf 9371765739143089799212))) (node (node (node (lf 1171471) (lf 9150666044325327929434) (lf 1171471) (lf 1171471)) (node (lf 12819325111) (lf 6979633172) (lf 12819325111) (lf 12819325111)) (lf 16174932143) (lf 1080956277062393896)) (node (node (lf 50029859676187) (lf 1125988427059118094) (lf 50029859676187) (lf 50029859676187)) (node (lf 58829979623499) (lf 84669375234074) (lf 58829979623499) (lf 58829979623499)) (lf 3195139) (lf 7379481339386699038744)) (node (node (lf 95119098552453) (lf 115459526115366) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933972369429) (lf 7919730726) (lf 48933972369429) (lf 48933972369429)) (lf 3162419) (lf 9297996769550045495326)) (node (node (lf 3825639445) (lf 74774038757384) (lf 3825639445) (lf 3825639445)) (lf 14832853197) (lf 3244397) (lf 8043618185729653817398)))) (node (node (node (node (lf 10134560903) (lf 9298276005921082507318) (lf 10134560903) (lf 10134560903)) (node (lf 3825655833) (lf 107761535320076) (lf 3825655833) (lf 3825655833)) (lf 14967070879) (lf 3416479)) (node (node (lf 44531361898505) (lf 88519813414920) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450145) (lf 7231817313704694988822) (lf 1450145) (lf 1450145)) (lf 69827377979499) (lf 954865381221621818)) (node (node (lf 51131384569877) (lf 141297310810134) (lf 51131384569877) (lf 51131384569877)) (node (lf 990906280989769868) (lf 882795691616272420) (lf 990906280989769868) (lf 990906280989769868)) (lf 3326221) (lf 8855148809891132719132)) (node (node (lf 12550791341) (lf 141300800766022) (lf 12550791341) (lf 12550791341)) (node (lf 999917878962176150) (lf 1126010965704917062) (lf 999917878962176150) (lf 999917878962176150)) (lf 3227973) (lf 7896026211044618059816))) (node (node (node (lf 110511187370117) (lf 9371927876426256826426) (lf 110511187370117) (lf 110511187370117)) (node (lf 16845856923) (lf 693632410490978318) (lf 16845856923) (lf 16845856923)) (lf 1810641) (lf 981863889644314640)) (node (node (lf 46732801187861) (lf 725164211797442572) (lf 46732801187861) (lf 46732801187861)) (node (lf 116561924391109) (lf 107762206408726) (lf 116561924391109) (lf 116561924391109)) (lf 1144052860663316666) (lf 7379382255796850196496)) (node (node (lf 52231030431771) (lf 909815645750247450) (lf 52231030431771) (lf 52231030431771)) (node (lf 5436448785) (lf 945846089620799524) (lf 5436448785) (lf 5436448785)) (lf 3490073) (lf 9371783744745506291740)) (node (node (lf 846773498580074636) (lf 141300801044554) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16711884953) (lf 13556875338) (lf 16711884953) (lf 16711884953)) (lf 3359055) (lf 9298086847040151207976))) (node (node (node (lf 95118293082253) (lf 9372062994310682837068) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992669) (lf 84669374873620) (lf 12684992669) (lf 12684992669)) (lf 7315742795) (lf 927827290380328988)) (node (node (lf 7896026205551489900678) (lf 725164211931660302) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 99135754527527676485877828) (lf 738675008263716890) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1153061709118423230) (lf 9372026932528314974224)) (node (node (lf 270365) (lf 945846092506480676) (lf 270365) (lf 270365)) (node (lf 1522263958689046594) (lf 137447141326886) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3227941) (lf 6715425577628246376478)) (node (node (lf 11879702673) (lf 137449758998636) (lf 11879702673) (lf 11879702673)) (lf 138003407790235) (lf 3408225) (lf 7896026214343152943150))) (node (node (node (lf 43433863667727) (lf 9298276037806919712880) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226783) (lf 13153894420) (lf 12819226783) (lf 12819226783)) (lf 17114456239) (lf 900814488306475052)) (node (node (lf 1270064574955225115) (lf 10804838420) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12175328519692063694914) (lf 909811794104107034) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3260675) (lf 7600878297068635340824)) (node (node (lf 30239724216359) (lf 17247862822) (lf 30239724216359) (lf 30239724216359)) (node (lf 12544200349672429731860) (lf 137447141720102) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3309875) (lf 8043744273325080887326)) (node (node (lf 103366442524836) (lf 9127690248) (lf 103366442524836) (lf 103366442524836)) (lf 16980353237) (lf 3457393) (lf 9150485880549023481910))))) (node (node (node (node (node (lf 1106053) (lf 7896134305132256542774) (lf 1106053) (lf 1106053)) (node (lf 1499191) (lf 7453160222693544607756) (lf 1499191) (lf 1499191)) (lf 6376087631) (lf 3277175)) (node (node (lf 96217938927759) (lf 17247944737) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564857) (lf 13556596756) (lf 1564857) (lf 1564857)) (lf 140753663295664) (lf 819750794189783086)) (node (node (lf 120407060603027) (lf 115459526115348) (lf 120407060603027) (lf 120407060603027)) (node (lf 14631420107) (lf 115459056353306) (lf 14631420107) (lf 14631420107)) (lf 3350935) (lf 7822320290746845429784)) (node (node (lf 22542605918217) (lf 141304022384678) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960776315090) (lf 107760058941508) (lf 120960776315090) (lf 120960776315090)) (lf 3359035) (lf 9371927861033094037534))) (node (node (node (lf 40134926016521) (lf 8043699252721969889338) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639513) (lf 9395814412) (lf 8120639513) (lf 8120639513)) (lf 778333) (lf 3359103)) (node (node (lf 79724190736521) (lf 141296371826696) (lf 79724190736521) (lf 79724190736521)) (node (lf 581699) (lf 738672806958759958) (lf 581699) (lf 581699)) (lf 68727731871803) (lf 1117002666804314179)) (node (node (lf 121506572230797) (lf 141297311350806) (lf 121506572230797) (lf 121506572230797)) (node (lf 12322785372643846045710) (lf 909817289648947236) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 3440913) (lf 6862972507520915324956)) (node (node (lf 1417261) (lf 10805411910) (lf 1417261) (lf 1417261)) (node (lf 8120901717) (lf 852038) (lf 8120901717) (lf 8120901717)) (lf 3211591) (lf 7600896320263237877800))) (node (node (node (lf 7379382255801213173892) (lf 8855365006862502707272) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8389107771) (lf 78073244729358) (lf 8389107771) (lf 8389107771)) (lf 1777825) (lf 774702703288090648)) (node (node (lf 47832447000599) (lf 909815644810723340) (lf 47832447000599) (lf 47832447000599)) (node (lf 47834058006599) (lf 909809595080851478) (lf 47834058006599) (lf 47834058006599)) (lf 14020102025499227422780) (lf 6862900443329807499280)) (node (node (lf 86441664369572614550798358) (lf 10805788698) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14027448521) (lf 11006820388) (lf 14027448521) (lf 14027448521)) (lf 3293467) (lf 9298122869240100470812)) (node (node (lf 1564847) (lf 141301337882706) (lf 1564847) (lf 1564847)) (node (lf 50033349713947) (lf 115456640614482) (lf 50033349713947) (lf 50033349713947)) (lf 3195219) (lf 9371927866530652176424))) (node (node (node (lf 112711552966797) (lf 9372026969911710318676) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341791) (lf 90166933094420) (lf 4228341791) (lf 4228341791)) (lf 68727060930605) (lf 783713201077731358)) (node (node (lf 84628054252200188107194376) (lf 945844441963970574) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 119310502109321) (lf 10335076378) (lf 119310502109321) (lf 119310502109321)) (lf 1056881) (lf 8043483061248158040088)) (node (node (lf 1319065) (lf 17248321572) (lf 1319065) (lf 1319065)) (node (lf 120410819158163) (lf 1126010965704917030) (lf 120410819158163) (lf 120410819158163)) (lf 3260711) (lf 9150404802561591132190)) (node (node (lf 16174686377) (lf 74769340989448) (lf 16174686377) (lf 16174686377)) (lf 6241869901) (lf 3539297) (lf 7896026217641687826484)))) (node (node (node (node (lf 9463472261) (lf 8043744286519220420662) (lf 9463472261) (lf 9463472261)) (node (lf 7986405415) (lf 738667311682322444) (lf 7986405415) (lf 7986405415)) (lf 8523604055) (lf 3449251)) (node (node (lf 927837190414786694) (lf 88519813005320) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1548473) (lf 851988) (lf 1548473) (lf 1548473)) (lf 69826975031351) (lf 1144009971319988270)) (node (node (lf 837756402579759250) (lf 10805493780) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 59928551710733) (lf 137449289236506) (lf 59928551710733) (lf 59928551710733)) (lf 3514795) (lf 9372026936926361485336)) (node (node (lf 97318121808009) (lf 909834887673495620) (lf 97318121808009) (lf 97318121808009)) (node (lf 47834326425623) (lf 13154189380) (lf 47834326425623) (lf 47834326425623)) (lf 3440961) (lf 8043564134837543878696))) (node (node (node (lf 92918464454791) (lf 9371873833230728282170) (lf 92918464454791) (lf 92918464454791)) (node (lf 16711622837) (lf 9224281840953506480140) (lf 16711622837) (lf 16711622837)) (lf 106390194915959185433296928) (lf 684626312694005776)) (node (node (lf 10403111059) (lf 17248092168) (lf 10403111059) (lf 10403111059)) (node (lf 1459208065542299714) (lf 738672810179985430) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 67627146502203) (lf 1117005965339246659)) (node (node (lf 990895282853224588) (lf 88520753332246) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13893197967) (lf 11006427172) (lf 13893197967) (lf 13893197967)) (lf 3277077) (lf 9371765730346996776988)) (node (node (lf 11068532865974057410572) (lf 10805493830) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14564384981) (lf 7919730758) (lf 14564384981) (lf 14564384981)) (lf 3375433) (lf 7896107275837910876200))) (node (node (node (lf 24740957921293) (lf 9150548940839411433544) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107381) (lf 9530343438) (lf 12685107381) (lf 12685107381)) (lf 876611) (lf 1134990677303123992)) (node (node (lf 100615582834835) (lf 141296640294924) (lf 100615582834835) (lf 100615582834835)) (node (lf 1468220762757849154) (lf 115458787917846) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1153060609606779068) (lf 7896026197850478526480)) (node (node (lf 105014031999119) (lf 1125988427864424474) (lf 105014031999119) (lf 105014031999119)) (node (lf 16174948557) (lf 13153894438) (lf 16174948557) (lf 16174948557)) (lf 3473693) (lf 9298140883638609985564)) (node (node (lf 3288702993) (lf 1157562557281550418) (lf 3288702993) (lf 3288702993)) (node (lf 138003542139083) (lf 884840) (lf 138003542139083) (lf 138003542139083)) (lf 3342675) (lf 9372062974519473537064))) (node (node (node (lf 918828892453732493) (lf 9150666042126304673878) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228243487) (lf 107756703236116) (lf 4228243487) (lf 4228243487)) (lf 1974447) (lf 1116979577060089886)) (node (node (lf 972878685320454280) (lf 17248141326) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 972891882211803272) (lf 882790196339834906) (lf 972891882211803272) (lf 972891882211803272)) (lf 2105585) (lf 7526983234382605828120)) (node (node (lf 160532187643941) (lf 17247551526) (lf 160532187643941) (lf 160532187643941)) (node (lf 119861130453138) (lf 7919697958) (lf 119861130453138) (lf 119861130453138)) (lf 3391789) (lf 8043618172535514284062)) (node (node (lf 20535787572) (lf 693629114103578632) (lf 20535787572) (lf 20535787572)) (lf 6241820701) (lf 3260771) (lf 9372026952319524274228)))) (node (node (node (node (lf 13221601413) (lf 9298140897932261146678) (lf 13221601413) (lf 13221601413)) (node (lf 104465954168982) (lf 76973062012940) (lf 104465954168982) (lf 104465954168982)) (lf 14967070935) (lf 3277179)) (node (node (lf 9346855575561) (lf 738678858701897736) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515697) (lf 966676) (lf 1515697) (lf 1515697)) (lf 13872528070709319761976) (lf 1080962874132160564)) (node (node (lf 1286173) (lf 1157509776696098838) (lf 1286173) (lf 1286173)) (node (lf 121509793849541) (lf 90167201546276) (lf 121509793849541) (lf 121509793849541)) (lf 3211529) (lf 7526983236581629083676)) (node (node (lf 96768365985928) (lf 141300398473284) (lf 96768365985928) (lf 96768365985928)) (node (lf 119311441748119) (lf 111057654333510) (lf 119311441748119) (lf 119311441748119)) (lf 3547567) (lf 9371729708147047514152))) (node (node (node (lf 110512261111943) (lf 8855419042361449857082) (lf 110512261111943) (lf 110512261111943)) (node (lf 8254873627) (lf 9396207628) (lf 8254873627) (lf 8254873627)) (lf 2105567) (lf 900799095143686160)) (node (node (lf 29139004497941) (lf 88520081440780) (lf 29139004497941) (lf 29139004497941)) (node (lf 112713432342661) (lf 82471291240470) (lf 112713432342661) (lf 112713432342661)) (lf 140204578660539) (lf 1135024762163740739)) (node (node (lf 52228882915351) (lf 882794047985975322) (lf 52228882915351) (lf 52228882915351)) (node (lf 7583965263) (lf 9224281854147646013476) (lf 7583965263) (lf 7583965263)) (lf 3408153) (lf 8855274910680699322396)) (node (node (lf 12684992677) (lf 141304022384710) (lf 12684992677) (lf 12684992677)) (node (lf 14564368585) (lf 137447141720134) (lf 14564368585) (lf 14564368585)) (lf 3195211) (lf 9371864816135868874792))) (node (node (node (lf 1207006483456327693) (lf 9372062992111659581512) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12685058221) (lf 1125982378402168852) (lf 12685058221) (lf 12685058221)) (lf 62129453998121) (lf 810733699330375708)) (node (node (lf 6715326495144419672198) (lf 1125988426924900364) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57729796874311) (lf 7231862351899992031258) (lf 57729796874311) (lf 57729796874311)) (lf 14093889002893577273406) (lf 7822320286348798918672)) (node (node (lf 8191210140627843072142) (lf 90164651393057) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16174948497) (lf 7248330790) (lf 16174948497) (lf 16174948497)) (lf 3490079) (lf 6420223629252828135454)) (node (node (lf 7583703057) (lf 2105452) (lf 7583703057) (lf 7583703057)) (lf 138003407855819) (lf 3473751) (lf 9371864818334892130348))) (node (node (node (lf 25840603766799) (lf 9372026973210245202010) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325103) (lf 7248068628) (lf 12819325103) (lf 12819325103)) (lf 2089167) (lf 1116985074618228776)) (node (node (lf 50031738724379) (lf 88521021014036) (lf 50031738724379) (lf 50031738724379)) (node (lf 58829979639883) (lf 84669643669530) (lf 58829979639883) (lf 58829979639883)) (lf 3219847) (lf 6715425574329711493144)) (node (node (lf 94569275629700) (lf 141301337702438) (lf 94569275629700) (lf 94569275629700)) (node (lf 51132995624981) (lf 137447141638182) (lf 51132995624981) (lf 51132995624981)) (lf 3195187) (lf 9371783745845017919518)) (node (node (lf 3557072917) (lf 9127116808) (lf 3557072917) (lf 3557072917)) (lf 16980353243) (lf 3342701) (lf 9297996782744185028662)))) (node (node (node (node (lf 10134610055) (lf 9372062982216054931510) (lf 10134610055) (lf 10134610055)) (node (lf 8120639543) (lf 909804095509413900) (lf 8120639543) (lf 8120639543)) (lf 14967038159) (lf 3441021)) (node (node (lf 44531361882121) (lf 909815644542287880) (lf 44531361882121) (lf 44531361882121)) (node (lf 2105521) (lf 693636810684973078) (lf 2105521) (lf 2105521)) (lf 69827377979483) (lf 963872580610580538)) (node (node (lf 85837127537679366701088780) (lf 882794047717539862) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 990906280989720716) (lf 7748515306650433257508) (lf 990906280989720716) (lf 990906280989720716)) (lf 3244303) (lf 9150296715071022415900)) (node (node (lf 12483674284) (lf 115459526115398) (lf 12483674284) (lf 12483674284)) (node (lf 122060287959190) (lf 115455700910150) (lf 122060287959190) (lf 122060287959190)) (lf 3260741) (lf 8855256902879259574312))) (node (node (node (lf 110512261111941) (lf 9150666026733141884986) (lf 110512261111941) (lf 110512261111941)) (node (lf 1126004373065261210) (lf 7231862345302922264590) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 2105565) (lf 1080943082922860560)) (node (node (lf 1243039680132513813) (lf 738678858970333196) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 954875284611965060) (lf 909809593067552790) (lf 954875284611965060) (lf 954875284611965060)) (lf 138555311210682) (lf 5829873768000938803216)) (node (node (lf 34636696838159) (lf 945844442769276954) (lf 34636696838159) (lf 34636696838159)) (node (lf 7583965257) (lf 11006705700) (lf 7583965257) (lf 7583965257)) (lf 3522841) (lf 8043681221830785957916)) (node (node (lf 1433647) (lf 13557309514) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 111058594136138) (lf 1794139) (lf 1794139)) (lf 3440975) (lf 8855401018067335692328))) (node (node (node (lf 112710479126669) (lf 9372081008709192351820) (lf 112710479126669) (lf 112710479126669)) (node (lf 16980091053) (lf 10334978068) (lf 16980091053) (lf 16980091053)) (lf 8255266891) (lf 954848888547205148)) (node (node (lf 7896026205551422750854) (lf 738678859104550926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99135164195684672269221896) (lf 90170288537626) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2105473) (lf 9372080975723843518480)) (node (node (lf 270361) (lf 90168611373092) (lf 270361) (lf 270361)) (node (lf 1522266157712302146) (lf 111057654333478) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3309861) (lf 7896017198347805163550)) (node (node (lf 16174686383) (lf 141304022384748) (lf 16174686383) (lf 16174686383)) (lf 9224371956933029675210) (lf 3440993) (lf 8043618181331607306286))) (node (node (node (lf 1216014783430656015) (lf 9372063014101892137072) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 17114325167) (lf 7248330772) (lf 17114325167) (lf 17114325167)) (lf 139654084542638) (lf 927836086473351212)) (node (node (lf 1270064576834273307) (lf 17247289364) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 120410416455883) (lf 909811794372542490) (lf 120410416455883) (lf 120410416455883)) (lf 3285391) (lf 9371765728147973521432)) (node (node (lf 161631296618535) (lf 2105382) (lf 161631296618535) (lf 161631296618535)) (node (lf 12544200349672429617172) (lf 945863679390826564) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3326259) (lf 9150548917749667250206)) (node (node (lf 12617973941) (lf 9127772168) (lf 12617973941) (lf 12617973941)) (lf 16980353229) (lf 3482023) (lf 9371846809433940754486))))) (node (node (node (node (node (lf 1204357) (lf 8855364996966898057270) (lf 1204357) (lf 1204357)) (node (lf 3825655847) (lf 693631310979350540) (lf 3825655847) (lf 3825655847)) (lf 8523604059) (lf 3309943)) (node (node (lf 113810124955783) (lf 725156514947497992) (lf 113810124955783) (lf 113810124955783)) (node (lf 1564849) (lf 111058593857556) (lf 1564849) (lf 1564849)) (lf 69827109511255) (lf 927837185984978990)) (node (node (lf 102815008776339) (lf 10805411860) (lf 102815008776339) (lf 102815008776339)) (node (lf 1679437) (lf 84670315036698) (lf 1679437) (lf 1679437)) (lf 3416479) (lf 9298059816646293913624)) (node (node (lf 57727112241189) (lf 107756837699617) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960776315076) (lf 1126007667170000964) (lf 120960776315076) (lf 120960776315076)) (lf 3350935) (lf 9372026940224896368670))) (node (node (node (lf 40134926082057) (lf 8043708259921224646714) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622839) (lf 1125976880844423180) (lf 16711622839) (lf 16711622839)) (lf 778329) (lf 3383707)) (node (node (lf 7674638256168252850316) (lf 88519813726216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 614467) (lf 7453223278585886048278) (lf 614467) (lf 614467)) (lf 69827243630683) (lf 1135017065582231619)) (node (node (lf 990879889489084556) (lf 141297311383574) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14027448523) (lf 945846087204782116) (lf 14027448523) (lf 14027448523)) (lf 3457297) (lf 9371756723147742019612)) (node (node (lf 59926672416781) (lf 17247862854) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120901705) (lf 7919697990) (lf 8120901705) (lf 8120901705)) (lf 3260743) (lf 8855274917277769089064))) (node (node (node (lf 7379454317793767399558) (lf 9150512912042392404040) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8389107765) (lf 882783596988366862) (lf 8389107765) (lf 8389107765)) (lf 2105553) (lf 837753098071392280)) (node (node (lf 47832447049751) (lf 945844441829752844) (lf 47832447049751) (lf 47832447049751)) (node (lf 12027664488512367419458) (lf 909809595349286934) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 114852675792889672121417788) (lf 7526983229984559317008)) (node (node (lf 86441664369572614550798350) (lf 17248239642) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16174948559) (lf 137449960325156) (lf 16174948559) (lf 16174948559)) (lf 3375389) (lf 9371909845535072895004)) (node (node (lf 1433743) (lf 141301337915474) (lf 1433743) (lf 1433743)) (node (lf 67626072694811) (lf 14093746258) (lf 67626072694811) (lf 67626072694811)) (lf 3227987) (lf 9298239969427482083368))) (node (node (node (lf 774704907479523460) (lf 9372081013107238862932) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8523341883) (lf 11006148628) (lf 8523341883) (lf 8523341883)) (lf 62129722466349) (lf 900806791725080606)) (node (node (lf 119307280507017) (lf 88520216379406) (lf 119307280507017) (lf 119307280507017)) (node (lf 118761216090308) (lf 84670314496026) (lf 118761216090308) (lf 118761216090308)) (lf 2105599) (lf 6641539518842936737816)) (node (node (lf 1319057) (lf 141298250989604) (lf 1319057) (lf 1319057)) (node (lf 119861130461395) (lf 14093533222) (lf 119861130461395) (lf 119861130461395)) (lf 3309863) (lf 9371765731446508404766)) (node (node (lf 16174686353) (lf 74773770174472) (lf 16174686353) (lf 16174686353)) (lf 8389369947) (lf 3162467) (lf 9371765743541136310324)))) (node (node (node (node (lf 11074084997) (lf 8855401025763917086774) (lf 11074084997) (lf 11074084997)) (node (lf 7986405399) (lf 76970511876108) (lf 7986405399) (lf 7986405399)) (lf 8523604047) (lf 3539321)) (node (node (lf 927837191354318991) (lf 141296371138568) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548465) (lf 7919697940) (lf 1548465) (lf 1548465)) (lf 1684412239320891446) (lf 837768491234181172)) (node (node (lf 981871590655615122) (lf 17247944724) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 59928551661581) (lf 90164651409444) (lf 59928551661581) (lf 59928551661581)) (lf 3547567) (lf 9372080980121890029592)) (node (node (lf 101716168319113) (lf 945863684692525124) (lf 101716168319113) (lf 101716168319113)) (node (lf 65426781003799) (lf 107760059220036) (lf 65426781003799) (lf 65426781003799)) (lf 3473729) (lf 8855220874082240544808))) (node (node (node (lf 110510650499207) (lf 8043744288718243676218) (lf 110510650499207) (lf 110510650499207)) (node (lf 1531963) (lf 115458116829196) (lf 1531963) (lf 1531963)) (lf 1827037) (lf 702640711203520528)) (node (node (lf 14161207443) (lf 141296371941384) (lf 14161207443) (lf 14161207443)) (node (lf 1459212463588810818) (lf 82470351716374) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 13946297033705294348346) (lf 1135023662652096579)) (node (node (lf 1302559) (lf 141297311465494) (lf 1302559) (lf 1302559)) (node (lf 999913480378728590) (lf 90167872897060) (lf 999913480378728590) (lf 999913480378728590)) (lf 3326229) (lf 7379535384781250838556)) (node (node (lf 90673421238059478307602444) (lf 17247944774) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564384969) (lf 137447141638214) (lf 14564384969) (lf 14564384969)) (lf 3424585) (lf 8043681228427855724584))) (node (node (node (lf 42333143965709) (lf 8855419050058031251528) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685107373) (lf 137448483930126) (lf 12685107373) (lf 12685107373)) (lf 23757406274) (lf 1143997876692082712)) (node (node (lf 118207768879251) (lf 10805673996) (lf 118207768879251) (lf 118207768879251)) (node (lf 1646665) (lf 82471291781142) (lf 1646665) (lf 1646665)) (lf 1153060609606779068) (lf 9150404794865009737744)) (node (node (lf 122606218043535) (lf 90170758316068) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027432081) (lf 111055641034790) (lf 14027432081) (lf 14027432081)) (lf 3490077) (lf 9371927859933582409756)) (node (node (lf 7583703085) (lf 2105448) (lf 7583703085) (lf 7583703085)) (node (lf 122610245066955) (lf 966760) (lf 122610245066955) (lf 122610245066955)) (lf 3391829) (lf 9372080988917983051816))) (node (node (node (lf 918828892453707908) (lf 9372026971011221946454) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8523341871) (lf 4697931796) (lf 8523341871) (lf 8523341871)) (lf 17114734799) (lf 774711499381112872)) (node (node (lf 1269787) (lf 88520216461326) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 882790197279359002) (lf 1663051) (lf 1663051)) (lf 3162371) (lf 8043492068447412797464)) (node (node (lf 160532187676709) (lf 111061479538726) (lf 160532187676709) (lf 160532187676709)) (node (lf 1744981) (lf 137447141605414) (lf 1744981) (lf 1744981)) (lf 3457325) (lf 8855274911780210950174)) (node (node (lf 20535787574) (lf 693629116385280008) (lf 20535787574) (lf 20535787574)) (lf 8389369885) (lf 3309923) (lf 9372080995515052818484)))) (node (node (node (node (lf 13221798021) (lf 9150666024534118629430) (lf 13221798021) (lf 13221798021)) (node (lf 12752191671) (lf 76973733101580) (lf 12752191671) (lf 12752191671)) (lf 14967070927) (lf 3309947)) (node (node (lf 26939175854093) (lf 88519813152776) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515681) (lf 16778215444) (lf 1515681) (lf 1515681)) (lf 140754200232120) (lf 1135006070465912884)) (node (node (lf 15944730714125) (lf 1157515274254319638) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713566560397) (lf 11006165028) (lf 112713566560397) (lf 112713566560397)) (lf 3178765) (lf 7600770212876601507868)) (node (node (lf 101166412497032) (lf 1126007669787672644) (lf 101166412497032) (lf 101166412497032)) (node (lf 122060287959250) (lf 13556596806) (lf 122060287959250) (lf 122060287959250)) (lf 3178821) (lf 7379508369780556333096))) (node (node (node (lf 84122371432581) (lf 9150566947541339553850) (lf 84122371432581) (lf 84122371432581)) (node (lf 11585104751533025091610) (lf 137448349712396) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1826977) (lf 927820693310562320)) (node (node (lf 46731190542357) (lf 141296639574028) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111478853765) (lf 882787995034877974) (lf 117111478853765) (lf 117111478853765)) (lf 139654890217690) (lf 1117024657037197379)) (node (node (lf 34636696870927) (lf 1157532866709061658) (lf 34636696870927) (lf 34636696870927)) (node (lf 5436465169) (lf 945846088681275428) (lf 5436465169) (lf 5436465169)) (lf 3424537) (lf 9150422815860589019164)) (node (node (lf 11611185293) (lf 945866983227408458) (lf 11611185293) (lf 11611185293)) (node (lf 14564368537) (lf 115462277578826) (lf 14564368537) (lf 14564368537)) (lf 3244363) (lf 8855364989270316662824))) (node (node (node (lf 1207006484530069517) (lf 9372081006510169096264) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12685058205) (lf 882790193923571732) (lf 12685058205) (lf 12685058205)) (lf 66527500509225) (lf 837755297094647836)) (node (node (lf 7896026205551489900690) (lf 88520215658510) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 57729259986953) (lf 738675005982015514) (lf 57729259986953) (lf 57729259986953)) (lf 14093889002893308837950) (lf 9371864802941729341456)) (node (node (lf 1318945) (lf 90170758578212) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 573478) (lf 1728595) (lf 1728595)) (lf 3178789) (lf 7379454321087469649950)) (node (node (lf 11879702701) (lf 10805493868) (lf 11879702701) (lf 11879702701)) (lf 120410684874907) (lf 3318163) (lf 9372026947921477763116))) (node (node (node (lf 43432789811215) (lf 9372063002007264231514) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325087) (lf 311316) (lf 12819325087) (lf 12819325087)) (lf 2089135) (lf 810742495423397932)) (node (node (lf 50031738740763) (lf 90170758299668) (lf 50031738740763) (lf 50031738740763)) (node (lf 12175328513094859710530) (lf 10335338522) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 3227907) (lf 7379508360984463310872)) (node (node (lf 98967322140804) (lf 17247830054) (lf 98967322140804) (lf 98967322140804)) (node (lf 46734814781461) (lf 966694) (lf 46734814781461) (lf 46734814781461)) (lf 3227955) (lf 8043699237328807100446)) (node (node (lf 11363464596172608667668) (lf 1125974681820905480) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832853149) (lf 3285391) (lf 7600959378354602573878)))) (node (node (node (node (lf 1122313) (lf 9372080996614564446262) (lf 1122313) (lf 1122313)) (node (lf 3825639449) (lf 945832893065248780) (lf 3825639449) (lf 3825639449)) (lf 17114587351) (lf 3473789)) (node (node (lf 82209907429036952849072140) (lf 945844441561317384) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105505) (lf 84672461881366) (lf 2105505) (lf 2105505)) (lf 69827377979451) (lf 927851479636181059)) (node (node (lf 85837127663781805736280084) (lf 141297311072278) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1695823) (lf 882795693897973796) (lf 1695823) (lf 1695823)) (lf 3260687) (lf 9297870667660967264284)) (node (node (lf 1425580) (lf 141301337702470) (lf 1425580) (lf 1425580)) (node (lf 1777753) (lf 115455969345606) (lf 1777753) (lf 1777753)) (lf 3293509) (lf 9150404808059149271080))) (node (node (node (lf 110512261177481) (lf 9372026955618059157562) (lf 110512261177481) (lf 110512261177481)) (node (lf 1548349) (lf 738668408912248846) (lf 1548349) (lf 1548349)) (lf 1810593) (lf 1116971880478695440)) (node (node (lf 1237015) (lf 1157515273583230988) (lf 1237015) (lf 1237015)) (node (lf 112163609419908) (lf 82470620413974) (lf 112163609419908) (lf 112163609419908)) (lf 139654822838458) (lf 6862891436130552741904)) (node (node (lf 52228882882575) (lf 1157540563290570778) (lf 52228882882575) (lf 52228882882575)) (node (lf 5436416017) (lf 90167873175588) (lf 5436416017) (lf 5436416017)) (lf 3195163) (lf 8043699236229295472668)) (node (node (lf 1360121175547961358) (lf 111061479899210) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 67626206978131) (lf 1126010965705195594) (lf 67626206978131) (lf 67626206978131)) (lf 3457359) (lf 9150548923247225389096))) (node (node (node (lf 112711552868493) (lf 9150666037728258162766) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980091037) (lf 1125984577425457172) (lf 16980091037) (lf 16980091037)) (lf 68727060930667) (lf 963856087936163868)) (node (node (lf 13745439023113) (lf 88520215805966) (lf 13745439023113) (lf 13745439023113)) (node (lf 99135754527527676485877768) (lf 84667093270554) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1056895) (lf 5829873772398985314328)) (node (node (lf 270353) (lf 90170758889508) (lf 270353) (lf 270353)) (node (lf 1522266157846519874) (lf 111057922768934) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3326245) (lf 7600878300367170224158)) (node (node (lf 11879686313) (lf 141304022384758) (lf 11879686313) (lf 11879686313)) (lf 8191345281055680184474) (lf 3473761) (lf 8855337970971087274030))) (node (node (node (lf 1216014783430770703) (lf 9372081028500401651824) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 516157) (lf 573460) (lf 516157) (lf 516157)) (lf 1974385) (lf 954857684640227372)) (node (node (lf 1270064576834289691) (lf 107762944606228) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 119860593524939) (lf 111061009776666) (lf 119860593524939) (lf 119860593524939)) (lf 3293443) (lf 7379535382582227583000)) (node (node (lf 161631833489447) (lf 10805493798) (lf 161631833489447) (lf 161631833489447)) (node (lf 119311307530437) (lf 107759119417412) (lf 119311307530437) (lf 119311307530437)) (lf 3391797) (lf 8855419026968287068190)) (node (node (lf 12349513892) (lf 137448081276936) (lf 12349513892) (lf 12349513892)) (lf 14832738461) (lf 3506545) (lf 7896125297933001785398))))) (node (node (node (node (node (lf 1204359) (lf 9150512902146787754038) (lf 1204359) (lf 1204359)) (node (lf 4228309031) (lf 7453178237092054122508) (lf 4228309031) (lf 4228309031)) (lf 6376087583) (lf 3375481)) (node (node (lf 783713206245908614) (lf 1157502079175065608) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564833) (lf 1126010965704917012) (lf 1564833) (lf 1564833)) (lf 69827109511223) (lf 963865983540813870)) (node (node (lf 120409073901723) (lf 17247862804) (lf 120409073901723) (lf 120409073901723)) (node (lf 59928551710789) (lf 10335649818) (lf 59928551710789) (lf 59928551710789)) (lf 3449251) (lf 9371864807339775852568)) (node (node (lf 57727112241161) (lf 107762944622660) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 111063828348996) (lf 1761367) (lf 1761367)) (lf 3375425) (lf 9372080983420424912926))) (node (node (node (lf 1188989886728896521) (lf 9150512904345811009594) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12416622761) (lf 111060070252556) (lf 12416622761) (lf 12416622761)) (lf 778321) (lf 3506559)) (node (node (lf 7674638256168252850312) (lf 141296371859464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 680003) (lf 738672809240461334) (lf 680003) (lf 680003)) (lf 69827243630651) (lf 963883575726948419)) (node (node (lf 990895282853224602) (lf 10805755926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14966972619) (lf 90166933372964) (lf 14966972619) (lf 14966972619)) (lf 3490065) (lf 6863008536317934354460)) (node (node (lf 59926403915789) (lf 1318982) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286937) (lf 137447141605446) (lf 5973286937) (lf 5973286937)) (lf 3293511) (lf 9150422822457658785832))) (node (node (node (lf 7379454317793767399556) (lf 9298086864632337252424) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8389107757) (lf 882783600209592334) (lf 8389107757) (lf 8389107757)) (lf 1712289) (lf 900803493190197272)) (node (node (lf 1252047979033116695) (lf 1157540562351046668) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1468216364308684866) (lf 909809596020375574) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 14020102025498287898684) (lf 8043492064049366286352)) (node (node (lf 86441664369572614550765582) (lf 88521021767706) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027448465) (lf 107756837699622) (lf 14027448465) (lf 14027448465)) (lf 3391773) (lf 8855419025868775440412)) (node (node (lf 3288719377) (lf 14094180434) (lf 3288719377) (lf 3288719377)) (node (lf 67626072629275) (lf 14093828178) (lf 67626072629275) (lf 67626072629275)) (lf 3277139) (lf 9372026945722454507560))) (node (node (node (lf 918820095555379332) (lf 9298140915524447191126) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228309023) (lf 90167872618516) (lf 4228309023) (lf 4228309023)) (lf 68726792233005) (lf 927828389891956766)) (node (node (lf 972878685320454294) (lf 141296774512654) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 972891882211803272) (lf 882790194058133530) (lf 972891882211803272) (lf 972891882211803272)) (lf 2105597) (lf 6862900447727854010392)) (node (node (lf 1351717) (lf 107762944606246) (lf 1351717) (lf 1351717)) (node (lf 981902380739747986) (lf 7248609318) (lf 981902380739747986) (lf 981902380739747986)) (lf 3326247) (lf 7379535385880762466334)) (node (node (lf 3959873589) (lf 9126969352) (lf 3959873589) (lf 3959873589)) (lf 6241869853) (lf 3195235) (lf 8043618184630142189620)))) (node (node (node (node (lf 13221568645) (lf 9150548930943806783542) (lf 13221568645) (lf 13221568645)) (node (lf 65424633159703) (lf 909804095509151756) (lf 65424633159703) (lf 65424633159703)) (lf 6375989279) (lf 3187075)) (node (node (lf 927837191354310790) (lf 725164211529007112) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1548449) (lf 884756) (lf 1548449) (lf 1548449)) (lf 1684415537855774774) (lf 900818886352986164)) (node (node (lf 981886983952629915) (lf 137449758998548) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 114912724082885) (lf 909817289648685092) (lf 114912724082885) (lf 114912724082885)) (lf 3383707) (lf 6420178592157042720796)) (node (node (lf 828759099802157192) (lf 107762944901188) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 65426780905495) (lf 13154222148) (lf 65426780905495) (lf 65426780905495)) (lf 3506497) (lf 9150368779262130241576))) (node (node (node (lf 92919001325703) (lf 9298122885732774887482) (lf 92919001325703) (lf 92919001325703)) (node (lf 8254890043) (lf 9396092940) (lf 8254890043) (lf 8254890043)) (lf 1827033) (lf 711647910458277904)) (node (node (lf 14161240211) (lf 725157614727577612) (lf 14161240211) (lf 14161240211)) (node (lf 1459212463857246274) (lf 82470620151830) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 13946306040904549089338) (lf 1144030862041055299)) (node (node (lf 17044242358287) (lf 88521021112346) (lf 17044242358287) (lf 17044242358287)) (node (lf 1712209) (lf 1125990074983956516) (lf 1712209) (lf 1712209)) (lf 3211543) (lf 7600896313666168111132)) (node (node (lf 11879686309) (lf 137447141326881) (lf 11879686309) (lf 11879686309)) (node (lf 16711885015) (lf 966726) (lf 16711885015) (lf 16711885015)) (lf 3457353) (lf 9298059825442386935848))) (node (node (node (lf 42334217707533) (lf 9298239987019668127816) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107357) (lf 82468069883924) (lf 12685107357) (lf 12685107357)) (lf 66528037642313) (lf 711654507528044572)) (node (node (lf 118208171548823) (lf 17248124940) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729259987013) (lf 10067214358) (lf 57729259987013) (lf 57729259987013)) (lf 140754468700348) (lf 9371765723749927010320)) (node (node (lf 8191210140627843104918) (lf 141298250334244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16174948553) (lf 115454224416806) (lf 16174948553) (lf 16174948553)) (lf 3359007) (lf 9372026939125384740892)) (node (node (lf 3288670225) (lf 17247944808) (lf 3288670225) (lf 3288670225)) (node (lf 138003676356811) (lf 16778215528) (lf 138003676356811) (lf 138003676356811)) (lf 3424597) (lf 7896026213243641315372))) (node (node (node (lf 7527046286980976582788) (lf 9372081014206750490710) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8523341855) (lf 111055640772628) (lf 8523341855) (lf 8523341855)) (lf 17114734767) (lf 900812289283219496)) (node (node (lf 32437673631771) (lf 141296774594574) (lf 32437673631771) (lf 32437673631771)) (node (lf 58829174317131) (lf 909811792090808346) (lf 58829174317131) (lf 58829174317131)) (lf 3187075) (lf 7379454317788934766616)) (node (node (lf 99517413531813) (lf 141300800765990) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933972369477) (lf 884774) (lf 48933972369477) (lf 48933972369477)) (lf 3506479) (lf 9150422816960100646942)) (node (node (lf 1482805) (lf 74771488620552) (lf 1482805) (lf 1482805)) (lf 14832853205) (lf 3342691) (lf 7896044233139708969014)))) (node (node (node (node (lf 9597689991) (lf 9372026953419035902006) (lf 9597689991) (lf 9597689991)) (node (lf 104465954168982) (lf 882782497476739084) (lf 104465954168982) (lf 104465954168982)) (lf 17114587355) (lf 3391869)) (node (node (lf 26939175854089) (lf 882794046778015752) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105529) (lf 137447141720084) (lf 2105529) (lf 2105529)) (lf 2056315) (lf 1144013269854871604)) (node (node (lf 51129237069837) (lf 88520752676886) (lf 51129237069837) (lf 51129237069837)) (node (lf 121509793849485) (lf 90167872634916) (lf 121509793849485) (lf 121509793849485)) (lf 3244301) (lf 8043492070646436053020)) (node (node (lf 101166882300040) (lf 111061479538758) (lf 101166882300040) (lf 101166882300040)) (node (lf 999917878962176150) (lf 111058593857606) (lf 999917878962176150) (lf 999917878962176150)) (lf 3195205) (lf 7379517376979811090472))) (node (node (node (lf 92919001325701) (lf 9298140900131284402234) (lf 92919001325701) (lf 92919001325701)) (node (lf 16845873339) (lf 9529622542) (lf 16845873339) (lf 16845873339)) (lf 1810649) (lf 963849490866397200)) (node (node (lf 46732801155093) (lf 1157507577001721868) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747289221) (lf 7748515298953851863062) (lf 117111747289221) (lf 117111747289221)) (lf 139654890217658) (lf 5829855753602429288464)) (node (node (lf 52228882915343) (lf 88521021374490) (lf 52228882915343) (lf 52228882915343)) (node (lf 7583965261) (lf 115459727441956) (lf 7583965261) (lf 7583965261)) (lf 3473689) (lf 9297996768450533867548)) (node (node (lf 12684992653) (lf 141300801011786) (lf 12684992653) (lf 12684992653)) (node (lf 14564270233) (lf 13556842570) (lf 14564270233) (lf 14564270233)) (lf 3342667) (lf 9150512894450206359592))) (node (node (node (lf 1207006484530167821) (lf 9372026965513663807564) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16980091061) (lf 84667093172244) (lf 16980091061) (lf 16980091061)) (lf 8255283307) (lf 900805692213452828)) (node (node (lf 7896026202252887867526) (lf 141296773791758) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57729259970569) (lf 7453223280784909303834) (lf 57729259970569) (lf 57729259970569)) (lf 17114816735) (lf 9150548910053085855760)) (node (node (lf 270367) (lf 909817295487451172) (lf 270367) (lf 270367)) (node (lf 50033618231379) (lf 7919419430) (lf 50033618231379) (lf 50033618231379)) (lf 3195173) (lf 6862972508620426952734)) (node (node (lf 11879702697) (lf 17247944812) (lf 11879702697) (lf 11879702697)) (lf 138003407855771) (lf 3375457) (lf 9372080991117006307372))) (node (node (node (lf 43433863553039) (lf 9372081016405773746266) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325179) (lf 7919157268) (lf 17114325179) (lf 17114325179)) (lf 1695919) (lf 837764093187670060)) (node (node (lf 1270046982769180699) (lf 141298250317844) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12175328519691929477186) (lf 1125984577425817626) (lf 12175328519691929477186) (lf 12175328519691929477186)) (lf 3252619) (lf 7896017195049270280216)) (node (node (lf 98967590576260) (lf 10805411878) (lf 98967590576260) (lf 98967590576260)) (node (lf 12544200349672429731908) (lf 16778215462) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3277107) (lf 9371864810638310735902)) (node (node (lf 103366442524836) (lf 882780298453483528) (lf 103366442524836) (lf 103366442524836)) (lf 14832804045) (lf 3375473) (lf 8855337975369133785142)))) (node (node (node (node (lf 22541666230281) (lf 8855337977568157040698) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639541) (lf 76972793839628) (lf 8120639541) (lf 8120639541)) (lf 17114587343) (lf 3506557)) (node (node (lf 82209907429036952849072136) (lf 1157540562082611208) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9445588753034933305504) (lf 693636813906198550) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727732002907) (lf 963880277192015939)) (node (node (lf 85837127663781805736280076) (lf 909815645481811990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 43435743043599) (lf 107763145932836) (lf 43435743043599) (lf 43435743043599)) (lf 3375377) (lf 9371657643955939688476)) (node (node (lf 1523884) (lf 10805379142) (lf 1523884) (lf 1523884)) (node (lf 5973401673) (lf 14093533254) (lf 5973401673) (lf 5973401673)) (lf 3342661) (lf 9371765736944066543656))) (node (node (node (lf 110512261243017) (lf 9372080998813587701818) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094124085) (lf 738668411193950222) (lf 4094124085) (lf 4094124085)) (lf 1777873) (lf 1134986279256612880)) (node (node (lf 30238650343447) (lf 88520081588236) (lf 30238650343447) (lf 30238650343447)) (node (lf 116561655931012) (lf 10066903062) (lf 116561655931012) (lf 116561655931012)) (lf 68727732019293) (lf 7379400270195359711248)) (node (node (lf 52231030431767) (lf 141297579786266) (lf 52231030431767) (lf 52231030431767)) (node (lf 7583965201) (lf 90167873208356) (lf 7583965201) (lf 7583965201)) (lf 3244315) (lf 9371864809538799108124)) (node (node (lf 11142112670088899641358) (lf 141300801126474) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 67626206978075) (lf 13556957258) (lf 67626206978075) (lf 67626206978075)) (lf 3539279) (lf 8855419032465845207080))) (node (node (node (lf 95118293049477) (lf 9372026966613175435342) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228341815) (lf 90162503909396) (lf 4228341815) (lf 4228341815)) (lf 68726792478765) (lf 1134992876326379548)) (node (node (lf 84628054252200188107210772) (lf 88520216068110) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 99135754527527676485861384) (lf 84669374971930) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1056893) (lf 6862891440528599253016)) (node (node (lf 1319071) (lf 141298250907684) (lf 1319071) (lf 1319071)) (node (lf 120410953392339) (lf 13556596774) (lf 120410953392339) (lf 120410953392339)) (lf 3162407) (lf 7896026205547059920926)) (node (node (lf 11879686289) (lf 630578717172793352) (lf 11879686289) (lf 11879686289)) (lf 9224371956933029675162) (lf 3490145) (lf 9150485876150976970798))) (node (node (node (lf 96216999387271) (lf 9372081032898448162936) (lf 96216999387271) (lf 96216999387271)) (node (lf 516145) (lf 7919419412) (lf 516145) (lf 516145)) (lf 13577380161132188794928) (lf 963864884029186092)) (node (node (lf 87421711769747) (lf 10805100564) (lf 87421711769747) (lf 87421711769747)) (node (lf 13826097355) (lf 909811795043631130) (lf 13826097355) (lf 13826097355)) (lf 3318163) (lf 8043618169236979400728)) (node (node (lf 161631833538599) (lf 17247944742) (lf 161631833538599) (lf 161631833538599)) (node (lf 121510330785989) (lf 107759387852868) (lf 121510330785989) (lf 121510330785989)) (lf 3424565) (lf 9150566932148176764958)) (node (node (lf 12617949348) (lf 9395404812) (lf 12617949348) (lf 12617949348)) (lf 16980353181) (lf 3211639) (lf 9150503894947532996662))))))
set_option maxRecDepth 524288 in
private def p17270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fec36a84e710b610ec14e82910fa6118c465804b0fc91fee222829d053600f405447e582561cfa3e8c4e709ca082c4ee84b70f3f08e406d47658b2a0aba395cc4902d11c962a386190a651bee07587068d9f0a5c14882008b5f17ec2d7458d816e02d4392450b85360a5c0c88197001a2f82031c4e509d6205c274881b00c61fec23fc44f139906ae0da8068827f02ac004406380c6007408fc44508820ba2031c8ab09ca13ac40b84e910362734228879f09ce207426d8c53007e00f437d86cf02b60cfc031880108c2047c02480a10a4e142c2fe847e823f1394275881709ce207423088cb009a047a031c4e509d6205c274881b139a11443cf803d0d9e00fc37d8c5518a6018c3f2411f989e1caa031c4e509d6205c19f84e910360ea40ad84e7103a012405085210a46149428285070a12151c2b585350b1a1774070811f0e56018c3e88463048e06aa08fc0bd09ce139440e84db08660a7414483ed049210ac08f8281027e03b40a7876498af2fac2d04c558442088c3cf803f0df5314e0e881d30f3e00f43674c51848a131a626c6190c2d31262ad859d8baa16724b1cc4912c52026286853a8c1f0aac2cac44d0b2a179630785e48fcb1394148843b053a04ac3958909052e202460586fb016607ec3f24c0b88820a7414b80e7003203aa404c4e508760a7414b8291189a0024484812b0e5620244b182011815313646784e5189e31343954c4f88760a74148812a989b31342728441053a0a5c14880ab03f6039c48487e501661bea626c945022a2422605c1f30fc920262728441053a0a5c605800d101203ac05a86fa98970a4414480db047531260f9890885eb0a9417a45c786ba13e600085c70bea13e2623c4e709ca12da288c60f0a21311627384e5096a0f5c06d4c43841222424dcc0af0011239e27584e5137211ec0e289a5063e239a20fc4e5083e1122620c4e1074210042154c3f851210cc0a84c3d8202002261dc161024d304e1d9838289070d0c20a8c331826112417d83b305810d3e275834f090530de275848298670fbc1f882c091ef23dc47a829e985f0bec1964c1386860cb24d4c9a90501304628685e2981f05841fe80630251177e28585df085526a62c386250c4514be308852e933318642be453f8c0214fa45ec355016122ee45e88bb053d264e0b1893508820a7a2bfc12103ea1524305857e92cb094c0fc48fb91f223ec14f493582c603a22c1c6250b05103626e840d09a924362718481050217e42fd858c91df06d403245d18c4a17422dcc6250b7121ae60d817a8f4f179c22645318bea14c23d2c44508760064004800f00160c6a3d0c29b0522005400981b88943111414e829b00ba029224cc4e709ca126425084a7095621da24fc4eb09d21e9c3d0844f0f49126627384e5093220e424f883e8933129424c883689f713ec16345a78baa169a2b3cbff0abd158627584e910d5140e28185668a7b159c16585030b5113ce27982a306b7168c16540fb854e30ca06dc4eb09ce139406d847b037612d425b83bb045a06640e289a905462244105894911de275c4e78913137e0f4c4e488ad02f61584279853d0ae6170c07d81eb06b602e448648ad8302061c0c288ad12ca00340b9491385460c7c6174891982205fa06dc4e709ca036c25a45b585462f7227dc5a70baa159206dc31d05120a5c10a80db07a60bec4d482a309f613c427985a3058e273c2bbc2cd059e0b544c988ad001e0af227dc4e709ca082c27d84f30ae607b411684b689f70a8c2b085a302fa0b2c16383891872270a27bc57709f604b627c800081b70eec18e8289052e085427384e5088a10cc25b822d065a2f4c06d89ad1332300c2ba84f70b6a0be422c89a481b710ec21983dd01b6252449f820b025a0b2c163838f059e0b544898935186e22422d9c00f001104b660785a281b70eec06d89bf139e04b416385a309e616cc17c845913ad04b616682cf05aa264c456800f002e304c15f40db9806082c2b9857509e613dc2b085a30a7e05f416582c7070e0e3c61c8923015a006c07e812d01b530e627584e908a6115440a4c35854e30d2435c45308aa21aa61bc00f002e02b40044c35871230ce165835d1863168c30885c2985f11642f44c2d8c0216d2615c2af09df165427784ed89da00022aec5030ab930a600983150581309e153835a984b2fac2e04c23852e0a440fd4be580022f940b64c21822a03ea60cc3891831307e00c80088b9317542e445eb889a0d6c2f58c1d8bea171a60dc44d0ac218442f34c19854e0d740f68c178b9217542bc4c1584162fee2268bfb03d9304e1b1800898231584607c4f30ae607b2606c0b71211302e220843b002a0e12604c1150175301e279856102f93016104892c9807082c0f64c018bd611322b8c57117ff183c2aa45158c1e14525fec2a508b22fc25fdc5eb17f317d42bb44f58c0213d25fbc02d014d2fd605180170115218624488608bd317a417c4bf3854a0c1c17b4bf185ee16d427b8bef89ea00022f4c5e90b692fb65eb85b297d7183c2ca4be982fe2f6e5ed856089ff11342f684fd89fe13f40004be780022f962aa860f09d92f8e08a805697c3005c0044bdf85962f762d18bdb89e613c6278800097b3179c5ebc6110b4517a627b85e908992f56308856097a70a8c152899886770cec0e884530901) (ReplayFast.packedGroup 6 0xb427584e508820a7414b80e7116a026c385407f806e02f427584e508820a7414b829101ce1c2c059807e8137139427484eb10f6088c1d484e710fa09241f68159005a136c222829d053604742a385050a661764071842b003a026c2b64097806e02f42b4408181020256073870a810313942758289086600dc05e829d029e1e1422080c110da0d7c1cc405989ca13ac1448433006e02f414e814f0f0a110414b80e70a1a1c2a026c4eb09ca003c15982b710a2218c04a80cc806f016401b8505005a13ac272844508760c6c04088b7009a1e94065809710c60ac4428404d89ce1394275887d006e14142a3802d116e013414b829101921c2c0fb82450fd5020604084e509d600b4148829b009a06e43ea844500b20a7402581a70db2245405487a5033e02ac625894e81031394275804d006e141430b84e710fa0fb426d8c510d9e1faa02cc04d005a13ac272829b052201640dc87d501020144465404d809a003427284eb019e308c3f580b30e16302c004829d052e110406480e6819f059c01b85050afa139c27284eb10fa0924274887b0072087c0fa404d89d6139401b85050196218c222829b053a00b405486d90c2e151c273887d04920fb426d8441052e131c06780eb0e1602cc3f580d105d60ac402c804d0102221c0b7801f0f8d034627284eb053a0a5c22080eb0e1602cc3f58445053600b405486d910a2119c04b816f00961f52067c4e509d6111414d829d005a02a436c84e710fa0fb40ac843b024201340d5831b05622144066c4e509d6111414d829d005a02a436c8441052e03ac44680210e15032e27284eb088a0a6c14e802d01521b642e6854709ce21f41f6815909d221ec21d83a3012a04841bd804d05520c6c0d5409589d61394220829d052e02d404a409789ca13ac222829b053a00b405486d908820a5c4438021012b03ac385403789ca13ac01b803998461faa01bc5890aa214cc27384e509d621f41248159005a13a443d84db088a0a7414d821f048e1c2c01b842507420e9443688510ad2033c068878500c6099c140814700e2029436c803909d61394220829704fe073c04a87c7028e00fc3c280cf126900e627284eb09d221ec01b83a510a20e8443684250a66091c385821f0b121544273887d0492056401684db116e033c068878500c6099c1408147039e025c3e3803f110d00de27284e909d621ec10f84db0c1212442498533048e1c2c220829d052e03ac073803706720334065886d0912018a01bc039006e143a19ccc0b0011091e10f8159075202cc06f424582b60fb4059812083531394275844108760a5c14881fb070606a2108c58b0501072e45580dd121103fe21d829d052203fc093402d89ca13ac12281cb005a0024108870b09ca13ac220843b053a0a5c14880ad015607ec1c1812710c6163448441cb89ca13ac108870b088210ec14b82910022004c1c282010353218c60687ea80ff07ec3f5402d89ca13ac108870b035201fc27284e909d621ec2228433053a0a6c14b8289014e0064016802b02a6143c3c2850d124506a627284eb0db20ce4291803310a20cf400e829b052e06440b384e509d60844385815b0092139c43e81b50faa091c0e581a9014215ac30c85208a470ce414d8297032d0ce61088339023e119a19cc4e509d61b643e381cf04221c2c00f800309d221ec11183a902b60124219829d052e0a2400b8019008e054c3c283390142148c283853501c2143605f821300c50ce627284eb088a11042198339066a016442f832d062a0b9210dc15b01c6028429a860b0a45084660585690daa032605e84eb09ca13a443d84db0192187406680cb01561e143a7886d00c60e84244821b04ce2524077883d0922312c30682110a1a160236ac00908820a7414b800b01d5187621d829d052215a405581268ad30a7414b844101cd14e62f0853882430924090424592f60a5c144892904260912287c4eb09ca143c22785688a1f13ac272850f10a1181e2ff85d68bb714d430585da8a13142429245ff8c4a153a2c1c48f0ae615fe30885fe83f326944e2838913ad020627584e709ca07e4040887c8adb02a436c456988aa1f1a287c4510f61020623287d680ff01fc040847a83f313ac27281f888cf13ac27484e510f61c2c3e3885108aa00944514423980a25fa0fcc46108ce1f5202cc4e500b20a5c14881f912c61fa2122c20900c506ae27284eb10ae139c42d8291053601640dc87d308c6257c14b81ab120d07362868528835b160c30341ab83ee07cc3f44059848a004402c8173036a09120a0cbd90899016627284e910b213ac42b805908fe210202cc4e500b200f40d586d480b30914008804902ce13a4272885909ce216c220829d052e06ac36a80590e7e01b41f6824902de1fa410f814101661bea0a0c1590afd0166222829b053a029c03882450092059c27284e710b613ac42b84db088210ec14b829100b21f4c0e68463048e220445381ad0ad215b428785090a9e18740758907024e131c38380dd01da108c492814102921dda0d5c091048a00440d5424582ce13a4272885909ce216c2758857088a110421d829d05222734227845110821ecc3fd86d502ba1f940b787e9048a04ac39f82e9043e007401f8707075202cc07181f5133214ca3f2c4e509d221642758857139a113c42084510f66)) (q (ReplayFast.packedGroup 6 0x142c08e803503ea03ac4ba89cf1246300c2b9861113420e3c1ad42df933a0e3448e42dd87120e3c490425d89d609720fac1f51232083421142b59342273c01b8c19138505be0b7813c823f05bc27584e9023e127424f883b08aa207a08fc4eb09d2139c08f42b393920e2c496425d8f761584424416f89d21394016850f02de114c429424788a2114c3ef424589ce13943c9879109361e2a0a4c7e10f1a11543ee406f87aa0daa01ac149003600d4037421b85462f7a075c4eb09d203ac61c87f708a21fe20fac20b0845073e4ba8037112103ae27584e90f361e742278796806b002414e8441052e034c01a80ea839720343cc8451101d06ae24e881083531ed43db844f0f5105be27484e50a1e1f2a09fc01b0292023a09ec2970512085401b80628277113c3de412b90ce127443441218bde113208fc8790f8a1154427411d888a110417282e90233005c2d9411389ce018c3f8849b0fe500c625484a30061040e00982bc81ff139c27288251056126c414407d88ae21aa023c12f00fa000427a851a808b011c001804480c3038c16e80610a7503a60ef80a4805f00bc07440e184ba1332068c341185d033e1a483f10891033627184808197058409540c9885a10c418c4081875a106c1a1844880df006c043403f8856181c0a3403b84460ea421585db01bd00c627284e7010200ec018807109ce1394016829d08760a4401f801d002e028c00486db00de05740e9833f013e1d4428f8127187a03fc081862501da20fc3c388770a9e098c2038144807f1394273829d052e1104075870d007e10ec1c28865007600c414888ab121202d406e87511252049c04dc01b027d00ee01f800b002200ea040cc4f0ea201be01f84e709ca110421d829705220e1443289090172026a01fc03100e2139c27284e910fe00b42228441052e0a44037886507462734227845110aa1f34174803d007e007404086db0e1a057419f809f044614942fd853701c602dc04d406f939a00c403884e709ca13a443f802d088a110421d844f08a221543e682e905620ad4019803d003a020442d80090db60cdc0ae809f0a52164c2f1838306c20d8c437887707c6310201dc4e709ca0a74220843b052e0a4410080eb070a1fb43868909016e2192018c4e709ca0a74222844108760a6c14b82910076029c36d803101d604ac386875100de02cc04dc1fb0fd901be45a888d0126235a02fc31500cd00c627384e500621d44024844505360a7401d80a70db613a443f802d08820a5c075870d00be0aa403782e910a901be1d4833f03a60574227802101420b7c29480618b2616c202fc4e509ce0a7414b844101d61c34222843b05ce0e1442a8865004202d444640318062139c272806f0012018402f809b0fad01be27384e500de2154222829b053a00ec05386db0062001427384e5053a110421d8433052e0a4407581270e1a04fc057810300420e0c1cb8877113e21941ab886e80df047c01dc03109ce1394274887f005a0a742228441087610cc1488289003a2734227845110aa1f3404082e5007e00f401d870d0db6056c11183a9067e0324050821b0a4e14a429285e10b2617ec2c785e30a6e038405e81530f0e03044378397019601bc4dc812680df139c272829705221d4405a80b310ca1fb4158820102de01ba065c4e709ca10cc144829d017a054c3c384db08760a44458812b027604f43a88281023210aa064c4e509ce00b4274887f139a113c42a84510f9a00f436d803f0e1a0a7421d829100920324484812b0ea2012c05987d702de1fb2064c049005a139427384e910fe2734227885508a21f3401f870d1212139c272829d08760a5c148812b04021d4405987ec81371394273885b005a11944e94081805a139c27281d103a61f3401e86da8063139c27284e910fe00b4018847f10a900c6222844105d200b427284e7012a1b6c19f81d302ba13a443f84db053a11042198289003a0064019803102a61f34386878708a208841d484810bf217ec29b808101c1025e2f08526812b0a74222829b17ed02160e9833f01390206060839b10dd01fe005800880b317842a6403980721d3439c80f50e3d00e601c877301e220e2026c46113b500e607980ef0f0500de4ba820b139d00b627584e508760a74148802d006e04ac3a7403789ca13ac14d828905220a5c01b80bd0072264c0e5870a8073139c27284eb10fa0fb4124801d009a218c02c80970e1613a443d83a9044601fc059803880ff05640424059806e02f427584e5088210cc14e8297051203b40a7878501e20204439404d809a00dc05e84e709ca13ac43e824907da13a443d84db088210ec219829d052e0a241d1805901da053c3c280f110e60f841ee849706aa130c30d85070b9e0de405a809480b3139427484eb10f6139c43e8037017a09241f68441053a0a5c04d404d806e02f427384e509d621f412483ed09d221ec220829d052e0164076807f003a0134431809b812a0e8c0ac8223016a021607187250239013602c84eb09ca013443983d5088210ec1c1407f80b213ac272804d10e60f5401b80bd05360a5c1488289132606a4385404d89d6139403f840110da00dc05e844108660e5c02c83bb015e10cc01b80bd05120a7402c8113021a054c016844508760c04181831b010a0134004407f80b203b403f8037017a) (ReplayFast.packedGroup 6 0x1340bc84851212251416f88ce809b121c245877b00ea1b5a020c4e909ca01044308062808312142458806806f00b401a82910512036c23b803712d625d402080d1063e25bc0d481d1130608ec498811f0466127c2298108808300d401b897f12ea25ac27384e5008212d40d483bb12de244c4bc4037806a0a2406d8477037600b426d8297188a00dc4e789ad13ba085407f816f01a20134075831f0332081c4df811f081a074431189490c4a08cc2fb849f0676042207fc02d188a26b403e8035059a0e940fa810505d6074404ac31f137d01f601680ad015e07d4082404d854600b462289dd115a01f44eb4037805a311401a828901b611dc0dd84e9052e085402689a113a204f401b8095063e26dc0e8811d039d02560e58336809b0a2414b8215005a311407f8041806a01c414480db052e085423b84e9053a1114220843305ca0ba40078041074a00241cd81f502a602540268063090a201c0bcc76300ea1b32020c441006a01c414480db088a0b94174800f052e085423b802d09d613a4273829d08660a4400380ad015e0e6c0fa80e7047601340318041033e12142508807102a206417f88e708c21ffa0a4c3910b7a17ec2e940d189d603440a4845508a2210a0a4c4eb09d22174229884481b705244bf8179029206840168c4b015e00d403884eb09ca1114220843308f6273c19680db02e20e941cd4179829225fc0a481a1005a312c0578035188a01c427584e5088a11042198297051211ec4e789ad13ba085418e832d054605c41ea838707360b2c1d285a302de03ac30881790bce0b740e441d187aa0c0a0e5c485100d06ae0da831a8293068401a807109d61394222843308f60c74196814912f506a601684e709ca0f4c25a4171805a0a44144836b00de0f4c11d414985120a5c10a822d005a11042198c4b015e01bc1c3839b074a03fc4d082a30596168c30885731805050e2fa8602827712b42fa861282570a74219828902a202ac0a940ff841603aa06dc4e90845034627584e90351013627584e9039500b61448297042a139c27284db01a205c402682d30256036c0d084b708ee03fc01680ab074a0f1c0b780eb023e122c2058269110626b426a82050c4618942c3813b05860424117849d050207443d7410989d2042424f413b823e13a4273835b093a1e8c2288826805b139427384b701fe00d409582d305120a5c10a843b08660f7c1818bd300621264016818110d503fe4d9825d13b900b61b0802d091626b44a489bf04660c7c07f40db809a04ac3cf80da82570e844bf40db809a0b4c0b880bd01a20a2414b821509b60a4411d80ed01560e941e3816f01d6122c2058269110626b44bf89dd09aa0a8c31385e10aa6050c06d8199115a01f40fc40db89d205241228247020e1d4a026c171088210cc1ca843b01b6311c0268975130604ac1ef80ab074a0f1c09d404d888210cc1ca8289052e0854068817101b6311c273804d01560e941e3816f02760ad44e88037035501361448297042a00d4038829d087610cc1ef8c3f02561f4402640db81b608b41488289047602ac1d282b5078f0a6c14b8191032e0ef60068c1e874b111422082e505d206f60078c1e82e303441448297042a11042198395006a01c414e81f502a606f4026c063006a01c427584e70fb22034408875f08ee200c03a86cb02e2067c62387ef0942127402687fc82e31f64273881109d6203411681990f9e118c448897881a30a2414b8215006a01c427584e5088a10cc14881bb08f606740d0831d065a0e9405e83e30476119405583c702e205bc16980eb01a2122c4bf42d39342273c1c489c281a3102c13680ed006a01c426d843301d605e42458883135a272426a89dd0c46189c31285e10bae154c0a182d30392034408385770ea9072627481c885a713a4273849b077a1ebc3e482d318810f8e27384e5096a08e41dd8c4b12d60f8c4bf4465845a0a44144823b01560f1c15a817185360a5c0c8819702e2307a15ac289052e08542208433072a139c0b7813b13a200dc15a849b10210f1e222844105ca0ba43d08c1e874b06f401a807108660a74144815303ea06ec0d0822d033a0a5c10a8441072a13ac274844505360f1c406880f0942029418081b5077606441d282b488470524123878f089e1e220e4c1c90f82113c3d643a192d60e244b9413b89d204ec1d043e3986a25ca1e3c6cb00e61d7a1d2c4510f3109761c489ca827713a412e856102750e8e15182c68743097442584510f550e660b6837b889a17942aa402d89d21394016887508a21f0a089c0af07b500c6089803109ce018c089849d10250d860188113041625241e389be806b00d427284e7096e036e11c80db12f50d6e3dc8453108d09162748244867300540b94245848a091c0a44337854614f40bf42eb854613ec0bf412b89ce139409580311062126c41742df822a1ca216ec4a5089904ae27384e5025620b2159c31d0605072627584e9109a21c422a87be829313ac2748148823b08cc49f410988a22082082c9dd12fe25241198890806b0a2414b821511d613ac272844108660a440e2847b03420c74195822d04762f4c07680350156042408280af073607d4031811d037b06f416f89ac837b0b74159411d8fb220343af880b04da07240ab8407028a06f42a985e10add00d61448297042a))) (q (q (ReplayFast.packedGroup 6 0x105c259807c8afb09ec13b81a08af711e425cc0db097115b600a856c8aef151c17f41db83b630da2b5c413053e0eb41d581088ad3020420d810907560a7a2a3c0150ad113a6209854683af070c0cf8011036a13a42b581d702ed15c611c8479097115b60cf819d02e605dc2b6824b0ae1075e12581d68ae309cc0ebc1d703fd0ff61fe80ca8adb05dc1138172839f11a40e785f28ad706d400884e9044e05da2b4c4c906561124180456787ee0a7a2b0c251033d155e0bb85558496067a2a9c24f033d154616882808a9f0f4c1b5454d834209340ce4547875a033a11bc237033d07760ee824d03fd150e14b8541984a309a07dc38b01f514f61d5841b053d14ee13a8419020e039a12cc259187503660ec819c81ab035400380d88a6f0f4c180448387e20fdc1b4412380da019c0ef80a68013002409140cf8012033a040c009010111260048482853f002422441ff80120a7a0fec1ff051607f229ac389048d13be277828885670eec1594533860a14b618e82fe8a5708b40d0452987760c0a293c5050f01149607887368a4706040ba4521854213fa28fc3c309c1146e39e877501de208a28cc0af07ae043228bc239033d144e22c82a509fd143e15285e88a1b0b341d1450b97ce1032283c2a10241141641b80ef0e950aee1c182ba8a0330045fc81e889f706ec0ce44f5854613fa275c31505fd13a60da801102e5139e0c2817a89ab13540f544e58ace05ea270c2a517e1127e0c0849e89b70d6c08f43c7878e0c0a26cc3c1024d135660b8c2689a7301c2ab44d197b605f2267c2cf099b0e8c21d85a089970b3c30744c9802a0af2263c27901291136183844c898b082c0be44c3870e0db41b244c1841a07b2256c12d032203e2251c8c7118a0a7a250c93d12760a7a1a7c20b03d1078e00a834f03c60af41a58c36893f07bc0ba442b841605f40c0842b02e9126616889ec892b0e240ae449393520a42248cc2d040d0d3e00a834f03c607840b944878776309a242c34d01d1120625e84b504a2036a12bc25701b5089611280d088ff1cac140433786d20d940028387066d119e167828088cb06ec0bf444d840e0eec1b4836d052d11160c3817c88830da400282c088772fac140443389de0a02215c1ef03d1048e086816102461122211c1cf0b3d10360c1816888170a9427e429b841e05fa0e4c1430535051e0e4814687c70c141b682c0878f0eec09343a7859a0db415f43a585aa05721d0c2d713d50b16162815086c30c7c17a8bed023d0d7615e82c1059a0db40ae835b986204a21acc4fd0af207a219dc31f04350cde15f82cd02b90cb61838375052d0be60c4816885ef06040b442eb84b6036a156c375055901560498bef02de015216fc1e905bb15c40b642d383e62f92165c1ef034605da164c2a700010b1e1838296858b172409442b5802a05da157c4f117ae0572156c129184a0a5a155c3c3024d0a7618f811e8537123c09384d1077612f2030c3a700c100ee0ad803a852f0a84157415989c2124a08dc15902350a4626e84d285130a84156428185420aaa12ec4df0981091e15182c482bb0a8c16440a182ba028204ec15d0139038e0ad80e281bf056c06f424589be130a117c4df0989081e15282f6840b0a9417c40018b0a00020fcc5850af507d62c2852c839f161428c41cb8baa150a0e4c5fb0b7906a630585ce832f182c2d641918bea15020bcc5f50a5505c630085f082df180428b41538c22144a0a8c5ed0899053e2f1842a828f177421541458bb210aa09ec5d7085504ae2c78280800314040004129854e0d62093c2a706b904960ab8144813f057404f411f85460b2a08ec157028d038627380e081d30594074405f8026017a084c015057d02160ae8084820b004447740a982ca02a2053c165014d02960b280a481ff058409240eb82c204a2073c15f029d036e27384ce81a313a424a409582be054203ec4e509b101be27384ca80c7139c264404d84b2303a020c281085630442c840378502164c2c84035860e2ff2019c22d0346067a018c303020e023a017c239034100b65ee82c680570e3c1654009806e00b401a84e9088210cc14d8297051206440cb8215001a01bc019802f006202bc0e883c7001207d41cd802b00c605e40208485012a26b2020c75f00ea1b2a018c06f006600bc27584e508f606ec14d8037052e06440cb800d051208540168035088210cc01883c7001207d41cd802b06d601340d48171033e06d40208104809b00b401a843b0866034462283e0806301bc019802f09d6139423d81bb05120a5c10a829b006e0644016803500e211042198291015a07d41cd803105fe06a411d819f036a128403e8041809a018a018c433088200b4056839b03ea01bc019802f05120a5c10a829b006e064401a843b01a2311462583e1033e00c402089dc81a325ac18f896e8083018c01a8071053a111414d81b5014a0132019c037006a01c414e84330512054c09583c6805f0a6c01b82970322065c0068289042a13ac274829d088210cc02083c7001207d41cd802f0066201c402875d0df2200c3fa80c1089e248a020c289052e0854016829d088210cc05681f50736039c3ae86f910060304020892c80df00dc016803500e21114220843305220a2419684770352068411d80af00de0f1c1cd404d85220a7421d812709d2) (ReplayFast.packedGroup 6 0x11b4391808d00e623a2020c03b006e110c14a8041010a025e068853c810b05940b080f10d7a1c8c039833f03a6138c32a84070a4e05541d480850bbe04f42b785fd0bfe06fc066811d08a202fc2684041806e05940b080f10d7a101c29384790e5e01d404280410a8e14f2020c3a9008102160b0828f087a0f9406d8736808305940b086bd067e074c271844302aa111c2ef814f0bfa0734066809f089e0074174872c8077058401b80f104ce0b74393403782be058410c876b007620cc01b826f04d600e423787da806f058410c873102be1dac01d883304c6141412483ed02c61bfc2a388350752088c11581650da208740aa80410072104414886270c52177c01b8335038e209423887da80830594368815f0ed60554237846d0fb620940e3840f066a010201dc16304321bfc2a388350456058439881650da2057c3b58155051e10f411281d30752088c124803b027204dc099812b012e14e406f403b84920fb419f81d30752088c020814f026a04c40e68085022a00ea115c21902be1dac0b0828f087a137c112c0db0a0908660af825d01de08ac120821904461d843bf84430449090612e80ef02be090412f82dd0ec1098e147843d01b5090612e80ef02ca057c363824103a6098a120c25d01de05541588241006e1884147843d01b6097412080ef043a057c24d82450f01038e010833d0143038c08a80a08563057c27182638a561df212ec161051e10f412e80db0e9509760af81610e2e098c11582430a8e1d2411184df02c205943608155088e0a6461b874703a60cfc01b890d0c42087412e81610532111c61b8747089e1cec310815f043a118428d82450886058422383e90e820ac4172454788860a54068421d886a0a1c24b807d043915160b2815f0d86074c3b6453d82be05843b780f10e6914960af81610a49149e0af816102c61b7c07886e681bf021408a80de893703bc1f687808457057c0b081630dda03bc371421d887a0a3c24b806f02ca057c0b08447053200e4293849b0da208740e9853c843b0584398843d051e125c037883707da09240af876b082209bc26e844705320874115853d986e20ca115c15502c61bfc0b286d108860a5419f80410752034441a421d82c61bfc2218223043a20d411587e68a57111c14c8c368a4f057c0b084a9093a149a24dc15f02c2126c292c5250ee10fd623c84bc8567165c2cd8bd7183a0e8c1598c2683ab07540dc425987ea09621a3c4f9184d03ae1fa80ea845708ac06840a983be02a20bcc0e9068e0d4c23d410186020d0418140bb825a05e45fc80bb01e607aa036c005020201b20b6c1f3006705b401981ea89070bec2a3436b8682120c1b5853d06d114461ba8c268a1b002c5f0450985421d92279c2a70bd513be00280668853143415e43eb89e6170a092c22d02490f5e0bf81ed070b06ec295438188ae05421bcc38d05590b7614a8287042907de0fb899a84ff05940af81c5065602320fbc3d5126d063e14a828f05320a1c25183d51171054e49b82d1111d04960f982dd03d5046e168801e810f071404340b383e607aa04ec20902fd01660e281a0805325b444d840d12ad007e221816502c210f40b18153003e1afc35c8029016a0e143694029852a233414782870532004447b800b1116054c47e80b3030623ea00fc8cd001600a44458059003e0a3c14a801105320a1c47b8153013a23f2059c28f052a0a6414388f7013b0a840b2816109da10cc5ff830503ee05a202cc8cd0052054c47e816302c21b840af86e900b203bc37e8003013a0a840b2819900d60c14219409d82c6057c3748165010e1bc403988d480b3058c0b086e10052054c04e83eb00b1027647e82a109dd0166014816302c21b8408d854b0a1215240d485450bfe01641aa88f302be1ba40a988fd054200141bc8425085202cc092827f013902ce0af8161021a0f5c48783d51202116c1dd81630dd201d42f44059800a05840af88cd005223cc085810d02c61ba43708153088610d40b2843d07021c0c1f5811b00b2187c0c783db016601cc03a86f10e02066417d806a831f125c258870504920912059c15f0052000c0b288d506560222014c8cd02a602cc008800b0052058c0b086e10c8e063c05c84ee831f0a541478163031d07de0d1806a8053058c323889712a213b428880290306259a0c7c1f70de902ce466800b0022054c00280030166063c44b80dd123607cc0b1815f01a6080c14a828f03ee1a3c1ac418f919a004400580b3054205940b0800109da10cc2cf8bff060a0a2403580b7034605b2059c29502c20a64449801f031e224c00f8295053202cc2c68295051e07da27bc4f703d9054e14a816502c20a640b18015001e004c44281530d7e1b8400f818f831e1c820a9c00f002622140a981810b15054e00780131166005414a828f0532054c05981f70b1b063c3ca4153801e004c44281630c8e00a40a984f08b17004c00a858b0b1a22cc1438299052a0a3c45d816303ee07cc37a458d91660a540b2828f0166007c0fb86c88b1722cc14a828f02c61bbc05981f70f29155e16b82cf113106ce0c681ff0366155a2c4c3c5024d0476039826b0239040e18a81028b0f0cac17f40278a22009a2c2c38b025107d60fa859e8b0306d40cf43f387e601ba266c2d10999075e0da81d70339018e1fd8062882f)) (q (ReplayFast.packedGroup 6 0x2fe406380f50981157e2af8a528b232b140558afa84330a8410c8c2a8b1f2b340558b048b1b2b940558ab28b172a5422d8a8282b707cc1ba815a8593309c16485ca82e305c40b442258a061574112415386ea054a2c0c375029d148e0978523025913ee10584fa8adf049c254848e8abf02ac52e40fd825e03f40964559937a075c514455592fa075c50a45238a62031a211cac301562be20fac00503e90b2e11d803683eb07d4165842282fb148c0be454b92da075c507449f9836127a1fdc3fb063514060eb81b504f9127e1048501093e05f223cc20b08f1152618682968a8f08245f442b3964a0acc591428987861164183828887cb0f945544545854200022a1c22d03d914f615085048a73092c0fd452d841213da295c1f314f911a623481ec85130a2414b452787b20c02112c1850449108e186811508460a5a292c2a109250e161c2804688db0dd4150846c8a370a846154035878600d207ec19101f9051e0a383208a130f0c22c8bf28a0b082427dc4fd08f113ce56c80af1669139e58d80ad1541138e55280ab15ad137e05780ab156d135657480ad15310d76076835c89a70a8c5ee815c89970a8c26541f5861a07d4604406d836a01b42c044d18b4e0ffa25dc2a301a10f5e28181f907ad12e61168058887704bc21d44238846015a24dc2cf08dd100e20183fe878f0f1c0c2855f17fe105a249c30d18550a46151829089230c343b2403180b207141958030890f08bc23fc20908f315942bc83d688df0c3409841e183c230da236cc2b00020c142e58487060111a607e81cb0af111961e9830288070b3c2d3859d08051176269841688770e3c0634433880215920dbc1b70241109e1ec8302882f07cc0b54411859e04c2203c12b026216a4202c3050a5a0e8a201c3a30a66119a13bc1f304ed0aee29b83d3060a0aea196c3d90659100615184fc87ff06142ad8565044b05a411284e687eb15e42ad816c878f06141e3422f8716169c2e4822f04f10c96003832b064a0c0a121c3750546000461585cb060a090c28843ed863a028a1f5c2a307cf00042e5851087cb02ac56d43cb878a115c27943c7841205f21d4ca510156296a1b5c2cf03630dd40d8435d817a22f21adc001046f16a42e58236868f2b640558aa6865b00bc11c83f4806715740fc8032864b01640e282df8a76023a16bc2d7031211fa0b8c17108d10b161ba82610a220eec1808305052e167c12fc55d04bd0aee181831d099d02ee00080bb0b96309a159c3c308b20c1c144832c85630f0c1a341f583ea0a5a044c007011109e61c5811e81cf068c0e2819c81470e2c1f585848113028c5fa808904f2039a135c38b059e057413585a1060a10ea0aac37502a90a4627c8584851312442cc415d8716057213ec16102ca0192129c2530aa905c60b8855884ef07a416f857303462f54232819c84df305c094426d85a204c2135c30105fe0eec18e81271862091a0c9c311032503063f1875901821bca133c0c50eb602fc37b40c5818a030c372426383b2029a0a7c297029e309a130c5c10b962ffc12fc1f902d9097615084590b2a0cb2124c3cb060109161f783f70601090e1dd830084830c9418882fe846f047c117c31d078d08ae167828918ae12520bdc183081a05ec112c1a309f5088e1e98537043b0dac181421985e20d1a0e3c3c108b613ca0dfc121041206de2818bfb03670e140bf41b185660a220cac1b7046d064e18b829e82b708cc1e284d482ab0bfc18183050776150a0a9c4f30a12053e1dd8305060105160d881c1033904e61c581290b8617045eb8beb052e14cc08f4135801a06ca099c2a7058904c6150843280c3056c03040cd86820332095c2a3000100ae151802a823b0654149819281e309dc20b40e187fe0382071c49507120d6a06fc1f3146d033621c843f06860aea050c38f02b9025e18782bd06860bfa042c4fd0af207aa020c1c5011900ee1c4835c80730cac181401f9266110c223815305ce007a01bc15f02c2043c4a18037007603d4079803902c2057c2958719043a01040b0816502be1aec19f84e30c9e0554147843d09fa036c38e83e5048605440a2845d189a08ba020c16102be058c36e83a90a8e1c6a01cc161006e00ec07980f502be0a3c21e80390486036c38e4039807600dc07a80f302be0584202803908061c5423c870f04c2058c36e84010a8e1c6c11181650d7614ac38c833f03a6193c10e8155121a113c04b89b117ba091a01dc037043a05940af815502c20a3c21e852700761c4436180410a8e14f41118085084e0cfc19a876d0ed211b423880db00721d5c292826d038e09242494085806e149c2a3853d075205540af816100761c441f38041014200e420285df0c3e189c10e828f087a0214148806f04fa091429240a1888e0a6461b815f0076010401b85270a8e14f41d481610e220f9c0aa80cd029e20240e6822302ca1b0c22184470141034622c84fe8143151407187670142007417440a19012073405040cd806e057c01d84030ed211e40d04097851e10f406d84ba8083057c01d828f087a137c06d8770807705940b0803701e21af42958733067e057c020803909ba00ec2038527043a110c14a8155051e10f41488627010a01bc29283e50bbe0ea404b4085851e10f425c404182ca058401b80f10d7a057c020873308de) (q (ReplayFast.packedGroup 6 0x13f41dd85790a8600da146c443086a0a540af828702c60e54144c21501a90a0611680370776056213cc005086a057c0b0843d006e042c1ee426b85420a944c5422f84d608bc4c3426f863e2372135c22f131e0b5444b42678032010a132c16502c213ba121c43502be058421e810d021608e41ed4169854e0a944da413185460a944cb4023854205940af8163025e04c427e8be50ab607cc0b4888b004a008c35b41ab8486068c18281ab04bf0a840b28163026213b41668bff05ee01120d5c2a9088e10f40d5896084870aa4223843d03560c14121425d854205940af8163026213b45ff840d02d2237448b8023004a04bc35b42438486068c454825d0542142a12ec26d12a9090e121889484ab0e2c0ac424384da25a206fc0df11b508fe1818473096908d6154844302ca111c0b1800705ca010a117c55711420b444cf41df877608b401b41dd87ee0e0a0c5c0150316077c0224177802a05d40ee8176835f00640694173835e062c0b941df83be05ca065c2550195087e15384fc8183099c060416b830613940b54175802a05d210ecb4b14ea0dd45b241f5986e11ea0f4c28d1875079e10e830083af0fbc1d58413053d071e080841f060506fe15f82bd0756159a0d6c32d084d05f61a880a8826b062c09a4159854e171a016c2a30059055626f84d482a711642264121864e0c0a07ac1bb0a8d02f629e82a10b2611b453b401180221402036c209071604b42e3806d0a5902ee2998280810b0e2c1ad403381ea02f409080bd06ea03d401980bb010a108c1158596824304ac09040f5817602142528033058e097413c4035871203d40aa403382b2054c05e80330176021400280350a0216341c482ad060a149c502830d15c100d605e815906d600140a98375006a02ec042858e82b3054c0b384150179054e05d808507ca0b1405e41398b4e101205ec0bb010a0ea205dc139017602f41ba815302b207d41448375000a152c01a855882b3054c09c80bb017a0dd400282a10a0205641c48035055a2d741848a1282b30ac45dd4153827202ec05e8375000a054c0fa82890a02286a0a9cb53054213ec5d540bb817a054c1ba80bb02530e241e58128817702ec5a1415386aa02f409c80bb05662ca205dc0bd06ea0a8405d413988da02f609c8a7d15260e2405e8a83055614842e185c117ae2fac53882cf08ce0bbc29a41399526082c53e8389017a0f5c2e582ab150503d618e84da818f140c2154035871200d205eca7d15260e24150835a81630e2410583d7046d021604281bf0542021429080b1150602141c5835d0066125c09c826b045e0dbc2bc860515260834260848f091a07a4132821f02b208fc0d640b18716086c17985c6810b02142908b9508b22ea2042c033017a0d5453e80b107b20c0418282ad071a2eba036c53101ea031a01ac06d0252170c2e58bd503f202141a74033806a00cc0a9817d0abe0a84000824302422b240558b0082fb2bdc0558ac082a7054c0be81bf86ea0a420d6c1ad046905f60198a9482a700cc0a98b2f15020dd45ac89b103ae11fc5d68a250b3a15220a9c03307d502160f781e702f901b61c4826f180500ce0a9803300da06fc1ba80350542021405581c708ae097c271893903ae124450341c7838e1642042c06d037e0dd401a82a1010a115c12f84e3123e075c2488a02810b071c5624033837e07cc15080330b96141c28884ab0109054e0a98243037d054e03681bf006a0de4163815308ae09e21bcc37504be09e2163cabb01562bba13ccabd01562bca12fc3c1058d01b60df806d05420e2c1ba8585183a170c2bf85cb03f20f14156827904be0de21e2c20d0982123c2538c0086f30f141868b7084f306fc1ba806d0b0a172423f406d837e0d5405e80b104f2124c036837916ad124e0f9803306ea172c0a7851102520f041c68b9684f306fc1ba80050542165413c8b2d1756115c24f406d860a2c345a9806d061a283220ac375000a0a8459585011752124c511427984120a842cc41bf806a0ea453e82a104f229f415081be84f30e2c53b8a73041a115c0a887a717f617242bf856e837f09e40df415d859a057213cc45b04120e2c1eb85a90b9609e420a8127063a14a454244a594ae02ac52742c78a820b1a20ac38d024e12ac252858303d9056e1c48128806b10540ad82a10b0200d42aa83750562157201ac15b0a8a00d41ba81210a4a2ef201ac15b150e00d4548458182b611b454a455d966627040eb8a2a8aab29a448781d7140110560ad84150aaa0dd454a455585420ac454380bb83e602ea20ac15b082a167c2e585811529053e2cf85cb029d10560fc855d02da2a521f5ca8103e600cc2e5859f024216045cc43c58aaa2c5a0adc15b078a148422b83eb151d0f2e09585ca85e3115c547415b94fa0f2c0ad83c50a22171429f80050a0216b4178415b878a14442e08beb06ea1684163815a87970dd41e285110b822fac14b83050b8a14fc076835506020bfc20a83df087a168c0eb83cb05e30bc4510415b82b62c8a2d6c375078a14442e08beb052e0d54163830d132e286c0ad81d70565168e1ba83cb0b43056c59442f184663082090c3750542172c2cf81210a220bc414b4277841609da2cdc45b024116660f983588b2f2b1c0558afe836706cc6014595871a13e40944593871a083409685c70a62) (ReplayFast.packedGroup 6 0x5940204047804602bc15783bb134e0a8c0af81610a320b9447088f108b600042db820706162392015c007010d000e0018443086a0e5c21a843d07b60ac4001829502be0a1c0b187090ef202fc109880a804710d4147843d050e008c01583e1059500ae005816102ca017c015894713560a8c146809c8057269c158802b071e086c18e82a309fa002c0b0816500be008c18182ff07760c140238023087a0a3c0378bef02de13f42218003086a0e6c0b08049121e276408a80570e86117c0a84049804610f4147806f09fa01241c08904809310d4143802300fa110c001839b02c204540d78745093a1d0a023c8d307022322015c9370546008c4a584fd07022502011c023005624dc144804705ba1192023c023005624dc14482a306b624ea015c28d001605840b2802300be0ac40af802b025e011c024804b042a193a025c023001605840b2805f0056011c025804985620a8c1c7820d0a45011e005816102ca008c02f89ab05460272015c2b10046237c47682a3071e000410d831d08ca08dc4714023801604c4024801300460c14146802b11c20344472402b826200042db802b137a26ac4ea831f08b20bd2015c2b10262013c278852f09fa15e402380010b6e16a401589971346116410380f3098100ae158843b0056083c069404f8562251c49b8939128223641c7845906c10126158804f128e24dc49c838f04360c7c024404f801604c4158804f09e22f5c1468051013b2344476890b022a011a028c0a1059a0ab402782b1071e0a34098800309e22f5c221843507360a540af828f050e058c100821701be0302027c131051a012e49b822f008e237a024c28d11b1007e1b685848017007c4c881ab088e10f418d8049001609f4025811b1151012e44c89910236269a00fc01f1321011e158812d0322013a011c16502c2019a00fc047003e149c158830105fe0a341dd83d3063a008c47180bd11b1008e15882a1004600042e58287051e0a5414c84a10a2223ca014c38b0435008e1c280fc803f008c014804b11720bbc137801e809700a4023829502be05841478299050e012c28c82650659012e0af81610a32090a014c023008e00a4184893902be058428c833b048500a61468047004600a44a182a102be058428b82390a32068c085827900aa00cc11a889c8053057c0b088d904721464085803311c5008e150802317de14fc14680510612012c4748309056215142cf85b7054205940af816102c604bc014871300aa0454482888b08de142400682cd1206010c003815280a30ac448088e1022a013e09780f703be0272025c8e905620a840af8161025e00a43898055022a222c12f88f4805305940af816100521c4c02586c4805305940af816100a2013c35d402380520ac4150816502c2008c082806b89fa15e426088d0804723340b2816100d609bc0d1828d05620a8414a815f051e0a641438163022604bc2768bff0336008c4ab889311ee0c1c06e86ea80470ac40fb889b060e008a0fbc003081a0974183896c8227000c47088db11ca2224183825c805308b4150803709da2ffc000859f0b6e10d421e80ed07ba05940b081f70226099403581a304de066c0a98028833722944ae840d12ed044e0fb82a109e22f541478299117e044c0dd81b90335044e08982b083ef0ac415084f117aa05940b08105117e06840dd811385362342020c31d008103d61c68158813b04bc25640478562057c0b0804701da03d417b822d006e042c08980af006606840dd81f70802159404e897085ef011c17b835105ca26ea1a8c04701ea0bdc1a883bb138e0d741588159071623fa1aec2a107cd0d460af816106020434057833b806626d2196c03309450bde02380f505420bdc18384f7056208244bb42f7854209ae158852d1302116c5f8815f02c20eec1e0810d015e25c207ac047056203d41358967022609fe116852c822710d40af8161087a00dc089810a81eb0c041dd82ff008e0f54158898d063a0bda023c2b1051e0a1c11d81a10376011c49989950466310c4b34047850e0a3c11d8435087a00dc1f081a1054206ec17f831d04fe03d415888dd008e24ba07ac0f505610bde07d898685df05940b082f68017002c177826e85ef019c177c1ab04f90b9605783d5055d0ac60018926851b269c20085650af20a341588209041a25f216ec31d04350ac625c81ec851b000c49589170366000c495820b122d0a260018911071e251a043c16502be021a137c16502c2002c033426791a60f04462422f926e085647f81151181046e2218447023506be610853f17dd046e173811a8007000c4d340d384de25b2001c29502be0a1c0b18003070e0a22001c4470886034c1728003035e08bc11f41af82ca058c13340d3851a02b414a815f050e058c0698215035d034e0698443088e0ba2157c15f02c2043211fc2a3055d034e14680ad02be058c11f82dd01aa034c00d88e913760e1c19d423f8562000c146829502be0a3c21e828702c6085406a82ef006e08ec06d823e85df0d7c15f4003851a02b414a815f050e058c00140df81be0bbc0f9829d12ad0bbe14e890085630a340af80ad052a0a1c0b182b10007000c10a80d2858f0c7c489850f0567116c4ec42b1851a057c0b080ad021a0a541438163057e0d7c14442ad82ca0584223843d0992041418c429182b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4740e0834306820ae408e8341038e07641af8300823b071c0e081eb075a0eac181810903ae003c08e41eb8382071c0f5830f009d07ae17f81c6835f02bc0d74147854a0a8c0a341e780220c620f2c1e50d6a1a8c229867283cb0794337844f0ce1079622a84510d41077e09786670c5e01dc33141d9854e0a8c5cf41d78582014415f417785c2008a06ec005057d02fe0ab837f02ee02fc15e40db81ba036a0eac2a1054e0a8c5bd41d388e60c0a0abc31302ad03a60c280e881970a9c5da40b78d5e02dc05a8697019619820e3c2a505462e520e0c2a305422e020dfc133074e03120d7c3d5010d064e2a2859e832303c40d04183860605fe1e68182809f013c181414d881e0c8209fc58700720cac1f8813f01f205341ef417d87120a720bdc2450766008a00fc1c1003d03961c480e50b92162209ac389046d04b62ad856502f504a61d8804e81f3006c047403d807a05f200fc227003d017602e8484810b096c0ea405388120b0c1cf8134801300e42c3832b00b2071429d819d0012023201fc193163a001404b803f02060c5427581b5005500fe002817f010a06fc166812906da0b041828a631656256c50584d3022a0dc41b982a7047e00b409684ed06ae064428a81af01f2014c118803e825304a40bf41bf82fe001415f836d02532c9c0948b3c836b30a408184eb036709141d98329004505fe5888b27054613ec21982a3167202b4555820902fe06ec13f81a0835730a418a83630601021604284f28337082c0d94085854e2c9c0428346832700cc279803305422cd459380ad154e2c4459e820b071e148c1928a3e831f0dec20b418985260a2c0dc80fd033d060e1e4802283030b0c1cf82da80db0a8c036416188120582086c0af0219035e00c80d682e700340b9415f84a2057a0b2c52b1655041e153821f02a102f619e833f066a210a04ac41904ea041c04a40b38166059405e404f87e2104c011404b808e0c3c189804f00960c0a0bbc3d305f905be3448639069a029209cc2a1059e132c09c815082d307140ce8009011505960c1818914e1058e5288ab906ea2b2a0b0c2c306620c82059c9e5016627820afc4b107e503261a981e5186d010602083cf0191055e187802281cb0a8c0a8406986fe008a033c06704b201a206bc0ad0726039406b4153830205d2050c45b063e02820a0c2cf092904f620c84c6826b04f4098c5d10721000e20d800282370f0c1644111854a13e2086c3d5062a0c3c189837d0046043421081d0821b0444086824f07f9044e1868550821f043c1678498821f0e84578410b838a04fa05dc5a70b3a02ec1d1410587a60da2052c1d9014903f611d8273033903de13d807c81e70dfc22040e98416117206fca5715362b5457883c715b9037612d8560807f055c19a8075081e00fa004c34d0011027e19f809e803f092c139801e81b30df401140d3884e00bc1ec857081a30bfc015c02b0601033e18a8046818b0a8c0a08494818306842a6823a817f0d0c01140bd94be061c53140b3830a278a054c1f31515027e0e9809e81430f042874003800606fa04ec003038d021e00181e68103000c0eb406f800605da035c00304450196001819280bf000c09a40578006120a028c00309d1013e001856a8097000c2b44049800615b2023c0030aed010600180ce806f000c040402b80061122011c003053d007e00181fe801713741348210801301740544007814a03a406c4003888e05840af8165086a110c00580230006004c0338305000e02bc28c80090776269c15180010b6e00ac103801f056500ae001802302ca0584005801300be01940af8007015e269c15184fd0af2042c11681b5120202cc4ab401f8046002c0b081650006004c22384350886057c00380af00120eec4d382a3000216dc033830508b2081a003c00b02c20594001801300ca06d4158802b000e082447c81f31299001e005816102ca000c02f8169000e0ac400f82908057002c0b081650006017c009806502d213f42bc8007052a06d44b282b102be058c1ac81eb018a0a02003c00b02c20594001805f02d2004c03281b50346240c1698958800710f400184470632269c01182e505620a8c00085a90016110c0af8161087a271c1c58047077604341818005063a0e0c12382cd057d000e01180ed000600ac4d38041000e011c0c74007934e0a8c01180030562057c0b08007021608b403540078006230c4d38023000e02bc0438037115d010601589a70006008c0af8161021a02bc02388c48057000c011815f02c20eec087810d060208e405782671185000e4d3800300820ac4151802b0776011c28289708057008c01582ae808f0954158400380820ac400188e3008e008c0af81610776043c180823911c20f0447840038082000c4d3803780460a9400085a905da090c002800b063e10a2001c0230562000c11c8527006e26d41dd804782b2007e1c589a68007269c011800b0562057c0b082a30002172c00183bb021a0c0400289b5003e0b02001c00305fe0c7410d82b10716271a001c2b1136a0e2c001404180460b9402080471376008c05782af0776269c0af81610a320b1a020c15f0562008c05789a705460584085822d05ca0104296896c8083008c05782af0776269c1518bef185a057c0b08519021608b4135830b00820acc102404182be) (ReplayFast.packedGroup 6 0x11940e8800b0542008401281a10a9a067411d805d0afa09c402686850d0e1a2c33186830c62122c03a8a46809b01a4005801d00420094150819d00ba0a8c02686350cce01cc522404d8016007401080250542067402e82a3148a01e403b862e804b008400e8069034202541814021803a01a401e846503a2002c15082a3004203e4047801715ce2e144fb8ab5168e08cc10481ed0ae62f542228b7c80430074034803d08ca0744010814b0181008601081a0803b071400e40218a760c0a00ec00b00d2000c01e846505420a8c5c281d115ce00740dd8a4500a600841a482e706060edc09e8233004a013c315804d0101013e0018069003a014c00582a10546291401e81d100420c0c09e802515ce11945c2823306920b9c1db805b0106013615082a30406030c06a8ab4804301a401e8021079a0c0a010c01d00a601a401e81d1098e0084032804c8043013c034803d03a2131c00e805300160a841518a4513ee0ee4028805b00421a7403a866480b7190403a864880a70d34131404f80d200f40e884c700160a841518a45003a013c131800300d200f400582a1054629140e884c7009e060c1ce801d13ee11945c28ae7004a014404c80530cd60c0c1dd823308d212245c1405385420a9c151813700ea04bc1c8869d0d56174c2d782d9089e076c35440518542002c151806916fe000c5228025007a11945c281d115ce26244c282a70c6618d43178331025e014c25f80630c7d0136001806900160a841518a45004a00744fb803d08ca2e140e88ae7131226140dd82a7142e024c31986350c5e0cc40978053077e045c0b7862d01d601342a9404f803a002c15182a113ee000c034803d03a22b9c153832f06960d341888025142e024c31986350c5e013c1cf82d9081204bc09885aa803b00741a48069007a11940e8800b05420a8c5738b8500b6018421783b7060608cc04180510406291426380d7156a04bc061864080b70a84151800b00d2000c01e8465170a0744573801d06920c0c119869b16fe076c0af86b10d660664231867e803b00740018069007a074415282a10546022403d8183073a016c353869f06620b6c2d585b90646053403884c70cd1016e235805a810706ec15082a3010322445a3405b811201ec0e2805a80f710bc030405b800601a401e81d1003a002c15082a315ce02040418091011211945c281bb08962914052805d00ca016c5bf8303073a0eec04386a90cce01ec33d86590a3a118c077813a810f0a94150808d08120a9415382a30d421994199814d025e0522041c083098d020615282a1054602dc05e808708120c842dd85bf032e073404086a1013e01c426380b4816f0a9415086330c6a0236198808d02c102d615282a1054602f4043840900ea0c84332808d8b76065c0c0408985420a8c005800300d200f42328b8503a22b9c4c48985003a0a94197843106960d341208a1716fe021c0448425064216fc0e6808d073e1a84319809f00e201d42638664811b1ac431b808d013d022615282a10546022434f82db0b5616e4191808d80e2131c0124089854a0a841518409028e0c8425f81170b76065c04086a501c2195a043c2a1054e0a8c353869d0d5218d41cf82db0b5616c42e881cd013e01c42638667026e04bc1c8408186620602030c069030600f2028c3f1079a0c6c28680ad011100f600581d4804b18dc35380750cd1002e189830f062a01a40018305054607640e88465001603fc1818063079a05fc1ce837d004a08b40cf81a1011a00f407b866100a21abc1db80870212032c34b403d8546023422584dd007a197c32d849d07d226bc5d68af7144a02040e78be2807b0a8c0468061007a127412981fb0d5a08a405a864a811b2a041198a56807b0a8c030849d0d5a02e434a402586fa11940e882a3004a19f4328867701fa094c0438674804b0df423281d1016e0664126823b05060a1413a827103f606e40848175076e00f406a808d004902de05b8654819706244b240b78d320a8c043868d04a607ec1148645016a29f2043c0b914f9002e0d1806903b211940e8830f062a0a8c1818049033e018c1dd817f045a0e741be80fd047a093c1298a230546002c53d8af3165204540f9865280170a8415382a3089606940d38b2f15aa254c53081151842197c32d86530a7e072c25f837703e215d430a81a903da002c25740818cb219741998409028d01a619381c105460a9c00182fb02ae2e7c1be836480c3289408a8af680a302dc326404f8c7618cc227863c800707041878313000600dc0288302804b0a8c55f8af503be2922001c003062a071a001c02507ee0adc001808106060c62012c1c7009e021c181817f075e04a41ea83150626042403480ff01e60a8c012819d03b607945938a1f034e2e82012c2a30cf619b433e86790d02190c32883310442115401280b500c1013e18a808702120c140278069054e0a8c1d78b9d02e22c92043c109054e0a8c04380cb164a106c0ab83af023a0c54182806902e30a9c151844b143a2e6c0d381e508fa07840b8867908aa1a0208ec2a705462e72065c2a50196021e0e380dd05f6021a079c2a303c207945d14069838e07040ec811d0836075c03480f306260bec01b80dd06d103ce0e081d9023a106c0eb8069038e07ac1d6803702fe03ca034c3ab00d107ae15c81c083af)) (q (ReplayFast.packedGroup 6 0x28ca018c031145a2e7c5e08bc50086126c5c44043978a01b4023804906260c140d182eb00f22c0c0698099179100c603680310552034401880431752012e04c8bb0808701b4021804b017a2f42025c30d082202f45e64043945e28c40218a34806301b401881af00ea01b40238049060a068c03c80bd161100c650c8a31002a012c0238037015e28d45048457046601c45194027804e00c2002c00507a600dc028407980f22f8a068c3d300a3014418140cd879a0482057c0af07aa04341b3406d802203345dc80cd00da2e1c5138b95061a10445db406d819a01b45df40cd802203342898ba8819b03340688513171e0c242088bca81a328642a28a310b3e0c1c2338a2e819b144c0368bd08197115c02d40a7857a304c160408385820afc1718156806f00dc041810480d72b44585809b14990016002806a812f0bfc0fa834b08f501ee053813480db01ec5ea809680c7116402d402f85da0eec1e18063047201b4017404388ae04e200cc0190086077205fc0bd167d02765a180bd162900a627a80f505e600a2049c0931666115c598408386fe0f4c04e80db0105000600080be812b07cc04a40bf8b5202fa052c1a70149031e1c580770266169c1b6815d01b9030e21c843f0705030603581ab006d0236200808c817f172c07040bb859e0dd407140b7874a169c04640a985aa08fa053c1f9018d0296033855b05f1000e1128002813b00dc2a7409781f213140f781528127116422d8b40811f102c2bc408988b62dda03cc51500f1021622c8b6e81070df405f402b802600aa010c1670041020628f83e3023501fe0f980e7010101d603385650af2066c5c8406d88ea12f2027c07502f9008600d8021016a102c2bc855b019601ec5ea820b098a023c0c280a8807f0fd4541402180ce15945db8bbf030a131200dc021009e0f4c00d806b060202bc18a806d007e01fa036c0fd009d00fe02783d300360c0418a806b015a0084036803f14762a8405b8b2080db013c03580ad0042022200dc04f07a600e400d804f004201b4057803700ff2b4c01f8ad4803701fc027812b0b5203bc03f804f0042006c036803f09ce2c8405b8a3a80ff013c03f806d006f0f4c01b407f8042013c1e9807917d601b40568537060a01fc14b836d06ca0e1c51e8aa30412020a03fc021163100fe15d803e80db01ac027c01b00422cda013c0170011008e04982d5030e009c03c40218042013c0358023015e14dc18a801b00da0274575406d804201b4035802307a602bc29b8303063a0c1426780c304ee2c12036c02100d6008c05780ad01bd008600d8023009e0084581404f810a008c03f801b1606025c036403786060c04027831301ba00dc1b2409781a202f4576407f810a008c00d806d01aa2c0a036c02315e9006e060801b0043149c18b83d9084e065411c857b005d006e00d806d15b5006e0608355003603fc03680c100362bd401084eb062a0c041dd831d186a0c5418083bb09d60c7407d8a9e8043030400d831506020f3c12480210026090409181951875006e03680c1014e006c0588aec803714f454e803300fe043c05d855b0af2100c05240098012006c04b40c388062962053c0a715cd030604280c100da02c458440c180da021457a40ab815606f2053c2c514ad02160178517010a034a04bc32b02d2161a044c089154501b601180bd1685008618a802100fd00b6168826d0a6600b2011c0c1012e008c03581ab017a02d406a8b8c8047008c01ec0bd016a2f0a011c0c1018603041aa80ed00da004c18a84eb019a0c0412483cf007a008c05382e3020501b6060809700da1004075406d80da036401983550256035c0a7807f02c503fe00984eb019a06d2053c12303d2029a07ec3d3007103e6105808e81a316d4077403586ea00d2060c097018202d409585a901a203bc5e040f788f2169c2e480e081e704ac09a40ef87a614dc02783368183030403380eb87fe02f45c640e182b60e9c24a404f861e0fdc1e9804e81b7107424040d985a202ec09640d7825604d44fd40c1812e035420180d1018103561e9853706060c1418e851b0986086a068c0b50256019c09a855b0af2032e0b68a8c816f0e3c05b40c580ce0fd204bc0b51745021e104808680a702f453f402180a60082015c0970206004c18a802b09d5025e0818c2909d6025c0d940c384820514195803900b2071461b80f108f503065e180bd80ce11e2028c47300a212d205cc4d7090101fe00c807e816f083c04140b580ce0ffa052c16d14b1027e60e81c8813b29541e381548133019c046407597ae01d204ac1a70101000e001859a8123000c0c7408f80060d62046c003070102260018504810f000c0db40838006148a040c00317c901ee00184f080f3000c27640778006054203ac0030f4d0006001800080ab000c02a407380060e62038c003182901a608884d880cf000c27e406584321482031cafd0a262c1a030c2d501890176007805b871206fa029c2e302ed0146180810107f5010e1da83b30085013e18d831906fa0274240404d89fe000e0e3800303b100f600980668007000c17f803d068a11c40f0819c807b000c15181c1008e2ea4001830107920a8c0fe816500061a44349846101b61a52012c42d085e0e0a010c0050579007606882bc80170fdc06c4003838e00740348003007a) (ReplayFast.packedGroup 5 0x5c1c4808d16f1005e5b489f3016e2dda003c03500022d5400a8037000e020c00c8ae316ee2dbc00b8b7480330c9c1e88302800f009401a80cf004e007c003833900022d541b68037002a05d406181e1007201f423d832b02f20c74051804700322ac201cc2830a71001e01a80cf004e007c0618015006e0db45aa818d03c614e40378009008e001c2be801908f60fb45584027806a030c0678009008e001c0d0817b02ae070c1da805f008900060008027007a00e423a8190807b074c01cc035002a033c01c803d00ae30cc053838318260c3c1da818b03ea010425b801f83320ce400f82b480830bac12b82b4807b12d41fc848080730afc160808305c6010418980b8804f00ec5af400180762d7c5aa8037006a033c0008a11142a277c1c483a50b4a30740678a15071200540ad812706da0eec1608313060611cc240400196aa00dc01a8047002a00e40138001148500e61828049035a068c02a89e90072278a01dcb55007600dc01a8015009600f40148063155d00f65b7801508b2013c040803d015628e201ec09b15c500ee01b8035002a00f4021804b0076018c4f8404b89762dc201dc2d505da005401d84950b4a30740ad836d057e0d24174843703cd010e00a8b6b00c62d9a01ec51316a500e6024804703460c1403c403796ca00f4019c0230139005e22b80e48013071402c803300120cac01c813f002e0b7a01ac0370096010c0288035166e2f1c0748bc0806b0dd401a8b2b168608ac59d403586ea01ac5e68ba300ca00d45db406b80d603a45d7406b86ea0b3c03281b101c62efa028ca8b14fa2a4c5448a6509a20502025ca7900862e4458f80e91715010e5a58a7516aa2da45ba80bb16c900de0118b55004608745a5802316d22dd41158b64806700241958039038a005c259847b0192022a018c0c514e5009e0048039065601640e2817301e2025a011c011004629f40368023004e27fc53c80371512121c0198a51077a2a3c01889e6806f008c53c89ff00da2a3c01889e7001a034454a8457010e29440568c1e8063064c0894027804600540138a8900f62a4a013ca8f002a00dc04c8a9480170c3c005808280470044021803100462ea402580271701012e036804700920c4c18281a305d6012c03c8af480972ea4069804a8047010c018806d004601445e5836b171d014601880430046009c03680b11721009e1ba8524804701b402383050092068c03c80b1161201b4024804706260bac24380d3004e01445e58acf149602ac01189f880a301445e78457020d01460368049002a011c18281a300f2121c04c806b15a2008c05589fc808700c40368a230162))) (q (q (ReplayFast.packedGroup 4 0x1c011800f151a299c542802100062a5a007c023002602cc00780f68027082c1c484c50aca158c2e48bf90286049c601848f045a12a404f8a94800f001c0298000800f000400380090042004c5cb8ba51766061422d8090802707cc074834f011e2e4a004c0330001001e0008023013a0004011801b000e2e9c04c8ba0800f02d4000c0350002001c015801316a22d4c5068009014a27ba004c035002629b40008b53000e00ac50681a7001207cc0394009806a003c0098a6d00022d4c003802b141a069c22b8b59001200740d6830500f22b72009c01314ee001c07980368027000401b8013006a001c079802b012a2852009c007006e03cc5b84007806e001c009801716ba2dc45208389014200545b9401796be12ec009cb530a262d32003cb550002001c03f8a6e800f001c2898b70800f000401b8389000e116422d8b73005e049c1308a72800f00dc1c4803500ee1724155800716ce2b8403089f1015604640638aae800f00dc1c480770b920aac2d3800715be047c014831d02162ab2003c037006a018402e805b0026277c003830b005e1382000c001013900560178158800f001c1c48b5f002a01a44fa4015871202a2003c38916b601a45b64001806e00d401d8b550002001c5b08b6316ba0054065400780022d5401b800716de) (ReplayFast.packedGroup 3 0x34005809d002600c2005c013019a005c005801916a62d2420382cf16cd00660038013001b115c5bb400b801a002c0234017800e27c422b89f48027008c04e80c505e2004c01180108027001c54a4011818a0272002c0110009001e0038013002200140004015833a0f4c23b83028027001c009809d14ea0fd42008b548027008c00d4007800e008c5af80230109001e0038013006211640628a6e80272c4c22c8b0e801f02145af40098046001e010809c8007008c001802108b202fa001c00308b6008c0628b448007116c54a40018002031400440018006000400380370162000400480b51519000e01a80370002)) (q (ReplayFast.packedGroup 2 0x24009800307a614dc00a8303060a068c18e84cd05ae2d42005c46d000d00260098b7708ae2dba003c00f0012001c00180230126162c00581bb03e605aa005c0070046024c2c5819d0342068c092400781122d8c22b8b5c8007002c00180070112002e0058b5f004602740058067007d002e0008013000e) (q (ReplayFast.packedGroup 1 0x400180090026001c0608005002229aa001c0070026000c005802d14d9002e004800700160014006809c8017001c0058003002600b45a7400d800e) (ReplayFast.packedGroup 0 0x9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17270 : (runProg 6 (evenMask 217) (s17270,get4 s17270 0) p17270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h25 h50 h51 h57 h58 h69 h74 h85 h89 h115 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s17270 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z5679,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6916 u74 74),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,(R u48 Z2402 48),Z3854⟩,⟨⟨Z333,(R Z5934 u118 118),Z333,Z333⟩,⟨(R u32 Z1642 32),(R (R Z7264 u74 74) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2865 u55 55),Z4359⟩,⟨⟨Z650,(R Z6202 u74 74),Z650,Z650⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7467,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3327,Z5013⟩,⟨⟨Z989,(R Z6446 u83 83),Z989,Z989⟩,⟨(R Z2184 u74 74),(R (R (R Z7738 u58 58) u99 99) u122 122),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3579,Z5305⟩⟩,⟨⟨⟨Z159,Z5714,Z159,Z159⟩,⟨(R u32 Z1431 32),(R (R Z7004 u99 99) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2436 112),Z3879⟩,⟨⟨Z379,(R Z6006 u116 116),Z379,Z379⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7310,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3114,Z4575⟩,⟨⟨Z697,Z6268,Z697,Z697⟩,⟨(R Z1998 u55 55),(R Z7529 u123 123),(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z3393,Z5078⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z6580 u99 99) u116 116),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2248 48),(R (R (R Z7782 u99 99) u116 116) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3642,Z5363⟩⟩,⟨⟨⟨Z188,Z5760,Z188,Z188⟩,⟨(R u32 Z1522 32),(R (R Z7102 u83 83) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2482 112),Z4055⟩,⟨⟨Z519,(R Z6066 u99 99),Z519,Z519⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7369 u99 99),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R Z3180 u58 58),Z4763⟩,⟨⟨Z746,(R Z6330 u118 118),Z746,Z746⟩,⟨(R u112 Z2058 112),(R Z7560 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3446,Z5173⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z6626,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2312,(R (R (R Z7820 u58 58) u116 116) u122 122),Z2312,Z2312⟩,Z3697,Z5409⟩⟩,⟨⟨⟨Z291,Z5836,Z291,Z291⟩,⟨(R u32 Z1574 32),(R (R Z7206 u74 74) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2748,Z4187⟩,⟨⟨Z590,Z6138,Z590,Z590⟩,⟨Z1857,(R (R Z7418 u83 83) u118 118),Z1857,Z1857⟩,(R u48 (R u32 Z3283 32) 48),Z4911⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6390 u58 58) u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2113,(R (R Z7610 u83 83) u123 123),Z2113,Z2113⟩,Z3500,Z5253⟩,⟨⟨(R u96 Z1242 96),(R Z6750 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2345,Z3763,Z5581⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5692,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u25 Z1374 25),(R (R Z6943 u58 58) u122 122),(R u25 Z1374 25),(R u25 Z1374 25)⟩,(R u48 Z2406 48),Z3859⟩,⟨⟨(R Z348 u69 69),Z5958,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1647 96),(R (R (R Z7275 u58 58) u74 74) u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3009,Z4403⟩,⟨⟨Z663,(R (R (R Z6224 u58 58) u74 74) u122 122),Z663,Z663⟩,⟨Z1931,(R (R (R Z7486 u58 58) u122 122) u123 123),Z1931,Z1931⟩,Z3335,Z5042⟩,⟨⟨Z1005,(R Z6535 u99 99),Z1005,Z1005⟩,⟨Z2203,(R (R Z7751 u58 58) u122 122),Z2203,Z2203⟩,Z3615,Z5330⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5730,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1451 96),(R Z7014 u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2465 48),Z3886⟩,⟨⟨Z405,(R (R Z6018 u58 58) u122 122),Z405,Z405⟩,⟨Z1712,(R (R Z7317 u58 58) u122 122),Z1712,Z1712⟩,Z3121,Z4635⟩,⟨⟨Z721,(R (R Z6284 u58 58) u122 122),Z721,Z721⟩,⟨Z2018,(R (R Z7534 u99 99) u118 118),Z2018,Z2018⟩,Z3399,Z5132⟩,⟨⟨(R Z1116 u21 21),(R (R (R Z6592 u58 58) u99 99) u122 122),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2261 48),(R (R (R (R Z7788 u58 58) u99 99) u118 118) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3651,Z5374⟩⟩,⟨⟨⟨Z247,Z5775,Z247,Z247⟩,⟨(R u32 Z1535 32),(R (R (R Z7142 u58 58) u99 99) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2487 112),Z4091⟩,⟨⟨Z539,(R Z6082 u118 118),Z539,Z539⟩,⟨(R (R Z1789 u3 3) u51 51),Z7376,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z3205 u118 118) u122 122),Z4828⟩,⟨⟨Z761,(R Z6344 u123 123),Z761,Z761⟩,⟨(R u112 Z2067 112),(R (R Z7592 u83 83) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3454,Z5184⟩,⟨⟨(R u32 Z1210 32),(R Z6648 u123 123),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2326,(R (R Z7831 u58 58) u122 122),Z2326,Z2326⟩,Z3704,Z5415⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5856,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1579 32),(R Z7214 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2757 u50 50),Z4231⟩,⟨⟨Z616,(R (R Z6158 u58 58) u122 122),Z616,Z616⟩,⟨(R (R Z1869 u99 99) u116 116),Z7446,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u112 (R u96 Z3309 96) 112),Z4927⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6414 u83 83) u99 99),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R (R (R Z7620 u58 58) u83 83) u116 116) u122 122),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3527,Z5260⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R Z6780 u83 83),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2360 48),Z3769,Z5624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1385,(R (R Z6965 u83 83) u116 116),Z1385,Z1385⟩,(R u48 Z2411 48),Z3868⟩,⟨⟨Z353,Z5972,Z353,Z353⟩,⟨(R u96 Z1651 96),(R (R Z7286 u74 74) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z3075 u58 58),Z4435⟩,⟨⟨(R Z670 u69 69),Z6234,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1954,(R (R Z7495 u83 83) u116 116),Z1954,Z1954⟩,Z3351,Z5062⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R (R Z6558 u58 58) u122 122),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z2211,(R (R (R Z7766 u58 58) u122 122) u123 123),Z2211,Z2211⟩,Z3619,Z5338⟩⟩,⟨⟨⟨Z176,Z5742,Z176,Z176⟩,⟨(R u25 Z1478 25),(R (R (R Z7028 u58 58) u118 118) u122 122),(R u25 Z1478 25),(R u25 Z1478 25)⟩,(R u112 Z2474 112),Z3995⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6032,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1749,(R (R (R Z7329 u58 58) u83 83) u122 122),Z1749,Z1749⟩,Z3141,Z4679⟩,⟨⟨Z736,(R Z6300 u83 83),Z736,Z736⟩,⟨(R u48 Z2035 48),(R Z7541 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3427,Z5143⟩,⟨⟨(R u85 Z1124 85),(R Z6598 u99 99),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2275 112),(R (R (R Z7795 u58 58) u99 99) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3660,Z5381⟩⟩,⟨⟨⟨Z267,Z5785,Z267,Z267⟩,⟨(R u96 Z1549 96),(R (R (R Z7185 u58 58) u74 74) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2646,Z4131⟩,⟨⟨Z548,(R Z6094 u123 123),Z548,Z548⟩,⟨Z1822,(R (R Z7396 u58 58) u122 122),Z1822,Z1822⟩,Z3211,Z4854⟩,⟨⟨Z774,Z6362,Z774,Z774⟩,⟨(R u112 Z2074 112),(R (R (R Z7599 u83 83) u99 99) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3462,Z5192⟩,⟨⟨(R u32 Z1219 32),(R Z6672 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2336,(R (R (R (R Z7846 u58 58) u118 118) u122 122) u123 123),Z2336,Z2336⟩,Z3716,Z5453⟩⟩,⟨⟨⟨Z300,Z5863,Z300,Z300⟩,⟨(R u96 Z1599 96),(R (R (R Z7221 u74 74) u83 83) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u119 Z2823 119),Z4299⟩,⟨⟨Z622,Z6166,Z622,Z622⟩,⟨Z1879,(R (R Z7455 u99 99) u116 116),Z1879,Z1879⟩,Z3319,Z4969⟩,⟨⟨Z921,(R Z6422 u83 83),Z921,Z921⟩,⟨Z2140,(R (R (R Z7625 u83 83) u118 118) u123 123),Z2140,Z2140⟩,Z3553,Z5266⟩,⟨⟨(R u25 Z1310 25),(R (R Z6813 u83 83) u118 118),(R u25 Z1310 25),(R u25 Z1310 25)⟩,(R u112 Z2376 112),Z3813,Z5658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5705,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1419 32),(R (R Z6998 u58 58) u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2431 112),Z3875⟩,⟨⟨Z360,(R Z5994 u99 99),Z360,Z360⟩,⟨(R u96 Z1655 96),Z7297,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3107,Z4527⟩,⟨⟨Z690,(R Z6244 u83 83),Z690,Z690⟩,⟨(R Z1974 u118 118),(R Z7522 u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3380,Z5069⟩,⟨⟨(R u85 Z1070 85),(R Z6572 u99 99),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2238 u123 123),(R Z7775 u99 99),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3635,Z5357⟩⟩,⟨⟨⟨Z182,Z5746,Z182,Z182⟩,⟨(R u85 Z1512 85),(R Z7069 u83 83),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2478 112),Z4031⟩,⟨⟨Z478,Z6042,Z478,Z478⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7359 u58 58) u122 122),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R Z3155 u117 117),Z4741⟩,⟨⟨Z740,Z6318,Z740,Z740⟩,⟨(R u48 Z2045 48),(R Z7550 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3437,Z5147⟩,⟨⟨(R Z1147 u118 118),(R Z6612 u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2287 112),(R (R (R Z7809 u58 58) u118 118) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3680,Z5395⟩⟩,⟨⟨⟨Z287,Z5815,Z287,Z287⟩,⟨(R u96 Z1559 96),(R (R Z7196 u74 74) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u49 Z2687 49),Z4159⟩,⟨⟨Z563,Z6110,Z563,Z563⟩,⟨Z1839,(R Z7405 u116 116),Z1839,Z1839⟩,(R Z3260 u123 123),Z4900⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6374,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7604 u83 83) u99 99),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3491,Z5235⟩,⟨⟨(R u96 Z1235 96),(R Z6686 u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2341,Z3759,Z5526⟩⟩,⟨⟨⟨Z320,Z5869,Z320,Z320⟩,⟨(R u96 Z1606 96),(R (R (R Z7254 u58 58) u74 74) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u119 Z2833 119),Z4331⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z6182 u74 74) u83 83),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1897 u5 5),(R Z7462 u116 116),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z3323,Z4994⟩,⟨⟨Z941,(R (R Z6432 u83 83) u118 118),Z941,Z941⟩,⟨(R Z2159 u58 58),(R (R Z7632 u83 83) u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3560,Z5298⟩,⟨⟨(R (R Z1355 u89 89) u122 122),(R (R (R Z6875 u58 58) u118 118) u122 122),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,(R u112 Z2386 112),Z3829,Z5669⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5681,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1360,Z6924,Z1360,Z1360⟩,(R u48 Z2403 48),Z3855⟩,⟨⟨Z334,(R Z5946 u123 123),Z334,Z334⟩,⟨(R u96 Z1644 96),(R (R (R Z7269 u58 58) u74 74) u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2892 u116 116) u118 118),Z4375⟩,⟨⟨Z651,(R Z6206 u74 74),Z651,Z651⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7471 u58 58) u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3328,Z5014⟩,⟨⟨Z992,(R Z6448 u83 83),Z992,Z992⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z7739 u99 99) u123 123),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3589,Z5306⟩⟩,⟨⟨⟨Z160,Z5720,Z160,Z160⟩,⟨(R u32 Z1432 32),(R (R (R Z7006 u58 58) u99 99) u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2456 48),Z3880⟩,⟨⟨Z380,(R Z6008 u116 116),Z380,Z380⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7311 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3115,Z4579⟩,⟨⟨Z706,(R Z6272 u116 116),Z706,Z706⟩,⟨(R Z2000 u55 55),(R Z7531 u99 99),(R Z2000 u55 55),(R Z2000 u55 55)⟩,Z3394,Z5104⟩,⟨⟨Z1095,(R (R Z6582 u99 99) u118 118),Z1095,Z1095⟩,⟨(R u48 Z2254 48),(R (R (R (R Z7784 u58 58) u99 99) u116 116) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3644,Z5365⟩⟩,⟨⟨⟨Z189,Z5764,Z189,Z189⟩,⟨(R u32 Z1523 32),(R (R Z7105 u83 83) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2483 112),Z4063⟩,⟨⟨Z522,Z6070,Z522,Z522⟩,⟨Z1770,(R Z7371 u116 116),Z1770,Z1770⟩,(R Z3181 u58 58),Z4773⟩,⟨⟨Z747,(R (R Z6338 u58 58) u122 122),Z747,Z747⟩,⟨(R u112 Z2061 112),(R (R (R Z7564 u58 58) u122 122) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3447,Z5181⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R Z6632 u116 116),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2313,(R (R Z7821 u116 116) u123 123),Z2313,Z2313⟩,Z3699,Z5411⟩⟩,⟨⟨⟨Z293,Z5849,Z293,Z293⟩,⟨(R u32 Z1575 32),(R (R Z7209 u74 74) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2749,Z4199⟩,⟨⟨Z591,Z6142,Z591,Z591⟩,⟨Z1859,(R (R (R Z7420 u58 58) u83 83) u122 122),Z1859,Z1859⟩,(R u48 (R u32 Z3284 32) 48),Z4916⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6392 u58 58) u122 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2116,(R Z7611 u83 83),Z2116,Z2116⟩,Z3503,Z5255⟩,⟨⟨(R u96 Z1245 96),(R (R Z6751 u74 74) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2350 48),Z3764,Z5592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5693,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u25 Z1375 25),(R Z6953 u116 116),(R u25 Z1375 25),(R u25 Z1375 25)⟩,(R u48 Z2407 48),Z3861⟩,⟨⟨(R Z349 u69 69),(R Z5962 u74 74),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1648 96),(R (R (R (R Z7280 u58 58) u74 74) u116 116) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3018,Z4419⟩,⟨⟨(R Z665 u69 69),(R (R Z6226 u74 74) u123 123),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1934,(R (R Z7487 u58 58) u122 122),Z1934,Z1934⟩,Z3337,Z5053⟩,⟨⟨Z1027,Z6538,Z1027,Z1027⟩,⟨Z2204,(R (R (R Z7756 u58 58) u116 116) u122 122),Z2204,Z2204⟩,Z3616,Z5335⟩⟩,⟨⟨⟨Z173,Z5731,Z173,Z173⟩,⟨(R u96 Z1452 96),Z7015,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2471 48),Z3975⟩,⟨⟨(R u65 Z443 65),(R (R Z6020 u58 58) u122 122),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z7318 u123 123),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,Z3125,Z4639⟩,⟨⟨(R Z723 u74 74),(R Z6286 u123 123),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u119 Z2019 119),(R (R (R Z7536 u58 58) u99 99) u122 122),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3417,Z5137⟩,⟨⟨(R Z1119 u21 21),(R (R Z6594 u99 99) u123 123),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2269 112),(R (R (R Z7789 u99 99) u118 118) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3652,Z5376⟩⟩,⟨⟨⟨Z261,Z5776,Z261,Z261⟩,⟨(R u96 Z1546 96),(R (R (R Z7164 u58 58) u118 118) u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u49 Z2500 49),Z4115⟩,⟨⟨Z541,(R Z6084 u118 118),Z541,Z541⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7380 u58 58) u122 122),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R Z3207 u122 122),Z4843⟩,⟨⟨Z767,Z6346,Z767,Z767⟩,⟨(R u112 Z2070 112),(R (R (R Z7594 u58 58) u83 83) u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3455,Z5185⟩,⟨⟨(R u32 Z1215 32),Z6652,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2329,(R (R (R (R Z7834 u58 58) u116 116) u118 118) u122 122),Z2329,Z2329⟩,Z3706,Z5416⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5857,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1580 32),(R (R Z7217 u74 74) u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u119 (R u115 Z2820 115) 119),Z4243⟩,⟨⟨(R Z617 u74 74),(R (R Z6160 u58 58) u122 122),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1870 u116 116),(R Z7447 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u112 (R u96 Z3310 96) 112),Z4928⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6416 u83 83) u99 99),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R Z7621 u83 83) u116 116) u123 123),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3528,Z5263⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R Z6784 u99 99),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2361 48),Z3771,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5700,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z6966 u83 83) u118 118),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 Z2428 112),Z3870⟩,⟨⟨Z354,Z5974,Z354,Z354⟩,⟨(R u96 Z1652 96),(R (R (R (R Z7290 u58 58) u74 74) u122 122) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z3078 u58 58),Z4455⟩,⟨⟨Z671,Z6236,Z671,Z671⟩,⟨Z1955,(R (R Z7496 u83 83) u118 118),Z1955,Z1955⟩,Z3352,Z5064⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R Z6564 u123 123),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z2219,(R (R Z7770 u99 99) u116 116),Z2219,Z2219⟩,Z3620,Z5339⟩⟩,⟨⟨⟨Z177,Z5743,Z177,Z177⟩,⟨(R u25 Z1485 25),(R (R (R Z7034 u58 58) u122 122) u123 123),(R u25 Z1485 25),(R u25 Z1485 25)⟩,(R u112 Z2475 112),Z4011⟩,⟨⟨Z471,(R Z6034 u74 74),Z471,Z471⟩,⟨Z1751,(R (R Z7330 u83 83) u123 123),Z1751,Z1751⟩,Z3147,Z4687⟩,⟨⟨Z737,Z6310,Z737,Z737⟩,⟨(R u48 Z2038 48),Z7545,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3433,Z5144⟩,⟨⟨(R u85 Z1126 85),(R Z6600 u99 99),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2279 112),(R (R Z7796 u99 99) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3663,Z5389⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5787,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1556 96),(R Z7187 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2647,Z4139⟩,⟨⟨Z559,Z6098,Z559,Z559⟩,⟨Z1824,Z7401,Z1824,Z1824⟩,(R Z3235 u55 55),Z4861⟩,⟨⟨Z775,(R Z6365 u99 99),Z775,Z775⟩,⟨(R u112 Z2076 112),(R (R (R Z7600 u83 83) u99 99) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3465,Z5194⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z6680 u58 58) u118 118) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2338,Z3721,Z5480⟩⟩,⟨⟨⟨Z308,Z5865,Z308,Z308⟩,⟨(R u96 Z1600 96),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u119 (R u115 Z2830 115) 119),Z4303⟩,⟨⟨Z628,(R Z6174 u74 74),Z628,Z628⟩,⟨Z1885,(R (R Z7456 u99 99) u118 118),Z1885,Z1885⟩,Z3320,Z4979⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6424 u83 83),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z2143,(R (R Z7626 u83 83) u118 118),Z2143,Z2143⟩,Z3555,Z5267⟩,⟨⟨(R u25 Z1315 25),(R (R (R Z6815 u58 58) u83 83) u122 122),(R u25 Z1315 25),(R u25 Z1315 25)⟩,(R u112 Z2377 112),Z3817,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5706,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1420 32),(R Z7001 u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2432 112),Z3876⟩,⟨⟨Z366,Z5998,Z366,Z366⟩,⟨(R u96 Z1656 96),(R Z7298 u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3108,Z4531⟩,⟨⟨Z693,Z6254,Z693,Z693⟩,⟨(R Z1976 u118 118),Z7524,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3385,Z5070⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6574 u99 99),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z2240 u99 99) u123 123),(R (R Z7776 u99 99) u116 116),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3637,Z5359⟩⟩,⟨⟨⟨Z183,Z5747,Z183,Z183⟩,⟨(R Z1515 u89 89),Z7085,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2479 112),Z4035⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6046,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1760 u97 97),(R Z7362 u99 99),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z3156 u117 117) u121 121),Z4751⟩,⟨⟨Z741,Z6322,Z741,Z741⟩,⟨(R u48 Z2047 48),(R (R (R Z7554 u58 58) u116 116) u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3439,Z5152⟩,⟨⟨Z1148,(R (R Z6618 u58 58) u122 122),Z1148,Z1148⟩,⟨Z2295,(R (R Z7810 u118 118) u123 123),Z2295,Z2295⟩,Z3683,Z5404⟩⟩,⟨⟨⟨Z288,Z5816,Z288,Z288⟩,⟨(R u96 Z1560 96),(R (R (R Z7199 u58 58) u74 74) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u49 Z2698 49),Z4163⟩,⟨⟨Z564,Z6114,Z564,Z564⟩,⟨Z1840,(R (R Z7408 u58 58) u122 122),Z1840,Z1840⟩,Z3264,Z4903⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6379 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7606 u83 83) u116 116),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3495,Z5241⟩,⟨⟨(R u96 Z1236 96),(R Z6688 u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2342,Z3760,Z5537⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5870,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1607 96),(R (R (R Z7260 u74 74) u99 99) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u119 (R Z2837 u117 117) 119),Z4339⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6184 u74 74) u83 83),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1899,(R Z7463 u118 118),Z1899,Z1899⟩,Z3324,Z5001⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z6440 u58 58) u83 83) u122 122),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z2162 u58 58),(R Z7734 u99 99),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3561,Z5300⟩,⟨⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z6881 u58 58) u122 122) u123 123),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,(R u112 Z2388 112),Z3830,Z5671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u25 Z1362 25),(R Z6933 u83 83),(R u25 Z1362 25),(R u25 Z1362 25)⟩,(R u48 Z2404 48),Z3856⟩,⟨⟨Z344,Z5954,Z344,Z344⟩,⟨(R u96 Z1645 96),(R (R Z7270 u74 74) u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3005,Z4391⟩,⟨⟨Z656,(R (R Z6214 u74 74) u118 118),Z656,Z656⟩,⟨Z1924,(R (R Z7477 u116 116) u123 123),Z1924,Z1924⟩,Z3331,Z5019⟩,⟨⟨Z993,(R Z6533 u99 99),Z993,Z993⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7740 u99 99),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3613,Z5309⟩⟩,⟨⟨⟨Z161,Z5727,Z161,Z161⟩,⟨(R u96 Z1446 96),(R Z7008 u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2457 48),Z3881⟩,⟨⟨Z403,(R Z6010 u118 118),Z403,Z403⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3119,Z4583⟩,⟨⟨(R Z719 u74 74),(R Z6276 u118 118),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u119 Z2006 119),(R Z7532 u99 99),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3395,Z5126⟩,⟨⟨Z1111,(R (R Z6584 u99 99) u118 118),Z1111,Z1111⟩,⟨(R u48 Z2259 48),(R (R (R Z7785 u99 99) u116 116) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3647,Z5369⟩⟩,⟨⟨⟨Z192,Z5765,Z192,Z192⟩,⟨(R u32 Z1532 32),(R Z7128 u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2484 112),Z4079⟩,⟨⟨Z531,Z6074,Z531,Z531⟩,⟨(R Z1787 u3 3),(R Z7372 u118 118),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z3182,Z4775⟩,⟨⟨Z748,(R (R Z6340 u58 58) u122 122),Z748,Z748⟩,⟨(R u112 Z2064 112),(R (R Z7565 u58 58) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3451,Z5182⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z6636 u118 118),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2314,(R (R (R Z7824 u58 58) u118 118) u122 122),Z2314,Z2314⟩,Z3701,Z5413⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5852,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1576 32),(R (R (R Z7212 u58 58) u74 74) u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2750,Z4215⟩,⟨⟨Z600,(R Z6150 u118 118),Z600,Z600⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z7421 u83 83) u123 123),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u112 (R u96 Z3300 96) 112),Z4924⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6396 u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z7615 u58 58) u83 83) u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3505,Z5257⟩,⟨⟨(R u96 Z1247 96),(R (R Z6758 u74 74) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2351 48),Z3765,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5694,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u25 Z1376 25),(R (R Z6962 u83 83) u99 99),(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R u48 Z2409 48),Z3864⟩,⟨⟨(R Z350 u69 69),(R Z5964 u74 74),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1649 96),(R (R (R Z7281 u74 74) u116 116) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z3023 u51 51) u57 57),Z4427⟩,⟨⟨(R Z666 u69 69),(R (R Z6228 u74 74) u123 123),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1943,(R (R Z7492 u83 83) u99 99),Z1943,Z1943⟩,Z3339,Z5056⟩,⟨⟨Z1029,Z6542,Z1029,Z1029⟩,⟨Z2205,(R (R Z7757 u116 116) u123 123),Z2205,Z2205⟩,Z3617,Z5336⟩⟩,⟨⟨⟨Z174,Z5738,Z174,Z174⟩,⟨Z1466,(R (R Z7019 u58 58) u122 122),Z1466,Z1466⟩,(R u112 Z2472 112),Z3979⟩,⟨⟨(R u65 Z447 65),(R Z6024 u123 123),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7326 u83 83) u116 116),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R Z3130 u57 57),Z4667⟩,⟨⟨Z724,(R Z6288 u123 123),Z724,Z724⟩,⟨(R Z2025 u99 99),(R (R Z7537 u99 99) u123 123),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3420,Z5138⟩,⟨⟨Z1121,(R (R Z6596 u99 99) u123 123),Z1121,Z1121⟩,⟨(R u112 Z2273 112),(R (R Z7790 u99 99) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3654,Z5377⟩⟩,⟨⟨⟨Z262,Z5779,Z262,Z262⟩,⟨(R u96 Z1547 96),(R (R Z7171 u58 58) u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z4119⟩,⟨⟨Z542,(R (R Z6090 u58 58) u122 122),Z542,Z542⟩,⟨Z1818,(R (R Z7386 u116 116) u123 123),Z1818,Z1818⟩,(R Z3208 u118 118),Z4846⟩,⟨⟨Z768,(R Z6350 u83 83),Z768,Z768⟩,⟨(R u112 Z2071 112),(R (R Z7597 u83 83) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3456,Z5186⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z6664 u58 58) u116 116) u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2332,(R (R (R (R Z7840 u58 58) u116 116) u122 122) u123 123),Z2332,Z2332⟩,Z3708,Z5417⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5859,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1581 32),(R (R (R Z7218 u74 74) u83 83) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u119 Z2821 119),Z4255⟩,⟨⟨Z618,(R Z6162 u123 123),Z618,Z618⟩,⟨Z1871,(R Z7451 u123 123),Z1871,Z1871⟩,Z3317,Z4932⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6418 u83 83),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2136,(R (R Z7622 u83 83) u116 116),Z2136,Z2136⟩,Z3531,Z5264⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R Z6787 u116 116),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2364 48),Z3773,Z5652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R Z6969 u83 83) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,(R u112 Z2429 112),Z3871⟩,⟨⟨Z356,(R Z5978 u83 83),Z356,Z356⟩,⟨(R u96 Z1653 96),(R (R (R Z7291 u58 58) u74 74) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z3101 u122 122) u123 123),Z4463⟩,⟨⟨Z676,Z6240,Z676,Z676⟩,⟨Z1957,(R (R (R Z7498 u58 58) u83 83) u122 122),Z1957,Z1957⟩,Z3372,Z5065⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z6566,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R (R Z7773 u58 58) u99 99) u122 122),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3632,Z5342⟩⟩,⟨⟨⟨Z178,Z5744,Z178,Z178⟩,⟨(R Z1490 u21 21),(R (R Z7035 u58 58) u122 122),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2476 112),Z4019⟩,⟨⟨Z472,(R Z6036 u74 74),Z472,Z472⟩,⟨Z1753,(R Z7353 u99 99),Z1753,Z1753⟩,(R (R Z3152 u117 117) u121 121),Z4711⟩,⟨⟨Z738,Z6312,Z738,Z738⟩,⟨(R u48 Z2039 48),(R Z7546 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3434,Z5145⟩,⟨⟨(R u85 Z1127 85),Z6602,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2281 112),(R (R Z7800 u58 58) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3665,Z5393⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5788,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1557 96),(R Z7192 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2648,Z4147⟩,⟨⟨Z561,(R Z6102 u74 74),Z561,Z561⟩,⟨Z1828,(R Z7402 u99 99),Z1828,Z1828⟩,(R Z3236 u55 55),Z4875⟩,⟨⟨Z777,(R Z6366 u99 99),Z777,Z777⟩,⟨Z2083,(R (R (R (R Z7602 u58 58) u83 83) u99 99) u122 122),Z2083,Z2083⟩,Z3488,Z5198⟩,⟨⟨(R u96 Z1229 96),(R (R Z6682 u118 118) u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2339,Z3756,Z5505⟩⟩,⟨⟨⟨Z309,Z5867,Z309,Z309⟩,⟨(R u96 Z1601 96),(R (R (R (R Z7224 u58 58) u74 74) u83 83) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u119 (R u115 Z2831 115) 119),Z4319⟩,⟨⟨Z634,(R Z6178 u74 74),Z634,Z634⟩,⟨(R Z1894 u5 5),(R (R (R Z7458 u58 58) u99 99) u122 122),(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z3321,Z4981⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z6428 u83 83) u116 116),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z2145,(R (R (R (R Z7630 u58 58) u83 83) u122 122) u123 123),Z2145,Z2145⟩,Z3557,Z5280⟩,⟨⟨(R Z1333 u58 58),(R Z6817 u83 83),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u112 Z2378 112),Z3823,Z5664⟩⟩⟩,⟨⟨⟨⟨Z141,Z5707,Z141,Z141⟩,⟨(R u32 Z1425 32),(R Z7002 u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2433 112),Z3877⟩,⟨⟨Z377,Z6002,Z377,Z377⟩,⟨(R u96 Z1657 96),(R (R Z7304 u58 58) u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3109,Z4559⟩,⟨⟨Z694,(R Z6260 u99 99),Z694,Z694⟩,⟨Z1977,(R Z7525 u116 116),Z1977,Z1977⟩,Z3386,Z5071⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z6576 u99 99),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2242,(R (R Z7777 u99 99) u118 118),Z2242,Z2242⟩,Z3639,Z5360⟩⟩,⟨⟨⟨Z186,Z5749,Z186,Z186⟩,⟨Z1519,(R Z7086 u99 99),Z1519,Z1519⟩,(R u112 Z2480 112),Z4039⟩,⟨⟨Z512,Z6048,Z512,Z512⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z7365 u99 99) u118 118),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R (R Z3157 u117 117) u121 121),Z4757⟩,⟨⟨Z742,Z6324,Z742,Z742⟩,⟨(R u48 Z2048 48),(R (R Z7555 u116 116) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3443,Z5160⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R Z6622 u123 123),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2301,(R Z7811 u118 118),Z2301,Z2301⟩,Z3684,Z5405⟩⟩,⟨⟨⟨Z289,Z5832,Z289,Z289⟩,⟨(R u96 Z1561 96),(R Z7201 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2736,Z4167⟩,⟨⟨Z567,(R Z6118 u83 83),Z567,Z567⟩,⟨Z1843,(R (R Z7414 u83 83) u99 99),Z1843,Z1843⟩,(R u48 (R u32 Z3274 32) 48),Z4904⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6382 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7607 u83 83) u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3496,Z5250⟩,⟨⟨(R u96 Z1238 96),(R Z6712 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2343,Z3761,Z5547⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5871,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1627 32),(R (R (R (R Z7262 u58 58) u74 74) u99 99) u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2840,Z4343⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6194 u74 74),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7465 u58 58) u122 122),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3325,Z5002⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6442 u83 83) u123 123),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2164,(R (R Z7735 u99 99) u116 116),Z2164,Z2164⟩,Z3564,Z5303⟩,⟨⟨(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R Z6882 u58 58) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,(R u112 Z2389 112),Z3831,Z5674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u25 Z1371 25),Z6938,(R u25 Z1371 25),(R u25 Z1371 25)⟩,(R u48 Z2405 48),Z3858⟩,⟨⟨(R Z347 u69 69),Z5956,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1646 96),(R Z7271 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3006,Z4399⟩,⟨⟨Z660,(R (R Z6216 u74 74) u118 118),Z660,Z660⟩,⟨Z1930,(R (R (R Z7480 u58 58) u118 118) u122 122),Z1930,Z1930⟩,Z3333,Z5028⟩,⟨⟨Z999,(R Z6534 u99 99),Z999,Z999⟩,⟨Z2189,(R (R Z7745 u58 58) u122 122),Z2189,Z2189⟩,Z3614,Z5312⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5729,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1450 96),(R (R Z7013 u58 58) u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2458 48),Z3885⟩,⟨⟨Z404,(R Z6012 u118 118),Z404,Z404⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7314 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3120,Z4627⟩,⟨⟨(R Z720 u74 74),(R (R Z6282 u58 58) u122 122),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u119 Z2017 119),(R (R Z7533 u99 99) u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3397,Z5127⟩,⟨⟨Z1114,(R (R (R Z6590 u58 58) u99 99) u122 122),Z1114,Z1114⟩,⟨(R u48 Z2260 48),(R (R Z7786 u99 99) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3649,Z5370⟩⟩,⟨⟨⟨Z193,Z5766,Z193,Z193⟩,⟨(R u32 Z1534 32),(R Z7135 u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2485 112),Z4083⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6076,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z7375 u123 123),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R Z3184 u58 58),Z4779⟩,⟨⟨Z749,(R Z6342 u123 123),Z749,Z749⟩,⟨(R u112 Z2065 112),(R (R Z7588 u83 83) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3452,Z5183⟩,⟨⟨(R u32 Z1209 32),(R (R Z6642 u58 58) u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2315,(R (R (R Z7830 u58 58) u122 122) u123 123),Z2315,Z2315⟩,Z3703,Z5414⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5855,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1578 32),(R (R Z7213 u74 74) u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2754,Z4223⟩,⟨⟨(R Z614 u74 74),(R Z6152 u118 118),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1866 u99 99),(R Z7444 u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u112 (R u96 Z3306 96) 112),Z4926⟩,⟨⟨Z883,(R Z6410 u83 83),Z883,Z883⟩,⟨(R Z2131 u97 97),(R (R (R Z7618 u83 83) u116 116) u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3506,Z5258⟩,⟨⟨(R u25 Z1255 25),(R (R (R Z6761 u58 58) u74 74) u122 122),(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R u48 Z2352 48),Z3767,Z5603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5695,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1380,(R Z6963 u83 83),Z1380,Z1380⟩,(R u48 Z2410 48),Z3866⟩,⟨⟨(R Z352 u69 69),Z5970,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1650 96),(R (R (R (R Z7284 u58 58) u74 74) u118 118) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z3025 u51 51) u57 57),Z4431⟩,⟨⟨(R Z668 u69 69),(R Z6230 u74 74),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1951,(R Z7493 u83 83),Z1951,Z1951⟩,Z3341,Z5059⟩,⟨⟨(R Z1036 u83 83),(R Z6546 u116 116),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2209,(R (R (R Z7760 u58 58) u118 118) u122 122),Z2209,Z2209⟩,Z3618,Z5337⟩⟩,⟨⟨⟨Z175,Z5741,Z175,Z175⟩,⟨(R u25 Z1473 25),(R (R (R Z7024 u58 58) u116 116) u122 122),(R u25 Z1473 25),(R u25 Z1473 25)⟩,(R u112 Z2473 112),Z3983⟩,⟨⟨(R u65 Z450 65),Z6030,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7327 u83 83) u118 118),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R Z3131 u57 57),Z4671⟩,⟨⟨Z735,(R Z6298 u83 83),Z735,Z735⟩,⟨Z2030,(R Z7538 u99 99),Z2030,Z2030⟩,Z3424,Z5140⟩,⟨⟨(R u85 Z1122 85),(R Z6597 u99 99),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2274 112),(R (R (R (R Z7794 u58 58) u99 99) u122 122) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3656,Z5380⟩⟩,⟨⟨⟨Z263,Z5784,Z263,Z263⟩,⟨(R u96 Z1548 96),(R (R Z7179 u74 74) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2645,Z4123⟩,⟨⟨Z545,(R (R Z6092 u58 58) u122 122),Z545,Z545⟩,⟨Z1821,(R (R (R Z7389 u58 58) u118 118) u122 122),Z1821,Z1821⟩,(R (R Z3210 u118 118) u122 122),Z4848⟩,⟨⟨Z773,(R Z6352 u83 83),Z773,Z773⟩,⟨(R u112 Z2073 112),(R (R Z7598 u83 83) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3460,Z5189⟩,⟨⟨(R u32 Z1218 32),(R (R Z6668 u116 116) u123 123),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2335,(R (R (R Z7841 u58 58) u116 116) u122 122),Z2335,Z2335⟩,Z3710,Z5448⟩⟩,⟨⟨⟨Z299,Z5862,Z299,Z299⟩,⟨(R u32 Z1582 32),(R (R Z7219 u74 74) u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u119 Z2822 119),Z4275⟩,⟨⟨Z621,(R Z6164 u123 123),Z621,Z621⟩,⟨Z1874,(R Z7453 u99 99),Z1874,Z1874⟩,Z3318,Z4942⟩,⟨⟨Z920,(R Z6420 u83 83),Z920,Z920⟩,⟨Z2138,(R (R (R (R Z7624 u58 58) u83 83) u118 118) u122 122),Z2138,Z2138⟩,Z3542,Z5265⟩,⟨⟨Z1307,(R (R Z6809 u83 83) u99 99),Z1307,Z1307⟩,(R u112 Z2375 112),Z3774,Z5657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5704,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z6992 u99 99),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u112 Z2430 112),Z3874⟩,⟨⟨Z359,Z5990,Z359,Z359⟩,⟨(R u96 Z1654 96),(R (R Z7292 u74 74) u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3105,Z4467⟩,⟨⟨Z680,(R Z6242 u83 83),Z680,Z680⟩,⟨Z1959,(R (R Z7499 u83 83) u123 123),Z1959,Z1959⟩,Z3375,Z5068⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6570 u99 99),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z2237 u99 99),(R (R Z7774 u99 99) u123 123),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3633,Z5353⟩⟩,⟨⟨⟨Z181,Z5745,Z181,Z181⟩,⟨(R u85 Z1501 85),(R (R (R Z7050 u58 58) u74 74) u122 122),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2477 112),Z4027⟩,⟨⟨Z475,Z6040,Z475,Z475⟩,⟨Z1756,Z7355,Z1756,Z1756⟩,(R (R Z3153 u117 117) u121 121),Z4734⟩,⟨⟨Z739,(R Z6314 u99 99),Z739,Z739⟩,⟨(R u48 Z2044 48),(R (R Z7549 u58 58) u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3436,Z5146⟩,⟨⟨(R u85 Z1129 85),(R Z6608 u116 116),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2286 112),(R (R (R Z7805 u58 58) u116 116) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3670,Z5394⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5813,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1558 96),(R (R Z7193 u74 74) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u49 Z2686 49),Z4151⟩,⟨⟨Z562,(R Z6104 u74 74),Z562,Z562⟩,⟨Z1834,Z7403,Z1834,Z1834⟩,(R u119 Z3251 119),Z4891⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6370,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2084,(R (R (R Z7603 u83 83) u99 99) u123 123),Z2084,Z2084⟩,Z3489,Z5224⟩,⟨⟨(R u96 Z1232 96),(R (R Z6684 u118 118) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2340,Z3758,Z5508⟩⟩,⟨⟨⟨Z310,Z5868,Z310,Z310⟩,⟨(R u96 Z1602 96),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u119 (R u115 Z2832 115) 119),Z4327⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6180 u74 74),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1896 u5 5),(R Z7460 u99 99),(R Z1896 u5 5),(R Z1896 u5 5)⟩,Z3322,Z4985⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R Z6430 u83 83) u118 118),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z2157 u58 58),(R (R (R Z7631 u58 58) u83 83) u122 122),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3559,Z5284⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z6839 u99 99),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u112 Z2385 112),Z3826,Z5668⟩⟩⟩,⟨⟨⟨⟨Z158,Z5713,Z158,Z158⟩,⟨(R u32 Z1426 32),(R (R Z7003 u99 99) u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2435 112),Z3878⟩,⟨⟨Z378,Z6004,Z378,Z378⟩,⟨(R u96 Z1658 96),(R Z7305 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3113,Z4567⟩,⟨⟨Z695,Z6262,Z695,Z695⟩,⟨Z1990,(R (R Z7528 u58 58) u122 122),Z1990,Z1990⟩,Z3392,Z5072⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z6578 u99 99) u116 116),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2247 48),(R (R (R Z7779 u58 58) u99 99) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3641,Z5362⟩⟩,⟨⟨⟨Z187,Z5752,Z187,Z187⟩,⟨(R u32 Z1520 32),(R Z7089 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2481 112),Z4043⟩,⟨⟨Z518,(R Z6050 u83 83),Z518,Z518⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R (R Z7367 u58 58) u99 99) u122 122),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z3166,Z4758⟩,⟨⟨Z743,(R Z6328 u116 116),Z743,Z743⟩,⟨(R u48 Z2050 48),(R (R Z7559 u118 118) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3445,Z5164⟩,⟨⟨(R Z1173 u55 55),(R Z6624 u123 123),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2305,(R (R (R Z7815 u58 58) u122 122) u123 123),Z2305,Z2305⟩,Z3688,Z5408⟩⟩,⟨⟨⟨Z290,Z5834,Z290,Z290⟩,⟨(R u32 Z1573 32),(R (R Z7202 u74 74) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2743,Z4183⟩,⟨⟨Z588,(R Z6134 u99 99),Z588,Z588⟩,⟨Z1844,(R (R Z7417 u83 83) u116 116),Z1844,Z1844⟩,(R u48 (R u32 Z3280 32) 48),Z4910⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6384 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2110,(R (R (R Z7609 u58 58) u83 83) u122 122),Z2110,Z2110⟩,Z3498,Z5252⟩,⟨⟨(R u96 Z1241 96),(R Z6718 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2344,Z3762,Z5548⟩⟩,⟨⟨⟨Z332,Z5872,Z332,Z332⟩,⟨(R u32 Z1629 32),(R (R (R Z7263 u74 74) u99 99) u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2864 u55 55),Z4347⟩,⟨⟨Z645,(R (R Z6198 u74 74) u99 99),Z645,Z645⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7466 u123 123),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3326,Z5007⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6444 u83 83) u123 123),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2167,(R (R Z7736 u99 99) u118 118),Z2167,Z2167⟩,Z3566,Z5304⟩,⟨⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z6914 u58 58) u74 74) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,(R u112 Z2390 112),Z3852,Z5677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17270 ok17270)
